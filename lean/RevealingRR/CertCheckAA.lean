import RevealingRR.CertCheck

/-!
# CertCheckAA: affine arithmetic for the kernel checker, with its soundness proof

The expression language `Ex`, the goals `Goal`, the trees `Tree` and the boxes of balls are those of
`CertCheck.lean`, so every existing reification (`Ex.eval`, `Goal.holds`, by `rfl`) applies
unchanged. Only the evaluation on a leaf box changes: plain balls are replaced by **affine forms**.

* `AF = ⟨c, a, e, bad⟩` stands for the reals `x` with `x·2^P = (c₁ − c₂) + Σᵢ (aᵢ₁ − aᵢ₂)·εᵢ + δ`,
  `|δ| ≤ e`, for given noise values `εᵢ ∈ [−1, 1]`, one per box variable (`AF.Mem`). Box variable
  `j` with ball `⟨a, b, r, _⟩` becomes `(a − b) + r·ε_j` (`toAFs`), exactly.
* Operations: exact `+`, `−`; `×` with the second-order terms swept into `e`; the reciprocal by the
  min-range linearisation `1/X = −(A/S)·X + g(X)`, `g ∈ [2N/hi, N/lo + N·lo/hi²]` (`inv_band`);
  `abs` (sign known: `±x`; else the ball `|c| ± (Σ|aᵢ| + e)`). All rounding is outward and
  branch-free on `Nat`, as in `CertCheck.lean`.
* `checkA_sound`, `checkGA_sound`: the same statements as `check_sound`, `checkG_sound`.

**Use** (templates: `CertCheckAAPhi.lean`, `CertCheckAAEta.lean`). The generator
writes `def T : Tree` and
`theorem chk : checkA 64 E T box0 = true := by decide +kernel` (`checkGA 64 G` for a `Goal`); above
`L` leaves it writes chunk theorems `c_j` in `…Part<k>` modules and assembles them with
`checkA_node` / `checkGA_node`. The field proof is the ball one with `checkA_sound` in place of
`check_sound`. Kernel cost measured: 30–75 ms and 9–21 MB per leaf (`phi`, `eta`), so chunks of
`L ≈ 100` leaves for expressions as heavy as `eta`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.AA

open RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Ball (nadd nsub nmul ndiv nshr npow cast_tsub_tsub shr_bounds div_bounds)

/-! ## 1. Affine forms and their operations (computation; kernel-fast) -/

/-- An affine form: centre `c = c.1 − c.2`, noise coefficients `a` (signed pairs), error radius
`e`, failure count `bad` (`0` = valid), all at scale `2^P`. -/
structure AF where
  c : ℕ × ℕ
  a : List (ℕ × ℕ)
  e : ℕ
  bad : ℕ

/-- Normalised signed pair `p − n`. -/
def nrm (p n : ℕ) : ℕ × ℕ := (Nat.sub p n, Nat.sub n p)

/-- `|x.1 − x.2|`. -/
def sabs (x : ℕ × ℕ) : ℕ := Nat.add (Nat.sub x.1 x.2) (Nat.sub x.2 x.1)

/-- Coefficientwise sum (missing entries are `0`). -/
def addL (xs ys : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ) → List (ℕ × ℕ)) (fun ys => ys)
    (fun x _ ih ys => List.casesOn (motive := fun _ => List (ℕ × ℕ)) ys (x :: ih [])
      (fun y ys' => nrm (Nat.add x.1 y.1) (Nat.add x.2 y.2) :: ih ys')) xs ys

/-- Coefficientwise negation. -/
def negL (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun x _ acc => (x.2, x.1) :: acc) xs

/-- Coefficients times `s / 2^P`, each rounded (error `< 1` per coefficient). -/
def scaleL (P : ℕ) (s : ℕ × ℕ) (xs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  List.rec (motive := fun _ => List (ℕ × ℕ)) []
    (fun x _ acc => nrm (Nat.shiftRight (Nat.add (Nat.mul s.1 x.1) (Nat.mul s.2 x.2)) P)
      (Nat.shiftRight (Nat.add (Nat.mul s.1 x.2) (Nat.mul s.2 x.1)) P) :: acc) xs

/-- `Σ |aᵢ|`. -/
def sumAbs (xs : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ acc => Nat.add (sabs x) acc) xs

/-- Length. -/
def lenL (xs : List (ℕ × ℕ)) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun _ _ acc => Nat.succ acc) xs

namespace AF

/-- Sum (exact). -/
def add (x y : AF) : AF :=
  ⟨nrm (Nat.add x.c.1 y.c.1) (Nat.add x.c.2 y.c.2), addL x.a y.a, Nat.add x.e y.e,
   Nat.add x.bad y.bad⟩

/-- Negation (exact). -/
def neg (x : AF) : AF := ⟨(x.c.2, x.c.1), negL x.a, x.e, x.bad⟩

/-- Product: `c₁c₂ + Σ(c₁bᵢ + c₂aᵢ)εᵢ`, error `|c₁|e₂ + |c₂|e₁ + (Σ|aᵢ| + e₁)(Σ|bᵢ| + e₂)` plus
rounding. -/
def mul (P : ℕ) (x y : AF) : AF :=
  ⟨nrm (Nat.shiftRight (Nat.add (Nat.mul x.c.1 y.c.1) (Nat.mul x.c.2 y.c.2)) P)
      (Nat.shiftRight (Nat.add (Nat.mul x.c.1 y.c.2) (Nat.mul x.c.2 y.c.1)) P),
   addL (scaleL P x.c y.a) (scaleL P y.c x.a),
   Nat.add (Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.mul (sabs x.c) y.e)
      (Nat.mul (sabs y.c) x.e)) (Nat.mul (Nat.add (sumAbs x.a) x.e) (Nat.add (sumAbs y.a) y.e))) P)
      (Nat.mul 2 (Nat.add (lenL x.a) (lenL y.a)))) 2,
   Nat.add x.bad y.bad⟩

/-- The reciprocal of a form with centre `m ≥ 0` and total radius `s` (valid iff `s < m`), given the
slope `A ≈ 2^{3P}/hi²`, the midpoint `B` of the band of `g` and its half-width `D`. -/
def invK (P : ℕ) (x : AF) (m s hi A B D : ℕ) : AF :=
  bif Nat.blt s m then
    ⟨nrm B (Nat.shiftRight (Nat.mul A m) P), negL (scaleL P (A, 0) x.a),
     Nat.add (Nat.add (Nat.add (Nat.add (Nat.shiftRight (Nat.mul A x.e) P) D)
       (Nat.shiftRight hi P)) (lenL x.a)) 4, x.bad⟩
  else ⟨(0, 0), [], 0, Nat.add x.bad 1⟩

/-- Reciprocal of a form with centre `≥ 0` (min-range linearisation on `[lo, hi] = [m − s, m + s]`):
`N/X = −α X + g(X)`, `N = 2^{2P}`, `α = A/2^P ≥ N/hi²`, `g ∈ [2N/hi, N/lo + N lo/hi² + hi/2^P]`. -/
def invPos (P : ℕ) (x : AF) : AF :=
  let m := sabs x.c
  let s := Nat.add (sumAbs x.a) x.e
  let lo := Nat.sub m s
  let hi := Nat.add m s
  let N := Nat.pow 2 (Nat.mul 2 P)
  let A := Nat.add (Nat.div (Nat.mul N (Nat.pow 2 P)) (Nat.mul hi hi)) 1
  let Glo := Nat.div (Nat.mul 2 N) hi
  let Ghi := Nat.add (Nat.add (Nat.div N lo) (Nat.div (Nat.mul N lo) (Nat.mul hi hi))) 2
  let B := Nat.div (Nat.add Glo Ghi) 2
  invK P x m s hi A B (Nat.sub Ghi B)

/-- Reciprocal; bad unless `0` is outside the range of the form. -/
def inv (P : ℕ) (x : AF) : AF :=
  bif Nat.beq (Nat.sub x.c.2 x.c.1) 0 then invPos P x else neg (invPos P (neg x))

/-- The exact form `n`. -/
def ofNat (P n : ℕ) : AF := ⟨(Nat.mul n (Nat.pow 2 P), 0), [], 0, 0⟩

/-- A form around the rational `q` (the ball `Ball.ofRat P q`). -/
def ofRat (P : ℕ) (q : ℚ) : AF :=
  ⟨(Nat.div (Nat.mul q.num.toNat (Nat.pow 2 P)) q.den,
    Nat.div (Nat.mul (-q.num).toNat (Nat.pow 2 P)) q.den), [], 1, 0⟩

/-- The exact form `0`. -/
def zero : AF := ⟨(0, 0), [], 0, 0⟩

/-- Horner evaluation (mirrors `Tube.horner`). -/
def hornerA (P : ℕ) (L : List AF) (x : AF) : AF :=
  List.rec (motive := fun _ => AF) zero (fun a _ acc => add a (mul P x acc)) L

/-- Its derivative (mirrors `Tube.hornerD`). -/
def hornerDA (P : ℕ) (L : List AF) (x : AF) : AF :=
  List.rec (motive := fun _ => AF) zero (fun _ as acc => add (hornerA P as x) (mul P x acc)) L

/-- Natural power. -/
def pow (P : ℕ) (x : AF) (n : ℕ) : AF :=
  Nat.rec (motive := fun _ => AF) (ofNat P 1) (fun _ acc => mul P acc x) n

/-- Absolute value: `±x` if the sign is known, else the ball `|c| ± (Σ|aᵢ| + e)`. -/
def abs (x : AF) : AF :=
  bif Nat.ble (Nat.add (sumAbs x.a) x.e) (sabs x.c) then
    (bif Nat.beq (Nat.sub x.c.2 x.c.1) 0 then x else neg x)
  else ⟨(sabs x.c, 0), [], Nat.add (sumAbs x.a) x.e, x.bad⟩

/-- The form is valid and its range lies in `(0, ∞)`. -/
def pos (x : AF) : Bool :=
  Nat.beq x.bad 0 && Nat.blt (Nat.add (Nat.add x.c.2 (sumAbs x.a)) x.e) x.c.1

end AF

/-- Environment lookup (default the exact `0`); by recursors, for the kernel. -/
def lookupA (env : List AF) (i : ℕ) : AF :=
  List.rec (motive := fun _ => ℕ → AF) (fun _ => AF.zero)
    (fun x _ ih j => Nat.casesOn (motive := fun _ => AF) j x (fun k => ih k)) env i

/-- The affine value of an expression (by the recursor `Ex.rec`, for the kernel). -/
noncomputable def evA (P : ℕ) (e : Ex) : List AF → AF :=
  Ex.rec (motive := fun _ => List AF → AF)
    (fun i env => lookupA env i)
    (fun n _ => AF.ofNat P n)
    (fun _ => AF.zero)
    (fun _ => AF.ofNat P 1)
    (fun q _ => AF.ofRat P q)
    (fun _ _ fx fy env => AF.add (fx env) (fy env))
    (fun _ _ fx fy env => AF.add (fx env) (AF.neg (fy env)))
    (fun _ _ fx fy env => AF.mul P (fx env) (fy env))
    (fun _ _ fx fy env => AF.mul P (fx env) (AF.inv P (fy env)))
    (fun _ fx env => AF.neg (fx env))
    (fun _ n fx env => AF.pow P (fx env) n)
    (fun rows _ _ fu fv env =>
      AF.hornerA P (rows.map fun r => AF.hornerA P (r.map (AF.ofRat P)) (fv env)) (fu env))
    (fun rows _ _ fu fv env =>
      AF.hornerDA P (rows.map fun r => AF.hornerA P (r.map (AF.ofRat P)) (fv env)) (fu env))
    (fun _ _ fx fb env => fb (fx env :: env))
    (fun _ fx env => AF.abs (fx env))
    e

/-- `j` zero coefficients. -/
def zerosL (j : ℕ) : List (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ)) [] (fun _ acc => (0, 0) :: acc) j

/-- The box as affine forms: variable `j` (ball `⟨a, b, r, bad⟩`) is `(a − b) + r ε_j`. -/
def toAFs (box : List Ball) : ℕ → List AF :=
  List.rec (motive := fun _ => ℕ → List AF) (fun _ => [])
    (fun b _ ih j => ⟨(b.a, b.b), zerosL j ++ [(b.r, 0)], 0, b.bad⟩ :: ih (Nat.succ j)) box

/-- **The checker** (affine arithmetic): `e` is positive on every leaf box of `t`. -/
noncomputable def checkA (P : ℕ) (e : Ex) (t : Tree) : List Ball → Bool :=
  Tree.rec (motive := fun _ => List Ball → Bool) (fun box => (evA P e (toAFs box 0)).pos)
    (fun i _ _ fl fr box => fl (modifyAt Ball.halfL i box) && fr (modifyAt Ball.halfR i box)) t

/-- The affine test of a goal (by the recursor, for the kernel). -/
noncomputable def goalChkA (P : ℕ) (g : Goal) : List AF → Bool :=
  Goal.rec (motive := fun _ => List AF → Bool)
    (fun e env => (evA P e env).pos)
    (fun _ _ fg fh env => fg env && fh env)
    (fun _ _ fg fh env => fg env || fh env)
    (fun x _ fg env => fg (evA P x env :: env)) g

/-- **The goal checker** (affine arithmetic): `g` holds on every leaf box of `t`. -/
noncomputable def checkGA (P : ℕ) (g : Goal) (t : Tree) : List Ball → Bool :=
  Tree.rec (motive := fun _ => List Ball → Bool) (fun box => goalChkA P g (toAFs box 0))
    (fun i _ _ fl fr box => fl (modifyAt Ball.halfL i box) && fr (modifyAt Ball.halfR i box)) t

/-! ## 2. Meaning of a form -/

/-- A signed pair as a real. -/
def pairR (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) - p.2

/-- `Σᵢ aᵢ εᵢ` (missing entries count as `0`). -/
def dot : List (ℕ × ℕ) → List ℝ → ℝ
  | p :: ps, t :: ts => pairR p * t + dot ps ts
  | _, _ => 0

/-- Noise values in `[−1, 1]`. -/
def NoiseOK (ε : List ℝ) : Prop := ∀ t ∈ ε, |t| ≤ 1

/-- `x` is represented by the form `A` at the noise values `ε` (vacuous for a bad form). -/
def AF.Mem (P : ℕ) (ε : List ℝ) (x : ℝ) (A : AF) : Prop :=
  A.bad = 0 → |x * 2 ^ P - (pairR A.c + dot A.a ε)| ≤ A.e

/-- Pointwise representation of an environment. -/
abbrev EnvMemA (P : ℕ) (ε : List ℝ) (env : List ℝ) (aenv : List AF) : Prop :=
  List.Forall₂ (fun v A => AF.Mem P ε v A) env aenv

/-! ### Lists of coefficients -/

theorem pairR_nrm (p n : ℕ) : pairR (nrm p n) = (p : ℝ) - n := by
  simp only [pairR, nrm, nsub]; exact cast_tsub_tsub p n

theorem sabs_cast (x : ℕ × ℕ) : ((sabs x : ℕ) : ℝ) = |pairR x| := by
  simp only [sabs, pairR, nadd, nsub]
  rcases le_total x.1 x.2 with h | h
  · have h' : (x.1 : ℝ) ≤ x.2 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
  · have h' : (x.2 : ℝ) ≤ x.1 := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]

theorem le_cast_tsub (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h

theorem dot_nil (ε : List ℝ) : dot [] ε = 0 := by cases ε <;> rfl

theorem dot_nil' (xs : List (ℕ × ℕ)) : dot xs [] = 0 := by cases xs <;> rfl

theorem dot_cons (p : ℕ × ℕ) (ps : List (ℕ × ℕ)) (t : ℝ) (ts : List ℝ) :
    dot (p :: ps) (t :: ts) = pairR p * t + dot ps ts := rfl

theorem NoiseOK.head {t : ℝ} {ts : List ℝ} (h : NoiseOK (t :: ts)) : |t| ≤ 1 :=
  h t List.mem_cons_self

theorem NoiseOK.tail {t : ℝ} {ts : List ℝ} (h : NoiseOK (t :: ts)) : NoiseOK ts :=
  fun s hs => h s (List.mem_cons_of_mem _ hs)

theorem dot_addL : ∀ (xs ys : List (ℕ × ℕ)) (ε : List ℝ),
    dot (addL xs ys) ε = dot xs ε + dot ys ε
  | [], ys, ε => by rw [dot_nil, zero_add]; rfl
  | _ :: _, [], [] => by simp only [dot_nil', add_zero]
  | x :: xs, [], t :: ts => by
      change dot (x :: addL xs []) (t :: ts) = _
      rw [dot_cons, dot_cons, dot_addL xs [] ts, dot_nil, dot_nil, add_zero, add_zero]
  | _ :: _, _ :: _, [] => by simp only [dot_nil', add_zero]
  | x :: xs, y :: ys, t :: ts => by
      change dot (nrm (Nat.add x.1 y.1) (Nat.add x.2 y.2) :: addL xs ys) (t :: ts) = _
      rw [dot_cons, dot_cons, dot_cons, dot_addL xs ys ts, pairR_nrm]
      simp only [pairR, nadd]; push_cast; ring

theorem dot_negL : ∀ (xs : List (ℕ × ℕ)) (ε : List ℝ), dot (negL xs) ε = -dot xs ε
  | [], ε => by rw [dot_nil, neg_zero]; rfl
  | _ :: _, [] => by simp only [dot_nil', neg_zero]
  | x :: xs, t :: ts => by
      change dot ((x.2, x.1) :: negL xs) (t :: ts) = _
      rw [dot_cons, dot_cons, dot_negL xs ts]; simp only [pairR]; ring

theorem dot_le : ∀ (xs : List (ℕ × ℕ)) (ε : List ℝ), NoiseOK ε → |dot xs ε| ≤ (sumAbs xs : ℝ)
  | [], ε, _ => by rw [dot_nil, abs_zero]; exact Nat.cast_nonneg _
  | _ :: _, [], _ => by rw [dot_nil', abs_zero]; exact Nat.cast_nonneg _
  | x :: xs, t :: ts, h => by
      rw [dot_cons]
      change _ ≤ ((Nat.add (sabs x) (sumAbs xs) : ℕ) : ℝ)
      rw [nadd, Nat.cast_add, sabs_cast]
      calc |pairR x * t + dot xs ts| ≤ |pairR x * t| + |dot xs ts| := abs_add_le _ _
        _ ≤ |pairR x| * 1 + sumAbs xs := by
            rw [abs_mul]; gcongr
            · exact h.head
            · exact dot_le xs ts h.tail
        _ = _ := by ring

/-- Rounding a difference of two shifted naturals. -/
theorem rnd (A B P : ℕ) :
    |(2 : ℝ) ^ P * (((A >>> P : ℕ) : ℝ) - ((B >>> P : ℕ) : ℝ)) - ((A : ℝ) - B)| ≤ 2 ^ P := by
  obtain ⟨hA1, hA2⟩ := shr_bounds A P
  obtain ⟨hB1, hB2⟩ := shr_bounds B P
  rw [abs_le]; constructor <;> linarith

theorem dot_scaleL (P : ℕ) (s : ℕ × ℕ) : ∀ (xs : List (ℕ × ℕ)) (ε : List ℝ), NoiseOK ε →
    |(2 : ℝ) ^ P * dot (scaleL P s xs) ε - pairR s * dot xs ε| ≤ 2 ^ P * (lenL xs : ℝ)
  | [], ε, _ => by
      change |(2 : ℝ) ^ P * dot [] ε - pairR s * dot [] ε| ≤ 2 ^ P * ((0 : ℕ) : ℝ)
      simp [dot_nil]
  | _ :: _, [], _ => by
      rw [dot_nil', dot_nil']; simp only [mul_zero, sub_zero, abs_zero]; positivity
  | x :: xs, t :: ts, h => by
      change |(2 : ℝ) ^ P *
          dot (nrm (Nat.shiftRight (Nat.add (Nat.mul s.1 x.1) (Nat.mul s.2 x.2)) P)
            (Nat.shiftRight (Nat.add (Nat.mul s.1 x.2) (Nat.mul s.2 x.1)) P) :: scaleL P s xs)
            (t :: ts) - pairR s * dot (x :: xs) (t :: ts)| ≤
        2 ^ P * ((Nat.succ (lenL xs) : ℕ) : ℝ)
      rw [dot_cons, dot_cons, pairR_nrm]
      simp only [nshr, nadd, nmul]
      have ih := dot_scaleL P s xs ts h.tail
      have hr := rnd (s.1 * x.1 + s.2 * x.2) (s.1 * x.2 + s.2 * x.1) P
      have hp : pairR s * pairR x =
          ((s.1 * x.1 + s.2 * x.2 : ℕ) : ℝ) - ((s.1 * x.2 + s.2 * x.1 : ℕ) : ℝ) := by
        simp only [pairR]; push_cast; ring
      rw [← hp] at hr
      set q := (((s.1 * x.1 + s.2 * x.2) >>> P : ℕ) : ℝ) - (((s.1 * x.2 + s.2 * x.1) >>> P : ℕ) : ℝ)
      calc _ = |(2 ^ P * q - pairR s * pairR x) * t +
              (2 ^ P * dot (scaleL P s xs) ts - pairR s * dot xs ts)| := by congr 1; ring
        _ ≤ |2 ^ P * q - pairR s * pairR x| * |t| +
              |2 ^ P * dot (scaleL P s xs) ts - pairR s * dot xs ts| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ 2 ^ P * 1 + 2 ^ P * (lenL xs : ℝ) := by
            gcongr
            exact h.head
        _ = _ := by push_cast; ring

/-! ### The operations are sound -/

section ops

variable {P : ℕ} {ε : List ℝ}

theorem mem_zero : AF.Mem P ε 0 AF.zero := by
  intro _; simp [AF.zero, pairR, dot_nil]

theorem mem_ofNat (n : ℕ) : AF.Mem P ε (n : ℝ) (AF.ofNat P n) := by
  intro _; simp [AF.ofNat, pairR, dot_nil]

theorem mem_ofRat (q : ℚ) : AF.Mem P ε (q : ℝ) (AF.ofRat P q) := by
  intro _
  have h := Ball.mem_ofRat P q rfl
  simp only [Ball.ofRat] at h
  simp only [AF.ofRat, pairR, dot_nil, add_zero, Nat.cast_one]
  simpa using h

theorem mem_add {u v : ℝ} {x y : AF} (hx : AF.Mem P ε u x) (hy : AF.Mem P ε v y) :
    AF.Mem P ε (u + v) (AF.add x y) := by
  intro hb
  simp only [AF.add, nadd] at hb ⊢
  have hx' := hx (by omega)
  have hy' := hy (by omega)
  rw [pairR_nrm, dot_addL]
  simp only [pairR] at hx' hy'
  rw [abs_le] at hx' hy' ⊢
  push_cast
  constructor <;> linarith

theorem mem_neg {u : ℝ} {x : AF} (hx : AF.Mem P ε u x) : AF.Mem P ε (-u) (AF.neg x) := by
  intro hb
  simp only [AF.neg] at hb ⊢
  have hx' := hx hb
  rw [dot_negL]
  simp only [pairR] at hx' ⊢
  rw [abs_le] at hx' ⊢
  constructor <;> linarith

theorem mem_sub {u v : ℝ} {x y : AF} (hx : AF.Mem P ε u x) (hy : AF.Mem P ε v y) :
    AF.Mem P ε (u - v) (AF.add x (AF.neg y)) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

theorem mem_mul (hε : NoiseOK ε) {u v : ℝ} {x y : AF} (hx : AF.Mem P ε u x)
    (hy : AF.Mem P ε v y) : AF.Mem P ε (u * v) (AF.mul P x y) := by
  intro hb
  simp only [AF.mul, nadd, nmul, nshr] at hb ⊢
  have hx' := hx (by omega)
  have hy' := hy (by omega)
  rw [pairR_nrm, dot_addL]
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  have hc := rnd (x.c.1 * y.c.1 + x.c.2 * y.c.2) (x.c.1 * y.c.2 + x.c.2 * y.c.1) P
  have hcc : pairR x.c * pairR y.c = ((x.c.1 * y.c.1 + x.c.2 * y.c.2 : ℕ) : ℝ) -
      ((x.c.1 * y.c.2 + x.c.2 * y.c.1 : ℕ) : ℝ) := by
    simp only [pairR]; push_cast; ring
  rw [← hcc] at hc
  have h1 := dot_scaleL P x.c y.a ε hε
  have h2 := dot_scaleL P y.c x.a ε hε
  have hLx := dot_le x.a ε hε
  have hLy := dot_le y.a ε hε
  obtain ⟨-, hE⟩ := shr_bounds
    (sabs x.c * y.e + sabs y.c * x.e + (sumAbs x.a + x.e) * (sumAbs y.a + y.e)) P
  push_cast at hE ⊢
  rw [sabs_cast, sabs_cast] at hE
  -- the second-order remainder
  have hk : |(u * 2 ^ P) * (v * 2 ^ P) - pairR x.c * pairR y.c - pairR x.c * dot y.a ε -
      pairR y.c * dot x.a ε| ≤ |pairR x.c| * y.e + |pairR y.c| * x.e +
        ((sumAbs x.a : ℝ) + x.e) * ((sumAbs y.a : ℝ) + y.e) := by
    set X := u * 2 ^ P
    set Y := v * 2 ^ P
    have e1 : X * Y - pairR x.c * pairR y.c - pairR x.c * dot y.a ε - pairR y.c * dot x.a ε =
        pairR x.c * (Y - (pairR y.c + dot y.a ε)) + pairR y.c * (X - (pairR x.c + dot x.a ε)) +
        (dot x.a ε + (X - (pairR x.c + dot x.a ε))) *
          (dot y.a ε + (Y - (pairR y.c + dot y.a ε))) := by ring
    rw [e1]
    calc _ ≤ |pairR x.c * (Y - (pairR y.c + dot y.a ε))| +
          |pairR y.c * (X - (pairR x.c + dot x.a ε))| +
          |(dot x.a ε + (X - (pairR x.c + dot x.a ε))) *
            (dot y.a ε + (Y - (pairR y.c + dot y.a ε)))| := abs_add_three _ _ _
      _ = |pairR x.c| * |Y - (pairR y.c + dot y.a ε)| +
          |pairR y.c| * |X - (pairR x.c + dot x.a ε)| +
          |dot x.a ε + (X - (pairR x.c + dot x.a ε))| *
            |dot y.a ε + (Y - (pairR y.c + dot y.a ε))| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ _ := by
          gcongr
          · exact (abs_add_le _ _).trans (add_le_add hLx hx')
          · exact (abs_add_le _ _).trans (add_le_add hLy hy')
  rw [abs_le] at hk hc h1 h2 ⊢
  constructor
  · refine le_of_mul_le_mul_right ?_ hs
    nlinarith
  · refine le_of_mul_le_mul_right ?_ hs
    nlinarith

/-- The band of the min-range linearisation of `X ↦ N/X` on `[lo, hi]`. -/
theorem inv_band {S N X lo hi A : ℝ} (hS : 0 < S) (hN : 0 ≤ N) (hlo : 0 < lo) (h1 : lo ≤ X)
    (h2 : X ≤ hi) (hA1 : N * S ≤ A * (hi * hi)) (hA2 : A * (hi * hi) ≤ N * S + hi * hi) :
    2 * N / hi ≤ N / X + A / S * X ∧
      N / X + A / S * X ≤ N / lo + N * lo / (hi * hi) + hi / S := by
  have hX : 0 < X := lt_of_lt_of_le hlo h1
  have hhi : 0 < hi := lt_of_lt_of_le hX h2
  have hg1 : 2 * N / hi ≤ N / X + N * X / (hi * hi) := by
    have e : N / X + N * X / (hi * hi) - 2 * N / hi = N * (hi - X) ^ 2 / (X * (hi * hi)) := by
      field_simp; ring
    have : 0 ≤ N * (hi - X) ^ 2 / (X * (hi * hi)) := by positivity
    linarith
  have hg2 : N / X + N * X / (hi * hi) ≤ N / lo + N * lo / (hi * hi) := by
    have e : N / lo + N * lo / (hi * hi) - (N / X + N * X / (hi * hi)) =
        N * (X - lo) * (hi * hi - X * lo) / (X * lo * (hi * hi)) := by
      field_simp; ring
    have h3 : 0 ≤ hi * hi - X * lo := by nlinarith
    have : 0 ≤ N * (X - lo) * (hi * hi - X * lo) / (X * lo * (hi * hi)) := by
      apply div_nonneg _ (by positivity)
      exact mul_nonneg (mul_nonneg hN (by linarith)) h3
    linarith
  have hα1 : N * X / (hi * hi) ≤ A / S * X := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hS]
    nlinarith [mul_le_mul_of_nonneg_left hA1 hX.le]
  have hα2 : A / S * X ≤ N * X / (hi * hi) + hi / S := by
    rw [div_mul_eq_mul_div, div_add_div _ _ (by positivity) hS.ne',
      div_le_div_iff₀ hS (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hA2 hX.le, mul_le_mul_of_nonneg_left h2 (le_of_lt
      (mul_pos hhi hhi)), mul_pos (mul_pos hhi hhi) hS]
  constructor <;> linarith

/-- The real arithmetic of the reciprocal, put together. -/
theorem inv_combine {T G B F D1 α X m L e Fe D Fh len Glo Ghi hiS : ℝ} (hT : T = G - α * X)
    (hG1 : Glo ≤ G) (hG2 : G ≤ Ghi + hiS) (hB : 2 * B ≤ Glo + Ghi) (hD : Ghi - B ≤ D)
    (hFh : hiS < Fh + 1) (hFh0 : 0 ≤ Fh) (hF1 : F ≤ α * m) (hF2 : α * m < F + 1)
    (hD1 : |D1 - α * L| ≤ len)
    (hα : 0 ≤ α) (hδ : |X - (m + L)| ≤ e) (hFe : α * e < Fe + 1) :
    |T - (B - F + -D1)| ≤ Fe + D + Fh + len + 4 := by
  have hαδ : |α * (X - (m + L))| ≤ α * e := by
    rw [abs_mul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left hδ hα
  rw [abs_le] at hD1 hαδ ⊢
  constructor <;> linarith

theorem mem_invK (hε : NoiseOK ε) {u : ℝ} {x : AF} (hc : x.c.2 ≤ x.c.1)
    (hx : AF.Mem P ε u x) {m s hi A B D Glo Ghi : ℕ} (hm : m = sabs x.c)
    (hs : s = Nat.add (sumAbs x.a) x.e) (hhi : hi = Nat.add m s)
    (hA : A = Nat.add (Nat.div (Nat.mul (Nat.pow 2 (Nat.mul 2 P)) (Nat.pow 2 P)) (Nat.mul hi hi)) 1)
    (hGlo : Glo = Nat.div (Nat.mul 2 (Nat.pow 2 (Nat.mul 2 P))) hi)
    (hGhi : Ghi = Nat.add (Nat.add (Nat.div (Nat.pow 2 (Nat.mul 2 P)) (Nat.sub m s))
      (Nat.div (Nat.mul (Nat.pow 2 (Nat.mul 2 P)) (Nat.sub m s)) (Nat.mul hi hi))) 2)
    (hB : B = Nat.div (Nat.add Glo Ghi) 2) (hD : D = Nat.sub Ghi B) :
    AF.Mem P ε u⁻¹ (AF.invK P x m s hi A B D) := by
  intro hb
  unfold AF.invK at hb ⊢
  cases hlt : Nat.blt s m with
  | false => simp [hlt] at hb
  | true =>
    simp only [hlt, Bool.cond_true] at hb ⊢
    have hsm : s < m := by simpa using hlt
    simp only [nadd, nmul, nshr, npow, ndiv, nsub] at hs hhi hA hGlo hGhi hB hD ⊢
    have hx' := hx hb
    have hL := dot_le x.a ε hε
    have hS : (0 : ℝ) < 2 ^ P := by positivity
    set S : ℝ := 2 ^ P with hSdef
    -- the centre is `m`, the range of `X = u·2^P` is `[m − s, m + s]`
    have hmR : (m : ℝ) = pairR x.c := by
      rw [hm, sabs_cast, abs_of_nonneg]
      simp only [pairR]; have : (x.c.2 : ℝ) ≤ x.c.1 := by exact_mod_cast hc
      linarith
    have hsR : (s : ℝ) = sumAbs x.a + x.e := by rw [hs]; push_cast; ring
    have hsmR : (s : ℝ) < m := by exact_mod_cast hsm
    have hloR : ((m - s : ℕ) : ℝ) = m - s := by rw [Nat.cast_sub hsm.le]
    have hhiR : (hi : ℝ) = m + s := by rw [hhi]; push_cast; ring
    have hδ : |u * S - (m + dot x.a ε)| ≤ x.e := by rw [hmR]; exact hx'
    have hX1 : (m : ℝ) - s ≤ u * S := by rw [abs_le] at hδ hL; linarith
    have hX2 : u * S ≤ (m : ℝ) + s := by rw [abs_le] at hδ hL; linarith
    have hlo : (0 : ℝ) < m - s := by linarith
    have hX : 0 < u * S := by linarith
    have hhipos : 0 < hi := by omega
    have hhiRpos : (0 : ℝ) < hi := by exact_mod_cast hhipos
    have hlopos : 0 < m - s := by omega
    -- `N = 2^{2P} = S²`
    have hN2 : (2 : ℝ) ^ (2 * P) = S * S := by rw [hSdef, ← pow_add]; congr 1; ring
    -- the slope `A`
    obtain ⟨hq1, hq2⟩ := div_bounds (2 ^ (2 * P) * 2 ^ P) (hi * hi) (by positivity)
    have hAR : (A : ℝ) = (((2 ^ (2 * P) * 2 ^ P) / (hi * hi) : ℕ) : ℝ) + 1 := by
      rw [hA]; push_cast; ring
    push_cast at hq1 hq2
    rw [hN2, ← hSdef] at hq1 hq2
    have hA1 : S * S * S ≤ A * (hi * hi) := by rw [hAR]; nlinarith
    have hA2 : (A : ℝ) * (hi * hi) ≤ S * S * S + hi * hi := by rw [hAR]; nlinarith
    -- the band of `g`
    obtain ⟨hg1, hg2⟩ := inv_band (N := S * S) (X := u * S) (lo := (m : ℝ) - s) (hi := hi)
      (A := A) hS (by positivity) hlo hX1 (by rw [hhiR]; exact hX2) hA1 hA2
    obtain ⟨hGlo1, -⟩ := div_bounds (2 * 2 ^ (2 * P)) hi hhipos
    push_cast at hGlo1
    rw [hN2] at hGlo1
    have hGloR : (Glo : ℝ) ≤ 2 * (S * S) / hi := by
      rw [hGlo, le_div_iff₀ hhiRpos]; linarith
    obtain ⟨-, hG1⟩ := div_bounds (2 ^ (2 * P)) (m - s) hlopos
    obtain ⟨-, hG2⟩ := div_bounds (2 ^ (2 * P) * (m - s)) (hi * hi) (by positivity)
    rw [hloR] at hG1
    push_cast at hG1 hG2
    rw [hN2] at hG1 hG2
    rw [hloR] at hG2
    have hGhiR : S * S / ((m : ℝ) - s) + S * S * ((m : ℝ) - s) / (hi * hi) ≤ Ghi := by
      have e1 : S * S / ((m : ℝ) - s) ≤ ((2 ^ (2 * P) / (m - s) : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hlo]; linarith
      have e2 : S * S * ((m : ℝ) - s) / (hi * hi) ≤
          ((2 ^ (2 * P) * (m - s) / (hi * hi) : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [hGhi]; push_cast; linarith
    -- the midpoint `B` and half-width `D`
    have hBR : 2 * (B : ℝ) ≤ Glo + Ghi := by
      have : 2 * B ≤ Glo + Ghi := by rw [hB]; omega
      exact_mod_cast this
    have hDR : (Ghi : ℝ) - B ≤ D := by rw [hD]; exact le_cast_tsub _ _
    -- roundings
    obtain ⟨hF1, hF2⟩ := shr_bounds (A * m) P
    obtain ⟨-, hFe⟩ := shr_bounds (A * x.e) P
    obtain ⟨-, hFh⟩ := shr_bounds hi P
    push_cast at hF1 hF2 hFe
    have hD1 := dot_scaleL P (A, 0) x.a ε hε
    have hpA : pairR (A, 0) = A := by simp [pairR]
    rw [hpA] at hD1
    -- combine
    rw [pairR_nrm, dot_negL]
    push_cast
    have hT : u⁻¹ * S = S * S / (u * S) - A / S * (u * S) + A / S * (u * S) := by
      have : u ≠ 0 := by rintro rfl; simp at hX
      field_simp; ring
    have := inv_combine (T := u⁻¹ * S) (G := S * S / (u * S) + A / S * (u * S)) (B := B)
      (F := ((A * m) >>> P : ℕ)) (D1 := dot (scaleL P (A, 0) x.a) ε) (α := A / S) (X := u * S)
      (m := m) (L := dot x.a ε) (e := x.e) (Fe := ((A * x.e) >>> P : ℕ)) (D := D)
      (Fh := (hi >>> P : ℕ)) (len := lenL x.a) (Glo := Glo) (Ghi := Ghi) (hiS := hi / S)
      (by rw [hT]; ring) (by linarith) (by linarith) hBR hDR
      (by rw [div_lt_iff₀ hS]; linarith) (Nat.cast_nonneg _)
      (by rw [div_mul_eq_mul_div, le_div_iff₀ hS]; linarith)
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ hS]; linarith)
      (by
        have e : dot (scaleL P (A, 0) x.a) ε - A / S * dot x.a ε =
            (S * dot (scaleL P (A, 0) x.a) ε - A * dot x.a ε) / S := by field_simp
        rw [e, abs_div, abs_of_pos hS, div_le_iff₀ hS]; linarith)
      (by positivity) hδ
      (by rw [div_mul_eq_mul_div, div_lt_iff₀ hS]; linarith)
    linarith

theorem mem_invPos (hε : NoiseOK ε) {u : ℝ} {x : AF} (hc : x.c.2 ≤ x.c.1)
    (hx : AF.Mem P ε u x) : AF.Mem P ε u⁻¹ (AF.invPos P x) :=
  mem_invK hε hc hx rfl rfl rfl rfl rfl rfl rfl rfl

theorem mem_inv (hε : NoiseOK ε) {u : ℝ} {x : AF} (hx : AF.Mem P ε u x) :
    AF.Mem P ε u⁻¹ (AF.inv P x) := by
  unfold AF.inv
  cases h : Nat.beq (Nat.sub x.c.2 x.c.1) 0 with
  | true =>
    simp only [Bool.cond_true]
    have : x.c.2 - x.c.1 = 0 := by simpa using h
    exact mem_invPos hε (by omega) hx
  | false =>
    simp only [Bool.cond_false]
    have h' : x.c.2 - x.c.1 ≠ 0 := Nat.ne_of_beq_eq_false h
    have hneg := mem_invPos hε (x := AF.neg x) (by simp only [AF.neg]; omega) (mem_neg hx)
    rw [inv_neg] at hneg
    simpa using mem_neg hneg

theorem mem_div (hε : NoiseOK ε) {u v : ℝ} {x y : AF} (hx : AF.Mem P ε u x)
    (hy : AF.Mem P ε v y) : AF.Mem P ε (u / v) (AF.mul P x (AF.inv P y)) := by
  rw [div_eq_mul_inv]; exact mem_mul hε hx (mem_inv hε hy)

theorem mem_pow (hε : NoiseOK ε) {u : ℝ} {x : AF} (hx : AF.Mem P ε u x) :
    ∀ n : ℕ, AF.Mem P ε (u ^ n) (AF.pow P x n)
  | 0 => by
      have h := mem_ofNat (P := P) (ε := ε) 1
      rw [Nat.cast_one] at h
      rw [_root_.pow_zero]; exact h
  | n + 1 => by rw [pow_succ]; exact mem_mul hε (mem_pow hε hx n) hx

theorem mem_abs (hε : NoiseOK ε) {u : ℝ} {x : AF} (hx : AF.Mem P ε u x) :
    AF.Mem P ε |u| (AF.abs x) := by
  have hS : (0 : ℝ) < 2 ^ P := by positivity
  have hL := dot_le x.a ε hε
  unfold AF.abs
  cases h1 : Nat.ble (Nat.add (sumAbs x.a) x.e) (sabs x.c) with
  | false =>
    simp only [Bool.cond_false]
    intro hb
    have hx' := hx hb
    simp only [dot_nil, add_zero, pairR, nadd, Nat.cast_add, Nat.cast_zero, sub_zero]
    rw [sabs_cast]
    have e : |u| * 2 ^ P = |u * 2 ^ P| := by rw [abs_mul, abs_of_pos hS]
    rw [e]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_le] at hx' hL ⊢
    constructor <;> linarith
  | true =>
    simp only [Bool.cond_true]
    have hle : sumAbs x.a + x.e ≤ sabs x.c := by simpa using h1
    have hleR : ((sumAbs x.a : ℝ) + x.e) ≤ |pairR x.c| := by
      rw [← sabs_cast]; exact_mod_cast hle
    cases h2 : Nat.beq (Nat.sub x.c.2 x.c.1) 0 with
    | true =>
      simp only [Bool.cond_true]
      intro hb
      have hc : x.c.2 ≤ x.c.1 := by
        have : x.c.2 - x.c.1 = 0 := by simpa using h2
        omega
      have hcR : 0 ≤ pairR x.c := by
        simp only [pairR]; have : (x.c.2 : ℝ) ≤ x.c.1 := by exact_mod_cast hc
        linarith
      rw [abs_of_nonneg hcR] at hleR
      have hx' := hx hb
      have hu : 0 ≤ u := by
        rw [abs_le] at hx' hL
        have : 0 ≤ u * 2 ^ P := by linarith
        exact nonneg_of_mul_nonneg_left this hS
      rw [abs_of_nonneg hu]; exact hx'
    | false =>
      simp only [Bool.cond_false]
      intro hb
      have h' : x.c.2 - x.c.1 ≠ 0 := Nat.ne_of_beq_eq_false h2
      have hc : x.c.1 ≤ x.c.2 := by omega
      have hcR : pairR x.c ≤ 0 := by
        simp only [pairR]; have : (x.c.1 : ℝ) ≤ x.c.2 := by exact_mod_cast hc
        linarith
      rw [abs_of_nonpos hcR] at hleR
      have hx' := hx hb
      have hu : u ≤ 0 := by
        rw [abs_le] at hx' hL
        have : u * 2 ^ P ≤ 0 := by linarith
        exact nonpos_of_mul_nonpos_left this hS
      rw [abs_of_nonpos hu]; exact mem_neg hx hb

theorem mem_hornerA (hε : NoiseOK ε) {l : List ℝ} {L : List AF}
    (h : List.Forall₂ (fun v A => AF.Mem P ε v A) l L) {u : ℝ} {X : AF}
    (hx : AF.Mem P ε u X) : AF.Mem P ε (horner l u) (AF.hornerA P L X) := by
  induction h with
  | nil => exact mem_zero
  | cons ha _ ih => exact mem_add ha (mem_mul hε hx ih)

theorem mem_hornerDA (hε : NoiseOK ε) {l : List ℝ} {L : List AF}
    (h : List.Forall₂ (fun v A => AF.Mem P ε v A) l L) {u : ℝ} {X : AF}
    (hx : AF.Mem P ε u X) : AF.Mem P ε (hornerD l u) (AF.hornerDA P L X) := by
  induction h with
  | nil => exact mem_zero
  | cons _ h2 ih => exact mem_add (mem_hornerA hε h2 hx) (mem_mul hε hx ih)

theorem forall₂_ratA (r : List ℚ) :
    List.Forall₂ (fun v A => AF.Mem P ε v A) (r.map (fun a : ℚ => (a : ℝ)))
      (r.map (AF.ofRat P)) := by
  induction r with
  | nil => exact List.Forall₂.nil
  | cons a r ih => exact List.Forall₂.cons (mem_ofRat a) ih

theorem forall₂_rowsA (hε : NoiseOK ε) (rows : List (List ℚ)) {v : ℝ} {V : AF}
    (hv : AF.Mem P ε v V) :
    List.Forall₂ (fun v A => AF.Mem P ε v A)
      (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) v)
      (rows.map fun r => AF.hornerA P (r.map (AF.ofRat P)) V) := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | cons r rows ih => exact List.Forall₂.cons (mem_hornerA hε (forall₂_ratA r) hv) ih

theorem pos_sound (hε : NoiseOK ε) {u : ℝ} {x : AF} (hx : AF.Mem P ε u x)
    (h : x.pos = true) : 0 < u := by
  simp only [AF.pos, nadd, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  have hx' := hx h.1
  have hL := dot_le x.a ε hε
  have h2 : ((x.c.2 + sumAbs x.a + x.e : ℕ) : ℝ) < x.c.1 := by exact_mod_cast h.2
  push_cast at h2
  simp only [pairR] at hx'
  rw [abs_le] at hx' hL
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  have : 0 < u * 2 ^ P := by linarith
  exact pos_of_mul_pos_left this hs.le

end ops

/-! ### Expressions and goals -/

theorem lookupA_mem {P : ℕ} {ε : List ℝ} {env : List ℝ} {aenv : List AF}
    (h : EnvMemA P ε env aenv) : ∀ i, AF.Mem P ε (lookupR env i) (lookupA aenv i) := by
  induction h with
  | nil => intro i; cases i <;> exact mem_zero
  | cons hab _ ih =>
    intro i
    cases i with
    | zero => exact hab
    | succ n => exact ih n

/-- **Soundness of the affine semantics.** -/
theorem evA_sound (P : ℕ) {ε : List ℝ} (hε : NoiseOK ε) :
    ∀ (e : Ex) (env : List ℝ) (aenv : List AF), EnvMemA P ε env aenv →
      AF.Mem P ε (e.eval env) (evA P e aenv)
  | .var i, _, _, h => lookupA_mem h i
  | .nat n, _, _, _ => mem_ofNat n
  | .zero, _, _, _ => mem_zero
  | .one, _, _, _ => by simpa [Ex.eval, evA] using mem_ofNat (P := P) (ε := ε) 1
  | .rat q, _, _, _ => mem_ofRat q
  | .add x y, env, aenv, h =>
      mem_add (evA_sound P hε x env aenv h) (evA_sound P hε y env aenv h)
  | .sub x y, env, aenv, h =>
      mem_sub (evA_sound P hε x env aenv h) (evA_sound P hε y env aenv h)
  | .mul x y, env, aenv, h =>
      mem_mul hε (evA_sound P hε x env aenv h) (evA_sound P hε y env aenv h)
  | .div x y, env, aenv, h =>
      mem_div hε (evA_sound P hε x env aenv h) (evA_sound P hε y env aenv h)
  | .neg x, env, aenv, h => mem_neg (evA_sound P hε x env aenv h)
  | .pow x n, env, aenv, h => mem_pow hε (evA_sound P hε x env aenv h) n
  | .hz rows u v, env, aenv, h =>
      mem_hornerA hε (forall₂_rowsA hε rows (evA_sound P hε v env aenv h))
        (evA_sound P hε u env aenv h)
  | .hzD rows u v, env, aenv, h =>
      mem_hornerDA hε (forall₂_rowsA hε rows (evA_sound P hε v env aenv h))
        (evA_sound P hε u env aenv h)
  | .lett x b, env, aenv, h =>
      evA_sound P hε b (x.eval env :: env) (evA P x aenv :: aenv)
        (List.Forall₂.cons (evA_sound P hε x env aenv h) h)
  | .abs x, env, aenv, h => mem_abs hε (evA_sound P hε x env aenv h)

theorem goalChkA_sound (P : ℕ) {ε : List ℝ} (hε : NoiseOK ε) :
    ∀ (g : Goal) (env : List ℝ) (aenv : List AF), EnvMemA P ε env aenv →
      goalChkA P g aenv = true → g.holds env
  | .pos e, env, aenv, h, hc => pos_sound hε (evA_sound P hε e env aenv h) hc
  | .and g1 g2, env, aenv, h, hc => by
      change (goalChkA P g1 aenv && goalChkA P g2 aenv) = true at hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨goalChkA_sound P hε g1 env aenv h hc.1, goalChkA_sound P hε g2 env aenv h hc.2⟩
  | .or g1 g2, env, aenv, h, hc => by
      change (goalChkA P g1 aenv || goalChkA P g2 aenv) = true at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact Or.inl (goalChkA_sound P hε g1 env aenv h hc)
      · exact Or.inr (goalChkA_sound P hε g2 env aenv h hc)
  | .lett x g, env, aenv, h, hc =>
      goalChkA_sound P hε g (x.eval env :: env) (evA P x aenv :: aenv)
        (List.Forall₂.cons (evA_sound P hε x env aenv h) h) hc

/-! ### From a box of balls to noise symbols -/

/-- The noise value of each variable: `(x·2^P − (a − b))/r` (or `0` if the ball is bad or exact). -/
noncomputable def epsOf (P : ℕ) : List ℝ → List Ball → List ℝ
  | x :: xs, b :: bs =>
      (if b.bad = 0 ∧ b.r ≠ 0 then (x * 2 ^ P - ((b.a : ℝ) - b.b)) / b.r else 0) :: epsOf P xs bs
  | _, _ => []

theorem epsOf_noise {P : ℕ} {env : List ℝ} {box : List Ball} (h : EnvMem P env box) :
    NoiseOK (epsOf P env box) := by
  induction h with
  | nil => intro t ht; simp [epsOf] at ht
  | @cons x b xs bs hxb _ ih =>
    intro t ht
    simp only [epsOf, List.mem_cons] at ht
    rcases ht with rfl | ht
    · split_ifs with hc
      · have hr : (0 : ℝ) < b.r := by exact_mod_cast Nat.pos_of_ne_zero hc.2
        rw [abs_div, abs_of_pos hr, div_le_one hr]
        exact hxb hc.1
      · simp
    · exact ih t ht

theorem dot_zeros (l : List (ℕ × ℕ)) (ε' : List ℝ) :
    ∀ pre : List ℝ, dot (zerosL pre.length ++ l) (pre ++ ε') = dot l ε'
  | [] => rfl
  | t :: pre => by
      change dot ((0, 0) :: (zerosL pre.length ++ l)) (t :: (pre ++ ε')) = _
      rw [dot_cons, dot_zeros l ε' pre]; simp [pairR]

theorem toAFs_mem {P : ℕ} {env : List ℝ} {box : List Ball} (h : EnvMem P env box) :
    ∀ pre : List ℝ, EnvMemA P (pre ++ epsOf P env box) env (toAFs box pre.length) := by
  induction h with
  | nil => intro pre; exact List.Forall₂.nil
  | @cons x b xs bs hxb _ ih =>
    intro pre
    set t : ℝ := if b.bad = 0 ∧ b.r ≠ 0 then (x * 2 ^ P - ((b.a : ℝ) - b.b)) / b.r else 0
      with ht
    have hcons : epsOf P (x :: xs) (b :: bs) = t :: epsOf P xs bs := rfl
    rw [hcons]
    refine List.Forall₂.cons ?_ ?_
    · intro hb
      change |x * 2 ^ P - (pairR (b.a, b.b) + dot (zerosL pre.length ++ [(b.r, 0)])
        (pre ++ t :: epsOf P xs bs))| ≤ ((0 : ℕ) : ℝ)
      rw [dot_zeros, dot_cons, dot_nil]
      have hxb' := hxb hb
      simp only [pairR, Nat.cast_zero, sub_zero, add_zero]
      by_cases hr : b.r = 0
      · rw [hr, Nat.cast_zero] at hxb'
        rw [hr, Nat.cast_zero, zero_mul, add_zero]; exact hxb'
      · have hr' : (b.r : ℝ) ≠ 0 := by exact_mod_cast hr
        have hb0 : b.bad = 0 := hb
        have htv : t = (x * 2 ^ P - ((b.a : ℝ) - b.b)) / b.r := by simp [ht, hb0, hr]
        rw [htv, mul_div_cancel₀ _ hr']
        simp
    · have := ih (pre ++ [t])
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at this
      exact this

/-- **Box to noise**: a point of a box of balls has noise values in `[−1, 1]` at which its
coordinates are represented by the affine forms `toAFs box 0`. -/
theorem box_noise {P : ℕ} {env : List ℝ} {box : List Ball} (h : EnvMem P env box) :
    NoiseOK (epsOf P env box) ∧ EnvMemA P (epsOf P env box) env (toAFs box 0) :=
  ⟨epsOf_noise h, toAFs_mem h []⟩

/-! ## 3. The checkers are sound -/

/-- **Soundness of the affine checker.** -/
theorem checkA_sound (P : ℕ) (e : Ex) :
    ∀ (t : Tree) (box : List Ball), checkA P e t box = true →
      ∀ env, EnvMem P env box → 0 < e.eval env
  | .leaf, box, h, env, henv =>
      pos_sound (box_noise henv).1
        (evA_sound P (box_noise henv).1 e env _ (box_noise henv).2) h
  | .node i l r, box, h, env, henv => by
      change (checkA P e l (modifyAt Ball.halfL i box) &&
        checkA P e r (modifyAt Ball.halfR i box)) = true at h
      simp only [Bool.and_eq_true] at h
      rcases envMem_split i henv with h1 | h1
      · exact checkA_sound P e l _ h.1 env h1
      · exact checkA_sound P e r _ h.2 env h1

/-- **Soundness of the affine goal checker.** -/
theorem checkGA_sound (P : ℕ) (g : Goal) :
    ∀ (t : Tree) (box : List Ball), checkGA P g t box = true →
      ∀ env, EnvMem P env box → g.holds env
  | .leaf, box, h, env, henv =>
      goalChkA_sound P (box_noise henv).1 g env _ (box_noise henv).2 h
  | .node i l r, box, h, env, henv => by
      change (checkGA P g l (modifyAt Ball.halfL i box) &&
        checkGA P g r (modifyAt Ball.halfR i box)) = true at h
      simp only [Bool.and_eq_true] at h
      rcases envMem_split i henv with h1 | h1
      · exact checkGA_sound P g l _ h.1 env h1
      · exact checkGA_sound P g r _ h.2 env h1

/-- Assembling an affine check from the checks of the two halves (chunk theorems). -/
theorem checkA_node {P : ℕ} {e : Ex} {i : ℕ} {l r : Tree} {box : List Ball}
    (hl : checkA P e l (modifyAt Ball.halfL i box) = true)
    (hr : checkA P e r (modifyAt Ball.halfR i box) = true) :
    checkA P e (.node i l r) box = true := by
  change (checkA P e l (modifyAt Ball.halfL i box) &&
    checkA P e r (modifyAt Ball.halfR i box)) = true
  rw [hl, hr]; rfl

/-- Assembling an affine goal check from the checks of the two halves. -/
theorem checkGA_node {P : ℕ} {g : Goal} {i : ℕ} {l r : Tree} {box : List Ball}
    (hl : checkGA P g l (modifyAt Ball.halfL i box) = true)
    (hr : checkGA P g r (modifyAt Ball.halfR i box) = true) :
    checkGA P g (.node i l r) box = true := by
  change (checkGA P g l (modifyAt Ball.halfL i box) &&
    checkGA P g r (modifyAt Ball.halfR i box)) = true
  rw [hl, hr]; rfl

end RevealingRR.CertCheck.AA
