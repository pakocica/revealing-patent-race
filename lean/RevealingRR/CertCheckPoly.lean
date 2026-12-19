import RevealingRR.CertCheck

/-!
# CertCheckPoly: exact polynomial bounds in the kernel

The residual field (H1) of a tube, `Σᵢ hᵢ(p, ρ)² ≤ θ₀²` with `h = F_e(Z) − Z_p F_p(Z)`, is a sum of
squares of *polynomials* in the box coordinates `(u, v) ∈ [−1, 1]²` that are `10⁻⁵` small
differences of `O(1)` terms: ball or affine arithmetic would need `≈ 10⁴` leaves. An exact check
composes the residual polynomials with rational coefficients and bounds each by
the sum of the absolute values of its Chebyshev coefficients (`|T_n| ≤ 1` on `[−1, 1]`). This
file does the same inside the Lean kernel (`decide +kernel`, no new axiom):

* `addL`, `mapL`, `mulL`: list polynomials over a coefficient type `C` (generic, so that the
  bivariate case `C = List ℚ` reuses the univariate proofs), with evaluation `evL ε A x =
  horner (A.map ε) x`; `ev2` is exactly the double Horner form of `TubeCenter.ofPoly2` and `Ex.hz`.
* `xMulCheb`, `chebOf`: conversion to the Chebyshev basis (Horner with `x·T₀ = T₁`,
  `x·Tₙ = (Tₙ₊₁ + Tₙ₋₁)/2`), with the semantics `chebS` and the bound `abs_chebS_le`.
* `Ex.toPoly`: an `Ex` (without `abs`; divisions only by syntactic constants, `Ex.polyOK`) as an
  exact bivariate polynomial, given polynomials for its variables; `Ex.toPoly_sound`.
* `resCheck` / `resCheck_sound`: the kernel test `Σᵢ (Σ |Chebyshev coefficients of eᵢ|)² ≤ θ²` and
  its consequence `Σᵢ eᵢ² ≤ θ²` on `[−1, 1]²`.

All computational definitions use recursors (`List.rec`, `Ex.rec`, `Nat.rec`), as in
`CertCheck.lean`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.Poly

open RevealingRR.Tube RevealingRR.CertCheck

/-! ## 1. Generic list polynomials -/

section Generic

variable {C : Type}

/-- `map` by the recursor. -/
def mapL {D : Type} (f : C → D) (A : List C) : List D :=
  List.rec (motive := fun _ => List D) [] (fun a _ ih => f a :: ih) A

/-- Coefficient-wise sum (lists padded by the longer tail). -/
def addL (cadd : C → C → C) (A : List C) : List C → List C :=
  List.rec (motive := fun _ => List C → List C) (fun B => B)
    (fun a t ih B => List.casesOn (motive := fun _ => List C) B (a :: t)
      (fun b B' => cadd a b :: ih B')) A

/-- Product: `(a :: A) · B = a·B + x·(A · B)`. -/
def mulL (cadd cmul : C → C → C) (czero : C) (A B : List C) : List C :=
  List.rec (motive := fun _ => List C) []
    (fun a _ ih => addL cadd (mapL (cmul a) B) (czero :: ih)) A

/-- Real value of a list polynomial with coefficient semantics `ε` (Horner, as `Tube.horner`). -/
noncomputable def evL (ε : C → ℝ) (A : List C) (x : ℝ) : ℝ := horner (A.map ε) x

theorem mapL_eq {D : Type} (f : C → D) (A : List C) : mapL f A = A.map f := by
  induction A with
  | nil => rfl
  | cons a A ih => simp only [mapL, List.map_cons] at ih ⊢; rw [← ih]

theorem evL_nil (ε : C → ℝ) (x : ℝ) : evL ε [] x = 0 := rfl

theorem evL_cons (ε : C → ℝ) (a : C) (A : List C) (x : ℝ) :
    evL ε (a :: A) x = ε a + x * evL ε A x := rfl

theorem addL_nil_left (cadd : C → C → C) (B : List C) : addL cadd [] B = B := rfl

theorem addL_cons_nil (cadd : C → C → C) (a : C) (A : List C) :
    addL cadd (a :: A) [] = a :: A := rfl

theorem addL_cons_cons (cadd : C → C → C) (a b : C) (A B : List C) :
    addL cadd (a :: A) (b :: B) = cadd a b :: addL cadd A B := rfl

theorem evL_addL (ε : C → ℝ) (cadd : C → C → C) (hadd : ∀ a b, ε (cadd a b) = ε a + ε b)
    (x : ℝ) : ∀ A B : List C, evL ε (addL cadd A B) x = evL ε A x + evL ε B x
  | [], B => by rw [addL_nil_left, evL_nil, zero_add]
  | a :: A, [] => by rw [addL_cons_nil, evL_nil, add_zero]
  | a :: A, b :: B => by
      rw [addL_cons_cons, evL_cons, evL_cons, evL_cons, hadd, evL_addL ε cadd hadd x A B]; ring

theorem evL_mapL (ε : C → ℝ) (f : C → C) (k : ℝ) (hf : ∀ a, ε (f a) = k * ε a) (x : ℝ) :
    ∀ A : List C, evL ε (mapL f A) x = k * evL ε A x
  | [] => by simp [mapL, evL_nil]
  | a :: A => by
      change evL ε (f a :: mapL f A) x = _
      rw [evL_cons, evL_cons, hf, evL_mapL ε f k hf x A]; ring

theorem evL_mulL (ε : C → ℝ) (cadd cmul : C → C → C) (czero : C)
    (hadd : ∀ a b, ε (cadd a b) = ε a + ε b) (hmul : ∀ a b, ε (cmul a b) = ε a * ε b)
    (hzero : ε czero = 0) (x : ℝ) (B : List C) :
    ∀ A : List C, evL ε (mulL cadd cmul czero A B) x = evL ε A x * evL ε B x
  | [] => by simp [mulL, evL_nil]
  | a :: A => by
      change evL ε (addL cadd (mapL (cmul a) B) (czero :: mulL cadd cmul czero A B)) x = _
      rw [evL_addL ε cadd hadd, evL_mapL ε (cmul a) (ε a) (fun b => hmul a b), evL_cons, hzero,
        evL_mulL ε cadd cmul czero hadd hmul hzero x B A, evL_cons]
      ring

/-! ### Chebyshev basis -/

/-- Multiplication by `x` in the Chebyshev basis: `x T₀ = T₁`, `x Tₙ = (Tₙ₊₁ + Tₙ₋₁)/2`. -/
def xMulCheb (cadd : C → C → C) (chalf : C → C) (czero : C) (A : List C) : List C :=
  List.casesOn (motive := fun _ => List C) A []
    (fun c0 rest => addL cadd (czero :: c0 :: mapL chalf rest) (mapL chalf rest))

/-- Chebyshev coefficients of a polynomial given by monomial coefficients (Horner). -/
def chebOf (cadd : C → C → C) (chalf : C → C) (czero : C) (A : List C) : List C :=
  List.rec (motive := fun _ => List C) []
    (fun a _ ih => addL cadd [a] (xMulCheb cadd chalf czero ih)) A

/-- Chebyshev polynomials of the first kind, as real functions. -/
noncomputable def chebT : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

theorem chebT_cos (θ : ℝ) : ∀ n : ℕ, chebT n (Real.cos θ) = Real.cos (n * θ)
  | 0 => by simp [chebT]
  | 1 => by simp [chebT]
  | n + 2 => by
      rw [chebT, chebT_cos θ (n + 1), chebT_cos θ n]
      have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.cos_add, Real.cos_sub]; ring

theorem abs_chebT_le {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) : |chebT n x| ≤ 1 := by
  rw [abs_le] at hx
  rw [← Real.cos_arccos hx.1 hx.2, chebT_cos]
  exact Real.abs_cos_le_one _

/-- Value of `Σᵢ aᵢ T_{k+i}(x)`. -/
noncomputable def chebS (ε : C → ℝ) : List C → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | a :: A, k, x => ε a * chebT k x + chebS ε A (k + 1) x

theorem chebS_addL (ε : C → ℝ) (cadd : C → C → C) (hadd : ∀ a b, ε (cadd a b) = ε a + ε b)
    (x : ℝ) : ∀ (A B : List C) (k : ℕ), chebS ε (addL cadd A B) k x = chebS ε A k x + chebS ε B k x
  | [], B, k => by rw [addL_nil_left]; simp [chebS]
  | a :: A, [], k => by rw [addL_cons_nil]; simp [chebS]
  | a :: A, b :: B, k => by
      rw [addL_cons_cons]; simp only [chebS]
      rw [hadd, chebS_addL ε cadd hadd x A B (k + 1)]; ring

theorem chebS_mapL (ε : C → ℝ) (f : C → C) (c : ℝ) (hf : ∀ a, ε (f a) = c * ε a) (x : ℝ) :
    ∀ (A : List C) (k : ℕ), chebS ε (mapL f A) k x = c * chebS ε A k x
  | [], k => by simp [mapL, chebS]
  | a :: A, k => by
      change chebS ε (f a :: mapL f A) k x = _
      simp only [chebS]; rw [hf, chebS_mapL ε f c hf x A (k + 1)]; ring

theorem chebS_cons (ε : C → ℝ) (a : C) (A : List C) (k : ℕ) (x : ℝ) :
    chebS ε (a :: A) k x = ε a * chebT k x + chebS ε A (k + 1) x := rfl

theorem chebT_succ_succ (k : ℕ) (x : ℝ) :
    chebT (k + 2) x = 2 * x * chebT (k + 1) x - chebT k x := by
  rw [chebT]

theorem x_mul_chebS (ε : C → ℝ) (x : ℝ) :
    ∀ (A : List C) (k : ℕ), x * chebS ε A (k + 1) x = (chebS ε A (k + 2) x + chebS ε A k x) / 2
  | [], k => by simp [chebS]
  | a :: A, k => by
      have ih := x_mul_chebS ε x A (k + 1)
      rw [show k + 1 + 2 = k + 2 + 1 from rfl] at ih
      rw [chebS_cons, chebS_cons, chebS_cons, chebT_succ_succ]
      linear_combination ih

theorem chebS_xMulCheb (ε : C → ℝ) (cadd : C → C → C) (chalf : C → C) (czero : C)
    (hadd : ∀ a b, ε (cadd a b) = ε a + ε b) (hhalf : ∀ a, ε (chalf a) = 1 / 2 * ε a)
    (hzero : ε czero = 0) (x : ℝ) :
    ∀ A : List C, chebS ε (xMulCheb cadd chalf czero A) 0 x = x * chebS ε A 0 x
  | [] => by simp [xMulCheb, chebS]
  | c0 :: rest => by
      change chebS ε (addL cadd (czero :: c0 :: mapL chalf rest) (mapL chalf rest)) 0 x = _
      rw [chebS_addL ε cadd hadd, chebS_cons, chebS_cons, chebS_cons,
        chebS_mapL ε chalf (1 / 2) hhalf, chebS_mapL ε chalf (1 / 2) hhalf, hzero]
      have h := x_mul_chebS ε x rest 0
      simp only [chebT, zero_add, Nat.reduceAdd] at h ⊢
      linear_combination (-1 : ℝ) * h

theorem chebS_chebOf (ε : C → ℝ) (cadd : C → C → C) (chalf : C → C) (czero : C)
    (hadd : ∀ a b, ε (cadd a b) = ε a + ε b) (hhalf : ∀ a, ε (chalf a) = 1 / 2 * ε a)
    (hzero : ε czero = 0) (x : ℝ) :
    ∀ A : List C, chebS ε (chebOf cadd chalf czero A) 0 x = evL ε A x
  | [] => by simp [chebOf, chebS, evL_nil]
  | a :: A => by
      change chebS ε (addL cadd [a] (xMulCheb cadd chalf czero (chebOf cadd chalf czero A))) 0 x = _
      rw [chebS_addL ε cadd hadd, chebS_xMulCheb ε cadd chalf czero hadd hhalf hzero,
        chebS_chebOf ε cadd chalf czero hadd hhalf hzero x A, evL_cons]
      simp [chebS, chebT]

/-- Sum of a coefficient bound over a list, by the recursor. -/
def sumL (B : C → ℚ) (A : List C) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0 (fun a _ ih => B a + ih) A

theorem abs_chebS_le (ε : C → ℝ) (B : C → ℚ) (hB : ∀ a, |ε a| ≤ (B a : ℝ)) {x : ℝ}
    (hx : |x| ≤ 1) : ∀ (A : List C) (k : ℕ), |chebS ε A k x| ≤ (sumL B A : ℝ)
  | [], k => by simp [chebS, sumL]
  | a :: A, k => by
      change |ε a * chebT k x + chebS ε A (k + 1) x| ≤ ((B a + sumL B A : ℚ) : ℝ)
      push_cast
      have h1 : |ε a * chebT k x| ≤ B a := by
        rw [abs_mul]
        calc |ε a| * |chebT k x| ≤ |ε a| * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebT_le hx k) (abs_nonneg _)
          _ ≤ B a := by rw [mul_one]; exact hB a
      exact (abs_add_le _ _).trans (add_le_add h1 (abs_chebS_le ε B hB hx A (k + 1)))

end Generic

/-! ## 2. Univariate and bivariate polynomials over `ℚ` -/

/-- Univariate: `ℚ`-coefficients, low degree first. -/
abbrev P1 := List ℚ
/-- Bivariate: rows = powers of `u`, each row a `v`-polynomial (layout of `TubeCenter.ofPoly2`). -/
abbrev P2 := List (List ℚ)

def qadd (a b : ℚ) : ℚ := a + b
def qmul (a b : ℚ) : ℚ := a * b
def qhalf (a : ℚ) : ℚ := a / 2

/-- The real value of a univariate polynomial. -/
noncomputable def ev1 (A : P1) (v : ℝ) : ℝ := evL (fun a : ℚ => (a : ℝ)) A v
/-- The real value of a bivariate polynomial (definitionally the double Horner of `Ex.hz`). -/
noncomputable def ev2 (P : P2) (u v : ℝ) : ℝ := evL (fun r => ev1 r v) P u

theorem ev2_def (P : P2) (u v : ℝ) :
    ev2 P u v = horner (P.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) v) u := rfl

def add1 : P1 → P1 → P1 := addL qadd
def mul1 : P1 → P1 → P1 := mulL qadd qmul 0
def add2 : P2 → P2 → P2 := addL add1
def mul2 : P2 → P2 → P2 := mulL add1 mul1 []
/-- Scalar multiple. -/
def smul2 (c : ℚ) (P : P2) : P2 := mapL (mapL (qmul c)) P
/-- The constant polynomial. -/
def const2 (c : ℚ) : P2 := [[c]]
/-- Power (as `Ball.pow`: `x⁰ = 1`, `x^{n+1} = xⁿ · x`). -/
def pow2 (P : P2) (n : ℕ) : P2 :=
  Nat.rec (motive := fun _ => P2) (const2 1) (fun _ acc => mul2 acc P) n
/-- Horner evaluation at a polynomial `X` of a list of polynomial coefficients. -/
def hornerP (L : List P2) (X : P2) : P2 :=
  List.rec (motive := fun _ => P2) [] (fun a _ acc => add2 a (mul2 X acc)) L
/-- Its formal derivative (mirrors `Tube.hornerD`). -/
def hornerDP (L : List P2) (X : P2) : P2 :=
  List.rec (motive := fun _ => P2) [] (fun _ as acc => add2 (hornerP as X) (mul2 X acc)) L
/-- The composite `Σⱼ Uʲ Σₖ cⱼₖ Vᵏ` (the polynomial of `Ex.hz rows U V`). -/
def hzP (rows : List (List ℚ)) (U V : P2) : P2 :=
  hornerP (mapL (fun r => hornerP (mapL const2 r) V) rows) U
/-- The polynomial of `Ex.hzD rows U V`. -/
def hzDP (rows : List (List ℚ)) (U V : P2) : P2 :=
  hornerDP (mapL (fun r => hornerP (mapL const2 r) V) rows) U

theorem ev1_add1 (A B : P1) (v : ℝ) : ev1 (add1 A B) v = ev1 A v + ev1 B v :=
  evL_addL _ qadd (fun a b => by simp [qadd]) v A B

theorem ev1_mul1 (A B : P1) (v : ℝ) : ev1 (mul1 A B) v = ev1 A v * ev1 B v :=
  evL_mulL _ qadd qmul 0 (fun a b => by simp [qadd]) (fun a b => by simp [qmul]) (by simp) v B A

theorem ev2_add2 (P Q : P2) (u v : ℝ) : ev2 (add2 P Q) u v = ev2 P u v + ev2 Q u v :=
  evL_addL _ add1 (fun a b => ev1_add1 a b v) u P Q

theorem ev2_mul2 (P Q : P2) (u v : ℝ) : ev2 (mul2 P Q) u v = ev2 P u v * ev2 Q u v :=
  evL_mulL _ add1 mul1 [] (fun a b => ev1_add1 a b v) (fun a b => ev1_mul1 a b v) rfl u Q P

theorem ev2_smul2 (c : ℚ) (P : P2) (u v : ℝ) : ev2 (smul2 c P) u v = c * ev2 P u v :=
  evL_mapL _ (mapL (qmul c)) c
    (fun r => evL_mapL _ (qmul c) c (fun a => by simp [qmul]) v r) u P

theorem ev2_const2 (c : ℚ) (u v : ℝ) : ev2 (const2 c) u v = c := by
  simp [ev2, ev1, const2, evL, horner]

theorem ev2_nil (u v : ℝ) : ev2 [] u v = 0 := rfl

theorem ev2_pow2 (P : P2) (u v : ℝ) : ∀ n : ℕ, ev2 (pow2 P n) u v = ev2 P u v ^ n
  | 0 => by rw [_root_.pow_zero]; exact (ev2_const2 1 u v).trans (by simp)
  | n + 1 => by
      change ev2 (mul2 (pow2 P n) P) u v = _
      rw [ev2_mul2, ev2_pow2 P u v n, pow_succ]

theorem ev2_hornerP (X : P2) (u v : ℝ) :
    ∀ L : List P2, ev2 (hornerP L X) u v = horner (L.map fun P => ev2 P u v) (ev2 X u v)
  | [] => rfl
  | a :: L => by
      change ev2 (add2 a (mul2 X (hornerP L X))) u v = _
      rw [ev2_add2, ev2_mul2, ev2_hornerP X u v L]; rfl

theorem ev2_hornerDP (X : P2) (u v : ℝ) :
    ∀ L : List P2, ev2 (hornerDP L X) u v = hornerD (L.map fun P => ev2 P u v) (ev2 X u v)
  | [] => rfl
  | a :: L => by
      change ev2 (add2 (hornerP L X) (mul2 X (hornerDP L X))) u v = _
      rw [ev2_add2, ev2_mul2, ev2_hornerDP X u v L, ev2_hornerP]; rfl

theorem map_rows (rows : List (List ℚ)) (V : P2) (u v : ℝ) :
    (mapL (fun r => hornerP (mapL const2 r) V) rows).map (fun P => ev2 P u v) =
      rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (ev2 V u v) := by
  rw [mapL_eq, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [ev2_hornerP, mapL_eq, List.map_map]
  congr 1
  congr 1
  funext a
  simp only [Function.comp_apply, ev2_const2]

theorem ev2_hzP (rows : List (List ℚ)) (U V : P2) (u v : ℝ) :
    ev2 (hzP rows U V) u v =
      horner (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (ev2 V u v)) (ev2 U u v) := by
  rw [hzP, ev2_hornerP, map_rows]

theorem ev2_hzDP (rows : List (List ℚ)) (U V : P2) (u v : ℝ) :
    ev2 (hzDP rows U V) u v =
      hornerD (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (ev2 V u v))
        (ev2 U u v) := by
  rw [hzDP, ev2_hornerDP, map_rows]

/-! ## 3. Chebyshev bound for bivariate polynomials -/

/-- Univariate Chebyshev coefficients. -/
def cheb1 (A : P1) : P1 := chebOf qadd qhalf 0 A
/-- Bivariate Chebyshev coefficients (rows: `T_j(u)`, entries: `T_k(v)`). -/
def cheb2 (P : P2) : P2 := chebOf add1 (mapL qhalf) [] (mapL cheb1 P)

/-- `|·|` on `ℚ`. -/
def qabs (a : ℚ) : ℚ := |a|

/-- `Σ |cᵢⱼ|`. -/
def absSum2 (P : P2) : ℚ := sumL (sumL qabs) P

/-- A square (one argument, so that the kernel evaluates it once). -/
def sq2 (s : ℚ) : ℚ := s * s

/-- Chebyshev value of a row (a `v`-polynomial in the Chebyshev basis). -/
noncomputable def chebRow (v : ℝ) (r : P1) : ℝ := chebS (fun a : ℚ => (a : ℝ)) r 0 v

theorem chebRow_cheb1 (r : P1) (v : ℝ) : chebRow v (cheb1 r) = ev1 r v :=
  chebS_chebOf _ qadd qhalf 0 (fun a b => by simp [qadd]) (fun a => by simp [qhalf]; ring) (by simp)
    v r

theorem chebRow_add1 (v : ℝ) (A B : P1) : chebRow v (add1 A B) = chebRow v A + chebRow v B :=
  chebS_addL _ qadd (fun a b => by simp [qadd]) v A B 0

theorem chebRow_half (v : ℝ) (A : P1) : chebRow v (mapL qhalf A) = 1 / 2 * chebRow v A :=
  chebS_mapL _ qhalf (1 / 2) (fun a => by simp [qhalf]; ring) v A 0

theorem abs_chebRow_le {v : ℝ} (hv : |v| ≤ 1) (r : P1) : |chebRow v r| ≤ (sumL qabs r : ℝ) :=
  abs_chebS_le _ qabs (fun a => by rw [qabs, Rat.cast_abs]) hv r 0

/-- **The Chebyshev bound**: `|P(u, v)| ≤ Σ |cⱼₖ|` on `[−1, 1]²`. -/
theorem abs_ev2_le (P : P2) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |ev2 P u v| ≤ (absSum2 (cheb2 P) : ℝ) := by
  have h1 : ev2 P u v = evL (chebRow v) (mapL cheb1 P) u := by
    unfold ev2 evL
    rw [mapL_eq, List.map_map]
    congr 1
    congr 1
    funext r
    simp only [Function.comp_apply, chebRow_cheb1]
  have h2 : chebS (chebRow v) (cheb2 P) 0 u = evL (chebRow v) (mapL cheb1 P) u :=
    chebS_chebOf (chebRow v) add1 (mapL qhalf) [] (chebRow_add1 v) (chebRow_half v) rfl u _
  rw [h1, ← h2]
  exact abs_chebS_le (chebRow v) (sumL qabs) (abs_chebRow_le hv) hu _ 0

/-! ## 4. Expressions as exact polynomials -/

/-- `e` is a syntactic constant (no variable, no `abs`, no Horner node). -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.isC (e : Ex) : Bool :=
  Ex.rec (motive := fun _ => Bool) (fun _ => false) (fun _ => true) true true (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ _ a b => a && b) (fun _ a => a) (fun _ _ a => a) (fun _ _ _ _ _ => false)
    (fun _ _ _ _ _ => false) (fun _ _ _ _ => false) (fun _ _ => false) e

/-- Its value (meaningful when `isC`). -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.cval (e : Ex) : ℚ :=
  Ex.rec (motive := fun _ => ℚ) (fun _ => 0) (fun n => (n : ℚ)) 0 1 (fun q => q)
    (fun _ _ a b => a + b) (fun _ _ a b => a - b) (fun _ _ a b => a * b) (fun _ _ a b => a / b)
    (fun _ a => -a) (fun _ n a => a ^ n) (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ => 0)
    (fun _ _ _ _ => 0) (fun _ _ => 0) e

theorem _root_.RevealingRR.CertCheck.Ex.cval_sound :
    ∀ (e : Ex), e.isC = true → ∀ env, e.eval env = (e.cval : ℝ)
  | .var _, h, _ => by simp [Ex.isC] at h
  | .nat n, _, _ => by simp [Ex.cval, Ex.eval]
  | .zero, _, _ => by simp [Ex.cval, Ex.eval]
  | .one, _, _ => by simp [Ex.cval, Ex.eval]
  | .rat q, _, _ => by simp [Ex.cval, Ex.eval]
  | .add x y, h, env => by
      change (x.isC && y.isC) = true at h
      simp only [Bool.and_eq_true] at h
      change x.eval env + y.eval env = ((x.cval + y.cval : ℚ) : ℝ)
      rw [cval_sound x h.1, cval_sound y h.2]; push_cast; rfl
  | .sub x y, h, env => by
      change (x.isC && y.isC) = true at h
      simp only [Bool.and_eq_true] at h
      change x.eval env - y.eval env = ((x.cval - y.cval : ℚ) : ℝ)
      rw [cval_sound x h.1, cval_sound y h.2]; push_cast; rfl
  | .mul x y, h, env => by
      change (x.isC && y.isC) = true at h
      simp only [Bool.and_eq_true] at h
      change x.eval env * y.eval env = ((x.cval * y.cval : ℚ) : ℝ)
      rw [cval_sound x h.1, cval_sound y h.2]; push_cast; rfl
  | .div x y, h, env => by
      change (x.isC && y.isC) = true at h
      simp only [Bool.and_eq_true] at h
      change x.eval env / y.eval env = ((x.cval / y.cval : ℚ) : ℝ)
      rw [cval_sound x h.1, cval_sound y h.2]; push_cast; rfl
  | .neg x, h, env => by
      change x.isC = true at h
      change -x.eval env = ((-x.cval : ℚ) : ℝ)
      rw [cval_sound x h]; push_cast; rfl
  | .pow x n, h, env => by
      change x.isC = true at h
      change x.eval env ^ n = ((x.cval ^ n : ℚ) : ℝ)
      rw [cval_sound x h]; push_cast; rfl
  | .hz _ _ _, h, _ => by simp [Ex.isC] at h
  | .hzD _ _ _, h, _ => by simp [Ex.isC] at h
  | .lett _ _, h, _ => by simp [Ex.isC] at h
  | .abs _, h, _ => by simp [Ex.isC] at h

/-- `e` has an exact polynomial: no `abs`, and every divisor a syntactic constant. -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.polyOK (e : Ex) : Bool :=
  Ex.rec (motive := fun _ => Bool) (fun _ => true) (fun _ => true) true true (fun _ => true)
    (fun _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ a b => a && b)
    (fun _ y a _ => a && y.isC) (fun _ a => a) (fun _ _ a => a) (fun _ _ _ a b => a && b)
    (fun _ _ _ a b => a && b) (fun _ _ a b => a && b) (fun _ _ => false) e

/-- Lookup in a list of polynomials (default `0`), by the recursors. -/
def lookupP (env : List P2) (i : ℕ) : P2 :=
  List.rec (motive := fun _ => ℕ → P2) (fun _ => [])
    (fun x _ ih j => Nat.casesOn (motive := fun _ => P2) j x (fun k => ih k)) env i

/-- **The exact polynomial of an expression**, given polynomials for its variables. -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.toPoly (e : Ex) : List P2 → P2 :=
  Ex.rec (motive := fun _ => List P2 → P2)
    (fun i env => lookupP env i)
    (fun n _ => const2 (n : ℚ))
    (fun _ => [])
    (fun _ => const2 1)
    (fun q _ => const2 q)
    (fun _ _ fx fy env => add2 (fx env) (fy env))
    (fun _ _ fx fy env => add2 (fx env) (smul2 (-1) (fy env)))
    (fun _ _ fx fy env => mul2 (fx env) (fy env))
    (fun _ y fx _ env => smul2 (y.cval)⁻¹ (fx env))
    (fun _ fx env => smul2 (-1) (fx env))
    (fun _ n fx env => pow2 (fx env) n)
    (fun rows _ _ fu fv env => hzP rows (fu env) (fv env))
    (fun rows _ _ fu fv env => hzDP rows (fu env) (fv env))
    (fun _ _ fx fb env => fb (fx env :: env))
    (fun _ _ _ => [])
    e

theorem lookupP_sound (u v : ℝ) :
    ∀ (env : List P2) (i : ℕ), ev2 (lookupP env i) u v = lookupR (env.map fun P => ev2 P u v) i
  | [], i => by cases i <;> rfl
  | P :: env, 0 => rfl
  | P :: env, n + 1 => lookupP_sound u v env n

/-- **Soundness of `toPoly`**: its value at `(u, v)` is the expression's value at the values of the
variable polynomials. -/
theorem _root_.RevealingRR.CertCheck.Ex.toPoly_sound (u v : ℝ) :
    ∀ (e : Ex) (env : List P2), e.polyOK = true →
      ev2 (e.toPoly env) u v = e.eval (env.map fun P => ev2 P u v)
  | .var i, env, _ => lookupP_sound u v env i
  | .nat n, env, _ => by
      change ev2 (const2 (n : ℚ)) u v = _
      rw [ev2_const2]; simp [Ex.eval]
  | .zero, _, _ => rfl
  | .one, env, _ => by
      change ev2 (const2 1) u v = _
      rw [ev2_const2]; simp [Ex.eval]
  | .rat q, env, _ => by
      change ev2 (const2 q) u v = _
      rw [ev2_const2]; rfl
  | .add x y, env, h => by
      change (x.polyOK && y.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (add2 (x.toPoly env) (y.toPoly env)) u v = _
      rw [ev2_add2, toPoly_sound u v x env h.1, toPoly_sound u v y env h.2]; rfl
  | .sub x y, env, h => by
      change (x.polyOK && y.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (add2 (x.toPoly env) (smul2 (-1) (y.toPoly env))) u v = _
      rw [ev2_add2, ev2_smul2, toPoly_sound u v x env h.1, toPoly_sound u v y env h.2]
      change _ = _ - _; push_cast; ring
  | .mul x y, env, h => by
      change (x.polyOK && y.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (mul2 (x.toPoly env) (y.toPoly env)) u v = _
      rw [ev2_mul2, toPoly_sound u v x env h.1, toPoly_sound u v y env h.2]; rfl
  | .div x y, env, h => by
      change (x.polyOK && y.isC) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (smul2 (y.cval)⁻¹ (x.toPoly env)) u v = _
      rw [ev2_smul2, toPoly_sound u v x env h.1]
      change _ = _ / y.eval _
      rw [Ex.cval_sound y h.2]; push_cast; ring
  | .neg x, env, h => by
      change x.polyOK = true at h
      change ev2 (smul2 (-1) (x.toPoly env)) u v = _
      rw [ev2_smul2, toPoly_sound u v x env h]
      change _ = -_; push_cast; ring
  | .pow x n, env, h => by
      change x.polyOK = true at h
      change ev2 (pow2 (x.toPoly env) n) u v = _
      rw [ev2_pow2, toPoly_sound u v x env h]; rfl
  | .hz rows a b, env, h => by
      change (a.polyOK && b.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (hzP rows (a.toPoly env) (b.toPoly env)) u v = _
      rw [ev2_hzP, toPoly_sound u v a env h.1, toPoly_sound u v b env h.2]; rfl
  | .hzD rows a b, env, h => by
      change (a.polyOK && b.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (hzDP rows (a.toPoly env) (b.toPoly env)) u v = _
      rw [ev2_hzDP, toPoly_sound u v a env h.1, toPoly_sound u v b env h.2]; rfl
  | .lett x b, env, h => by
      change (x.polyOK && b.polyOK) = true at h
      simp only [Bool.and_eq_true] at h
      change ev2 (b.toPoly (x.toPoly env :: env)) u v = _
      rw [toPoly_sound u v b _ h.2, List.map_cons, toPoly_sound u v x env h.1]; rfl
  | .abs _, _, h => by simp [Ex.polyOK] at h

/-! ## 5. The residual test -/

/-- `Σᵢ (Σ |Chebyshev coefficients of eᵢ|)²` for a list of expressions. -/
noncomputable def resSum (es : List Ex) (env : List P2) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun e _ ih => sq2 (absSum2 (cheb2 (e.toPoly env))) + ih) es

/-- All expressions have exact polynomials. -/
noncomputable def allOK (es : List Ex) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun e _ ih => e.polyOK && ih) es

/-- **The residual check** (kernel-evaluated): `Σᵢ (Σ |cᵢ|)² ≤ θ²`. -/
noncomputable def resCheck (es : List Ex) (env : List P2) (θsq : ℚ) : Bool :=
  allOK es && decide (resSum es env ≤ θsq)

/-- `Σᵢ eᵢ²` (real). -/
noncomputable def sqSum (es : List Ex) (env : List ℝ) : ℝ :=
  List.rec (motive := fun _ => ℝ) 0 (fun e _ ih => e.eval env ^ 2 + ih) es

theorem sqSum_le (env : List P2) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ∀ es : List Ex, allOK es = true →
      sqSum es (env.map fun P => ev2 P u v) ≤ (resSum es env : ℝ)
  | [], _ => by simp [sqSum, resSum]
  | e :: es, h => by
      change (e.polyOK && allOK es) = true at h
      simp only [Bool.and_eq_true] at h
      change e.eval _ ^ 2 + sqSum es _ ≤
        ((sq2 (absSum2 (cheb2 (e.toPoly env))) + resSum es env : ℚ) : ℝ)
      simp only [sq2]
      push_cast
      have h1 := abs_ev2_le (e.toPoly env) hu hv
      rw [Ex.toPoly_sound u v e env h.1] at h1
      have h2 : e.eval (env.map fun P => ev2 P u v) ^ 2 ≤
          (absSum2 (cheb2 (e.toPoly env)) : ℝ) * absSum2 (cheb2 (e.toPoly env)) := by
        rw [← sq_abs, sq]
        exact mul_le_mul h1 h1 (abs_nonneg _) ((abs_nonneg _).trans h1)
      exact add_le_add h2 (sqSum_le env hu hv es h.2)

/-- **Soundness of the residual check**: on `[−1, 1]²`, `Σᵢ eᵢ² ≤ θ²`. -/
theorem resCheck_sound (es : List Ex) (env : List P2) (θsq : ℚ)
    (h : resCheck es env θsq = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    sqSum es (env.map fun P => ev2 P u v) ≤ (θsq : ℝ) := by
  unfold resCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact (sqSum_le env hu hv es h.1).trans (by exact_mod_cast h.2)

end RevealingRR.CertCheck.Poly
