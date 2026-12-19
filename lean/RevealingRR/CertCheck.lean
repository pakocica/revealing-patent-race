import RevealingRR.TubeInterface

/-!
# CertCheck: a kernel-checked ball-arithmetic checker for the polynomial certificates

The certificates of the project are finitely many polynomial or rational inequalities on boxes.
This file gives a checker that the **Lean kernel** runs (`decide +kernel`, no `native_decide`, no
new axiom) and its soundness theorem:

* `Ball`: a fixed-point ball `[c − r, c + r] · 2^{−P}`, centre `c = a − b` with `a b : ℕ`, radius
  `r : ℕ`, and an error count `bad` (`0` = valid). All operations are **branch-free `Nat`
  arithmetic** except the reciprocal (kernel cost: `Nat` operations are GMP-accelerated, ≈ 0.6 µs;
  `Int` operations and compiled `match`es cost 5–20 µs, so they are avoided).
* `Ex`: an expression language (variables, numerals, rationals, `+ − × ÷`, powers, the Horner
  tube centres of `TubeCenter.ofPoly2`, `let`) with a real semantics `Ex.eval`, written so that it
  unfolds **definitionally** to the Lean definitions of the project (reification by `rfl`), and a
  ball semantics `Ex.ev`.
* `Tree`: a bisection tree (the precomputed witness); `check P e t box` evaluates `e` on every leaf
  box and tests positivity.
* `check_sound`: `check P e t box = true → ∀ env ∈ box, 0 < e.eval env`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck

open RevealingRR.Tube

/-! ## 1. Balls -/

/-- A ball `[(a − b) − r, (a − b) + r] · 2^{−P}`; `bad ≠ 0` marks a failed operation (a
reciprocal of a ball containing `0`). -/
structure Ball where
  a : ℕ
  b : ℕ
  r : ℕ
  bad : ℕ

namespace Ball

/-- `x` lies in the ball at scale `2^P` (vacuous for a bad ball). -/
def Mem (P : ℕ) (x : ℝ) (B : Ball) : Prop :=
  B.bad = 0 → |x * 2 ^ P - ((B.a : ℝ) - B.b)| ≤ B.r

/-- The exact ball `0`. -/
def zero : Ball := ⟨0, 0, 0, 0⟩

/-! The computational definitions call `Nat.add`, `Nat.mul`, … directly and recurse with the
recursors (`List.rec`, `Nat.rec`): the kernel then reduces them without unfolding the instance
chain `HAdd.hAdd → instHAdd → Add.add → instAddNat` or compiled matchers (measured 3–5× faster).
`nadd` … `npow` turn them back into the usual notation in the proofs. -/

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-- The exact ball `n`. -/
def ofNat (P n : ℕ) : Ball := ⟨Nat.mul n (Nat.pow 2 P), 0, 0, 0⟩

/-- A ball around the rational `q` (centre rounded towards `0`, radius one unit). -/
def ofRat (P : ℕ) (q : ℚ) : Ball :=
  ⟨Nat.div (Nat.mul q.num.toNat (Nat.pow 2 P)) q.den,
   Nat.div (Nat.mul (-q.num).toNat (Nat.pow 2 P)) q.den, 1, 0⟩

/-- Sum (exact). -/
def add (x y : Ball) : Ball :=
  ⟨Nat.sub (Nat.add x.a y.a) (Nat.add x.b y.b), Nat.sub (Nat.add x.b y.b) (Nat.add x.a y.a),
   Nat.add x.r y.r, Nat.add x.bad y.bad⟩

/-- Negation (exact). -/
def neg (x : Ball) : Ball := ⟨x.b, x.a, x.r, x.bad⟩

/-- Difference (exact). -/
def sub (x y : Ball) : Ball := add x (neg y)

/-- Product, rounded at scale `2^P`; branch-free. -/
def mul (P : ℕ) (x y : Ball) : Ball :=
  ⟨Nat.sub (Nat.shiftRight (Nat.add (Nat.mul x.a y.a) (Nat.mul x.b y.b)) P)
      (Nat.shiftRight (Nat.add (Nat.mul x.a y.b) (Nat.mul x.b y.a)) P),
   Nat.sub (Nat.shiftRight (Nat.add (Nat.mul x.a y.b) (Nat.mul x.b y.a)) P)
      (Nat.shiftRight (Nat.add (Nat.mul x.a y.a) (Nat.mul x.b y.b)) P),
   Nat.add (Nat.shiftRight (Nat.add (Nat.add (Nat.mul (Nat.add x.a x.b) y.r)
      (Nat.mul (Nat.add y.a y.b) x.r)) (Nat.mul x.r y.r)) P) 2,
   Nat.add x.bad y.bad⟩

/-- Reciprocal; bad unless `0` is outside the ball. -/
def inv (P : ℕ) (x : Ball) : Ball :=
  let m := Nat.add (Nat.sub x.a x.b) (Nat.sub x.b x.a)
  let lo := Nat.div (Nat.pow 2 (Nat.mul 2 P)) (Nat.add m x.r)
  let hi := Nat.add (Nat.div (Nat.pow 2 (Nat.mul 2 P)) (Nat.sub m x.r)) 1
  let c := Nat.div (Nat.add lo hi) 2
  bif Nat.blt x.r m then
    (bif Nat.beq (Nat.sub x.b x.a) 0 then ⟨c, 0, Nat.sub hi c, x.bad⟩
      else ⟨0, c, Nat.sub hi c, x.bad⟩)
  else ⟨0, 0, 0, Nat.add x.bad 1⟩

/-- Quotient. -/
def div (P : ℕ) (x y : Ball) : Ball := mul P x (inv P y)

/-- Natural power. -/
def pow (P : ℕ) (x : Ball) (n : ℕ) : Ball :=
  Nat.rec (motive := fun _ => Ball) (ofNat P 1) (fun _ acc => mul P acc x) n

/-- The ball is valid and lies in `(0, ∞)`. -/
def pos (x : Ball) : Bool := Nat.beq x.bad 0 && Nat.blt (Nat.add x.b x.r) x.a

/-- Left half of a ball (bisection). -/
def halfL (x : Ball) : Ball :=
  ⟨Nat.sub x.a (Nat.add x.b (Nat.div x.r 2)), Nat.sub (Nat.add x.b (Nat.div x.r 2)) x.a,
   Nat.sub x.r (Nat.div x.r 2), x.bad⟩

/-- Right half of a ball (bisection). -/
def halfR (x : Ball) : Ball :=
  ⟨Nat.sub (Nat.add x.a (Nat.div x.r 2)) x.b, Nat.sub x.b (Nat.add x.a (Nat.div x.r 2)),
   Nat.sub x.r (Nat.div x.r 2), x.bad⟩

/-- Absolute value: centre `|c|`, same radius (reverse triangle inequality); branch-free. -/
def abs (x : Ball) : Ball :=
  ⟨Nat.add (Nat.sub x.a x.b) (Nat.sub x.b x.a), 0, x.r, x.bad⟩

/-- Horner evaluation on balls (mirrors `Tube.horner`). -/
def hornerB (P : ℕ) (L : List Ball) (x : Ball) : Ball :=
  List.rec (motive := fun _ => Ball) zero (fun a _ acc => add a (mul P x acc)) L

/-- Its derivative (mirrors `Tube.hornerD`). -/
def hornerDB (P : ℕ) (L : List Ball) (x : Ball) : Ball :=
  List.rec (motive := fun _ => Ball) zero (fun _ as acc => add (hornerB P as x) (mul P x acc)) L

/-! ### Soundness of the ball operations -/

theorem cast_tsub_tsub (A B : ℕ) : ((A - B : ℕ) : ℝ) - ((B - A : ℕ) : ℝ) = (A : ℝ) - B := by
  rcases le_total A B with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; push_cast; ring

theorem shr_bounds (N P : ℕ) :
    ((N >>> P : ℕ) : ℝ) * 2 ^ P ≤ N ∧ (N : ℝ) < ((N >>> P : ℕ) + 1) * 2 ^ P := by
  rw [Nat.shiftRight_eq_div_pow]
  have h2 : 0 < 2 ^ P := by positivity
  constructor
  · exact_mod_cast Nat.div_mul_le_self N (2 ^ P)
  · have h : N < (N / 2 ^ P + 1) * 2 ^ P := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add h2
    exact_mod_cast h

theorem div_bounds (N d : ℕ) (hd : 0 < d) :
    ((N / d : ℕ) : ℝ) * d ≤ N ∧ (N : ℝ) < ((N / d : ℕ) + 1) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self N d
  · have h : N < (N / d + 1) * d := by
      rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hd
    exact_mod_cast h

theorem mem_zero (P : ℕ) : Mem P 0 zero := by
  intro _; simp [zero]

theorem mem_ofNat (P n : ℕ) : Mem P (n : ℝ) (ofNat P n) := by
  intro _; simp [ofNat]

theorem mem_ofRat (P : ℕ) (q : ℚ) : Mem P (q : ℝ) (ofRat P q) := by
  intro _
  have hd : 0 < q.den := q.den_pos
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def]
  have hdR : (0 : ℝ) < q.den := by exact_mod_cast hd
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  simp only [ofRat, nmul, npow, ndiv]
  rcases le_or_gt 0 q.num with hn | hn
  · have h1 : (-q.num).toNat = 0 := by omega
    have h2 : ((q.num.toNat : ℕ) : ℝ) = (q.num : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hn
    rw [h1, zero_mul, Nat.zero_div]
    obtain ⟨hl, hu⟩ := div_bounds (q.num.toNat * 2 ^ P) q.den hd
    push_cast at hl hu ⊢
    rw [h2] at hl hu
    rw [hq, abs_le]
    constructor
    · rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hdR]; nlinarith
    · rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hdR]; nlinarith
  · have h1 : q.num.toNat = 0 := by omega
    have h2 : (((-q.num).toNat : ℕ) : ℝ) = -(q.num : ℝ) := by
      have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ -q.num)
      rw [← Int.cast_neg]; exact_mod_cast this
    rw [h1, zero_mul, Nat.zero_div]
    obtain ⟨hl, hu⟩ := div_bounds ((-q.num).toNat * 2 ^ P) q.den hd
    push_cast at hl hu ⊢
    rw [h2] at hl hu
    rw [hq, abs_le]
    constructor
    · rw [le_sub_iff_add_le, div_mul_eq_mul_div, le_div_iff₀ hdR]; nlinarith
    · rw [sub_le_iff_le_add, div_mul_eq_mul_div, div_le_iff₀ hdR]; nlinarith

theorem mem_add {P : ℕ} {u v : ℝ} {x y : Ball} (hx : Mem P u x) (hy : Mem P v y) :
    Mem P (u + v) (add x y) := by
  intro hb
  simp only [add, nadd, nsub] at hb ⊢
  have hx' := hx (by omega)
  have hy' := hy (by omega)
  rw [cast_tsub_tsub]
  push_cast
  calc |(u + v) * 2 ^ P - ((x.a + y.a : ℝ) - (x.b + y.b))|
        = |(u * 2 ^ P - ((x.a : ℝ) - x.b)) + (v * 2 ^ P - ((y.a : ℝ) - y.b))| := by
          congr 1; ring
    _ ≤ |u * 2 ^ P - ((x.a : ℝ) - x.b)| + |v * 2 ^ P - ((y.a : ℝ) - y.b)| := abs_add_le _ _
    _ ≤ x.r + y.r := add_le_add hx' hy'

theorem mem_neg {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) : Mem P (-u) (neg x) := by
  intro hb
  simp only [neg] at hb ⊢
  have hx' := hx hb
  calc |-u * 2 ^ P - ((x.b : ℝ) - x.a)| = |-(u * 2 ^ P - ((x.a : ℝ) - x.b))| := by
        congr 1; ring
    _ = _ := abs_neg _
    _ ≤ x.r := hx'

theorem mem_sub {P : ℕ} {u v : ℝ} {x y : Ball} (hx : Mem P u x) (hy : Mem P v y) :
    Mem P (u - v) (sub x y) := by
  rw [sub_eq_add_neg]; exact mem_add hx (mem_neg hy)

theorem mem_mul {P : ℕ} {u v : ℝ} {x y : Ball} (hx : Mem P u x) (hy : Mem P v y) :
    Mem P (u * v) (mul P x y) := by
  intro hb
  simp only [mul, nadd, nsub, nmul, nshr] at hb ⊢
  have hx' := hx (by omega)
  have hy' := hy (by omega)
  rw [cast_tsub_tsub]
  obtain ⟨hA1, hA2⟩ := shr_bounds (x.a * y.a + x.b * y.b) P
  obtain ⟨hB1, hB2⟩ := shr_bounds (x.a * y.b + x.b * y.a) P
  obtain ⟨hE1, hE2⟩ := shr_bounds ((x.a + x.b) * y.r + (y.a + y.b) * x.r + x.r * y.r) P
  set qA : ℝ := (((x.a * y.a + x.b * y.b) >>> P : ℕ) : ℝ)
  set qB : ℝ := (((x.a * y.b + x.b * y.a) >>> P : ℕ) : ℝ)
  set qE : ℝ := ((((x.a + x.b) * y.r + (y.a + y.b) * x.r + x.r * y.r) >>> P : ℕ) : ℝ)
  push_cast at hA1 hA2 hB1 hB2 hE1 hE2 ⊢
  set s : ℝ := 2 ^ P with hs_def
  have hs : 0 < s := by positivity
  set cx : ℝ := (x.a : ℝ) - x.b
  set cy : ℝ := (y.a : ℝ) - y.b
  have hcx : |cx| ≤ (x.a : ℝ) + x.b := by
    rw [abs_le]; constructor <;> simp only [cx] <;> linarith [(x.a.cast_nonneg : (0 : ℝ) ≤ x.a),
      (x.b.cast_nonneg : (0 : ℝ) ≤ x.b)]
  have hcy : |cy| ≤ (y.a : ℝ) + y.b := by
    rw [abs_le]; constructor <;> simp only [cy] <;> linarith [(y.a.cast_nonneg : (0 : ℝ) ≤ y.a),
      (y.b.cast_nonneg : (0 : ℝ) ≤ y.b)]
  set U := u * s
  set V := v * s
  have hrx : (0 : ℝ) ≤ x.r := Nat.cast_nonneg _
  have hry : (0 : ℝ) ≤ y.r := Nat.cast_nonneg _
  have hk : |U * V - cx * cy| ≤ ((x.a : ℝ) + x.b) * y.r + ((y.a : ℝ) + y.b) * x.r + x.r * y.r := by
    have h1 : U * V - cx * cy = cx * (V - cy) + cy * (U - cx) + (U - cx) * (V - cy) := by ring
    rw [h1]
    calc |cx * (V - cy) + cy * (U - cx) + (U - cx) * (V - cy)|
          ≤ |cx * (V - cy)| + |cy * (U - cx)| + |(U - cx) * (V - cy)| := abs_add_three _ _ _
      _ = |cx| * |V - cy| + |cy| * |U - cx| + |U - cx| * |V - cy| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ ((x.a : ℝ) + x.b) * y.r + ((y.a : ℝ) + y.b) * x.r + x.r * y.r := by
          gcongr
  have hcc : cx * cy = ((x.a : ℝ) * y.a + x.b * y.b) - ((x.a : ℝ) * y.b + x.b * y.a) := by
    simp only [cx, cy]; ring
  rw [abs_le] at hk ⊢
  have e1 : (u * v * s - (qA - qB)) * s = U * V - qA * s + qB * s := by simp only [U, V]; ring
  constructor
  · by_contra h
    rw [not_le] at h
    have := mul_lt_mul_of_pos_right h hs
    rw [e1] at this
    nlinarith
  · by_contra h
    rw [not_le] at h
    have := mul_lt_mul_of_pos_right h hs
    rw [e1] at this
    nlinarith

/-- The core estimate of the reciprocal. -/
theorem inv_core (N m r : ℕ) (U : ℝ) (hr : r < m) (hU1 : (m : ℝ) - r ≤ U)
    (hU2 : U ≤ (m : ℝ) + r) :
    (N / (m + r) + (N / (m - r) + 1)) / 2 ≤ N / (m - r) + 1 ∧
      |(N : ℝ) / U - (((N / (m + r) + (N / (m - r) + 1)) / 2 : ℕ) : ℝ)| ≤
        (((N / (m - r) + 1) - (N / (m + r) + (N / (m - r) + 1)) / 2 : ℕ) : ℝ) := by
  set lo := N / (m + r)
  set hi := N / (m - r) + 1
  set c := (lo + hi) / 2
  have hmr : (0 : ℝ) < (m : ℝ) - r := by
    have : (r : ℝ) < m := by exact_mod_cast hr
    linarith
  have hU : 0 < U := by linarith
  have hpos1 : 0 < m + r := by omega
  have hpos2 : 0 < m - r := by omega
  obtain ⟨hl, -⟩ := div_bounds N (m + r) hpos1
  obtain ⟨-, hh⟩ := div_bounds N (m - r) hpos2
  have hcast : ((m - r : ℕ) : ℝ) = (m : ℝ) - r := by rw [Nat.cast_sub hr.le]
  rw [hcast] at hh
  push_cast at hl
  -- lo ≤ N / U < hi
  have hlo : (lo : ℝ) ≤ (N : ℝ) / U := by
    rw [le_div_iff₀ hU]
    have : (lo : ℝ) * U ≤ (lo : ℝ) * ((m : ℝ) + r) :=
      mul_le_mul_of_nonneg_left hU2 (Nat.cast_nonneg _)
    linarith
  have hhi : (N : ℝ) / U < (hi : ℝ) := by
    rw [div_lt_iff₀ hU]
    have : ((N / (m - r) : ℕ) + 1 : ℝ) * ((m : ℝ) - r) ≤ ((N / (m - r) : ℕ) + 1 : ℝ) * U :=
      mul_le_mul_of_nonneg_left hU1 (by positivity)
    simp only [hi]; push_cast
    linarith
  have hlohi : lo < hi := by exact_mod_cast hlo.trans_lt hhi
  have hc1 : c ≤ hi := by simp only [c]; omega
  have hc2 : 2 * c ≤ lo + hi := by simp only [c]; omega
  have hc2' : 2 * (c : ℝ) ≤ lo + hi := by exact_mod_cast hc2
  refine ⟨hc1, ?_⟩
  rw [Nat.cast_sub hc1, abs_le]
  constructor <;> linarith

theorem mem_inv {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) : Mem P u⁻¹ (inv P x) := by
  intro hb
  simp only [inv, nadd, nsub, nmul, ndiv, npow] at hb ⊢
  set m := (x.a - x.b) + (x.b - x.a) with hm
  cases hlt : Nat.blt x.r m with
  | false => simp [hlt] at hb
  | true =>
    have hr : x.r < m := by simpa using hlt
    simp only [hlt, Bool.cond_true] at hb ⊢
    have hs : (0 : ℝ) < 2 ^ P := by positivity
    have hN : ((2 ^ (2 * P) : ℕ) : ℝ) = (2 : ℝ) ^ P * 2 ^ P := by
      push_cast; rw [← pow_add]; ring_nf
    cases hbeq : Nat.beq (x.b - x.a) 0 with
    | true =>
      have hb0 : x.b - x.a = 0 := by simpa using hbeq
      simp only [hbeq, Bool.cond_true] at hb ⊢
      have hle : x.b ≤ x.a := by omega
      have hmR : (m : ℝ) = (x.a : ℝ) - x.b := by
        rw [hm, hb0, add_zero, Nat.cast_sub hle]
      have hx' := hx hb
      rw [← hmR, abs_le] at hx'
      obtain ⟨-, hcore⟩ := inv_core (2 ^ (2 * P)) m x.r (u * 2 ^ P) hr (by linarith)
        (by linarith)
      have hU : 0 < u * 2 ^ P := by
        have : (x.r : ℝ) < m := by exact_mod_cast hr
        linarith
      have hu : 0 < u := by
        by_contra h; rw [not_lt] at h; nlinarith
      have heq : u⁻¹ * 2 ^ P = ((2 ^ (2 * P) : ℕ) : ℝ) / (u * 2 ^ P) := by
        rw [hN]; field_simp
      rw [heq]
      simpa using hcore
    | false =>
      have hb0 : x.b - x.a ≠ 0 := Nat.ne_of_beq_eq_false hbeq
      simp only [hbeq, Bool.cond_false] at hb ⊢
      have hlt' : x.a < x.b := by omega
      have ha0 : x.a - x.b = 0 := by omega
      have hmR : (m : ℝ) = (x.b : ℝ) - x.a := by
        rw [hm, ha0, zero_add, Nat.cast_sub hlt'.le]
      have hx' := hx hb
      rw [abs_le] at hx'
      obtain ⟨-, hcore⟩ := inv_core (2 ^ (2 * P)) m x.r (-(u * 2 ^ P)) hr (by linarith)
        (by linarith)
      have hU : u * 2 ^ P < 0 := by
        have : (x.r : ℝ) < m := by exact_mod_cast hr
        linarith
      have hu : u < 0 := by
        by_contra h; rw [not_lt] at h; nlinarith
      have heq : u⁻¹ * 2 ^ P = -(((2 ^ (2 * P) : ℕ) : ℝ) / (-(u * 2 ^ P))) := by
        rw [hN]; field_simp
      rw [heq]
      have : |-((((2 ^ (2 * P) : ℕ) : ℝ) / (-(u * 2 ^ P)))) -
          ((0 : ℝ) - ((((2 ^ (2 * P) / (m + x.r) + (2 ^ (2 * P) / (m - x.r) + 1)) / 2 : ℕ)) : ℝ))| =
          |((2 ^ (2 * P) : ℕ) : ℝ) / (-(u * 2 ^ P)) -
            ((((2 ^ (2 * P) / (m + x.r) + (2 ^ (2 * P) / (m - x.r) + 1)) / 2 : ℕ)) : ℝ)| := by
        rw [← abs_neg]; congr 1; ring
      simp only [Nat.cast_zero] at this ⊢
      rw [this]
      exact hcore

theorem mem_abs {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) : Mem P |u| (abs x) := by
  intro hb
  simp only [abs, nadd, nsub] at hb ⊢
  have hx' := hx hb
  have hc : (((x.a - x.b + (x.b - x.a) : ℕ)) : ℝ) = |(x.a : ℝ) - x.b| := by
    rcases le_total x.a x.b with h | h
    · have h' : (x.a : ℝ) ≤ x.b := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by linarith)]; ring
    · have h' : (x.b : ℝ) ≤ x.a := by exact_mod_cast h
      rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by linarith)]
  rw [hc, Nat.cast_zero, sub_zero]
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  calc _root_.abs (|u| * 2 ^ P - |(x.a : ℝ) - x.b|)
        = _root_.abs (|u * 2 ^ P| - |(x.a : ℝ) - x.b|) := by
        rw [abs_mul, abs_of_pos hs]
    _ ≤ |u * 2 ^ P - ((x.a : ℝ) - x.b)| := abs_abs_sub_abs_le_abs_sub _ _
    _ ≤ x.r := hx'

theorem mem_div {P : ℕ} {u v : ℝ} {x y : Ball} (hx : Mem P u x) (hy : Mem P v y) :
    Mem P (u / v) (div P x y) := by
  rw [div_eq_mul_inv]; exact mem_mul hx (mem_inv hy)

theorem mem_pow {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) : ∀ n : ℕ, Mem P (u ^ n) (pow P x n)
  | 0 => by
      have h := mem_ofNat P 1
      rw [Nat.cast_one] at h
      rw [_root_.pow_zero]; exact h
  | n + 1 => by rw [pow_succ]; exact mem_mul (mem_pow hx n) hx

theorem pos_sound {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) (h : pos x = true) : 0 < u := by
  simp only [pos, nadd, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at h
  have hx' := hx h.1
  rw [abs_le] at hx'
  have h2 : ((x.b : ℝ) + x.r) < x.a := by exact_mod_cast h.2
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  have : 0 < u * 2 ^ P := by linarith
  exact pos_of_mul_pos_left this hs.le

theorem mem_half {P : ℕ} {u : ℝ} {x : Ball} (hx : Mem P u x) :
    Mem P u (halfL x) ∨ Mem P u (halfR x) := by
  by_cases hb : x.bad = 0
  · have hx' := hx hb
    have hh : x.r / 2 ≤ x.r - x.r / 2 := by omega
    have hh' : ((x.r / 2 : ℕ) : ℝ) ≤ ((x.r - x.r / 2 : ℕ) : ℝ) := by exact_mod_cast hh
    have hcr : ((x.r - x.r / 2 : ℕ) : ℝ) = (x.r : ℝ) - ((x.r / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.div_le_self _ _)]
    rcases le_total (u * 2 ^ P) ((x.a : ℝ) - x.b) with h | h
    · left
      intro _
      simp only [halfL, nadd, nsub, ndiv]
      rw [cast_tsub_tsub, abs_le]
      push_cast
      rw [abs_le] at hx'
      constructor <;> linarith
    · right
      intro _
      simp only [halfR, nadd, nsub, ndiv]
      rw [cast_tsub_tsub, abs_le]
      push_cast
      rw [abs_le] at hx'
      constructor <;> linarith
  · left; intro h; exact absurd h hb

theorem mem_hornerB {P : ℕ} {l : List ℝ} {L : List Ball}
    (h : List.Forall₂ (fun v B => Mem P v B) l L) {u : ℝ} {X : Ball} (hx : Mem P u X) :
    Mem P (horner l u) (hornerB P L X) := by
  induction h with
  | nil => exact mem_zero P
  | cons ha _ ih => exact mem_add ha (mem_mul hx ih)

theorem mem_hornerDB {P : ℕ} {l : List ℝ} {L : List Ball}
    (h : List.Forall₂ (fun v B => Mem P v B) l L) {u : ℝ} {X : Ball} (hx : Mem P u X) :
    Mem P (hornerD l u) (hornerDB P L X) := by
  induction h with
  | nil => exact mem_zero P
  | cons _ h2 ih => exact mem_add (mem_hornerB h2 hx) (mem_mul hx ih)

theorem forall₂_rat (P : ℕ) (r : List ℚ) :
    List.Forall₂ (fun v B => Mem P v B) (r.map (fun a : ℚ => (a : ℝ))) (r.map (ofRat P)) := by
  induction r with
  | nil => exact List.Forall₂.nil
  | cons a r ih => exact List.Forall₂.cons (mem_ofRat P a) ih

theorem forall₂_rows (P : ℕ) (rows : List (List ℚ)) {v : ℝ} {V : Ball} (hv : Mem P v V) :
    List.Forall₂ (fun v B => Mem P v B)
      (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) v)
      (rows.map fun r => hornerB P (r.map (ofRat P)) V) := by
  induction rows with
  | nil => exact List.Forall₂.nil
  | cons r rows ih => exact List.Forall₂.cons (mem_hornerB (forall₂_rat P r) hv) ih

end Ball

/-! ## 2. Expressions -/

/-- Expressions. `nat n` is meant for numerals `n ≥ 2` (its value `(n : ℝ)` is definitionally the
numeral `OfNat.ofNat n`); `zero`, `one` for `0`, `1`; `rat q` for a rational coefficient `(q : ℝ)`;
`hz rows u v` is coordinate `Z` of `TubeCenter.ofPoly2` and `hzD rows u v` its Horner
derivative; `lett x b` evaluates `b` with `x` pushed on the environment (variable `0`). -/
inductive Ex where
  | var (i : ℕ)
  | nat (n : ℕ)
  | zero
  | one
  | rat (q : ℚ)
  | add (x y : Ex)
  | sub (x y : Ex)
  | mul (x y : Ex)
  | div (x y : Ex)
  | neg (x : Ex)
  | pow (x : Ex) (n : ℕ)
  | hz (rows : List (List ℚ)) (u v : Ex)
  | hzD (rows : List (List ℚ)) (u v : Ex)
  | lett (x b : Ex)
  | abs (x : Ex)

/-- Environment lookup (default `0`). -/
def lookupR : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, n + 1 => lookupR xs n

/-- Environment lookup on balls (default the exact `0`); by recursors, for the kernel. -/
def lookupB (env : List Ball) (i : ℕ) : Ball :=
  List.rec (motive := fun _ => ℕ → Ball) (fun _ => Ball.zero)
    (fun x _ ih j => Nat.casesOn (motive := fun _ => Ball) j x (fun k => ih k)) env i

/-- The real value. -/
noncomputable def Ex.eval : Ex → List ℝ → ℝ
  | .var i, env => lookupR env i
  | .nat n, _ => (n : ℝ)
  | .zero, _ => 0
  | .one, _ => 1
  | .rat q, _ => (q : ℝ)
  | .add x y, env => x.eval env + y.eval env
  | .sub x y, env => x.eval env - y.eval env
  | .mul x y, env => x.eval env * y.eval env
  | .div x y, env => x.eval env / y.eval env
  | .neg x, env => -x.eval env
  | .pow x n, env => x.eval env ^ n
  | .hz rows u v, env =>
      horner (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (v.eval env)) (u.eval env)
  | .hzD rows u v, env =>
      hornerD (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (v.eval env)) (u.eval env)
  | .lett x b, env => b.eval (x.eval env :: env)
  | .abs x, env => |x.eval env|

/-- The ball value (by the recursor `Ex.rec`, for the kernel; the equations are `rfl`). -/
noncomputable def Ex.ev (P : ℕ) (e : Ex) : List Ball → Ball :=
  Ex.rec (motive := fun _ => List Ball → Ball)
    (fun i env => lookupB env i)
    (fun n _ => Ball.ofNat P n)
    (fun _ => Ball.zero)
    (fun _ => Ball.ofNat P 1)
    (fun q _ => Ball.ofRat P q)
    (fun _ _ fx fy env => Ball.add (fx env) (fy env))
    (fun _ _ fx fy env => Ball.sub (fx env) (fy env))
    (fun _ _ fx fy env => Ball.mul P (fx env) (fy env))
    (fun _ _ fx fy env => Ball.div P (fx env) (fy env))
    (fun _ fx env => Ball.neg (fx env))
    (fun _ n fx env => Ball.pow P (fx env) n)
    (fun rows _ _ fu fv env =>
      Ball.hornerB P (rows.map fun r => Ball.hornerB P (r.map (Ball.ofRat P)) (fv env)) (fu env))
    (fun rows _ _ fu fv env =>
      Ball.hornerDB P (rows.map fun r => Ball.hornerB P (r.map (Ball.ofRat P)) (fv env)) (fu env))
    (fun _ _ fx fb env => fb (fx env :: env))
    (fun _ fx env => Ball.abs (fx env))
    e

/-- Pointwise membership of an environment in a box. -/
abbrev EnvMem (P : ℕ) (env : List ℝ) (box : List Ball) : Prop :=
  List.Forall₂ (fun v B => Ball.Mem P v B) env box

theorem lookup_mem {P : ℕ} {env : List ℝ} {box : List Ball} (h : EnvMem P env box) :
    ∀ i, Ball.Mem P (lookupR env i) (lookupB box i) := by
  induction h with
  | nil => intro i; cases i <;> exact Ball.mem_zero P
  | cons hab _ ih =>
    intro i
    cases i with
    | zero => exact hab
    | succ n => exact ih n

/-- **Soundness of the ball semantics.** -/
theorem Ex.ev_sound (P : ℕ) :
    ∀ (e : Ex) (env : List ℝ) (box : List Ball), EnvMem P env box →
      Ball.Mem P (e.eval env) (e.ev P box)
  | .var i, _, _, h => lookup_mem h i
  | .nat n, _, _, _ => Ball.mem_ofNat P n
  | .zero, _, _, _ => Ball.mem_zero P
  | .one, _, _, _ => by simpa [Ex.eval, Ex.ev] using Ball.mem_ofNat P 1
  | .rat q, _, _, _ => Ball.mem_ofRat P q
  | .add x y, env, box, h => Ball.mem_add (ev_sound P x env box h) (ev_sound P y env box h)
  | .sub x y, env, box, h => Ball.mem_sub (ev_sound P x env box h) (ev_sound P y env box h)
  | .mul x y, env, box, h => Ball.mem_mul (ev_sound P x env box h) (ev_sound P y env box h)
  | .div x y, env, box, h => Ball.mem_div (ev_sound P x env box h) (ev_sound P y env box h)
  | .neg x, env, box, h => Ball.mem_neg (ev_sound P x env box h)
  | .pow x n, env, box, h => Ball.mem_pow (ev_sound P x env box h) n
  | .hz rows u v, env, box, h =>
      Ball.mem_hornerB (Ball.forall₂_rows P rows (ev_sound P v env box h))
        (ev_sound P u env box h)
  | .hzD rows u v, env, box, h =>
      Ball.mem_hornerDB (Ball.forall₂_rows P rows (ev_sound P v env box h))
        (ev_sound P u env box h)
  | .lett x b, env, box, h =>
      ev_sound P b (x.eval env :: env) (x.ev P box :: box)
        (List.Forall₂.cons (ev_sound P x env box h) h)
  | .abs x, env, box, h => Ball.mem_abs (ev_sound P x env box h)

/-! ## 3. The bisection tree and the checker -/

/-- A bisection tree: `node i l r` halves variable `i` of the box. -/
inductive Tree where
  | leaf
  | node (i : ℕ) (l r : Tree)

/-- Replace entry `i` of a box by `f` of it. -/
def modifyAt (f : Ball → Ball) (i : ℕ) (l : List Ball) : List Ball :=
  List.rec (motive := fun _ => ℕ → List Ball) (fun _ => [])
    (fun x xs ih j => Nat.casesOn (motive := fun _ => List Ball) j (f x :: xs) (fun k => x :: ih k))
    l i

/-- **The checker**: `e` is positive on every leaf box of `t` (by balls). -/
noncomputable def check (P : ℕ) (e : Ex) (t : Tree) : List Ball → Bool :=
  Tree.rec (motive := fun _ => List Ball → Bool) (fun box => (e.ev P box).pos)
    (fun i _ _ fl fr box => fl (modifyAt Ball.halfL i box) && fr (modifyAt Ball.halfR i box)) t

theorem envMem_split {P : ℕ} :
    ∀ (i : ℕ) {env : List ℝ} {box : List Ball}, EnvMem P env box →
      EnvMem P env (modifyAt Ball.halfL i box) ∨ EnvMem P env (modifyAt Ball.halfR i box)
  | i, _, _, .nil => by cases i <;> exact Or.inl List.Forall₂.nil
  | 0, _, _, .cons hab h => by
      rcases Ball.mem_half hab with h1 | h1
      · exact Or.inl (List.Forall₂.cons h1 h)
      · exact Or.inr (List.Forall₂.cons h1 h)
  | n + 1, _, _, .cons hab h => by
      rcases envMem_split n h with h1 | h1
      · exact Or.inl (List.Forall₂.cons hab h1)
      · exact Or.inr (List.Forall₂.cons hab h1)

/-- **Soundness of the checker.** -/
theorem check_sound (P : ℕ) (e : Ex) :
    ∀ (t : Tree) (box : List Ball), check P e t box = true →
      ∀ env, EnvMem P env box → 0 < e.eval env
  | .leaf, box, h, env, henv => Ball.pos_sound (Ex.ev_sound P e env box henv) h
  | .node i l r, box, h, env, henv => by
      change (check P e l (modifyAt Ball.halfL i box) &&
        check P e r (modifyAt Ball.halfR i box)) = true at h
      simp only [Bool.and_eq_true] at h
      rcases envMem_split i henv with h1 | h1
      · exact check_sound P e l _ h.1 env h1
      · exact check_sound P e r _ h.2 env h1

/-- Assembling a check from the checks of the two halves (no recomputation: used to split one
certificate into many kernel-checked chunk theorems). -/
theorem check_node {P : ℕ} {e : Ex} {i : ℕ} {l r : Tree} {box : List Ball}
    (hl : check P e l (modifyAt Ball.halfL i box) = true)
    (hr : check P e r (modifyAt Ball.halfR i box) = true) :
    check P e (.node i l r) box = true := by
  change (check P e l (modifyAt Ball.halfL i box) && check P e r (modifyAt Ball.halfR i box)) = true
  rw [hl, hr]; rfl

/-! ## 3b. Boolean goals: conjunctions, disjunctions and shared `let`s of positivity atoms -/

/-- A goal: positivity atoms combined by `and`, `or`, with shared `let`s (variable `0`). -/
inductive Goal where
  | pos (e : Ex)
  | and (g h : Goal)
  | or (g h : Goal)
  | lett (x : Ex) (g : Goal)

/-- The real statement of a goal. -/
def Goal.holds : Goal → List ℝ → Prop
  | .pos e, env => 0 < e.eval env
  | .and g h, env => g.holds env ∧ h.holds env
  | .or g h, env => g.holds env ∨ h.holds env
  | .lett x g, env => g.holds (x.eval env :: env)

/-- The ball test of a goal (by the recursor, for the kernel). -/
noncomputable def Goal.chk (P : ℕ) (g : Goal) : List Ball → Bool :=
  Goal.rec (motive := fun _ => List Ball → Bool)
    (fun e env => (e.ev P env).pos)
    (fun _ _ fg fh env => fg env && fh env)
    (fun _ _ fg fh env => fg env || fh env)
    (fun x _ fg env => fg (x.ev P env :: env)) g

theorem Goal.chk_sound (P : ℕ) :
    ∀ (g : Goal) (env : List ℝ) (box : List Ball), EnvMem P env box → g.chk P box = true →
      g.holds env
  | .pos e, env, box, h, hc => Ball.pos_sound (Ex.ev_sound P e env box h) hc
  | .and g1 g2, env, box, h, hc => by
      change (g1.chk P box && g2.chk P box) = true at hc
      simp only [Bool.and_eq_true] at hc
      exact ⟨chk_sound P g1 env box h hc.1, chk_sound P g2 env box h hc.2⟩
  | .or g1 g2, env, box, h, hc => by
      change (g1.chk P box || g2.chk P box) = true at hc
      simp only [Bool.or_eq_true] at hc
      rcases hc with hc | hc
      · exact Or.inl (chk_sound P g1 env box h hc)
      · exact Or.inr (chk_sound P g2 env box h hc)
  | .lett x g, env, box, h, hc =>
      chk_sound P g (x.eval env :: env) (x.ev P box :: box)
        (List.Forall₂.cons (Ex.ev_sound P x env box h) h) hc

/-- **The goal checker**: `g` holds on every leaf box of `t` (by balls). -/
noncomputable def checkG (P : ℕ) (g : Goal) (t : Tree) : List Ball → Bool :=
  Tree.rec (motive := fun _ => List Ball → Bool) (fun box => g.chk P box)
    (fun i _ _ fl fr box => fl (modifyAt Ball.halfL i box) && fr (modifyAt Ball.halfR i box)) t

/-- **Soundness of the goal checker.** -/
theorem checkG_sound (P : ℕ) (g : Goal) :
    ∀ (t : Tree) (box : List Ball), checkG P g t box = true →
      ∀ env, EnvMem P env box → g.holds env
  | .leaf, box, h, env, henv => Goal.chk_sound P g env box henv h
  | .node i l r, box, h, env, henv => by
      change (checkG P g l (modifyAt Ball.halfL i box) &&
        checkG P g r (modifyAt Ball.halfR i box)) = true at h
      simp only [Bool.and_eq_true] at h
      rcases envMem_split i henv with h1 | h1
      · exact checkG_sound P g l _ h.1 env h1
      · exact checkG_sound P g r _ h.2 env h1

/-- Assembling a goal check from the checks of the two halves. -/
theorem checkG_node {P : ℕ} {g : Goal} {i : ℕ} {l r : Tree} {box : List Ball}
    (hl : checkG P g l (modifyAt Ball.halfL i box) = true)
    (hr : checkG P g r (modifyAt Ball.halfR i box) = true) :
    checkG P g (.node i l r) box = true := by
  change (checkG P g l (modifyAt Ball.halfL i box) &&
    checkG P g r (modifyAt Ball.halfR i box)) = true
  rw [hl, hr]; rfl

/-! ## 4. Boxes from rational bounds -/

/-- A real in `[lo, hi]` lies in a valid ball whose scaled bounds enclose `[lo, hi]`. -/
theorem mem_of_bounds {P : ℕ} {B : Ball} {x lo hi : ℝ} (hlo : (B.a : ℝ) - B.b - B.r ≤ lo * 2 ^ P)
    (hhi : hi * 2 ^ P ≤ (B.a : ℝ) - B.b + B.r) (hx1 : lo ≤ x) (hx2 : x ≤ hi) :
    Ball.Mem P x B := by
  intro _
  have hs : (0 : ℝ) < 2 ^ P := by positivity
  have h1 : lo * 2 ^ P ≤ x * 2 ^ P := mul_le_mul_of_nonneg_right hx1 hs.le
  have h2 : x * 2 ^ P ≤ hi * 2 ^ P := mul_le_mul_of_nonneg_right hx2 hs.le
  rw [abs_le]; constructor <;> linarith

end RevealingRR.CertCheck
