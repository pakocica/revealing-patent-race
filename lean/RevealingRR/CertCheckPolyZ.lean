import RevealingRR.CertCheckPoly

/-!
# CertCheckPolyZ: the residual check with natural-number fractions

`CertCheckPoly.lean` / `CertCheckPolyD.lean` compose the residual polynomials of a tube with
coefficients in `ℚ`. In the kernel every `ℚ` operation normalises by a `gcd` through `Int`
arithmetic (≈ 20 µs per `Int` operation), and every intermediate term stays in the whnf cache, so
time and memory grow quickly with the number of coefficients. Here the same computation runs on
**fractions of naturals** `Fz = ⟨p, n, e⟩`, value `(p − n)/(e + 1)`:

* the denominator is stored as `e = d − 1`, so it is never `0` and every operation is sound with no
  side condition;
* `fadd` adds numerators directly when the denominators agree (the common case once a polynomial
  has a common denominator, `commonF`) and otherwise uses `lcm`; `fmul` multiplies; there is no
  `gcd` normalisation of numerators;
* every operation calls `Nat.add`, `Nat.mul`, … directly (GMP-accelerated in the kernel).

The polynomial layer reuses the generic list lemmas of `CertCheckPoly.lean` (`addL`, `mulL`,
`chebOf`, …) with the coefficient type `Fz`. Values are Laurent polynomials in the second variable
`x` (`x = s = 1/(1 + ρ)` on chart tubes, `x = ρ` on plain tubes): `(P, j)` stands for
`P(u, x)/x^j`; divisions by `x` are exact shifts (`dropH`). Bound values (`Ex.lett`) are trimmed
and brought to a common denominator (`normLF`). The final check (`resChkF`) divides by `x^{j+k}`,
composes with `x = σ₀ + σ₁ v` and bounds the result by the absolute sum of its Chebyshev
coefficients on `[−1, 1]²` (`resChkF_sound`), exactly as `resCheckS` of `CertCheckPolyD.lean`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.PolyZ

open RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-! ## 1. Fractions of naturals -/

/-- The fraction `(p − n)/(e + 1)`. -/
structure Fz where
  p : ℕ
  n : ℕ
  e : ℕ

namespace Fz

/-- The real value. -/
noncomputable def val (a : Fz) : ℝ := ((a.p : ℝ) - a.n) / ((a.e : ℝ) + 1)

/-- `0`. -/
def zero : Fz := ⟨0, 0, 0⟩

/-- `1`. -/
def one : Fz := ⟨1, 0, 0⟩

/-- Sum over the `lcm` of the denominators. -/
def addLcm (a b : Fz) : Fz :=
  let A := Nat.succ a.e
  let B := Nat.succ b.e
  let g := Nat.gcd A B
  let ka := Nat.div B g
  let kb := Nat.div A g
  ⟨Nat.add (Nat.mul a.p ka) (Nat.mul b.p kb), Nat.add (Nat.mul a.n ka) (Nat.mul b.n kb),
    Nat.sub (Nat.mul A ka) 1⟩

/-- The numerator is literally `0 − 0`. -/
def isNil (a : Fz) : Bool := Nat.beq (Nat.add a.p a.n) 0

/-- Sum with equal denominators. -/
def addE (a b : Fz) : Fz := ⟨Nat.add a.p b.p, Nat.add a.n b.n, a.e⟩

/-- Sum with different denominators: a literal zero summand is dropped, otherwise `addLcm`. -/
def addN (a b : Fz) : Fz := bif isNil a then b else bif isNil b then a else addLcm a b

/-- Sum: numerators added when the denominators agree (`addE`), else `addN`. -/
def add (a b : Fz) : Fz := bif Nat.beq a.e b.e then addE a b else addN a b

/-- Product. -/
def mul (a b : Fz) : Fz :=
  ⟨Nat.add (Nat.mul a.p b.p) (Nat.mul a.n b.n), Nat.add (Nat.mul a.p b.n) (Nat.mul a.n b.p),
    Nat.add (Nat.mul a.e b.e) (Nat.add a.e b.e)⟩

/-- Negation. -/
def neg (a : Fz) : Fz := ⟨a.n, a.p, a.e⟩

/-- Half. -/
def half (a : Fz) : Fz := ⟨a.p, a.n, Nat.add (Nat.mul 2 a.e) 1⟩

/-- Absolute value. -/
def fabs (a : Fz) : Fz := ⟨Nat.add (Nat.sub a.p a.n) (Nat.sub a.n a.p), 0, a.e⟩

/-- The value is `0`. -/
def isZ (a : Fz) : Bool := Nat.beq a.p a.n

/-- Reciprocal (meaningful when `isZ a = false`). -/
def inv (a : Fz) : Fz :=
  bif Nat.blt a.n a.p then ⟨Nat.succ a.e, 0, Nat.sub (Nat.sub a.p a.n) 1⟩
  else ⟨0, Nat.succ a.e, Nat.sub (Nat.sub a.n a.p) 1⟩

/-- A rational. -/
def ofQ (q : ℚ) : Fz := ⟨q.num.toNat, (-q.num).toNat, Nat.sub q.den 1⟩

/-- A natural. -/
def ofNat (k : ℕ) : Fz := ⟨k, 0, 0⟩

/-- The zero with denominator `L` (for `commonF`). -/
def zeroD (L : ℕ) : Fz := ⟨0, 0, Nat.sub L 1⟩

end Fz

/-! ## 2. Polynomials with `Fz` coefficients -/

/-- Univariate. -/
abbrev F1 := List Fz
/-- Bivariate: rows = powers of `u`, each row an `x`-polynomial. -/
abbrev F2 := List F1

def add1F : F1 → F1 → F1 := addL Fz.add
def mul1F : F1 → F1 → F1 := mulL Fz.add Fz.mul Fz.zero
def add2F : F2 → F2 → F2 := addL add1F
def mul2F : F2 → F2 → F2 := mulL add1F mul1F []
def const2F (c : Fz) : F2 := [[c]]
def neg2F (P : F2) : F2 := mapL (mapL Fz.neg) P
def smul2F (c : Fz) (P : F2) : F2 := mapL (mapL (Fz.mul c)) P

/-- The value is `0` at every head of a row. -/
def headsZ (P : F2) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun r _ ih => List.casesOn (motive := fun _ => Bool) r ih (fun a _ => Fz.isZ a && ih)) P

/-- Drop the head of every row (exact division by `x` when `headsZ`). -/
def dropH (P : F2) : F2 :=
  mapL (fun r => List.casesOn (motive := fun _ => F1) r [] (fun _ t => t)) P

/-- Multiplication by `x`. -/
def mulX (P : F2) : F2 :=
  mapL (fun r => List.casesOn (motive := fun _ => F1) r [] (fun _ _ => Fz.zero :: r)) P

/-- Multiplication by `x^k`. -/
def mulXk (P : F2) (k : ℕ) : F2 := Nat.rec (motive := fun _ => F2) P (fun _ acc => mulX acc) k

/-- Drop trailing zero coefficients of a row. -/
def trim1 (r : F1) : F1 :=
  List.rec (motive := fun _ => F1) []
    (fun a _ ih => bif Fz.isZ a then List.casesOn (motive := fun _ => F1) ih [] (fun _ _ => a :: ih)
      else a :: ih) r

/-- Trim every row and drop trailing empty rows. -/
def trim2 (P : F2) : F2 :=
  List.rec (motive := fun _ => F2) []
    (fun r _ ih => List.casesOn (motive := fun _ => F2) (trim1 r)
      (List.casesOn (motive := fun _ => F2) ih [] (fun _ _ => [] :: ih))
      (fun a t => (a :: t) :: ih)) P

/-- `lcm` of the denominators. -/
def lcmD (P : F2) : ℕ :=
  List.rec (motive := fun _ => ℕ) 1
    (fun r _ ih => List.rec (motive := fun _ => ℕ) ih
      (fun a _ ih' => Nat.div (Nat.mul ih' (Nat.succ a.e)) (Nat.gcd ih' (Nat.succ a.e))) r) P

/-- Bring every coefficient to the common denominator `lcmD P` (value unchanged). -/
def commonF (P : F2) : F2 := mapL (mapL (Fz.add (Fz.zeroD (lcmD P)))) P

/-! ### Laurent polynomials in `x` -/

/-- `P / x^j`. -/
abbrev LF := F2 × ℕ

/-- Divide by `x` while exact (at most `j` times). -/
def normX (j : ℕ) : F2 → LF :=
  Nat.rec (motive := fun _ => F2 → LF) (fun P => (P, 0))
    (fun n ih P => bif headsZ P then ih (dropH P) else (P, n + 1)) j

def constLF (c : Fz) : LF := (const2F c, 0)

def addLF (x y : LF) : LF :=
  normX (max x.2 y.2) (add2F (mulXk x.1 (max x.2 y.2 - x.2)) (mulXk y.1 (max x.2 y.2 - y.2)))

def mulLF (x y : LF) : LF := normX (Nat.add x.2 y.2) (mul2F x.1 y.1)

def negLF (x : LF) : LF := (neg2F x.1, x.2)

def powLF (x : LF) (n : ℕ) : LF :=
  Nat.rec (motive := fun _ => LF) (constLF Fz.one) (fun _ acc => mulLF acc x) n

/-- All coefficients of a row vanish. -/
def allZ1 (r : F1) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => Fz.isZ a && ih) r

/-- All coefficients vanish. -/
def allZ2 (P : F2) : Bool := List.rec (motive := fun _ => Bool) true (fun r _ ih => allZ1 r && ih) P

/-- Every coefficient but the first vanishes. -/
def isConstF (P : F2) : Bool :=
  List.casesOn (motive := fun _ => Bool) P true
    (fun r rest => List.casesOn (motive := fun _ => Bool) r (allZ2 rest)
      (fun _ rt => allZ1 rt && allZ2 rest))

/-- The constant coefficient. -/
def headF (P : F2) : Fz :=
  List.casesOn (motive := fun _ => Fz) P Fz.zero
    (fun r _ => List.casesOn (motive := fun _ => Fz) r Fz.zero (fun a _ => a))

/-- Quotient by a value with constant numerator `c/x^j`, with the flag (`c ≠ 0`, constant). -/
def divLF (x y : LF) : LF × Bool :=
  (normX x.2 (smul2F (Fz.inv (headF y.1)) (mulXk x.1 y.2)),
    isConstF y.1 && !Fz.isZ (headF y.1))

def hornerLF (L : List LF) (X : LF) : LF :=
  List.rec (motive := fun _ => LF) ([], 0) (fun a _ acc => addLF a (mulLF X acc)) L

def hornerDLF (L : List LF) (X : LF) : LF :=
  List.rec (motive := fun _ => LF) ([], 0) (fun _ as acc => addLF (hornerLF as X) (mulLF X acc)) L

def rowsLF (rows : List (List ℚ)) (V : LF) : List LF :=
  mapL (fun r => hornerLF (mapL (fun q => constLF (Fz.ofQ q)) r) V) rows

/-- Normalisation of a bound value: trimmed, common denominator. -/
def normLF (x : LF) : LF := (commonF (trim2 x.1), x.2)

def lookupLF (env : List LF) (i : ℕ) : LF :=
  List.rec (motive := fun _ => ℕ → LF) (fun _ => ([], 0))
    (fun x _ ih j => Nat.casesOn (motive := fun _ => LF) j x (fun k => ih k)) env i

/-- **An expression as a Laurent polynomial in `x` with `Fz` coefficients**, with a flag. -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.toPolyF (e : Ex) : List LF → LF × Bool :=
  Ex.rec (motive := fun _ => List LF → LF × Bool)
    (fun i env => (lookupLF env i, true))
    (fun n _ => (constLF (Fz.ofNat n), true))
    (fun _ => (([], 0), true))
    (fun _ => (constLF Fz.one, true))
    (fun q _ => (constLF (Fz.ofQ q), true))
    (fun _ _ fx fy env => (addLF (fx env).1 (fy env).1, (fx env).2 && (fy env).2))
    (fun _ _ fx fy env => (addLF (fx env).1 (negLF (fy env).1), (fx env).2 && (fy env).2))
    (fun _ _ fx fy env => (mulLF (fx env).1 (fy env).1, (fx env).2 && (fy env).2))
    (fun _ _ fx fy env => ((divLF (fx env).1 (fy env).1).1,
      (fx env).2 && (fy env).2 && (divLF (fx env).1 (fy env).1).2))
    (fun _ fx env => (negLF (fx env).1, (fx env).2))
    (fun _ n fx env => (powLF (fx env).1 n, (fx env).2))
    (fun rows _ _ fu fv env =>
      (hornerLF (rowsLF rows (fv env).1) (fu env).1, (fu env).2 && (fv env).2))
    (fun rows _ _ fu fv env =>
      (hornerDLF (rowsLF rows (fv env).1) (fu env).1, (fu env).2 && (fv env).2))
    (fun _ _ fx fb env => ((fb (normLF (fx env).1 :: env)).1,
      (fx env).2 && (fb (normLF (fx env).1 :: env)).2))
    (fun _ _ _ => (([], 0), false))
    e

/-! ### The final check -/

/-- `k` exact divisions by `x`, with the flag. -/
def divXk (k : ℕ) (P : F2) : F2 × Bool :=
  Nat.rec (motive := fun _ => F2 × Bool) (P, true)
    (fun _ ih => (dropH ih.1, ih.2 && headsZ ih.1)) k

/-- A row `r(x)` composed with `x = σ₀ + σ₁ v`. -/
def compRowF (σ0 σ1 : Fz) (r : F1) : F1 :=
  List.rec (motive := fun _ => F1) [] (fun a _ acc => add1F [a] (mul1F [σ0, σ1] acc)) r

def compSF (σ0 σ1 : Fz) (Q : F2) : F2 := mapL (compRowF σ0 σ1) Q

def cheb1F (A : F1) : F1 := chebOf Fz.add Fz.half Fz.zero A
def cheb2F (P : F2) : F2 := chebOf add1F (mapL Fz.half) [] (mapL cheb1F P)

/-- `Σ |cᵢ|` of a row, as a fraction. -/
def absSum1 (r : F1) : Fz :=
  List.rec (motive := fun _ => Fz) Fz.zero (fun a _ ih => Fz.add (Fz.fabs a) ih) r

/-- `Σ |cᵢⱼ|` as a fraction. -/
def absSumF (P : F2) : Fz :=
  List.rec (motive := fun _ => Fz) Fz.zero (fun r _ ih => Fz.add (absSum1 r) ih) P

/-- The absolute Chebyshev sum `S` of `(G/x^{j+k})(u, σ₀ + σ₁ v)` and the flag. -/
noncomputable def chebSumF (σ0 σ1 : ℚ) (k : ℕ) (e : Ex) (env : List LF) : Fz × Bool :=
  (absSumF (cheb2F (compSF (Fz.ofQ σ0) (Fz.ofQ σ1)
      (trim2 (divXk (Nat.add (e.toPolyF env).1.2 k) (e.toPolyF env).1.1).1))),
    (e.toPolyF env).2 && (divXk (Nat.add (e.toPolyF env).1.2 k) (e.toPolyF env).1.1).2)

/-- **The kernel test** `S² ≤ b_num / b_den` (in naturals). -/
noncomputable def resChkF (σ0 σ1 : ℚ) (k : ℕ) (e : Ex) (env : List LF) (bnum bden : ℕ) : Bool :=
  (chebSumF σ0 σ1 k e env).2 && Nat.ble 1 bden &&
    Nat.ble (Nat.mul (Nat.mul (Nat.sub (chebSumF σ0 σ1 k e env).1.p (chebSumF σ0 σ1 k e env).1.n)
        (Nat.sub (chebSumF σ0 σ1 k e env).1.p (chebSumF σ0 σ1 k e env).1.n)) bden)
      (Nat.mul bnum (Nat.mul (Nat.succ (chebSumF σ0 σ1 k e env).1.e)
        (Nat.succ (chebSumF σ0 σ1 k e env).1.e)))

/-! ## 3. Soundness: fractions -/

namespace Fz

theorem val_zero : zero.val = 0 := by simp [val, zero]

theorem val_one : one.val = 1 := by simp [val, one]

theorem val_ofNat (k : ℕ) : (ofNat k).val = k := by simp [val, ofNat]

theorem val_zeroD (L : ℕ) : (zeroD L).val = 0 := by simp [val, zeroD]

theorem val_addE (a b : Fz) (h : a.e = b.e) : (addE a b).val = a.val + b.val := by
  unfold addE val
  simp only [Ball.nadd, Nat.cast_add]
  rw [← h]
  ring

theorem val_addLcm (a b : Fz) : (addLcm a b).val = a.val + b.val := by
  unfold addLcm val
  simp only [Ball.nadd, Ball.nmul, Ball.ndiv, Ball.nsub, Nat.succ_eq_add_one]
  have hA : 0 < a.e + 1 := Nat.succ_pos _
  have hB : 0 < b.e + 1 := Nat.succ_pos _
  set g := Nat.gcd (a.e + 1) (b.e + 1) with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hA
  obtain ⟨A', hA'⟩ := Nat.gcd_dvd_left (a.e + 1) (b.e + 1)
  obtain ⟨B', hB'⟩ := Nat.gcd_dvd_right (a.e + 1) (b.e + 1)
  rw [← hgdef] at hA' hB'
  have hka : (b.e + 1) / g = B' := by rw [hB']; exact Nat.mul_div_cancel_left _ hg
  have hkb : (a.e + 1) / g = A' := by rw [hA']; exact Nat.mul_div_cancel_left _ hg
  rw [hka, hkb]
  have hA0 : 0 < A' := by
    rcases Nat.eq_zero_or_pos A' with h0 | h0
    · rw [h0, mul_zero] at hA'; omega
    · exact h0
  have hB0 : 0 < B' := by
    rcases Nat.eq_zero_or_pos B' with h0 | h0
    · rw [h0, mul_zero] at hB'; omega
    · exact h0
  have h1 : 1 ≤ (a.e + 1) * B' := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcast : (((a.e + 1) * B' - 1 : ℕ) : ℝ) + 1 = (g : ℝ) * A' * B' := by
    rw [Nat.cast_sub h1, Nat.cast_mul, hA']; push_cast; ring
  rw [hcast]
  have heA : (a.e : ℝ) + 1 = g * A' := by exact_mod_cast hA'
  have heB : (b.e : ℝ) + 1 = g * B' := by exact_mod_cast hB'
  rw [heA, heB]
  have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hA'' : (A' : ℝ) ≠ 0 := by exact_mod_cast hA0.ne'
  have hB'' : (B' : ℝ) ≠ 0 := by exact_mod_cast hB0.ne'
  push_cast
  field_simp
  ring

theorem val_isNil {a : Fz} (h : isNil a = true) : a.val = 0 := by
  unfold isNil at h
  have h' : a.p + a.n = 0 := Nat.eq_of_beq_eq_true h
  have hp : a.p = 0 := by omega
  have hn : a.n = 0 := by omega
  simp [val, hp, hn]

theorem val_addN (a b : Fz) : (addN a b).val = a.val + b.val := by
  unfold addN
  cases ha : isNil a
  · cases hb : isNil b
    · exact val_addLcm a b
    · simp only [Bool.cond_false, Bool.cond_true]; rw [val_isNil hb, add_zero]
  · simp only [Bool.cond_true]; rw [val_isNil ha, zero_add]

theorem val_add (a b : Fz) : (add a b).val = a.val + b.val := by
  unfold add
  cases h : Nat.beq a.e b.e
  · exact val_addN a b
  · exact val_addE a b (Nat.eq_of_beq_eq_true h)

theorem val_mul (a b : Fz) : (mul a b).val = a.val * b.val := by
  unfold mul val
  simp only [Ball.nadd, Ball.nmul]
  push_cast
  have h1 : (a.e : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (b.e : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (a.e : ℝ) * b.e + (a.e + b.e) + 1 = ((a.e : ℝ) + 1) * (b.e + 1) := by ring
  rw [h3]
  field_simp
  ring

theorem val_neg (a : Fz) : (neg a).val = -a.val := by
  unfold neg val; ring

theorem val_half (a : Fz) : (half a).val = 1 / 2 * a.val := by
  unfold half val
  simp only [Ball.nadd, Ball.nmul]
  push_cast
  have h1 : (a.e : ℝ) + 1 ≠ 0 := by positivity
  have h3 : 2 * (a.e : ℝ) + 1 + 1 = 2 * ((a.e : ℝ) + 1) := by ring
  rw [h3]
  field_simp

theorem cast_tsub_add_tsub (p n : ℕ) : (((p - n : ℕ) + (n - p : ℕ) : ℕ) : ℝ) = |(p : ℝ) - n| := by
  rcases le_total n p with h | h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (by linarith [(Nat.cast_le (α := ℝ)).2 h])]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (by linarith [(Nat.cast_le (α := ℝ)).2 h])]
    ring

theorem val_fabs (a : Fz) : (fabs a).val = |a.val| := by
  unfold fabs val
  simp only [Ball.nadd, Ball.nsub]
  rw [cast_tsub_add_tsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (a.e : ℝ) + 1)]
  simp

theorem val_isZ {a : Fz} (h : isZ a = true) : a.val = 0 := by
  unfold isZ at h
  have h' : a.p = a.n := Nat.eq_of_beq_eq_true h
  simp [val, h']

theorem val_inv {a : Fz} (h : isZ a = false) : (inv a).val = a.val⁻¹ := by
  unfold isZ at h
  have hne : a.p ≠ a.n := Nat.ne_of_beq_eq_false h
  have key : Nat.blt a.n a.p = true ↔ a.n < a.p := by simp [Nat.blt_eq]
  unfold inv val
  simp only [Ball.nsub, Nat.succ_eq_add_one]
  have he : (a.e : ℝ) + 1 ≠ 0 := by positivity
  rw [inv_div]
  cases hlt : Nat.blt a.n a.p
  · have hle : ¬ a.n < a.p := fun h' => by rw [← key, hlt] at h'; exact Bool.false_ne_true h'
    have hlt' : a.p < a.n := by omega
    have h1 : 1 ≤ a.n - a.p := by omega
    simp only [Bool.cond_false]
    rw [Nat.cast_sub h1, Nat.cast_sub hlt'.le]
    have hpn : (a.p : ℝ) < a.n := by exact_mod_cast hlt'
    have h2 : (a.n : ℝ) - a.p ≠ 0 := by linarith
    have h3 : (a.p : ℝ) - a.n ≠ 0 := by linarith
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_add, sub_add_cancel]
    rw [div_eq_div_iff h2 h3]
    ring
  · have hlt' : a.n < a.p := key.1 hlt
    have h1 : 1 ≤ a.p - a.n := by omega
    simp only [Bool.cond_true]
    rw [Nat.cast_sub h1, Nat.cast_sub hlt'.le]
    have hpn : (a.n : ℝ) < a.p := by exact_mod_cast hlt'
    have h3 : (a.p : ℝ) - a.n ≠ 0 := by linarith
    simp only [Nat.cast_one, Nat.cast_zero, Nat.cast_add, sub_add_cancel, sub_zero]

theorem val_ofQ (q : ℚ) : (ofQ q).val = q := by
  unfold ofQ val
  simp only [Ball.nsub]
  have hd : 1 ≤ q.den := q.pos
  rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  have h1 : ((q.num.toNat : ℕ) : ℝ) - (((-q.num).toNat : ℕ) : ℝ) = (q.num : ℝ) := by
    have h2 := congrArg (fun z : ℤ => (z : ℝ)) (Int.toNat_sub_toNat_neg q.num)
    push_cast at h2
    exact h2
  rw [h1, Rat.cast_def]

end Fz

/-! ## 4. Soundness: polynomials -/

/-- The real value of a row. -/
noncomputable def evF1 (A : F1) (x : ℝ) : ℝ := evL Fz.val A x

/-- The real value of a bivariate polynomial (rows: powers of `u`). -/
noncomputable def evF2 (P : F2) (u x : ℝ) : ℝ := evL (fun r => evF1 r x) P u

theorem evF1_nil (x : ℝ) : evF1 [] x = 0 := rfl

theorem evF1_cons (a : Fz) (A : F1) (x : ℝ) : evF1 (a :: A) x = a.val + x * evF1 A x := rfl

theorem evF2_nil (u x : ℝ) : evF2 [] u x = 0 := rfl

theorem evF2_cons (r : F1) (P : F2) (u x : ℝ) :
    evF2 (r :: P) u x = evF1 r x + u * evF2 P u x := rfl

theorem evF1_add1F (A B : F1) (x : ℝ) : evF1 (add1F A B) x = evF1 A x + evF1 B x :=
  evL_addL _ Fz.add Fz.val_add x A B

theorem evF1_mul1F (A B : F1) (x : ℝ) : evF1 (mul1F A B) x = evF1 A x * evF1 B x :=
  evL_mulL _ Fz.add Fz.mul Fz.zero Fz.val_add Fz.val_mul Fz.val_zero x B A

theorem evF2_add2F (P Q : F2) (u x : ℝ) : evF2 (add2F P Q) u x = evF2 P u x + evF2 Q u x :=
  evL_addL _ add1F (fun a b => evF1_add1F a b x) u P Q

theorem evF2_mul2F (P Q : F2) (u x : ℝ) : evF2 (mul2F P Q) u x = evF2 P u x * evF2 Q u x :=
  evL_mulL _ add1F mul1F [] (fun a b => evF1_add1F a b x) (fun a b => evF1_mul1F a b x) rfl u Q P

theorem evF2_smul2F (c : Fz) (P : F2) (u x : ℝ) : evF2 (smul2F c P) u x = c.val * evF2 P u x :=
  evL_mapL _ (mapL (Fz.mul c)) c.val
    (fun r => evL_mapL _ (Fz.mul c) c.val (fun a => Fz.val_mul c a) x r) u P

theorem evF2_neg2F (P : F2) (u x : ℝ) : evF2 (neg2F P) u x = -evF2 P u x := by
  have h := evL_mapL (fun r => evF1 r x) (mapL Fz.neg) (-1)
    (fun r => evL_mapL Fz.val Fz.neg (-1) (fun a => by rw [Fz.val_neg]; ring) x r) u P
  unfold neg2F evF2
  rw [h]; ring

theorem evF2_const2F (c : Fz) (u x : ℝ) : evF2 (const2F c) u x = c.val := by
  simp [evF2, evF1, const2F, evL, horner]

theorem headsZ_sound {u x : ℝ} : ∀ P : F2, headsZ P = true → evF2 P u x = x * evF2 (dropH P) u x
  | [], _ => by simp [evF2_nil, dropH, mapL]
  | [] :: P, h => by
      change headsZ P = true at h
      change evF2 ([] :: P) u x = x * evF2 ([] :: dropH P) u x
      rw [evF2_cons, evF2_cons, headsZ_sound P h, evF1_nil]; ring
  | (a :: t) :: P, h => by
      change (Fz.isZ a && headsZ P) = true at h
      simp only [Bool.and_eq_true] at h
      change evF2 ((a :: t) :: P) u x = x * evF2 (t :: dropH P) u x
      rw [evF2_cons, evF2_cons, headsZ_sound P h.2, evF1_cons, Fz.val_isZ h.1]; ring

theorem evF2_mulX (u x : ℝ) : ∀ P : F2, evF2 (mulX P) u x = x * evF2 P u x
  | [] => by simp [evF2_nil, mulX, mapL]
  | [] :: P => by
      change evF2 ([] :: mulX P) u x = _
      rw [evF2_cons, evF2_cons, evF2_mulX u x P, evF1_nil]; ring
  | (a :: t) :: P => by
      change evF2 ((Fz.zero :: a :: t) :: mulX P) u x = _
      rw [evF2_cons, evF2_cons, evF2_mulX u x P, evF1_cons, Fz.val_zero]; ring

theorem evF2_mulXk (P : F2) (u x : ℝ) : ∀ k : ℕ, evF2 (mulXk P k) u x = x ^ k * evF2 P u x
  | 0 => by simp [mulXk]
  | k + 1 => by
      change evF2 (mulX (mulXk P k)) u x = _
      rw [evF2_mulX, evF2_mulXk P u x k, pow_succ]; ring

theorem evF1_trim1 (x : ℝ) : ∀ r : F1, evF1 (trim1 r) x = evF1 r x
  | [] => rfl
  | a :: t => by
      have ih := evF1_trim1 x t
      change evF1 (bif Fz.isZ a then List.casesOn (motive := fun _ => F1) (trim1 t) []
        (fun _ _ => a :: trim1 t) else a :: trim1 t) x = _
      cases ha : Fz.isZ a
      · simp only [Bool.cond_false]; rw [evF1_cons, evF1_cons, ih]
      · simp only [Bool.cond_true]
        cases ht : trim1 t with
        | nil =>
            rw [ht] at ih
            change (0 : ℝ) = _
            rw [evF1_cons, ← ih, Fz.val_isZ ha, evF1_nil]; ring
        | cons b t' =>
            rw [ht] at ih
            change evF1 (a :: b :: t') x = _
            rw [evF1_cons, ih, evF1_cons]

theorem evF2_trim2 (u x : ℝ) : ∀ P : F2, evF2 (trim2 P) u x = evF2 P u x
  | [] => rfl
  | r :: P => by
      have ih := evF2_trim2 u x P
      have hr := evF1_trim1 x r
      change evF2 (List.casesOn (motive := fun _ => F2) (trim1 r)
        (List.casesOn (motive := fun _ => F2) (trim2 P) [] (fun _ _ => [] :: trim2 P))
        (fun a t => (a :: t) :: trim2 P)) u x = _
      cases h1 : trim1 r with
      | nil =>
          rw [h1] at hr
          cases h2 : trim2 P with
          | nil =>
              rw [h2] at ih
              change (0 : ℝ) = _
              rw [evF2_cons, ← hr, ← ih, evF1_nil, evF2_nil]; ring
          | cons r' P' =>
              rw [h2] at ih
              change evF2 ([] :: r' :: P') u x = _
              rw [evF2_cons, ih, hr, evF2_cons]
      | cons a t =>
          rw [h1] at hr
          change evF2 ((a :: t) :: trim2 P) u x = _
          rw [evF2_cons, ih, hr, evF2_cons]

theorem evF2_commonF (P : F2) (u x : ℝ) : evF2 (commonF P) u x = evF2 P u x := by
  have h := evL_mapL (fun r => evF1 r x) (mapL (Fz.add (Fz.zeroD (lcmD P)))) 1
    (fun r => evL_mapL Fz.val (Fz.add (Fz.zeroD (lcmD P))) 1
      (fun a => by rw [Fz.val_add, Fz.val_zeroD]; ring) x r) u P
  unfold commonF evF2
  rw [h]; ring

theorem allZ1_sound {x : ℝ} : ∀ r : F1, allZ1 r = true → evF1 r x = 0
  | [], _ => rfl
  | a :: r, h => by
      change (Fz.isZ a && allZ1 r) = true at h
      simp only [Bool.and_eq_true] at h
      rw [evF1_cons, Fz.val_isZ h.1, allZ1_sound r h.2]; ring

theorem allZ2_sound {u x : ℝ} : ∀ P : F2, allZ2 P = true → evF2 P u x = 0
  | [], _ => rfl
  | r :: P, h => by
      change (allZ1 r && allZ2 P) = true at h
      simp only [Bool.and_eq_true] at h
      rw [evF2_cons, allZ1_sound r h.1, allZ2_sound P h.2]; ring

theorem isConstF_sound {u x : ℝ} (P : F2) (h : isConstF P = true) :
    evF2 P u x = (headF P).val := by
  match P, h with
  | [], _ => simp [headF, evF2_nil, Fz.val_zero]
  | [] :: rest, h =>
      change allZ2 rest = true at h
      change evF2 ([] :: rest) u x = Fz.zero.val
      rw [evF2_cons, allZ2_sound rest h, evF1_nil, Fz.val_zero]; ring
  | (a :: rt) :: rest, h =>
      change (allZ1 rt && allZ2 rest) = true at h
      simp only [Bool.and_eq_true] at h
      change evF2 ((a :: rt) :: rest) u x = a.val
      rw [evF2_cons, evF1_cons, allZ1_sound rt h.1, allZ2_sound rest h.2]; ring

/-! ## 5. Soundness: Laurent polynomials and expressions -/

/-- The value of a Laurent polynomial `P / x^j`. -/
noncomputable def evLF (y : LF) (u x : ℝ) : ℝ := evF2 y.1 u x / x ^ y.2

section Laurent

variable {u x : ℝ} (hx : x ≠ 0)
include hx

theorem evLF_normX : ∀ (j : ℕ) (P : F2), evLF (normX j P) u x = evF2 P u x / x ^ j
  | 0, P => rfl
  | n + 1, P => by
      change evLF (bif headsZ P then normX n (dropH P) else (P, n + 1)) u x = _
      cases h : headsZ P with
      | false => rfl
      | true =>
          simp only [Bool.cond_true]
          rw [evLF_normX n, headsZ_sound P h, pow_succ]
          field_simp

theorem evLF_addLF (y z : LF) : evLF (addLF y z) u x = evLF y u x + evLF z u x := by
  unfold addLF
  rw [evLF_normX hx, evF2_add2F, evF2_mulXk, evF2_mulXk]
  unfold evLF
  have h1 : y.2 ≤ max y.2 z.2 := le_max_left _ _
  have h2 : z.2 ≤ max y.2 z.2 := le_max_right _ _
  have e1 : x ^ max y.2 z.2 = x ^ (max y.2 z.2 - y.2) * x ^ y.2 := by
    rw [← pow_add, Nat.sub_add_cancel h1]
  have e2 : x ^ max y.2 z.2 = x ^ (max y.2 z.2 - z.2) * x ^ z.2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have hp1 : x ^ (max y.2 z.2 - y.2) ≠ 0 := pow_ne_zero _ hx
  have hp2 : x ^ (max y.2 z.2 - z.2) ≠ 0 := pow_ne_zero _ hx
  have hq1 : x ^ y.2 ≠ 0 := pow_ne_zero _ hx
  have hq2 : x ^ z.2 ≠ 0 := pow_ne_zero _ hx
  rw [add_div]
  congr 1
  · rw [e1]; field_simp
  · rw [e2]; field_simp

theorem evLF_mulLF (y z : LF) : evLF (mulLF y z) u x = evLF y u x * evLF z u x := by
  unfold mulLF
  rw [evLF_normX hx, evF2_mul2F]
  unfold evLF
  rw [show Nat.add y.2 z.2 = y.2 + z.2 from rfl, pow_add]
  field_simp

omit hx in
theorem evLF_negLF (y : LF) : evLF (negLF y) u x = -evLF y u x := by
  unfold negLF evLF; rw [evF2_neg2F]; ring

omit hx in
theorem evLF_constLF (c : Fz) : evLF (constLF c) u x = c.val := by
  unfold constLF evLF; rw [evF2_const2F]; simp

theorem evLF_powLF (y : LF) : ∀ n : ℕ, evLF (powLF y n) u x = evLF y u x ^ n
  | 0 => by rw [_root_.pow_zero]; exact (evLF_constLF Fz.one).trans Fz.val_one
  | n + 1 => by
      change evLF (mulLF (powLF y n) y) u x = _
      rw [evLF_mulLF hx, evLF_powLF y n, pow_succ]

theorem evLF_divLF (y z : LF) (h : (divLF y z).2 = true) :
    evLF (divLF y z).1 u x = evLF y u x / evLF z u x := by
  change (isConstF z.1 && !Fz.isZ (headF z.1)) = true at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  change evLF (normX y.2 (smul2F (Fz.inv (headF z.1)) (mulXk y.1 z.2))) u x = _
  rw [evLF_normX hx, evF2_smul2F, evF2_mulXk, Fz.val_inv h.2]
  unfold evLF
  rw [isConstF_sound z.1 h.1]
  have hp : x ^ z.2 ≠ 0 := pow_ne_zero _ hx
  rw [div_div_eq_mul_div]
  field_simp

theorem evLF_hornerLF (X : LF) :
    ∀ L : List LF, evLF (hornerLF L X) u x = horner (L.map fun y => evLF y u x) (evLF X u x)
  | [] => by simp [hornerLF, evLF, evF2_nil, horner]
  | a :: L => by
      change evLF (addLF a (mulLF X (hornerLF L X))) u x = _
      rw [evLF_addLF hx, evLF_mulLF hx, evLF_hornerLF X L]; rfl

theorem evLF_hornerDLF (X : LF) :
    ∀ L : List LF, evLF (hornerDLF L X) u x = hornerD (L.map fun y => evLF y u x) (evLF X u x)
  | [] => by simp [hornerDLF, evLF, evF2_nil, hornerD]
  | a :: L => by
      change evLF (addLF (hornerLF L X) (mulLF X (hornerDLF L X))) u x = _
      rw [evLF_addLF hx, evLF_mulLF hx, evLF_hornerDLF X L, evLF_hornerLF hx]; rfl

theorem map_rowsLF (rows : List (List ℚ)) (V : LF) :
    (rowsLF rows V).map (fun y => evLF y u x) =
      rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (evLF V u x) := by
  unfold rowsLF
  rw [mapL_eq, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [evLF_hornerLF hx, mapL_eq, List.map_map]
  congr 1
  congr 1
  funext a
  simp only [Function.comp_apply, evLF_constLF, Fz.val_ofQ]

omit hx in
theorem evLF_normLF (y : LF) : evLF (normLF y) u x = evLF y u x := by
  unfold normLF evLF; rw [evF2_commonF, evF2_trim2]

end Laurent

theorem lookupLF_sound (u x : ℝ) :
    ∀ (env : List LF) (i : ℕ), evLF (lookupLF env i) u x = lookupR (env.map fun y => evLF y u x) i
  | [], i => by cases i <;> simp [lookupLF, lookupR, evLF, evF2_nil]
  | y :: env, 0 => rfl
  | y :: env, n + 1 => lookupLF_sound u x env n

/-- **Soundness of `toPolyF`** (where `x ≠ 0`). -/
theorem _root_.RevealingRR.CertCheck.Ex.toPolyF_sound {u x : ℝ} (hx : x ≠ 0) :
    ∀ (e : Ex) (env : List LF), (e.toPolyF env).2 = true →
      evLF (e.toPolyF env).1 u x = e.eval (env.map fun y => evLF y u x)
  | .var i, env, _ => lookupLF_sound u x env i
  | .nat n, env, _ => by
      change evLF (constLF (Fz.ofNat n)) u x = _
      rw [evLF_constLF, Fz.val_ofNat]; rfl
  | .zero, _, _ => by simp [Ex.toPolyF, evLF, evF2_nil, Ex.eval]
  | .one, env, _ => by
      change evLF (constLF Fz.one) u x = _
      rw [evLF_constLF, Fz.val_one]; rfl
  | .rat q, env, _ => by
      change evLF (constLF (Fz.ofQ q)) u x = _
      rw [evLF_constLF, Fz.val_ofQ]; rfl
  | .add a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (addLF (a.toPolyF env).1 (b.toPolyF env).1) u x = _
      rw [evLF_addLF hx, Ex.toPolyF_sound hx a env h.1, Ex.toPolyF_sound hx b env h.2]
      rfl
  | .sub a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (addLF (a.toPolyF env).1 (negLF (b.toPolyF env).1)) u x = _
      rw [evLF_addLF hx, evLF_negLF, Ex.toPolyF_sound hx a env h.1,
        Ex.toPolyF_sound hx b env h.2]
      change _ = _ - _; ring
  | .mul a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (mulLF (a.toPolyF env).1 (b.toPolyF env).1) u x = _
      rw [evLF_mulLF hx, Ex.toPolyF_sound hx a env h.1, Ex.toPolyF_sound hx b env h.2]
      rfl
  | .div a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2 &&
        (divLF (a.toPolyF env).1 (b.toPolyF env).1).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (divLF (a.toPolyF env).1 (b.toPolyF env).1).1 u x = _
      rw [evLF_divLF hx _ _ h.2, Ex.toPolyF_sound hx a env h.1.1,
        Ex.toPolyF_sound hx b env h.1.2]
      rfl
  | .neg a, env, h => by
      change (a.toPolyF env).2 = true at h
      change evLF (negLF (a.toPolyF env).1) u x = _
      rw [evLF_negLF, Ex.toPolyF_sound hx a env h]
      rfl
  | .pow a n, env, h => by
      change (a.toPolyF env).2 = true at h
      change evLF (powLF (a.toPolyF env).1 n) u x = _
      rw [evLF_powLF hx, Ex.toPolyF_sound hx a env h]; rfl
  | .hz rows a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (hornerLF (rowsLF rows (b.toPolyF env).1) (a.toPolyF env).1) u x = _
      rw [evLF_hornerLF hx, map_rowsLF hx, Ex.toPolyF_sound hx a env h.1,
        Ex.toPolyF_sound hx b env h.2]
      rfl
  | .hzD rows a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (hornerDLF (rowsLF rows (b.toPolyF env).1) (a.toPolyF env).1) u x = _
      rw [evLF_hornerDLF hx, map_rowsLF hx, Ex.toPolyF_sound hx a env h.1,
        Ex.toPolyF_sound hx b env h.2]
      rfl
  | .lett a b, env, h => by
      change ((a.toPolyF env).2 && (b.toPolyF (normLF (a.toPolyF env).1 :: env)).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLF (b.toPolyF (normLF (a.toPolyF env).1 :: env)).1 u x = _
      rw [Ex.toPolyF_sound hx b _ h.2, List.map_cons, evLF_normLF,
        Ex.toPolyF_sound hx a env h.1]
      rfl
  | .abs _, _, h => by simp [Ex.toPolyF] at h

/-! ## 6. Soundness: the final check -/

theorem divXk_sound (P : F2) (u x : ℝ) :
    ∀ k : ℕ, (divXk k P).2 = true → evF2 P u x = x ^ k * evF2 (divXk k P).1 u x
  | 0, _ => by simp [divXk]
  | k + 1, h => by
      change ((divXk k P).2 && headsZ (divXk k P).1) = true at h
      simp only [Bool.and_eq_true] at h
      change _ = _ * evF2 (dropH (divXk k P).1) u x
      rw [divXk_sound P u x k h.1, headsZ_sound _ h.2, pow_succ]; ring

theorem evF1_compRowF (σ0 σ1 : Fz) (v : ℝ) :
    ∀ r : F1, evF1 (compRowF σ0 σ1 r) v = evF1 r (σ0.val + σ1.val * v)
  | [] => rfl
  | a :: r => by
      change evF1 (add1F [a] (mul1F [σ0, σ1] (compRowF σ0 σ1 r))) v = _
      rw [evF1_add1F, evF1_mul1F, evF1_compRowF σ0 σ1 v r]
      simp only [evF1, evL, horner, List.map_cons, List.map_nil]
      ring

theorem evF2_compSF (σ0 σ1 : Fz) (u v : ℝ) :
    ∀ Q : F2, evF2 (compSF σ0 σ1 Q) u v = evF2 Q u (σ0.val + σ1.val * v)
  | [] => rfl
  | r :: Q => by
      change evF1 (compRowF σ0 σ1 r) v + u * evF2 (compSF σ0 σ1 Q) u v = _
      rw [evF1_compRowF, evF2_compSF σ0 σ1 u v Q]; rfl

/-- Chebyshev value of a row. -/
noncomputable def chebRowF (v : ℝ) (r : F1) : ℝ := chebS Fz.val r 0 v

theorem chebRowF_cheb1F (r : F1) (v : ℝ) : chebRowF v (cheb1F r) = evF1 r v :=
  chebS_chebOf _ Fz.add Fz.half Fz.zero Fz.val_add Fz.val_half Fz.val_zero v r

theorem chebRowF_add1F (v : ℝ) (A B : F1) :
    chebRowF v (add1F A B) = chebRowF v A + chebRowF v B :=
  chebS_addL _ Fz.add Fz.val_add v A B 0

theorem chebRowF_half (v : ℝ) (A : F1) : chebRowF v (mapL Fz.half A) = 1 / 2 * chebRowF v A :=
  chebS_mapL _ Fz.half (1 / 2) Fz.val_half v A 0

theorem abs_chebS_le_F {x : ℝ} (hx : |x| ≤ 1) :
    ∀ (A : F1) (k : ℕ), |chebS Fz.val A k x| ≤ (absSum1 A).val
  | [], k => by simp [chebS, absSum1, Fz.val_zero]
  | a :: A, k => by
      rw [chebS_cons]
      change _ ≤ (Fz.add (Fz.fabs a) (absSum1 A)).val
      rw [Fz.val_add, Fz.val_fabs]
      have h1 : |a.val * chebT k x| ≤ |a.val| := by
        rw [abs_mul]
        calc |a.val| * |chebT k x| ≤ |a.val| * 1 :=
              mul_le_mul_of_nonneg_left (abs_chebT_le hx k) (abs_nonneg _)
          _ = |a.val| := mul_one _
      exact (abs_add_le _ _).trans (add_le_add h1 (abs_chebS_le_F hx A (k + 1)))

theorem abs_chebS2_le {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ∀ (P : F2) (k : ℕ), |chebS (chebRowF v) P k u| ≤ (absSumF P).val
  | [], k => by simp [chebS, absSumF, Fz.val_zero]
  | r :: P, k => by
      rw [chebS_cons]
      change _ ≤ (Fz.add (absSum1 r) (absSumF P)).val
      rw [Fz.val_add]
      have h0 := abs_chebS_le_F hv r 0
      have h1 : |chebRowF v r * chebT k u| ≤ (absSum1 r).val := by
        rw [abs_mul]
        calc |chebRowF v r| * |chebT k u| ≤ (absSum1 r).val * 1 :=
              mul_le_mul h0 (abs_chebT_le hu k) (abs_nonneg _) ((abs_nonneg _).trans h0)
          _ = _ := mul_one _
      exact (abs_add_le _ _).trans (add_le_add h1 (abs_chebS2_le hu hv P (k + 1)))

/-- **The Chebyshev bound**: `|P(u, v)| ≤ Σ |cⱼₖ|` on `[−1, 1]²`. -/
theorem abs_evF2_le (P : F2) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    |evF2 P u v| ≤ (absSumF (cheb2F P)).val := by
  have h1 : evF2 P u v = evL (chebRowF v) (mapL cheb1F P) u := by
    unfold evF2 evL
    rw [mapL_eq, List.map_map]
    congr 1
    congr 1
    funext r
    simp only [Function.comp_apply, chebRowF_cheb1F]
  have h2 : chebS (chebRowF v) (cheb2F P) 0 u = evL (chebRowF v) (mapL cheb1F P) u :=
    chebS_chebOf (chebRowF v) add1F (mapL Fz.half) [] (chebRowF_add1F v) (chebRowF_half v) rfl u _
  rw [h1, ← h2]
  exact abs_chebS2_le hu hv _ 0

/-- **Soundness of the Chebyshev sum**: `|e| ≤ S |s|^k` at `s = σ₀ + σ₁ v ≠ 0`. -/
theorem chebSumF_sound {σ0 σ1 : ℚ} {k : ℕ} {e : Ex} {env : List LF}
    (h : (chebSumF σ0 σ1 k e env).2 = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    |e.eval (env.map fun y => evLF y u ((σ0 : ℝ) + σ1 * v))| ≤
      (chebSumF σ0 σ1 k e env).1.val * |(σ0 : ℝ) + σ1 * v| ^ k := by
  set s : ℝ := (σ0 : ℝ) + σ1 * v with hsdef
  change ((e.toPolyF env).2 && (divXk (Nat.add (e.toPolyF env).1.2 k) (e.toPolyF env).1.1).2)
    = true at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have he := Ex.toPolyF_sound (u := u) hs e env h1
  have hG := divXk_sound (e.toPolyF env).1.1 u s _ h2
  set Q := (divXk (Nat.add (e.toPolyF env).1.2 k) (e.toPolyF env).1.1).1
  have hval : e.eval (env.map fun y => evLF y u s) = s ^ k * evF2 Q u s := by
    rw [← he]
    unfold evLF
    rw [hG, show Nat.add (e.toPolyF env).1.2 k = (e.toPolyF env).1.2 + k from rfl, pow_add]
    have : s ^ (e.toPolyF env).1.2 ≠ 0 := pow_ne_zero _ hs
    field_simp
  have hQ : evF2 Q u s = evF2 (compSF (Fz.ofQ σ0) (Fz.ofQ σ1) (trim2 Q)) u v := by
    rw [evF2_compSF, Fz.val_ofQ, Fz.val_ofQ, evF2_trim2]
  have hB := abs_evF2_le (compSF (Fz.ofQ σ0) (Fz.ofQ σ1) (trim2 Q)) hu hv
  rw [← hQ] at hB
  change |e.eval (env.map fun y => evLF y u s)| ≤
    (absSumF (cheb2F (compSF (Fz.ofQ σ0) (Fz.ofQ σ1) (trim2 Q)))).val * |s| ^ k
  rw [hval, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hB (by positivity)

/-- **Soundness of the kernel test**: on `(u, v) ∈ [−1, 1]²` with `s = σ₀ + σ₁ v ≠ 0`,
`e(env(u, s))² ≤ (b_num/b_den) s^{2k}`. -/
theorem resChkF_sound {σ0 σ1 : ℚ} {k : ℕ} {e : Ex} {env : List LF} {bnum bden : ℕ}
    (h : resChkF σ0 σ1 k e env bnum bden = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    e.eval (env.map fun y => evLF y u ((σ0 : ℝ) + σ1 * v)) ^ 2 ≤
      (bnum : ℝ) / bden * ((σ0 : ℝ) + σ1 * v) ^ (2 * k) := by
  unfold resChkF at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Ball.nmul, Ball.nsub, Nat.succ_eq_add_one] at h
  obtain ⟨⟨hf, hb⟩, hle⟩ := h
  set S := (chebSumF σ0 σ1 k e env).1 with hS
  set s : ℝ := (σ0 : ℝ) + σ1 * v
  have hmain := chebSumF_sound hf hu hv hs
  rw [← hS] at hmain
  set T : ℕ := S.p - S.n
  have hsk : 0 < |s| ^ k := pow_pos (abs_pos.mpr hs) k
  have hS0 : 0 ≤ S.val := by
    have := (abs_nonneg _).trans hmain
    exact nonneg_of_mul_nonneg_left this hsk
  have hST : S.val ≤ (T : ℝ) / ((S.e : ℝ) + 1) := by
    unfold Fz.val
    apply div_le_div_of_nonneg_right _ (by positivity)
    have : (S.p : ℝ) - S.n ≤ ((S.p - S.n : ℕ) : ℝ) := by
      rcases le_total S.n S.p with h' | h'
      · rw [Nat.cast_sub h']
      · rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
        linarith [(Nat.cast_le (α := ℝ)).2 h']
    exact this
  have hb' : (0 : ℝ) < bden := by exact_mod_cast hb
  have he1 : (0 : ℝ) < (S.e : ℝ) + 1 := by positivity
  have hTb : ((T : ℝ) / ((S.e : ℝ) + 1)) ^ 2 ≤ (bnum : ℝ) / bden := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hb']
    have : ((T * T * bden : ℕ) : ℝ) ≤ ((bnum * ((S.e + 1) * (S.e + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hle
    push_cast at this
    nlinarith [this]
  have h2 : |e.eval (env.map fun y => evLF y u s)| ^ 2 ≤ (S.val * |s| ^ k) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) hmain 2
  rw [sq_abs] at h2
  calc e.eval (env.map fun y => evLF y u s) ^ 2 ≤ (S.val * |s| ^ k) ^ 2 := h2
    _ = S.val ^ 2 * s ^ (2 * k) := by
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]
    _ ≤ ((T : ℝ) / ((S.e : ℝ) + 1)) ^ 2 * s ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hST 2)
        rw [pow_mul]; positivity
    _ ≤ (bnum : ℝ) / bden * s ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_right hTb
        rw [pow_mul]; positivity

end RevealingRR.CertCheck.PolyZ
