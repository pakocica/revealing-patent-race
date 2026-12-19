import RevealingRR.CertCheckPoly

/-!
# CertCheckPolyD: exact Laurent polynomials in a chart variable (chart tubes)

On the chart tubes (`TubeMain.sChart`, `N7bTubeInterface.centerChart`, `centerFixedP`) the box
variable `v` is affine in `s = 1/(1 + ρ)`, so `ρ = (1 − s)/s` is not a polynomial in `(u, v)`. Here
values are fractions `P / D^j` with a fixed affine denominator `D(v) = d₀ + d₁ v` (`= s`),
normalised by exact division by `D` whenever possible (`normD`). The residual `hᵢ` of a chart tube
is then `Gᵢ / D^{jᵢ}`; the kernel divides `Gᵢ` exactly by `D^{jᵢ + k}` (zero remainders checked) and
bounds the quotient by its Chebyshev coefficients, which gives `Σᵢ hᵢ² ≤ θ₀_z² s^{2k}`
(`resCheckD_sound`).

* `divRow`, `divP2`: division by `d₀ + d₁ v` (`d₁ ≠ 0`) with remainder;
* `normD`, `addLP`, `mulLP`, `divLP`, …: the Laurent operations, `evLP` their value;
* `Ex.toPolyD`, `Ex.toPolyD_sound`: an `Ex` as a Laurent polynomial (divisions by values whose
  numerator is a constant, checked on the computed polynomial);
* `resCheckD`, `resCheckD_sound`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.Poly

open RevealingRR.Tube RevealingRR.CertCheck

/-! ## 1. Division by `d₀ + d₁ v` -/

/-- Quotient and remainder of a row (a `v`-polynomial) by `d₀ + d₁ v`. -/
def divRow (d0 d1 : ℚ) (r : P1) : P1 × ℚ :=
  List.rec (motive := fun _ => P1 × ℚ) ([], 0)
    (fun a _ ih => ((ih.2 / d1) :: ih.1, a - d0 * (ih.2 / d1))) r

theorem divRow_sound {d0 d1 : ℚ} (hd : d1 ≠ 0) (v : ℝ) :
    ∀ r : P1, ev1 r v = ((d0 : ℝ) + d1 * v) * ev1 (divRow d0 d1 r).1 v + (divRow d0 d1 r).2
  | [] => by simp [divRow, ev1, evL, horner]
  | a :: A => by
      have ih := divRow_sound (d0 := d0) hd v A
      change ev1 (a :: A) v =
        ((d0 : ℝ) + d1 * v) * ev1 (((divRow d0 d1 A).2 / d1) :: (divRow d0 d1 A).1) v +
          ((a - d0 * ((divRow d0 d1 A).2 / d1) : ℚ) : ℝ)
      have hd' : (d1 : ℝ) ≠ 0 := by exact_mod_cast hd
      rw [show ev1 (a :: A) v = (a : ℝ) + v * ev1 A v from rfl, ih,
        show ev1 (((divRow d0 d1 A).2 / d1) :: (divRow d0 d1 A).1) v =
          (((divRow d0 d1 A).2 / d1 : ℚ) : ℝ) + v * ev1 (divRow d0 d1 A).1 v from rfl]
      push_cast
      field_simp
      ring

/-- Row-wise division of a bivariate polynomial by `d₀ + d₁ v`; `true` iff every remainder
is `0`. -/
def divP2 (d0 d1 : ℚ) (P : P2) : P2 × Bool :=
  List.rec (motive := fun _ => P2 × Bool) ([], true)
    (fun r _ ih => ((divRow d0 d1 r).1 :: ih.1, decide ((divRow d0 d1 r).2 = 0) && ih.2)) P

theorem divP2_sound {d0 d1 : ℚ} (hd : d1 ≠ 0) (u v : ℝ) :
    ∀ P : P2, (divP2 d0 d1 P).2 = true →
      ev2 P u v = ((d0 : ℝ) + d1 * v) * ev2 (divP2 d0 d1 P).1 u v
  | [], _ => by simp [divP2, ev2, evL, horner]
  | r :: P, h => by
      change (decide ((divRow d0 d1 r).2 = 0) && (divP2 d0 d1 P).2) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      have ih := divP2_sound hd u v P h.2
      change ev1 r v + u * ev2 P u v =
        ((d0 : ℝ) + d1 * v) * (ev1 (divRow d0 d1 r).1 v + u * ev2 (divP2 d0 d1 P).1 u v)
      rw [divRow_sound hd v r, h.1, ih]
      push_cast
      ring

/-! ## 2. Laurent polynomials `P / D^j` -/

/-- `P / D^j`. -/
abbrev LP := P2 × ℕ

/-- `D` as a polynomial. -/
def Dpoly (d0 d1 : ℚ) : P2 := [[d0, d1]]

/-- Its value. -/
noncomputable def Dval (d0 d1 : ℚ) (v : ℝ) : ℝ := (d0 : ℝ) + d1 * v

/-- The value of a Laurent polynomial. -/
noncomputable def evLP (d0 d1 : ℚ) (x : LP) (u v : ℝ) : ℝ := ev2 x.1 u v / Dval d0 d1 v ^ x.2

theorem ev2_Dpoly (d0 d1 : ℚ) (u v : ℝ) : ev2 (Dpoly d0 d1) u v = Dval d0 d1 v := by
  simp [Dpoly, Dval, ev2, ev1, evL, horner]; ring

/-- `P · D^k`. -/
def mulDpow (d0 d1 : ℚ) (P : P2) (k : ℕ) : P2 :=
  Nat.rec (motive := fun _ => P2) P (fun _ acc => mul2 acc (Dpoly d0 d1)) k

theorem ev2_mulDpow (d0 d1 : ℚ) (P : P2) (u v : ℝ) :
    ∀ k : ℕ, ev2 (mulDpow d0 d1 P k) u v = ev2 P u v * Dval d0 d1 v ^ k
  | 0 => by simp [mulDpow]
  | k + 1 => by
      change ev2 (mul2 (mulDpow d0 d1 P k) (Dpoly d0 d1)) u v = _
      rw [ev2_mul2, ev2_mulDpow d0 d1 P u v k, ev2_Dpoly, pow_succ]; ring

/-- Normalisation: divide by `D` while exact (at most `j` times). -/
def normD (d0 d1 : ℚ) (j : ℕ) : P2 → LP :=
  Nat.rec (motive := fun _ => P2 → LP) (fun P => (P, 0))
    (fun n ih P => bif (divP2 d0 d1 P).2 then ih (divP2 d0 d1 P).1 else (P, n + 1)) j

theorem evLP_normD {d0 d1 : ℚ} (hd : d1 ≠ 0) {u v : ℝ} (hD : Dval d0 d1 v ≠ 0) :
    ∀ (j : ℕ) (P : P2), evLP d0 d1 (normD d0 d1 j P) u v = ev2 P u v / Dval d0 d1 v ^ j
  | 0, P => rfl
  | n + 1, P => by
      change evLP d0 d1 (bif (divP2 d0 d1 P).2 then normD d0 d1 n (divP2 d0 d1 P).1
        else (P, n + 1)) u v = _
      cases h : (divP2 d0 d1 P).2 with
      | false => rfl
      | true =>
          simp only [Bool.cond_true]
          rw [evLP_normD hd hD n, divP2_sound hd u v P h, pow_succ]
          change _ = Dval d0 d1 v * _ / _
          field_simp

/-- The constant `c`. -/
def constLP (c : ℚ) : LP := (const2 c, 0)

/-- Sum (common denominator `D^{max}`, then normalised). -/
def addLP (d0 d1 : ℚ) (x y : LP) : LP :=
  normD d0 d1 (max x.2 y.2)
    (add2 (mulDpow d0 d1 x.1 (max x.2 y.2 - x.2)) (mulDpow d0 d1 y.1 (max x.2 y.2 - y.2)))

/-- Product (normalised). -/
def mulLP (d0 d1 : ℚ) (x y : LP) : LP := normD d0 d1 (Nat.add x.2 y.2) (mul2 x.1 y.1)

/-- Scalar multiple. -/
def smulLP (c : ℚ) (x : LP) : LP := (smul2 c x.1, x.2)

/-- Power. -/
def powLP (d0 d1 : ℚ) (x : LP) (n : ℕ) : LP :=
  Nat.rec (motive := fun _ => LP) (constLP 1) (fun _ acc => mulLP d0 d1 acc x) n

/-- All coefficients of a row vanish. -/
def allZero1 (r : P1) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ ih => decide (a = 0) && ih) r

/-- All coefficients vanish. -/
def allZero2 (P : P2) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun r _ ih => allZero1 r && ih) P

/-- `P` is a constant (every coefficient but the first vanishes). -/
def isConstP (P : P2) : Bool :=
  List.casesOn (motive := fun _ => Bool) P true
    (fun r rest => List.casesOn (motive := fun _ => Bool) r (allZero2 rest)
      (fun _ rt => allZero1 rt && allZero2 rest))

/-- The constant coefficient. -/
def headC (P : P2) : ℚ :=
  List.casesOn (motive := fun _ => ℚ) P 0
    (fun r _ => List.casesOn (motive := fun _ => ℚ) r 0 (fun a _ => a))

/-- Quotient by a value whose numerator is constant (`c / D^j`), with the flag. -/
def divLP (d0 d1 : ℚ) (x y : LP) : LP × Bool :=
  (normD d0 d1 x.2 (smul2 (headC y.1)⁻¹ (mulDpow d0 d1 x.1 y.2)), isConstP y.1)

/-- Horner evaluation at a Laurent polynomial. -/
def hornerLP (d0 d1 : ℚ) (L : List LP) (X : LP) : LP :=
  List.rec (motive := fun _ => LP) ([], 0) (fun a _ acc => addLP d0 d1 a (mulLP d0 d1 X acc)) L

/-- Its formal derivative. -/
def hornerDLP (d0 d1 : ℚ) (L : List LP) (X : LP) : LP :=
  List.rec (motive := fun _ => LP) ([], 0)
    (fun _ as acc => addLP d0 d1 (hornerLP d0 d1 as X) (mulLP d0 d1 X acc)) L

/-- The rows evaluated at `V`. -/
def rowsLP (d0 d1 : ℚ) (rows : List (List ℚ)) (V : LP) : List LP :=
  mapL (fun r => hornerLP d0 d1 (mapL constLP r) V) rows

/-! ### Soundness of the Laurent operations -/

section Sound

variable {d0 d1 : ℚ} (hd : d1 ≠ 0) {u v : ℝ} (hD : Dval d0 d1 v ≠ 0)
include hd hD

theorem evLP_addLP (x y : LP) :
    evLP d0 d1 (addLP d0 d1 x y) u v = evLP d0 d1 x u v + evLP d0 d1 y u v := by
  unfold addLP
  rw [evLP_normD hd hD, ev2_add2, ev2_mulDpow, ev2_mulDpow]
  unfold evLP
  have h1 : x.2 ≤ max x.2 y.2 := le_max_left _ _
  have h2 : y.2 ≤ max x.2 y.2 := le_max_right _ _
  have e1 : Dval d0 d1 v ^ max x.2 y.2 =
      Dval d0 d1 v ^ (max x.2 y.2 - x.2) * Dval d0 d1 v ^ x.2 := by
    rw [← pow_add, Nat.sub_add_cancel h1]
  have e2 : Dval d0 d1 v ^ max x.2 y.2 =
      Dval d0 d1 v ^ (max x.2 y.2 - y.2) * Dval d0 d1 v ^ y.2 := by
    rw [← pow_add, Nat.sub_add_cancel h2]
  have hp1 : Dval d0 d1 v ^ (max x.2 y.2 - x.2) ≠ 0 := pow_ne_zero _ hD
  have hp2 : Dval d0 d1 v ^ (max x.2 y.2 - y.2) ≠ 0 := pow_ne_zero _ hD
  have hq1 : Dval d0 d1 v ^ x.2 ≠ 0 := pow_ne_zero _ hD
  have hq2 : Dval d0 d1 v ^ y.2 ≠ 0 := pow_ne_zero _ hD
  rw [add_div]
  congr 1
  · rw [e1]; field_simp
  · rw [e2]; field_simp

theorem evLP_mulLP (x y : LP) :
    evLP d0 d1 (mulLP d0 d1 x y) u v = evLP d0 d1 x u v * evLP d0 d1 y u v := by
  unfold mulLP
  rw [evLP_normD hd hD, ev2_mul2]
  unfold evLP
  rw [show Nat.add x.2 y.2 = x.2 + y.2 from rfl, pow_add]
  field_simp

omit hd hD in
theorem evLP_smulLP (c : ℚ) (x : LP) : evLP d0 d1 (smulLP c x) u v = c * evLP d0 d1 x u v := by
  unfold smulLP evLP; rw [ev2_smul2]; ring

omit hd hD in
theorem evLP_constLP (c : ℚ) : evLP d0 d1 (constLP c) u v = c := by
  unfold constLP evLP; rw [ev2_const2]; simp

theorem evLP_powLP (x : LP) : ∀ n : ℕ, evLP d0 d1 (powLP d0 d1 x n) u v = evLP d0 d1 x u v ^ n
  | 0 => by rw [_root_.pow_zero]; exact (evLP_constLP 1).trans (by simp)
  | n + 1 => by
      change evLP d0 d1 (mulLP d0 d1 (powLP d0 d1 x n) x) u v = _
      rw [evLP_mulLP hd hD, evLP_powLP x n, pow_succ]

omit hd hD in
theorem allZero1_sound : ∀ r : P1, allZero1 r = true → ev1 r v = 0
  | [], _ => rfl
  | a :: r, h => by
      change (decide (a = 0) && allZero1 r) = true at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      change (a : ℝ) + v * ev1 r v = 0
      rw [h.1, allZero1_sound r h.2]; simp

omit hd hD in
theorem allZero2_sound : ∀ P : P2, allZero2 P = true → ev2 P u v = 0
  | [], _ => rfl
  | r :: P, h => by
      change (allZero1 r && allZero2 P) = true at h
      simp only [Bool.and_eq_true] at h
      change ev1 r v + u * ev2 P u v = 0
      rw [allZero1_sound r h.1, allZero2_sound P h.2]; simp

omit hd hD in
theorem isConstP_sound (P : P2) (h : isConstP P = true) : ev2 P u v = headC P := by
  match P, h with
  | [], _ => simp [headC, ev2_nil]
  | [] :: rest, h =>
      change allZero2 rest = true at h
      change ev1 [] v + u * ev2 rest u v = ((0 : ℚ) : ℝ)
      rw [allZero2_sound rest h]; simp [ev1, evL, horner]
  | (a :: rt) :: rest, h =>
      change (allZero1 rt && allZero2 rest) = true at h
      simp only [Bool.and_eq_true] at h
      change ((a : ℝ) + v * ev1 rt v) + u * ev2 rest u v = (a : ℝ)
      rw [allZero1_sound rt h.1, allZero2_sound rest h.2]; ring

theorem evLP_divLP (x y : LP) (h : (divLP d0 d1 x y).2 = true) :
    evLP d0 d1 (divLP d0 d1 x y).1 u v = evLP d0 d1 x u v / evLP d0 d1 y u v := by
  change isConstP y.1 = true at h
  change evLP d0 d1 (normD d0 d1 x.2 (smul2 (headC y.1)⁻¹ (mulDpow d0 d1 x.1 y.2))) u v = _
  rw [evLP_normD hd hD, ev2_smul2, ev2_mulDpow]
  unfold evLP
  rw [isConstP_sound y.1 h]
  have hp : Dval d0 d1 v ^ y.2 ≠ 0 := pow_ne_zero _ hD
  have hq : Dval d0 d1 v ^ x.2 ≠ 0 := pow_ne_zero _ hD
  push_cast
  rw [div_div_eq_mul_div]
  field_simp

theorem evLP_hornerLP (X : LP) :
    ∀ L : List LP, evLP d0 d1 (hornerLP d0 d1 L X) u v =
      horner (L.map fun x => evLP d0 d1 x u v) (evLP d0 d1 X u v)
  | [] => by simp [hornerLP, evLP, ev2_nil, horner]
  | a :: L => by
      change evLP d0 d1 (addLP d0 d1 a (mulLP d0 d1 X (hornerLP d0 d1 L X))) u v = _
      rw [evLP_addLP hd hD, evLP_mulLP hd hD, evLP_hornerLP X L]; rfl

theorem evLP_hornerDLP (X : LP) :
    ∀ L : List LP, evLP d0 d1 (hornerDLP d0 d1 L X) u v =
      hornerD (L.map fun x => evLP d0 d1 x u v) (evLP d0 d1 X u v)
  | [] => by simp [hornerDLP, evLP, ev2_nil, hornerD]
  | a :: L => by
      change evLP d0 d1 (addLP d0 d1 (hornerLP d0 d1 L X) (mulLP d0 d1 X (hornerDLP d0 d1 L X)))
        u v = _
      rw [evLP_addLP hd hD, evLP_mulLP hd hD, evLP_hornerDLP X L, evLP_hornerLP hd hD]; rfl

theorem map_rowsLP (rows : List (List ℚ)) (V : LP) :
    (rowsLP d0 d1 rows V).map (fun x => evLP d0 d1 x u v) =
      rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (evLP d0 d1 V u v) := by
  unfold rowsLP
  rw [mapL_eq, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply]
  rw [evLP_hornerLP hd hD, mapL_eq, List.map_map]
  congr 1
  congr 1
  funext a
  simp only [Function.comp_apply, evLP_constLP]

end Sound

/-! ## 3. Expressions as Laurent polynomials -/

/-- Lookup (default `0`). -/
def lookupLP (env : List LP) (i : ℕ) : LP :=
  List.rec (motive := fun _ => ℕ → LP) (fun _ => ([], 0))
    (fun x _ ih j => Nat.casesOn (motive := fun _ => LP) j x (fun k => ih k)) env i

/-- **An expression as a Laurent polynomial in `D`**, with a flag (`false`: an `abs`, or a divisor
whose numerator is not constant). -/
noncomputable def _root_.RevealingRR.CertCheck.Ex.toPolyD (d0 d1 : ℚ) (e : Ex) :
    List LP → LP × Bool :=
  Ex.rec (motive := fun _ => List LP → LP × Bool)
    (fun i env => (lookupLP env i, true))
    (fun n _ => (constLP (n : ℚ), true))
    (fun _ => (([], 0), true))
    (fun _ => (constLP 1, true))
    (fun q _ => (constLP q, true))
    (fun _ _ fx fy env => (addLP d0 d1 (fx env).1 (fy env).1, (fx env).2 && (fy env).2))
    (fun _ _ fx fy env =>
      (addLP d0 d1 (fx env).1 (smulLP (-1) (fy env).1), (fx env).2 && (fy env).2))
    (fun _ _ fx fy env => (mulLP d0 d1 (fx env).1 (fy env).1, (fx env).2 && (fy env).2))
    (fun _ _ fx fy env => ((divLP d0 d1 (fx env).1 (fy env).1).1,
      (fx env).2 && (fy env).2 && (divLP d0 d1 (fx env).1 (fy env).1).2))
    (fun _ fx env => (smulLP (-1) (fx env).1, (fx env).2))
    (fun _ n fx env => (powLP d0 d1 (fx env).1 n, (fx env).2))
    (fun rows _ _ fu fv env =>
      (hornerLP d0 d1 (rowsLP d0 d1 rows (fv env).1) (fu env).1, (fu env).2 && (fv env).2))
    (fun rows _ _ fu fv env =>
      (hornerDLP d0 d1 (rowsLP d0 d1 rows (fv env).1) (fu env).1, (fu env).2 && (fv env).2))
    (fun _ _ fx fb env => ((fb ((fx env).1 :: env)).1, (fx env).2 && (fb ((fx env).1 :: env)).2))
    (fun _ _ _ => (([], 0), false))
    e

theorem lookupLP_sound (d0 d1 : ℚ) (u v : ℝ) :
    ∀ (env : List LP) (i : ℕ),
      evLP d0 d1 (lookupLP env i) u v = lookupR (env.map fun x => evLP d0 d1 x u v) i
  | [], i => by cases i <;> simp [lookupLP, lookupR, evLP, ev2_nil]
  | x :: env, 0 => rfl
  | x :: env, n + 1 => lookupLP_sound d0 d1 u v env n

/-- **Soundness of `toPolyD`** (where `D(v) ≠ 0`). -/
theorem _root_.RevealingRR.CertCheck.Ex.toPolyD_sound {d0 d1 : ℚ} (hd : d1 ≠ 0) {u v : ℝ}
    (hD : Dval d0 d1 v ≠ 0) :
    ∀ (e : Ex) (env : List LP), (e.toPolyD d0 d1 env).2 = true →
      evLP d0 d1 (e.toPolyD d0 d1 env).1 u v = e.eval (env.map fun x => evLP d0 d1 x u v)
  | .var i, env, _ => lookupLP_sound d0 d1 u v env i
  | .nat n, env, _ => by
      change evLP d0 d1 (constLP (n : ℚ)) u v = _
      rw [evLP_constLP]; simp [Ex.eval]
  | .zero, _, _ => by simp [Ex.toPolyD, evLP, ev2_nil, Ex.eval]
  | .one, env, _ => by
      change evLP d0 d1 (constLP 1) u v = _
      rw [evLP_constLP]; simp [Ex.eval]
  | .rat q, env, _ => by
      change evLP d0 d1 (constLP q) u v = _
      rw [evLP_constLP]; rfl
  | .add x y, env, h => by
      change ((x.toPolyD d0 d1 env).2 && (y.toPolyD d0 d1 env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (addLP d0 d1 (x.toPolyD d0 d1 env).1 (y.toPolyD d0 d1 env).1) u v = _
      rw [evLP_addLP hd hD, Ex.toPolyD_sound hd hD x env h.1, Ex.toPolyD_sound hd hD y env h.2]
      rfl
  | .sub x y, env, h => by
      change ((x.toPolyD d0 d1 env).2 && (y.toPolyD d0 d1 env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (addLP d0 d1 (x.toPolyD d0 d1 env).1
        (smulLP (-1) (y.toPolyD d0 d1 env).1)) u v = _
      rw [evLP_addLP hd hD, evLP_smulLP, Ex.toPolyD_sound hd hD x env h.1,
        Ex.toPolyD_sound hd hD y env h.2]
      change _ = _ - _; push_cast; ring
  | .mul x y, env, h => by
      change ((x.toPolyD d0 d1 env).2 && (y.toPolyD d0 d1 env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (mulLP d0 d1 (x.toPolyD d0 d1 env).1 (y.toPolyD d0 d1 env).1) u v = _
      rw [evLP_mulLP hd hD, Ex.toPolyD_sound hd hD x env h.1, Ex.toPolyD_sound hd hD y env h.2]
      rfl
  | .div x y, env, h => by
      change ((x.toPolyD d0 d1 env).2 && (y.toPolyD d0 d1 env).2 &&
        (divLP d0 d1 (x.toPolyD d0 d1 env).1 (y.toPolyD d0 d1 env).1).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (divLP d0 d1 (x.toPolyD d0 d1 env).1 (y.toPolyD d0 d1 env).1).1 u v = _
      rw [evLP_divLP hd hD _ _ h.2, Ex.toPolyD_sound hd hD x env h.1.1,
        Ex.toPolyD_sound hd hD y env h.1.2]
      rfl
  | .neg x, env, h => by
      change (x.toPolyD d0 d1 env).2 = true at h
      change evLP d0 d1 (smulLP (-1) (x.toPolyD d0 d1 env).1) u v = _
      rw [evLP_smulLP, Ex.toPolyD_sound hd hD x env h]
      change _ = -_; push_cast; ring
  | .pow x n, env, h => by
      change (x.toPolyD d0 d1 env).2 = true at h
      change evLP d0 d1 (powLP d0 d1 (x.toPolyD d0 d1 env).1 n) u v = _
      rw [evLP_powLP hd hD, Ex.toPolyD_sound hd hD x env h]; rfl
  | .hz rows a b, env, h => by
      change ((a.toPolyD d0 d1 env).2 && (b.toPolyD d0 d1 env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (hornerLP d0 d1 (rowsLP d0 d1 rows (b.toPolyD d0 d1 env).1)
        (a.toPolyD d0 d1 env).1) u v = _
      rw [evLP_hornerLP hd hD, map_rowsLP hd hD, Ex.toPolyD_sound hd hD a env h.1,
        Ex.toPolyD_sound hd hD b env h.2]
      rfl
  | .hzD rows a b, env, h => by
      change ((a.toPolyD d0 d1 env).2 && (b.toPolyD d0 d1 env).2) = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (hornerDLP d0 d1 (rowsLP d0 d1 rows (b.toPolyD d0 d1 env).1)
        (a.toPolyD d0 d1 env).1) u v = _
      rw [evLP_hornerDLP hd hD, map_rowsLP hd hD, Ex.toPolyD_sound hd hD a env h.1,
        Ex.toPolyD_sound hd hD b env h.2]
      rfl
  | .lett x b, env, h => by
      change ((x.toPolyD d0 d1 env).2 && (b.toPolyD d0 d1 ((x.toPolyD d0 d1 env).1 :: env)).2)
        = true at h
      simp only [Bool.and_eq_true] at h
      change evLP d0 d1 (b.toPolyD d0 d1 ((x.toPolyD d0 d1 env).1 :: env)).1 u v = _
      rw [Ex.toPolyD_sound hd hD b _ h.2, List.map_cons, Ex.toPolyD_sound hd hD x env h.1]
      rfl
  | .abs _, _, h => by simp [Ex.toPolyD] at h

/-! ## 4. The chart residual test -/

/-- `P / D^k` by `k` exact divisions, with the flag. -/
def divDk (d0 d1 : ℚ) (k : ℕ) (P : P2) : P2 × Bool :=
  Nat.rec (motive := fun _ => P2 × Bool) (P, true)
    (fun _ ih => ((divP2 d0 d1 ih.1).1, ih.2 && (divP2 d0 d1 ih.1).2)) k

theorem divDk_sound {d0 d1 : ℚ} (hd : d1 ≠ 0) (u v : ℝ) (P : P2) :
    ∀ k : ℕ, (divDk d0 d1 k P).2 = true →
      ev2 P u v = Dval d0 d1 v ^ k * ev2 (divDk d0 d1 k P).1 u v
  | 0, _ => by simp [divDk]
  | k + 1, h => by
      change ((divDk d0 d1 k P).2 && (divP2 d0 d1 (divDk d0 d1 k P).1).2) = true at h
      simp only [Bool.and_eq_true] at h
      change _ = _ * ev2 (divP2 d0 d1 (divDk d0 d1 k P).1).1 u v
      rw [divDk_sound hd u v P k h.1, divP2_sound hd u v _ h.2, pow_succ]
      unfold Dval; ring

/-- The quotient `Gᵢ / D^{jᵢ + k}` of an expression and its flag. -/
noncomputable def quotD (d0 d1 : ℚ) (k : ℕ) (e : Ex) (env : List LP) : P2 × Bool :=
  divDk d0 d1 (Nat.add (e.toPolyD d0 d1 env).1.2 k) (e.toPolyD d0 d1 env).1.1

/-- `Σᵢ (Σ |Chebyshev coefficients of Gᵢ / D^{jᵢ + k}|)²`. -/
noncomputable def resSumD (d0 d1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun e _ ih => sq2 (absSum2 (cheb2 (quotD d0 d1 k e env).1)) + ih) es

/-- All flags. -/
noncomputable def allOKD (d0 d1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun e _ ih => (e.toPolyD d0 d1 env).2 && (quotD d0 d1 k e env).2 && ih) es

/-- **The chart residual check** (kernel-evaluated). -/
noncomputable def resCheckD (d0 d1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) (θsq : ℚ) : Bool :=
  allOKD d0 d1 k es env && decide (resSumD d0 d1 k es env ≤ θsq)

theorem sqSum_le_D {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (env : List LP) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hD : Dval d0 d1 v ≠ 0) :
    ∀ es : List Ex, allOKD d0 d1 k es env = true →
      sqSum es (env.map fun x => evLP d0 d1 x u v) ≤
        (resSumD d0 d1 k es env : ℝ) * Dval d0 d1 v ^ (2 * k)
  | [], _ => by simp [sqSum, resSumD]
  | e :: es, h => by
      change ((e.toPolyD d0 d1 env).2 && (quotD d0 d1 k e env).2 && allOKD d0 d1 k es env) = true
        at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      change e.eval _ ^ 2 + sqSum es _ ≤
        ((sq2 (absSum2 (cheb2 (quotD d0 d1 k e env).1)) + resSumD d0 d1 k es env : ℚ) : ℝ) *
          Dval d0 d1 v ^ (2 * k)
      simp only [sq2]
      push_cast
      rw [add_mul]
      refine add_le_add ?_ (sqSum_le_D hd k env hu hv hD es h3)
      -- e = G / D^j, G = D^(j + k) Q, so e = D^k Q
      have hG := divDk_sound hd u v (e.toPolyD d0 d1 env).1.1 _ h2
      have he := Ex.toPolyD_sound (u := u) hd hD e env h1
      set Q := (quotD d0 d1 k e env).1
      have hQ := abs_ev2_le Q hu hv
      have hval : e.eval (env.map fun x => evLP d0 d1 x u v) = Dval d0 d1 v ^ k * ev2 Q u v := by
        rw [← he]
        unfold evLP
        rw [hG, show Nat.add (e.toPolyD d0 d1 env).1.2 k = (e.toPolyD d0 d1 env).1.2 + k from rfl,
          pow_add]
        have : Dval d0 d1 v ^ (e.toPolyD d0 d1 env).1.2 ≠ 0 := pow_ne_zero _ hD
        field_simp
        rfl
      have hDk : 0 ≤ Dval d0 d1 v ^ (2 * k) := by rw [pow_mul]; positivity
      have hsq : (Dval d0 d1 v ^ k * ev2 Q u v) ^ 2 = Dval d0 d1 v ^ (2 * k) * ev2 Q u v ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
      have hB : ev2 Q u v ^ 2 ≤ (absSum2 (cheb2 Q) : ℝ) * absSum2 (cheb2 Q) := by
        rw [← sq_abs, sq]; exact mul_le_mul hQ hQ (abs_nonneg _) ((abs_nonneg _).trans hQ)
      rw [hval]
      calc (Dval d0 d1 v ^ k * ev2 Q u v) ^ 2 = Dval d0 d1 v ^ (2 * k) * ev2 Q u v ^ 2 := hsq
        _ ≤ Dval d0 d1 v ^ (2 * k) * ((absSum2 (cheb2 Q) : ℝ) * absSum2 (cheb2 Q)) :=
          mul_le_mul_of_nonneg_left hB hDk
        _ = _ := by ring

/-- **Soundness of the chart residual check**: on `[−1, 1]²` with `D(v) ≠ 0`,
`Σᵢ eᵢ² ≤ θ² D(v)^{2k}`. -/
theorem resCheckD_sound {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (es : List Ex) (env : List LP)
    (θsq : ℚ) (h : resCheckD d0 d1 k es env θsq = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hD : Dval d0 d1 v ≠ 0) :
    sqSum es (env.map fun x => evLP d0 d1 x u v) ≤ (θsq : ℝ) * Dval d0 d1 v ^ (2 * k) := by
  unfold resCheckD at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine (sqSum_le_D hd k env hu hv hD es h.1).trans ?_
  have hDk : 0 ≤ Dval d0 d1 v ^ (2 * k) := by rw [pow_mul]; positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) hDk

/-! ## 5. The chart variable itself as second variable (`D = s`, cheap divisions)

With `(d₀, d₁) = (0, 1)` the second variable of the polynomials is `s` itself, `D = s`, and every
division by `D` is a shift (no growing denominators). Only at the end each quotient `Q(u, s)` is
composed with `s = σ₀ + σ₁ v` (`compS`) and bounded on `(u, v) ∈ [−1, 1]²`. -/

/-- A row `r(s)` composed with `s = σ₀ + σ₁ v` (Horner). -/
def compRow (σ0 σ1 : ℚ) (r : P1) : P1 :=
  List.rec (motive := fun _ => P1) [] (fun a _ acc => add1 [a] (mul1 [σ0, σ1] acc)) r

/-- `Q(u, s)` composed with `s = σ₀ + σ₁ v`. -/
def compS (σ0 σ1 : ℚ) (Q : P2) : P2 := mapL (compRow σ0 σ1) Q

theorem ev1_compRow (σ0 σ1 : ℚ) (v : ℝ) :
    ∀ r : P1, ev1 (compRow σ0 σ1 r) v = ev1 r ((σ0 : ℝ) + σ1 * v)
  | [] => rfl
  | a :: r => by
      change ev1 (add1 [a] (mul1 [σ0, σ1] (compRow σ0 σ1 r))) v = _
      rw [ev1_add1, ev1_mul1, ev1_compRow σ0 σ1 v r]
      simp only [ev1, evL, horner, List.map_cons, List.map_nil]
      ring

theorem ev2_compS (σ0 σ1 : ℚ) (u v : ℝ) :
    ∀ Q : P2, ev2 (compS σ0 σ1 Q) u v = ev2 Q u ((σ0 : ℝ) + σ1 * v)
  | [] => rfl
  | r :: Q => by
      change ev1 (compRow σ0 σ1 r) v + u * ev2 (compS σ0 σ1 Q) u v = _
      rw [ev1_compRow, ev2_compS σ0 σ1 u v Q]; rfl

/-- `Σᵢ (Σ |Chebyshev coefficients of (Gᵢ / s^{jᵢ + k})(u, σ₀ + σ₁ v)|)²`. -/
noncomputable def resSumS (σ0 σ1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) : ℚ :=
  List.rec (motive := fun _ => ℚ) 0
    (fun e _ ih => sq2 (absSum2 (cheb2 (compS σ0 σ1 (quotD 0 1 k e env).1))) + ih) es

/-- **The chart residual check in the variable `s`** (kernel-evaluated). -/
noncomputable def resCheckS (σ0 σ1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) (θsq : ℚ) : Bool :=
  allOKD 0 1 k es env && decide (resSumS σ0 σ1 k es env ≤ θsq)

theorem sqSum_le_S (σ0 σ1 : ℚ) (k : ℕ) (env : List LP) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    ∀ es : List Ex, allOKD 0 1 k es env = true →
      sqSum es (env.map fun x => evLP 0 1 x u ((σ0 : ℝ) + σ1 * v)) ≤
        (resSumS σ0 σ1 k es env : ℝ) * ((σ0 : ℝ) + σ1 * v) ^ (2 * k)
  | [], _ => by simp [sqSum, resSumS]
  | e :: es, h => by
      set s : ℝ := (σ0 : ℝ) + σ1 * v with hsdef
      have hD : Dval 0 1 s ≠ 0 := by unfold Dval; simpa using hs
      have hDs : Dval 0 1 s = s := by unfold Dval; simp
      change ((e.toPolyD 0 1 env).2 && (quotD 0 1 k e env).2 && allOKD 0 1 k es env) = true at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      change e.eval _ ^ 2 + sqSum es _ ≤
        ((sq2 (absSum2 (cheb2 (compS σ0 σ1 (quotD 0 1 k e env).1))) + resSumS σ0 σ1 k es env : ℚ) :
          ℝ) * s ^ (2 * k)
      simp only [sq2]
      push_cast
      rw [add_mul]
      refine add_le_add ?_ (sqSum_le_S σ0 σ1 k env hu hv hs es h3)
      have hG := divDk_sound (d0 := 0) one_ne_zero u s (e.toPolyD 0 1 env).1.1 _ h2
      have he := Ex.toPolyD_sound (u := u) one_ne_zero hD e env h1
      set Q := (quotD 0 1 k e env).1
      have hQ := abs_ev2_le (compS σ0 σ1 Q) hu hv
      rw [ev2_compS] at hQ
      have hval : e.eval (env.map fun x => evLP 0 1 x u s) = s ^ k * ev2 Q u s := by
        rw [← he]
        unfold evLP
        rw [hG, show Nat.add (e.toPolyD 0 1 env).1.2 k = (e.toPolyD 0 1 env).1.2 + k from rfl,
          pow_add, hDs]
        have : s ^ (e.toPolyD 0 1 env).1.2 ≠ 0 := pow_ne_zero _ hs
        field_simp
        rfl
      have hDk : 0 ≤ s ^ (2 * k) := by rw [pow_mul]; positivity
      have hsq : (s ^ k * ev2 Q u s) ^ 2 = s ^ (2 * k) * ev2 Q u s ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm k 2]
      have hB : ev2 Q u s ^ 2 ≤ (absSum2 (cheb2 (compS σ0 σ1 Q)) : ℝ) *
          absSum2 (cheb2 (compS σ0 σ1 Q)) := by
        rw [← sq_abs, sq]; exact mul_le_mul hQ hQ (abs_nonneg _) ((abs_nonneg _).trans hQ)
      rw [hval]
      calc (s ^ k * ev2 Q u s) ^ 2 = s ^ (2 * k) * ev2 Q u s ^ 2 := hsq
        _ ≤ s ^ (2 * k) * ((absSum2 (cheb2 (compS σ0 σ1 Q)) : ℝ) *
            absSum2 (cheb2 (compS σ0 σ1 Q))) := mul_le_mul_of_nonneg_left hB hDk
        _ = _ := by ring

/-- **Soundness of `resCheckS`**: on `(u, v) ∈ [−1, 1]²` with `s = σ₀ + σ₁ v ≠ 0`,
`Σᵢ eᵢ(env(u, s))² ≤ θ² s^{2k}`. -/
theorem resCheckS_sound (σ0 σ1 : ℚ) (k : ℕ) (es : List Ex) (env : List LP) (θsq : ℚ)
    (h : resCheckS σ0 σ1 k es env θsq = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    sqSum es (env.map fun x => evLP 0 1 x u ((σ0 : ℝ) + σ1 * v)) ≤
      (θsq : ℝ) * ((σ0 : ℝ) + σ1 * v) ^ (2 * k) := by
  unfold resCheckS at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine (sqSum_le_S σ0 σ1 k env hu hv hs es h.1).trans ?_
  have hDk : 0 ≤ ((σ0 : ℝ) + σ1 * v) ^ (2 * k) := by rw [pow_mul]; positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) hDk

end RevealingRR.CertCheck.Poly
