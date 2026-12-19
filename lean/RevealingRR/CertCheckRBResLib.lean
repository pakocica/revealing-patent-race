import RevealingRR.CertCheckTubeSplit
import RevealingRR.RootBoxInterface

/-!
# CertCheckRBResLib: the pair residual of the root boxes, by exact bivariate polynomials

The fields `SN_pair_residual`,
`AN_pair_residual`, `AI_pair_residual` of `RootBox.Data_rootbox.Certificate`
(`RootBoxDataCert.lean`; the `residual` field of `RootBox.PairIneqsS`, `PairIneqsA`; Proposition 8
`nprop:alleq`, N1, N3, `nlem:singleCrossing`).

The field is `Σᵢ hwᵢ² ≤ θ₀w²` on the 5-variable box `ρ₁ ∈ J`, `h ∈ (0, h_max]`, `P₁ ∈ [q_lo, q_hi]`,
`π ∈ [π_lo, π_hi]`, `v ∈ [0, 1]`, a `10⁻⁸` bound on differences of `O(1)` terms divided by `h`.
It is reduced to bivariate exact polynomial sups:

* **identity (R1)** (`hwG_R1`, `field_simp; ring`, exact for `h ≠ 0`): with `p_k = v P_k`, `P₂ = P₁ + h π`,
  `ρ₂ = ρ₁ + h`, the clock-1 residual
  `r = F(ρ, Z_e, p) − Z_p F^p(ρ, Z_e, p)` (`resG`) and `φ = F^p(ρ, Z_e, p)`,
  `hwᵢ = P₂ (r₂ − r₁)ᵢ/h + π r₁ᵢ + P₁ (Z_p − Z_W)ᵢ(p₁, ρ₁) (φ₂ − φ₁)/h`;
* **mean value theorem** along the segment `(u, τ)₁ → (u, τ)₂` of the fitted square `[−1, 1]²`
  (`abs_ev2_sub_le`): `|P(u₂, τ₂) − P(u₁, τ₁)| ≤ |Δu| Σ|cheb ∂_u P| + |Δτ| Σ|cheb ∂_τ P|`, with the
  formal partial derivatives `dU`, `dV` (kernel-computable, by the recursors) and their `HasDerivAt`
  soundness (`hasDerivAt_ev2_line`); here `|Δu| ≤ (2/p_max) h |π|`, `Δτ = 2h/(ρ_b − ρ_a)`
  (`ddBound`);
* the generic assembly `pairResidual_of`: every sup is the exact sum of |Chebyshev coefficients|
  (`CertCheckPoly.abs_ev2_le`), a kernel computation (`resDD`, `phiDD`, `chebC`), and the
  final inequality `Σᵢ boundᵢ² ≤ θ₀w²` is rational.

`hwS_form`, `hwA_form` put `hwS`, `hwA` at the centre `ZeS`, `ZWS`, `ZwQS`, `ZwQS'` (resp. A) in
the form of `pairResidual_of`. The per-tube data and kernel checks are in `CertCheckRBResSN.lean`,
`CertCheckRBResAN.lean`, `CertCheckRBResAI.lean` (generated files).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.RBRes

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.CertCheck.TubeCert

/-! ## 1. Formal partial derivatives of bivariate polynomials -/

/-- The formal derivative of a univariate polynomial (Horner form, as `Tube.hornerD`):
`(a + x A)' = A + x A'`. -/
def d1 (A : P1) : P1 :=
  List.rec (motive := fun _ => P1) [] (fun _ as ih => add1 as (0 :: ih)) A

/-- The formal `u`-derivative (rows = powers of `u`): `(r + u Q)_u = Q + u Q_u`. -/
def dU (P : P2) : P2 :=
  List.rec (motive := fun _ => P2) [] (fun _ Q ih => add2 Q ([] :: ih)) P

/-- The formal `v`-derivative (row by row). -/
def dV (P : P2) : P2 := mapL d1 P

theorem d1_cons (a : ℚ) (A : P1) : d1 (a :: A) = add1 A (0 :: d1 A) := rfl

theorem dU_cons (r : P1) (P : P2) : dU (r :: P) = add2 P ([] :: dU P) := rfl

theorem dV_cons (r : P1) (P : P2) : dV (r :: P) = d1 r :: dV P := rfl

theorem ev1_cons (a : ℚ) (A : P1) (x : ℝ) : ev1 (a :: A) x = a + x * ev1 A x := rfl

theorem ev2_cons (r : P1) (P : P2) (u v : ℝ) : ev2 (r :: P) u v = ev1 r v + u * ev2 P u v := rfl

theorem hasDerivAt_ev1 (x : ℝ) : ∀ A : P1, HasDerivAt (fun y => ev1 A y) (ev1 (d1 A) x) x
  | [] => hasDerivAt_const x (0 : ℝ)
  | a :: A => by
      have h := (hasDerivAt_const x (a : ℝ)).add ((hasDerivAt_id x).mul (hasDerivAt_ev1 x A))
      refine h.congr_deriv ?_
      rw [d1_cons, ev1_add1, ev1_cons, Rat.cast_zero]
      simp

/-- **Derivative along a line**: `t ↦ P(u₀ + t a, v₀ + t b)` has derivative
`a ∂_u P + b ∂_v P`. -/
theorem hasDerivAt_ev2_line (u₀ a v₀ b t : ℝ) : ∀ P : P2,
    HasDerivAt (fun s => ev2 P (u₀ + s * a) (v₀ + s * b))
      (a * ev2 (dU P) (u₀ + t * a) (v₀ + t * b) + b * ev2 (dV P) (u₀ + t * a) (v₀ + t * b)) t
  | [] => (hasDerivAt_const t (0 : ℝ)).congr_deriv (by
      change (0 : ℝ) = a * 0 + b * 0
      ring)
  | r :: P => by
      have hu : HasDerivAt (fun s => u₀ + s * a) a t := by
        simpa using ((hasDerivAt_id t).mul_const a).const_add u₀
      have hv : HasDerivAt (fun s => v₀ + s * b) b t := by
        simpa using ((hasDerivAt_id t).mul_const b).const_add v₀
      have h1 : HasDerivAt (fun s => ev1 r (v₀ + s * b)) (ev1 (d1 r) (v₀ + t * b) * b) t :=
        (hasDerivAt_ev1 (v₀ + t * b) r).comp t hv
      have h2 := hu.mul (hasDerivAt_ev2_line u₀ a v₀ b t P)
      have h3 := h1.add h2
      refine h3.congr_deriv ?_
      rw [dU_cons, dV_cons, ev2_add2, ev2_cons, ev2_cons]
      change _ = a * (_ + (0 + _ * _)) + b * _
      ring

theorem abs_combo_le {x y c : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    |x + c * (y - x)| ≤ 1 := by
  rw [abs_le] at hx hy ⊢
  obtain ⟨hc0, hc1⟩ := hc
  constructor <;> nlinarith

/-- **The mean value bound** on `[−1, 1]²`:
`|P(u₂, v₂) − P(u₁, v₁)| ≤ |u₂ − u₁| Σ|cheb ∂_u P| + |v₂ − v₁| Σ|cheb ∂_v P|`. -/
theorem abs_ev2_sub_le (P : P2) {u₁ v₁ u₂ v₂ : ℝ} (hu₁ : |u₁| ≤ 1) (hv₁ : |v₁| ≤ 1)
    (hu₂ : |u₂| ≤ 1) (hv₂ : |v₂| ≤ 1) :
    |ev2 P u₂ v₂ - ev2 P u₁ v₁| ≤
      |u₂ - u₁| * (absSum2 (cheb2 (dU P)) : ℝ) + |v₂ - v₁| * (absSum2 (cheb2 (dV P)) : ℝ) := by
  set a := u₂ - u₁ with ha
  set b := v₂ - v₁ with hb
  let g : ℝ → ℝ := fun s => ev2 P (u₁ + s * a) (v₁ + s * b)
  let g' : ℝ → ℝ := fun s =>
    a * ev2 (dU P) (u₁ + s * a) (v₁ + s * b) + b * ev2 (dV P) (u₁ + s * a) (v₁ + s * b)
  have hd : ∀ s, HasDerivAt g (g' s) s := fun s => hasDerivAt_ev2_line u₁ a v₁ b s P
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => hd s)
  have h1 : g 1 = ev2 P u₂ v₂ := by
    change ev2 P (u₁ + 1 * a) (v₁ + 1 * b) = _
    rw [ha, hb]
    congr 1 <;> ring
  have h0 : g 0 = ev2 P u₁ v₁ := by
    change ev2 P (u₁ + 0 * a) (v₁ + 0 * b) = _
    simp
  have hcI : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hc
  have hcu : |u₁ + c * a| ≤ 1 := abs_combo_le hu₁ hu₂ hcI
  have hcv : |v₁ + c * b| ≤ 1 := abs_combo_le hv₁ hv₂ hcI
  have hdiff : ev2 P u₂ v₂ - ev2 P u₁ v₁ = g' c := by
    rw [hgc, ← h1, ← h0]; ring
  rw [hdiff]
  calc |g' c| ≤ |a| * |ev2 (dU P) (u₁ + c * a) (v₁ + c * b)| +
        |b| * |ev2 (dV P) (u₁ + c * a) (v₁ + c * b)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |a| * (absSum2 (cheb2 (dU P)) : ℝ) + |b| * (absSum2 (cheb2 (dV P)) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (abs_ev2_le _ hcu hcv) (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (abs_ev2_le _ hcu hcv) (abs_nonneg _))

/-- The Chebyshev sum is nonnegative (it bounds `|P(0, 0)|`). -/
theorem absSum2_cheb2_nonneg (P : P2) : (0 : ℝ) ≤ (absSum2 (cheb2 P) : ℝ) :=
  (abs_nonneg _).trans (abs_ev2_le P (u := 0) (v := 0) (by simp) (by simp))

/-! ## 2. The kernel checks -/

/-- `Σ |Chebyshev coefficients of P| ≤ b` (kernel-evaluated). -/
noncomputable def chebLe (P : P2) (b : ℚ) : Bool := decide (absSum2 (cheb2 P) ≤ b)

/-- **A residual component** `e`: exact polynomial, and the Chebyshev sums of it and of its two
partial derivatives below `bS`, `bU`, `bV` (one kernel declaration). -/
noncomputable def resDD (e : Ex) (env : List P2) (bS bU bV : ℚ) : Bool :=
  e.polyOK && (chebLe (e.toPoly env) bS && chebLe (dU (e.toPoly env)) bU &&
    chebLe (dV (e.toPoly env)) bV)

/-- **The belief field** `e`: the Chebyshev sums of its two partial derivatives. -/
noncomputable def phiDD (e : Ex) (env : List P2) (bU bV : ℚ) : Bool :=
  e.polyOK && (chebLe (dU (e.toPoly env)) bU && chebLe (dV (e.toPoly env)) bV)

/-- **A slope gap** `e`: its Chebyshev sum. -/
noncomputable def chebC (e : Ex) (env : List P2) (b : ℚ) : Bool :=
  e.polyOK && chebLe (e.toPoly env) b

theorem chebLe_sound {P : P2} {b : ℚ} (h : chebLe P b = true) :
    (absSum2 (cheb2 P) : ℝ) ≤ (b : ℝ) := by
  unfold chebLe at h
  exact_mod_cast of_decide_eq_true h

theorem resDD_sound {e : Ex} {env : List P2} {bS bU bV : ℚ} (h : resDD e env bS bU bV = true) :
    e.polyOK = true ∧ (absSum2 (cheb2 (e.toPoly env)) : ℝ) ≤ (bS : ℝ) ∧
      (absSum2 (cheb2 (dU (e.toPoly env))) : ℝ) ≤ (bU : ℝ) ∧
      (absSum2 (cheb2 (dV (e.toPoly env))) : ℝ) ≤ (bV : ℝ) := by
  unfold resDD at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, chebLe_sound h.2.1.1, chebLe_sound h.2.1.2, chebLe_sound h.2.2⟩

theorem phiDD_sound {e : Ex} {env : List P2} {bU bV : ℚ} (h : phiDD e env bU bV = true) :
    e.polyOK = true ∧ (absSum2 (cheb2 (dU (e.toPoly env))) : ℝ) ≤ (bU : ℝ) ∧
      (absSum2 (cheb2 (dV (e.toPoly env))) : ℝ) ≤ (bV : ℝ) := by
  unfold phiDD at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, chebLe_sound h.2.1, chebLe_sound h.2.2⟩

theorem chebC_sound {e : Ex} {env : List P2} {b : ℚ} (h : chebC e env b = true) :
    e.polyOK = true ∧ (absSum2 (cheb2 (e.toPoly env)) : ℝ) ≤ (b : ℝ) := by
  unfold chebC at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, chebLe_sound h.2⟩

/-! ## 3. Identity (R1) -/

/-- The `w` residual of a field `F`, `F^p`: the common form of `hwS` and `hwA`. -/
noncomputable def hwG {m : ℕ} (F : ℝ → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (Fp : ℝ → (Fin m → ℝ) → ℝ → ℝ) (ρ₁ h P₁ π v : ℝ) (e₁ W₁ w zw' : Fin m → ℝ) : Fin m → ℝ :=
  fun i =>
    ((P₁ + h * π) * F (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i - P₁ * F ρ₁ e₁ (v * P₁) i -
        P₁ * W₁ i * (Fp (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) - Fp ρ₁ e₁ (v * P₁))) / h -
      zw' i * Fp (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π))

/-- The clock-1 residual `F(ρ, E, p) − Z_p F^p(ρ, E, p)` at a centre with state part `E` and
`p`-derivative `Zq`. -/
noncomputable def resG {m : ℕ} (F : ℝ → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (Fp : ℝ → (Fin m → ℝ) → ℝ → ℝ) (E Zq : ℝ → ℝ → Fin m → ℝ) (p ρ : ℝ) (i : Fin m) : ℝ :=
  F ρ (E p ρ) p i - Zq p ρ i * Fp ρ (E p ρ) p

/-- **Identity (R1)** (`h ≠ 0`; N1, N3): the `w`
residual at the derived centre is `P₂ (r₂ − r₁)/h + π r₁ + P₁ (Z_p − Z_W)(φ₂ − φ₁)/h`. -/
theorem hwG_R1 {m : ℕ} (F : ℝ → (Fin m → ℝ) → ℝ → Fin m → ℝ) (Fp : ℝ → (Fin m → ℝ) → ℝ → ℝ)
    (E Wf Zq : ℝ → ℝ → Fin m → ℝ) (ρ₁ h P₁ π v : ℝ) (hh : h ≠ 0) (i : Fin m) :
    hwG F Fp ρ₁ h P₁ π v (E (v * P₁) ρ₁) (Wf (v * P₁) ρ₁)
        (fun j => (E (v * (P₁ + h * π)) (ρ₁ + h) j - E (v * P₁) ρ₁ j) / h)
        (fun j => ((P₁ + h * π) * Zq (v * (P₁ + h * π)) (ρ₁ + h) j - P₁ * Zq (v * P₁) ρ₁ j) / h)
        i =
      (P₁ + h * π) * ((resG F Fp E Zq (v * (P₁ + h * π)) (ρ₁ + h) i -
          resG F Fp E Zq (v * P₁) ρ₁ i) / h) +
        π * resG F Fp E Zq (v * P₁) ρ₁ i +
        P₁ * (Zq (v * P₁) ρ₁ i - Wf (v * P₁) ρ₁ i) *
          ((Fp (ρ₁ + h) (E (v * (P₁ + h * π)) (ρ₁ + h)) (v * (P₁ + h * π)) -
            Fp ρ₁ (E (v * P₁) ρ₁) (v * P₁)) / h) := by
  have he : E (v * P₁) ρ₁ + h • (fun j => (E (v * (P₁ + h * π)) (ρ₁ + h) j - E (v * P₁) ρ₁ j) / h) =
      E (v * (P₁ + h * π)) (ρ₁ + h) := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp only [hwG, resG]
  rw [he]
  field_simp
  ring

/-! ## 4. The bound -/

theorem abs_R1_le {P₁ P₂ π dr r₁ g dφ Q Pm A S C D : ℝ} (hP₁ : 0 ≤ P₁) (hP₁Q : P₁ ≤ Q)
    (hP₂ : 0 ≤ P₂) (hP₂Q : P₂ ≤ Q) (hπ : |π| ≤ Pm) (hdr : |dr| ≤ A) (hr : |r₁| ≤ S) (hg : |g| ≤ C)
    (hdφ : |dφ| ≤ D) :
    |P₂ * dr + π * r₁ + P₁ * g * dφ| ≤ Q * A + Pm * S + Q * C * D := by
  have hQ : 0 ≤ Q := hP₁.trans hP₁Q
  have hA : 0 ≤ A := (abs_nonneg _).trans hdr
  have hPm : 0 ≤ Pm := (abs_nonneg _).trans hπ
  have hC : 0 ≤ C := (abs_nonneg _).trans hg
  have t1 : |P₂ * dr| ≤ Q * A := by
    rw [abs_mul, abs_of_nonneg hP₂]
    exact mul_le_mul hP₂Q hdr (abs_nonneg _) hQ
  have t2 : |π * r₁| ≤ Pm * S := by
    rw [abs_mul]
    exact mul_le_mul hπ hr (abs_nonneg _) hPm
  have t3 : |P₁ * g * dφ| ≤ Q * C * D := by
    rw [abs_mul, abs_mul, abs_of_nonneg hP₁]
    exact mul_le_mul (mul_le_mul hP₁Q hg (abs_nonneg _) hQ) hdφ (abs_nonneg _)
      (mul_nonneg hQ hC)
  calc |P₂ * dr + π * r₁ + P₁ * g * dφ| ≤ |P₂ * dr + π * r₁| + |P₁ * g * dφ| := abs_add_le _ _
    _ ≤ |P₂ * dr| + |π * r₁| + |P₁ * g * dφ| := by gcongr; exact abs_add_le _ _
    _ ≤ Q * A + Pm * S + Q * C * D := by gcongr

theorem sq_le_sq_of_abs_le {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 :=
  sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2

/-- **The divided-difference bound** (mean value theorem): along `p₂ − p₁ = h (v π)`,
`ρ₂ = ρ₁ + h`, `|(P(u₂, τ₂) − P(u₁, τ₁))/h| ≤ (2/p_max)(−π_lo) b_u + (2/(ρ_b − ρ_a)) b_v`. -/
theorem ddBound (P : P2) {pmax ρa ρb πlo bu bv p₁ p₂ ρ₁ h π v : ℝ} (hpm : 0 < pmax)
    (hab : ρa < ρb) (hbu : (absSum2 (cheb2 (dU P)) : ℝ) ≤ bu)
    (hbv : (absSum2 (cheb2 (dV P)) : ℝ) ≤ bv) (hh : 0 < h) (hv : v ∈ Icc (0 : ℝ) 1)
    (hπ : πlo ≤ π) (hπ0 : π ≤ 0) (hp : p₂ - p₁ = h * (v * π))
    (hu₁ : |p₁ * (2 / pmax) + -1| ≤ 1) (hu₂ : |p₂ * (2 / pmax) + -1| ≤ 1)
    (hv₁ : |2 * (ρ₁ - ρa) / (ρb - ρa) - 1| ≤ 1) (hv₂ : |2 * (ρ₁ + h - ρa) / (ρb - ρa) - 1| ≤ 1) :
    |(ev2 P (p₂ * (2 / pmax) + -1) (2 * (ρ₁ + h - ρa) / (ρb - ρa) - 1) -
        ev2 P (p₁ * (2 / pmax) + -1) (2 * (ρ₁ - ρa) / (ρb - ρa) - 1)) / h| ≤
      2 / pmax * -πlo * bu + 2 / (ρb - ρa) * bv := by
  have hd : 0 < ρb - ρa := sub_pos.2 hab
  have hα : 0 < 2 / pmax := by positivity
  have hβ : 0 < 2 / (ρb - ρa) := by positivity
  have hbu0 : 0 ≤ bu := (absSum2_cheb2_nonneg _).trans hbu
  have hbv0 : 0 ≤ bv := (absSum2_cheb2_nonneg _).trans hbv
  rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
  refine (abs_ev2_sub_le P hu₁ hv₁ hu₂ hv₂).trans ?_
  have e1 : p₂ * (2 / pmax) + -1 - (p₁ * (2 / pmax) + -1) = h * (v * π) * (2 / pmax) := by
    rw [← hp]; ring
  have e2 : 2 * (ρ₁ + h - ρa) / (ρb - ρa) - 1 - (2 * (ρ₁ - ρa) / (ρb - ρa) - 1) =
      h * (2 / (ρb - ρa)) := by
    field_simp; ring
  rw [e1, e2, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg hv.1,
    abs_of_nonpos hπ0, abs_of_pos hα, abs_of_pos hβ]
  have hvπ : v * -π ≤ -πlo := by nlinarith [hv.1, hv.2]
  have k1 : h * (v * -π) * (2 / pmax) * (absSum2 (cheb2 (dU P)) : ℝ) ≤
      h * (2 / pmax * -πlo * bu) := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hvπ hh.le) hbu (absSum2_cheb2_nonneg _)
      (mul_nonneg hh.le (by linarith))
    nlinarith [hα]
  have k2 : h * (2 / (ρb - ρa)) * (absSum2 (cheb2 (dV P)) : ℝ) ≤ h * (2 / (ρb - ρa) * bv) := by
    have := mul_le_mul_of_nonneg_left hbv (mul_nonneg hh.le hβ.le)
    linarith
  linarith

/-- **The pair residual from polynomial data** (generic in the system: `F`, `F^p`, the centre's
state, slope and `Z_p` parts `E`, `Wf`, `Zq`; N1, N3, `nlem:singleCrossing`; Proposition 8
`nprop:alleq`): identity (R1), `ddBound` for `r` and `φ`, `abs_ev2_le` for `r₁` and the slope
gap, and the rational inequality `hθ`. The polynomials `RP i`, `ΦP`, `GP i` represent `r`, `φ`,
`Z_p − Z_W` in the coordinates `u = 2p/p_max − 1`, `τ = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`. -/
theorem pairResidual_of {m : ℕ} (F : ℝ → (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (Fp : ℝ → (Fin m → ℝ) → ℝ → ℝ) (E Wf Zq : ℝ → ℝ → Fin m → ℝ)
    {pmax ρa ρb a b hmax qlo qhi πlo πhi θ : ℝ} (RP GP : Fin m → P2) (ΦP : P2)
    (bS bU bV bC : Fin m → ℝ) (bΦU bΦV : ℝ)
    (hR : ∀ p ρ i, resG F Fp E Zq p ρ i =
      ev2 (RP i) (p * (2 / pmax) + -1) (2 * (ρ - ρa) / (ρb - ρa) - 1))
    (hΦ : ∀ p ρ, Fp ρ (E p ρ) p = ev2 ΦP (p * (2 / pmax) + -1) (2 * (ρ - ρa) / (ρb - ρa) - 1))
    (hG : ∀ p ρ i, Zq p ρ i - Wf p ρ i =
      ev2 (GP i) (p * (2 / pmax) + -1) (2 * (ρ - ρa) / (ρb - ρa) - 1))
    (hbS : ∀ i, (absSum2 (cheb2 (RP i)) : ℝ) ≤ bS i)
    (hbU : ∀ i, (absSum2 (cheb2 (dU (RP i))) : ℝ) ≤ bU i)
    (hbV : ∀ i, (absSum2 (cheb2 (dV (RP i))) : ℝ) ≤ bV i)
    (hbC : ∀ i, (absSum2 (cheb2 (GP i)) : ℝ) ≤ bC i)
    (hbΦU : (absSum2 (cheb2 (dU ΦP)) : ℝ) ≤ bΦU) (hbΦV : (absSum2 (cheb2 (dV ΦP)) : ℝ) ≤ bΦV)
    (hpm : 0 < pmax) (hab : ρa < ρb) (ha : ρa ≤ a) (hb : b + hmax ≤ ρb) (hq : qhi ≤ pmax)
    (hq0 : 0 ≤ qlo + hmax * πlo) (hπ0 : πhi ≤ 0)
    (hθ : ∑ i, (qhi * (2 / pmax * -πlo * bU i + 2 / (ρb - ρa) * bV i) + -πlo * bS i +
      qhi * bC i * (2 / pmax * -πlo * bΦU + 2 / (ρb - ρa) * bΦV)) ^ 2 ≤ θ ^ 2) :
    ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc qlo qhi, ∀ π ∈ Icc πlo πhi,
      ∀ v ∈ Icc (0 : ℝ) 1,
        ∑ i, hwG F Fp ρ₁ h P₁ π v (E (v * P₁) ρ₁) (Wf (v * P₁) ρ₁)
          (fun j => (E (v * (P₁ + h * π)) (ρ₁ + h) j - E (v * P₁) ρ₁ j) / h)
          (fun j => ((P₁ + h * π) * Zq (v * (P₁ + h * π)) (ρ₁ + h) j - P₁ * Zq (v * P₁) ρ₁ j) / h)
          i ^ 2 ≤ θ ^ 2 := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hθ
  have hpm2 : pmax * (2 / pmax) = 2 := by field_simp
  have hα : 0 < 2 / pmax := by positivity
  have hπ' : π ≤ 0 := hπ.2.trans hπ0
  have hπlo : πlo ≤ 0 := hπ.1.trans hπ'
  have hP₂lo : 0 ≤ P₁ + h * π := by nlinarith [hh.1, hh.2, hP.1, hπ.1]
  have hP₂hi : P₁ + h * π ≤ qhi := by nlinarith [hh.1, hP.2]
  have hP₁lo : 0 ≤ P₁ := by nlinarith [hP.1, hh.1, hh.2]
  have hp₁ : v * P₁ ∈ Icc 0 pmax :=
    ⟨mul_nonneg hv.1 hP₁lo, by nlinarith [hv.1, hv.2, hP.2]⟩
  have hp₂ : v * (P₁ + h * π) ∈ Icc 0 pmax :=
    ⟨mul_nonneg hv.1 hP₂lo, by nlinarith [hv.1, hv.2]⟩
  have hu₁ := abs_u_le hα hpm2 hp₁
  have hu₂ := abs_u_le hα hpm2 hp₂
  have hρ₁ : ρ₁ ∈ Icc ρa ρb := ⟨ha.trans hρ.1, by linarith [hρ.2, hh.1, hh.2]⟩
  have hρ₂ : ρ₁ + h ∈ Icc ρa ρb := ⟨by linarith [ha, hρ.1, hh.1], by linarith [hρ.2, hh.2]⟩
  have hv₁ := abs_vPlain_le hab hρ₁
  have hv₂ := abs_vPlain_le hab hρ₂
  have hpp : v * (P₁ + h * π) - v * P₁ = h * (v * π) := by ring
  rw [hwG_R1 F Fp E Wf Zq ρ₁ h P₁ π v hh.1.ne' i]
  refine sq_le_sq_of_abs_le (abs_R1_le hP₁lo hP.2 hP₂lo hP₂hi ?_ ?_ ?_ ?_ ?_)
  · rw [abs_of_nonpos hπ']; linarith [hπ.1]
  · rw [hR, hR]
    exact ddBound (RP i) hpm hab (hbU i) (hbV i) hh.1 hv hπ.1 hπ' hpp hu₁ hu₂ hv₁ hv₂
  · rw [hR]; exact (abs_ev2_le _ hu₁ hv₁).trans (hbS i)
  · rw [hG]; exact (abs_ev2_le _ hu₁ hv₁).trans (hbC i)
  · rw [hΦ, hΦ]
    exact ddBound ΦP hpm hab hbΦU hbΦV hh.1 hv hπ.1 hπ' hpp hu₁ hu₂ hv₁ hv₂

/-! ## 5. The two systems -/

/-- The state part `(e¹, e⁰)` of a symmetric clock-1 centre. -/
noncomputable def ES (c : TubeCenter 4) (p ρ : ℝ) : Fin 2 → ℝ := ![c.Z p ρ 0, c.Z p ρ 1]
/-- The slope part `(S¹, S⁰)`. -/
noncomputable def WS (c : TubeCenter 4) (p ρ : ℝ) : Fin 2 → ℝ := ![c.Z p ρ 2, c.Z p ρ 3]
/-- The `p`-derivative of the state part. -/
noncomputable def ZqS (c : TubeCenter 4) (p ρ : ℝ) : Fin 2 → ℝ := ![c.Zp p ρ 0, c.Zp p ρ 1]

/-- The state part `(a, b, c)` of an asymmetric clock-1 centre. -/
noncomputable def EA (c : TubeCenter 6) (p ρ : ℝ) : Fin 3 → ℝ :=
  ![c.Z p ρ 0, c.Z p ρ 1, c.Z p ρ 2]
/-- The slope part `(a′, b′, c′)`. -/
noncomputable def WA (c : TubeCenter 6) (p ρ : ℝ) : Fin 3 → ℝ :=
  ![c.Z p ρ 3, c.Z p ρ 4, c.Z p ρ 5]
/-- The `p`-derivative of the state part (indices as in `ZwQA'`). -/
noncomputable def ZqA (c : TubeCenter 6) (p ρ : ℝ) (i : Fin 3) : ℝ :=
  c.Zp p ρ (Fin.castLE (by norm_num) i)

/-- `hwS` at the derived centre in the form of `pairResidual_of`. -/
theorem hwS_form (c : TubeCenter 4) (ρ₁ h P₁ π v : ℝ) :
    hwS ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v) (ZWS c ρ₁ P₁ v) (ZwQS c ρ₁ h P₁ π v) (ZwQS' c ρ₁ h P₁ π v) =
      hwG FS FpS ρ₁ h P₁ π v (ES c (v * P₁) ρ₁) (WS c (v * P₁) ρ₁)
        (fun j => (ES c (v * (P₁ + h * π)) (ρ₁ + h) j - ES c (v * P₁) ρ₁ j) / h)
        (fun j => ((P₁ + h * π) * ZqS c (v * (P₁ + h * π)) (ρ₁ + h) j -
          P₁ * ZqS c (v * P₁) ρ₁ j) / h) := by
  have h1 : ZwQS c ρ₁ h P₁ π v =
      fun j => (ES c (v * (P₁ + h * π)) (ρ₁ + h) j - ES c (v * P₁) ρ₁ j) / h := by
    funext j; fin_cases j <;> rfl
  have h2 : ZwQS' c ρ₁ h P₁ π v = fun j => ((P₁ + h * π) * ZqS c (v * (P₁ + h * π)) (ρ₁ + h) j -
      P₁ * ZqS c (v * P₁) ρ₁ j) / h := by
    funext j; fin_cases j <;> rfl
  rw [h1, h2]
  rfl

/-- `hwA` at the derived centre in the form of `pairResidual_of`. -/
theorem hwA_form (c : TubeCenter 6) (ρ₁ h P₁ π v : ℝ) :
    hwA ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v) (ZWA c ρ₁ P₁ v) (ZwQA c ρ₁ h P₁ π v) (ZwQA' c ρ₁ h P₁ π v) =
      hwG FA FpA ρ₁ h P₁ π v (EA c (v * P₁) ρ₁) (WA c (v * P₁) ρ₁)
        (fun j => (EA c (v * (P₁ + h * π)) (ρ₁ + h) j - EA c (v * P₁) ρ₁ j) / h)
        (fun j => ((P₁ + h * π) * ZqA c (v * (P₁ + h * π)) (ρ₁ + h) j -
          P₁ * ZqA c (v * P₁) ρ₁ j) / h) := by
  have h1 : ZwQA c ρ₁ h P₁ π v =
      fun j => (EA c (v * (P₁ + h * π)) (ρ₁ + h) j - EA c (v * P₁) ρ₁ j) / h := by
    funext j; fin_cases j <;> rfl
  rw [h1]
  rfl

end RevealingRR.CertCheck.RBRes
