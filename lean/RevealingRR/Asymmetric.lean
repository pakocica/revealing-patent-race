import RevealingRR.Symmetric

/-!
# One firm known to have a breakthrough (Section 6 `sec:ass`, Supplementary Appendix SE `SA:I`)

Firm `A`'s breakthrough is public; firm `B`'s state is its private information. With the SA's
normalization `v = 1`, `a = 1` (so `r` stands for `ρ = a r / v`), an equilibrium is a trajectory
`(e^{1,A}_t, e^{1,B}_t, e^{0,B}_t, p^B_t)` of `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` (Problem S1
`prob:ODE1pe`).

## Files
* `Asymmetric.lean` (this file): the forms of `lem:psi` used here (`ψ`, `ψ⁻¹`, `z*` themselves
  are `Symmetric.psi`, `Symmetric.psiInv`, `Symmetric.zStar`); the vector field (`F1A`, `F1B`,
  `F0B`, `Fp`, `field`) and the passage from the value system `eq:ODE1p-eq1`–`eq:ODE1p-eq4`
  to it (`efforts_of_values`); the Jacobian via Mathlib's Fréchet derivative
  (`hasFDerivAt_field`); the critical point (Lemma E.1 `lem:uniqueSS1p`, `lem_uniqueSS1p`); Lemma
  SE.7 `lem:e1ASS` (`lem_e1ASS`); Proposition 6 `prop:e1Ae1B` at the critical point
  (`prop_e1Ae1B_crit`); the linearization: the
  paper's `J_A` is the Fréchet derivative there (`jac_eq_JA`), its characteristic polynomial
  (`det_JA_sub`), Lemma SE.1 `lem:uniquenu1p` (`lem_uniquenu1p`) and Lemma SE.8 `lem:nunu1p`
  (`lem_nunu1p`).
* `AsymmetricPhi.lean`: `φ^{1,B}`, `φ^{1,A}` (Lemma SE.3 `lem:EAB`), concavity of `φ^{1,B}`,
  Lemma SE.5 `lem:e0Bdec` and the algebraic steps of Lemmas SE.4 `lem:e1ABinc`, SE.6
  `lem:constraints1p`.
* `AsymmetricCompare.lean`: Proposition 7 `prop:compSS` (`prop_compSS`, against
  `Symmetric.IsCritical`), Proposition 6 `prop:e1Ae1B` along a trajectory (`prop_e1Ae1B`) and
  Lemma SE.6 `lem:constraints1p` along a trajectory (`lem_constraints1p`).

## What is taken as given
Nothing for the algebraic results (Lemmas E.1, SE.1, SE.3 well-definedness and monotonicity,
SE.7, SE.8, the concavity of `φ^{1,B}`, and Proposition 7 for any symmetric critical point).
Results about trajectories take the
trajectory as an explicit hypothesis: differentiable functions solving the ODEs, converging to
the critical point where the paper uses that. Inequalities that the paper obtains from other
ODE-level lemmas (SE.3 (i) `lem:EAB`, SE.4 `lem:e1ABinc`, SE.5 `lem:e0Bdec`) enter as named
hypotheses in this file and in `AsymmetricPhi.lean`. The trajectory layer (Lemmas SE.2
`lem:convSS1p`, SE.3 `lem:EAB` along trajectories, SE.4 `lem:e1ABinc`, SE.10 `lem:alltoSS1p`;
Propositions 4 `prop:uniqeq1p`, 5 `prop:1peff`; H0) is in `AsymmetricDynamics*.lean`,
`AsymmetricLimit.lean` and `Bridge.lean`.
-/

namespace RevealingRR.Asymmetric

open Set

noncomputable section

/-! ### The function `ψ` (Lemma SD.1 `lem:psi`)

`ψ`, its explicit inverse and its positive fixed point `z*` are those of `Symmetric.lean`
(`Symmetric.psi`, `Symmetric.psiInv`, `Symmetric.zStar`; Lemma SD.1 `lem:psi` is
`Symmetric.lem_psi`), re-exported into this namespace. Below are the forms of `lem:psi` used in the
asymmetric game, all derived from the symmetric ones. -/

export RevealingRR.Symmetric (psi psiInv zStar)

/-- The defining identity of `ψ` in polynomial form: `2(1 − z)(ψ(z) + r) = z²` for `z < 1`. -/
theorem psi_mul {r z : ℝ} (hz : z < 1) : 2 * (1 - z) * (psi r z + r) = z ^ 2 := by
  unfold psi
  have : (2 * (1 - z)) ≠ 0 := by linarith
  field_simp
  ring

/-- `ψ(z) = y` iff `z² = 2(1 − z)(y + r)` (for `z < 1`). -/
theorem psi_eq_iff {r z y : ℝ} (hz : z < 1) : psi r z = y ↔ z ^ 2 = 2 * (1 - z) * (y + r) := by
  constructor
  · rintro rfl; exact (psi_mul hz).symm
  · intro h
    have h2 := psi_mul (r := r) hz
    have hpos : 0 < 2 * (1 - z) := by linarith
    have : 2 * (1 - z) * (psi r z + r) = 2 * (1 - z) * (y + r) := by rw [h2, h]
    have := mul_left_cancel₀ hpos.ne' this
    linarith

/-- `ψ(z) + r ≥ 0` on `(-∞, 1)`. -/
theorem psi_add_nonneg {r z : ℝ} (hz : z < 1) : 0 ≤ psi r z + r := by
  have h := psi_mul (r := r) hz
  by_contra hc
  nlinarith [sq_nonneg z, not_le.1 hc]

/-- `ψ` is strictly increasing on `[0, 1)` (`Symmetric.psi_strictMonoOn`). -/
theorem psi_lt_psi {r x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) : psi r x < psi r y :=
  Symmetric.psi_strictMonoOn r ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy.le, hy⟩ hxy

theorem psi_le_psi {r x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : psi r x ≤ psi r y := by
  rcases hxy.lt_or_eq with h | h
  · exact (psi_lt_psi hx h hy).le
  · rw [h]

/-- Strict monotonicity of `ψ`, read backwards. -/
theorem lt_of_psi_lt_psi {r x y : ℝ} (hy : 0 ≤ y) (hx : x < 1) (h : psi r x < psi r y) : x < y := by
  by_contra hc
  exact absurd (psi_le_psi hy (not_lt.1 hc) hx) (not_le.2 h)

theorem le_of_psi_le_psi {r x y : ℝ} (hy : 0 ≤ y) (hx : x < 1) (h : psi r x ≤ psi r y) : x ≤ y := by
  by_contra hc
  exact absurd (psi_lt_psi hy (not_le.1 hc) hx) (not_lt.2 h)

/-- Injectivity of `ψ` on `[0, 1)`. -/
theorem psi_inj {r x y : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hy : 0 ≤ y) (hy1 : y < 1)
    (h : psi r x = psi r y) : x = y :=
  le_antisymm (le_of_psi_le_psi hy hx1 h.le) (le_of_psi_le_psi hx hy1 h.ge)

/-- `ψ⁻¹(y) ∈ [0, 1)` and `ψ(ψ⁻¹(y)) = y` for `y ≥ −r` (`Symmetric.psiInv_spec`). -/
theorem psiInv_spec {r y : ℝ} (hy : 0 ≤ y + r) :
    0 ≤ psiInv r y ∧ psiInv r y < 1 ∧ psi r (psiInv r y) = y := by
  obtain ⟨⟨h0, h1⟩, h2⟩ := Symmetric.psiInv_spec (r := r) (y := y) (by linarith)
  exact ⟨h0, h1, h2⟩

theorem psiInv_pos {r y : ℝ} (hy : 0 < y + r) : 0 < psiInv r y := by
  obtain ⟨h0, h1, h2⟩ := psiInv_spec hy.le
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso
    have := psi_mul (r := r) h1
    rw [h2, ← h] at this
    nlinarith

/-- The positive fixed point `z* = zStar r` of `ψ` (Lemma SD.1 `lem:psi`, from `Symmetric.lem_psi`);
it equals the complete-information effort `e^{11}_C` (`zstar_eq_of_effortSystem`). -/
theorem zstar_spec {r : ℝ} (hr : 0 < r) :
    0 < zStar r ∧ zStar r < 1 ∧ psi r (zStar r) = zStar r ∧
      ∀ z, 0 ≤ z → z < zStar r → psi r z < z := by
  obtain ⟨-, -, -, -, -, -, -, -, ⟨hz, hfix, -⟩, hlt, -⟩ := Symmetric.lem_psi hr
  exact ⟨by linarith [hz.1], hz.2, hfix, fun z h0 h1 => hlt z ⟨h0, h1⟩⟩

/-! ### The vector field (Problem S1 `prob:ODE1pe`) and the value-function system

Normalization `v = 1`, `a = 1` (Supplementary Appendix SE `SA:I`), so `r` stands for `ρ = a r / v`.
Coordinates `(e^{1,A}_A, e^{1,B}_A, e^{0,B}_A, p^B_A)`. -/

/-- `F^{1,A}_A`, right-hand side of `eq:ODE1pe-eq1`. -/
def F1A (r e1A e1B _e0B p : ℝ) : ℝ := 1 / 2 * e1A ^ 2 - (r + p * e1B) * (1 - e1A)

/-- `F^{1,B}_A`, right-hand side of `eq:ODE1pe-eq2`. -/
def F1B (r e1A e1B _e0B _p : ℝ) : ℝ := 1 / 2 * e1B ^ 2 - (r + e1A) * (1 - e1B)

/-- `F^{0,B}_A`, right-hand side of `eq:ODE1pe-eq3`. -/
def F0B (r e1A e1B e0B _p : ℝ) : ℝ := 1 / 2 * e0B ^ 2 - 1 / 2 * e1B ^ 2 + (r + e1A) * e0B

/-- `F^{p}_A`, right-hand side of `eq:ODE1pe-eq4` (the law of motion of beliefs, equation (3)
`eq:dotpt`). -/
def Fp (_r _e1A e1B e0B p : ℝ) : ℝ := (1 - p) * (e0B - p * e1B)

/-- The vector field `(F^{1,A}_A, F^{1,B}_A, F^{0,B}_A, F^p_A)` on `ℝ⁴`, with coordinates
`x 0 = e^{1,A}`, `x 1 = e^{1,B}`, `x 2 = e^{0,B}`, `x 3 = p^B`. -/
def field (r : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![F1A r (x 0) (x 1) (x 2) (x 3), F1B r (x 0) (x 1) (x 2) (x 3),
    F0B r (x 0) (x 1) (x 2) (x 3), Fp r (x 0) (x 1) (x 2) (x 3)]

/-- Right-hand side of the value equations `eq:ODE1p-eq1`–`eq:ODE1p-eq3` (with `v = a = 1`):
`−v̇ = ½ e² − (r + hazard) · v`. -/
def valRHS (r e hazard val : ℝ) : ℝ := 1 / 2 * e ^ 2 - (r + hazard) * val

/-- **From values to efforts** (opening of Supplementary Appendix SE `SA:I`): if the continuation
values solve
`eq:ODE1p-eq1`–`eq:ODE1p-eq4` and the efforts are given by `eq:ODE1p:efforts`
(`e^{1,A} = 1 − v^{1,A}`, `e^{1,B} = 1 − v^{1,B}`, `e^{0,B} = v^{1,B} − v^{0,B}`), then the efforts
and the belief solve `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4`. -/
theorem efforts_of_values {r t : ℝ} {v1A v1B v0B p : ℝ → ℝ} {dv1A dv1B dv0B dp : ℝ}
    (h1A : HasDerivAt v1A dv1A t) (h1B : HasDerivAt v1B dv1B t) (h0B : HasDerivAt v0B dv0B t)
    (hp : HasDerivAt p dp t)
    (o1A : -dv1A = valRHS r (1 - v1A t) (p t * (1 - v1B t)) (v1A t))
    (o1B : -dv1B = valRHS r (1 - v1B t) (1 - v1A t) (v1B t))
    (o0B : -dv0B = valRHS r (v1B t - v0B t) (1 - v1A t) (v0B t))
    (op : dp = (1 - p t) * ((v1B t - v0B t) - p t * (1 - v1B t))) :
    HasDerivAt (fun s => 1 - v1A s) (F1A r (1 - v1A t) (1 - v1B t) (v1B t - v0B t) (p t)) t ∧
    HasDerivAt (fun s => 1 - v1B s) (F1B r (1 - v1A t) (1 - v1B t) (v1B t - v0B t) (p t)) t ∧
    HasDerivAt (fun s => v1B s - v0B s)
      (F0B r (1 - v1A t) (1 - v1B t) (v1B t - v0B t) (p t)) t ∧
    HasDerivAt p (Fp r (1 - v1A t) (1 - v1B t) (v1B t - v0B t) (p t)) t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert h1A.const_sub 1 using 1
    simp only [valRHS] at o1A; simp only [F1A]; linarith
  · convert h1B.const_sub 1 using 1
    simp only [valRHS] at o1B; simp only [F1B]; linarith
  · convert h1B.sub h0B using 1
    simp only [valRHS] at o1B o0B; simp only [F0B]; linarith
  · convert hp using 1
    simp only [Fp]; rw [op]

/-! ### The Jacobian, computed with Mathlib's Fréchet derivative -/

/-- The Jacobian of `field r` at a general point `x`, entry `(i, j) = ∂ F_i / ∂ x_j`. -/
def jac (r : ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0 + r + x 3 * x 1, -(x 3 * (1 - x 0)), 0, -(x 1 * (1 - x 0));
     -(1 - x 1), x 1 + r + x 0, 0, 0;
     x 2, -x 1, x 2 + r + x 0, 0;
     0, -(x 3 * (1 - x 3)), 1 - x 3, -(x 2 - x 3 * x 1) - (1 - x 3) * x 1]

/-- **Independent check of the Jacobian.** The vector field is Fréchet differentiable everywhere
and its derivative at `x` is the linear map of the matrix `jac r x`. -/
theorem hasFDerivAt_field (r : ℝ) (x : Fin 4 → ℝ) :
    HasFDerivAt (field r) (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac r x))) x := by
  rw [hasFDerivAt_pi']
  have P : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    fun i => hasFDerivAt_apply i x
  intro i
  fin_cases i
  · have H := (((P 0).pow 2).const_mul (1 / 2)).sub
      (((P 3).mul (P 1)).const_add r |>.mul ((P 0).const_sub 1))
    convert H using 1
    · ext y; simp [field, F1A]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have H := (((P 1).pow 2).const_mul (1 / 2)).sub
      (((P 0).const_add r).mul ((P 1).const_sub 1))
    convert H using 1
    · ext y; simp [field, F1B]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have H := ((((P 2).pow 2).const_mul (1 / 2)).sub (((P 1).pow 2).const_mul (1 / 2))).add
      (((P 0).const_add r).mul (P 2))
    convert H using 1
    · ext y; simp [field, F0B]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have H := ((P 3).const_sub 1).mul ((P 2).sub ((P 3).mul (P 1)))
    convert H using 1
    · ext y; simp [field, Fp]
    · ext v
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring

/-! ### The critical point (Lemma E.1 `lem:uniqueSS1p`) -/

/-- `(e^{1,A}, e^{1,B}, e^{0,B}, p^B)` is a critical point of `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4`
with the constraints of Lemma `lem:uniqueSS1p`: `e^{1,A}, e^{1,B} ∈ (0,1)`,
`e^{0,B} ∈ (0, e^{1,B})`, `p^B ∈ (0,1)`. -/
structure IsCrit (r e1A e1B e0B p : ℝ) : Prop where
  f1A : F1A r e1A e1B e0B p = 0
  f1B : F1B r e1A e1B e0B p = 0
  f0B : F0B r e1A e1B e0B p = 0
  fp : Fp r e1A e1B e0B p = 0
  e1A_pos : 0 < e1A
  e1A_lt : e1A < 1
  e1B_pos : 0 < e1B
  e1B_lt : e1B < 1
  e0B_pos : 0 < e0B
  e0B_lt : e0B < e1B
  p_pos : 0 < p
  p_lt : p < 1

/-- The function `Γ(z) = [ψ(ψ(z))/z]² + ψ(ψ(z))/(1 − z)` of the proof of `lem:uniqueSS1p`. -/
def Gam (r z : ℝ) : ℝ := (psi r (psi r z) / z) ^ 2 + psi r (psi r z) / (1 - z)

namespace IsCrit

variable {r e1A e1B e0B p : ℝ} (h : IsCrit r e1A e1B e0B p)
include h

theorem e0B_eq : e0B = p * e1B := by
  have := h.fp; unfold Fp at this
  have hp : (1 - p) ≠ 0 := by linarith [h.p_lt]
  have := (mul_eq_zero.1 this).resolve_left hp
  linarith

/-- `e^{0,B} = ψ(e^{1,A})`. -/
theorem psi_e1A : psi r e1A = e0B := by
  rw [psi_eq_iff h.e1A_lt]
  have := h.f1A; unfold F1A at this; rw [← h.e0B_eq] at this; linarith

/-- `e^{1,A} = ψ(e^{1,B})`. -/
theorem psi_e1B : psi r e1B = e1A := by
  rw [psi_eq_iff h.e1B_lt]
  have := h.f1B; unfold F1B at this; linarith

/-- Polynomial form of `eq:1pSSres-eq3`: `(e^{0,B})² + 2 e^{0,B} (r + e^{1,A}) = (e^{1,B})²`. -/
theorem poly3 : e0B ^ 2 + 2 * e0B * (r + e1A) = e1B ^ 2 := by
  have := h.f0B; unfold F0B at this; linarith

/-- `2 (r + e^{1,A}) (1 − e^{1,B}) = (e^{1,B})²` (critical point of `eq:ODE1pe-eq2`). -/
theorem poly2 : 2 * (r + e1A) * (1 - e1B) = e1B ^ 2 := by
  have := h.f1B; unfold F1B at this; linarith

/-- `2 (r + e^{0,B}) (1 − e^{1,A}) = (e^{1,A})²` (critical point of `eq:ODE1pe-eq1`). -/
theorem poly1 : 2 * (r + e0B) * (1 - e1A) = e1A ^ 2 := by
  have := h.f1A; unfold F1A at this; rw [← h.e0B_eq] at this; linarith

/-- Equation `eq:1pSSres-eq3`: `1 = (e^{0,B}/e^{1,B})² + e^{0,B}/(1 − e^{1,B})`. -/
theorem eq3 : (e0B / e1B) ^ 2 + e0B / (1 - e1B) = 1 := by
  have h1 : e1B ≠ 0 := h.e1B_pos.ne'
  have h2 : (1 - e1B) ≠ 0 := by linarith [h.e1B_lt]
  field_simp
  linear_combination (1 - e1B) * h.poly3 - e0B * h.poly2

/-- `Γ(e^{1,B}) = 1`. -/
theorem gam : Gam r e1B = 1 := by
  rw [Gam, h.psi_e1B, h.psi_e1A, h.eq3]

/-- The last claim in the proof of `lem:uniqueSS1p`: `e^{0,B} < 1 − e^{1,B}`. -/
theorem e0B_lt_one_sub : e0B < 1 - e1B := by
  have h3 := h.eq3
  have hpos : 0 < (e0B / e1B) ^ 2 := by have := div_pos h.e0B_pos h.e1B_pos; positivity
  have : e0B / (1 - e1B) < 1 := by linarith
  rwa [div_lt_one (by linarith [h.e1B_lt])] at this

end IsCrit

/-- `Γ` is strictly increasing where `ψ(z) ∈ (0,1)` and `ψ(ψ(z)) ≥ 0` (proof of
`lem:uniqueSS1p`). The paper states this on `[ψ⁻¹(ψ⁻¹(0)), 1)`; it needs `ψ(z) < 1`, i.e.
`z < ψ⁻¹(1)`, which holds on the relevant range `[ψ⁻¹(ψ⁻¹(0)), e^{11}_C]`. -/
theorem gam_lt {r b b' : ℝ} (hr : 0 < r) (hb : 0 < b) (hbb : b < b') (hb1 : b' < 1)
    (ha : 0 < psi r b) (ha1 : psi r b' < 1) (hc : 0 ≤ psi r (psi r b)) :
    Gam r b < Gam r b' := by
  unfold Gam
  set a := psi r b with ha_def
  set a' := psi r b' with ha'_def
  have hb'0 : 0 < b' := hb.trans hbb
  have haa : a < a' := psi_lt_psi hb.le hbb hb1
  have ha'0 : 0 < a' := ha.trans haa
  have ha1' : a < 1 := haa.trans ha1
  set c := psi r a with hc_def
  set c' := psi r a' with hc'_def
  have hcc : c < c' := psi_lt_psi ha.le haa ha1
  have E1 := psi_mul (r := r) (hbb.trans hb1)
  have E2 := psi_mul (r := r) hb1
  have E3 := psi_mul (r := r) ha1'
  have E4 := psi_mul (r := r) ha1
  rw [← ha_def] at E1; rw [← ha'_def] at E2; rw [← hc_def] at E3; rw [← hc'_def] at E4
  -- `ψ(z)/z` is increasing: `a b' < a' b`
  have k1 : a * b' < a' * b := by
    have : 4 * (1 - b) * (1 - b') * (a * b' - a' * b)
        = -2 * b * b' * (b' - b) - 4 * r * (1 - b) * (1 - b') * (b' - b) := by
      linear_combination (2 * (1 - b') * b') * E1 + (-2 * (1 - b) * b) * E2
    have hpos : 0 < 4 * (1 - b) * (1 - b') := by
      have : 0 < 1 - b := by linarith
      have : 0 < 1 - b' := by linarith
      positivity
    have hneg : -2 * b * b' * (b' - b) - 4 * r * (1 - b) * (1 - b') * (b' - b) < 0 := by
      have : 0 < b' - b := by linarith
      have : 0 < 1 - b := by linarith
      have : 0 < 1 - b' := by linarith
      have : 0 < b * b' * (b' - b) := by positivity
      have : 0 < r * (1 - b) * (1 - b') * (b' - b) := by positivity
      linarith
    nlinarith
  have k2 : a / (1 - a) < a' / (1 - a') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have k3 : a / b < a' / b' := by rw [div_lt_div_iff₀ hb hb'0]; linarith
  have k4 : a / (1 - a) * (a / b) < a' / (1 - a') * (a' / b') :=
    mul_lt_mul'' k2 k3 (div_pos ha (by linarith)).le (div_pos ha hb).le
  have eA : (c + r) / b = a / (1 - a) * (a / b) / 2 := by
    have : (1 - a) ≠ 0 := by linarith
    field_simp
    linear_combination E3
  have eA' : (c' + r) / b' = a' / (1 - a') * (a' / b') / 2 := by
    have : (1 - a') ≠ 0 := by linarith
    field_simp
    linear_combination E4
  have k5 : c / b < c' / b' := by
    have e1 : c / b = (c + r) / b - r / b := by ring
    have e2 : c' / b' = (c' + r) / b' - r / b' := by ring
    have : r / b' < r / b := div_lt_div_of_pos_left hr hb hbb
    rw [e1, e2, eA, eA']
    linarith
  have k6 : (c / b) ^ 2 < (c' / b') ^ 2 := by
    have : 0 ≤ c / b := div_nonneg hc hb.le
    nlinarith
  have k7 : c / (1 - b) < c' / (1 - b') := by
    have h1 : c / (1 - b) ≤ c / (1 - b') :=
      div_le_div_of_nonneg_left hc (by linarith) (by linarith)
    have h2 : c / (1 - b') < c' / (1 - b') := div_lt_div_of_pos_right hcc (by linarith)
    linarith
  linarith

/-- Uniqueness part of Lemma E.1 `lem:uniqueSS1p`: two critical points satisfying the
constraints coincide. -/
theorem IsCrit.unique {r e1A e1B e0B p e1A' e1B' e0B' p' : ℝ} (hr : 0 < r)
    (h : IsCrit r e1A e1B e0B p) (h' : IsCrit r e1A' e1B' e0B' p') :
    e1A = e1A' ∧ e1B = e1B' ∧ e0B = e0B' ∧ p = p' := by
  have key : e1B = e1B' := by
    rcases lt_trichotomy e1B e1B' with hl | hl | hl
    · have := gam_lt hr h.e1B_pos hl h'.e1B_lt (by rw [h.psi_e1B]; exact h.e1A_pos)
        (by rw [h'.psi_e1B]; exact h'.e1A_lt)
        (by rw [h.psi_e1B, h.psi_e1A]; exact h.e0B_pos.le)
      rw [h.gam, h'.gam] at this; exact absurd this (lt_irrefl _)
    · exact hl
    · have := gam_lt hr h'.e1B_pos hl h.e1B_lt (by rw [h'.psi_e1B]; exact h'.e1A_pos)
        (by rw [h.psi_e1B]; exact h.e1A_lt)
        (by rw [h'.psi_e1B, h'.psi_e1A]; exact h'.e0B_pos.le)
      rw [h.gam, h'.gam] at this; exact absurd this (lt_irrefl _)
  have hA : e1A = e1A' := by rw [← h.psi_e1B, ← h'.psi_e1B, key]
  have hB : e0B = e0B' := by rw [← h.psi_e1A, ← h'.psi_e1A, hA]
  refine ⟨hA, key, hB, ?_⟩
  have e1 := h.e0B_eq; have e2 := h'.e0B_eq
  rw [hB, key] at e1
  have hne := h'.e1B_pos.ne'
  have : (p - p') * e1B' = 0 := by linarith
  have := (mul_eq_zero.1 this).resolve_right hne
  linarith

theorem continuousOn_psi (r : ℝ) : ContinuousOn (psi r) (Iio 1) := by
  unfold psi
  refine ContinuousOn.sub ?_ continuousOn_const
  refine (continuousOn_id.pow 2).div
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_
  intro x hx
  have : x < 1 := hx
  exact mul_ne_zero two_ne_zero (sub_ne_zero.2 (ne_of_gt this))

theorem continuousOn_gam {r lo hi : ℝ} (hlo : 0 < lo) (hhi : hi < 1)
    (hmap : ∀ z ∈ Icc lo hi, psi r z < 1) : ContinuousOn (Gam r) (Icc lo hi) := by
  have hpsi : ContinuousOn (psi r) (Icc lo hi) :=
    (continuousOn_psi r).mono (fun z hz => show z < 1 from hz.2.trans_lt hhi)
  have hpp : ContinuousOn (fun z => psi r (psi r z)) (Icc lo hi) :=
    (continuousOn_psi r).comp hpsi (fun z hz => show psi r z < 1 from hmap z hz)
  unfold Gam
  refine ContinuousOn.add ?_ ?_
  · refine ContinuousOn.pow (hpp.div continuousOn_id ?_) 2
    intro z hz; exact (hlo.trans_le hz.1).ne'
  · refine hpp.div (continuousOn_const.sub continuousOn_id) ?_
    intro z hz; exact sub_ne_zero.2 (ne_of_gt (hz.2.trans_lt hhi))

/-- Existence part of Lemma `lem:uniqueSS1p`, with `e^{1,B} ∈ (ψ⁻¹(ψ⁻¹(0)), e^{11}_C)` where
`e^{11}_C = z*` is the fixed point of `ψ`. -/
theorem exists_crit {r : ℝ} (hr : 0 < r) :
    ∃ e1A e1B e0B p, IsCrit r e1A e1B e0B p ∧ psiInv r (psiInv r 0) < e1B ∧ e1B < zStar r := by
  obtain ⟨zs0, zs1, zsf, zslt⟩ := zstar_spec hr
  obtain ⟨-, hu1, hu⟩ := psiInv_spec (r := r) (y := 0) (by linarith)
  have hu0 : 0 < psiInv r 0 := psiInv_pos (by linarith)
  obtain ⟨-, hz1, hz⟩ := psiInv_spec (r := r) (y := psiInv r 0) (by linarith)
  have hz0 : 0 < psiInv r (psiInv r 0) := psiInv_pos (by linarith)
  set zs := zStar r
  set u0 := psiInv r 0
  set z0 := psiInv r u0
  have hus : u0 < zs := by
    by_contra hc
    have := psi_le_psi (r := r) zs0.le (not_lt.1 hc) hu1
    rw [zsf, hu] at this; linarith
  have hzs : z0 < zs := lt_of_psi_lt_psi zs0.le hz1 (by rw [hz, zsf]; exact hus)
  have hmap : ∀ z ∈ Icc z0 zs, psi r z < 1 := fun z hz' =>
    (psi_le_psi (hz0.le.trans hz'.1) hz'.2 zs1).trans_lt (by rw [zsf]; exact zs1)
  have hcont := continuousOn_gam hz0 zs1 hmap
  have hG0 : Gam r z0 = 0 := by simp [Gam, hz, hu]
  have hG1 : 1 < Gam r zs := by
    rw [Gam, zsf, zsf, div_self zs0.ne']
    have : 0 < zs / (1 - zs) := div_pos zs0 (by linarith)
    linarith
  obtain ⟨b, ⟨hb0, hb1⟩, hgb⟩ := intermediate_value_Ioo hzs.le hcont ⟨by rw [hG0]; norm_num, hG1⟩
  have hb_pos : 0 < b := hz0.trans hb0
  have hblt : b < 1 := hb1.trans zs1
  set a := psi r b with ha_def
  set c := psi r a with hc_def
  have ha_gt : u0 < a := by rw [← hz]; exact psi_lt_psi hz0.le hb0 hblt
  have ha_pos : 0 < a := hu0.trans ha_gt
  have ha_lt_b : a < b := zslt b hb_pos.le hb1
  have ha1 : a < 1 := ha_lt_b.trans hblt
  have hc_pos : 0 < c := by rw [← hu]; exact psi_lt_psi hu0.le ha_gt ha1
  have hc_lt_a : c < a := zslt a ha_pos.le (ha_lt_b.trans hb1)
  have hc_lt_b : c < b := hc_lt_a.trans ha_lt_b
  have E1 := psi_mul (r := r) ha1
  have E2 := psi_mul (r := r) hblt
  rw [← hc_def] at E1; rw [← ha_def] at E2
  have hpb : c / b * b = c := div_mul_cancel₀ c hb_pos.ne'
  have hG : (c / b) ^ 2 + c / (1 - b) = 1 := hgb
  rw [div_pow, div_add_div _ _ (by positivity) (by linarith), div_eq_one_iff_eq (by
    have : 0 < 1 - b := by linarith
    positivity)] at hG
  have P3 : c ^ 2 + 2 * c * (r + a) = b ^ 2 := by
    have h1b : 0 < 1 - b := by linarith
    have : (1 - b) * (c ^ 2 + 2 * c * (r + a) - b ^ 2) = 0 := by
      linear_combination hG + c * E2
    have := (mul_eq_zero.1 this).resolve_left h1b.ne'
    linarith
  refine ⟨a, b, c, c / b, ⟨?_, ?_, ?_, ?_, ha_pos, ha1, hb_pos, hblt, hc_pos, hc_lt_b,
    div_pos hc_pos hb_pos, (div_lt_one hb_pos).2 hc_lt_b⟩, hb0, hb1⟩
  · simp only [F1A]; rw [hpb]; linarith
  · simp only [F1B]; linarith
  · simp only [F0B]; linarith
  · simp only [Fp]; rw [hpb]; ring

/-- **Lemma E.1 `lem:uniqueSS1p`.** The system `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` has a
unique critical point `(e^{1,A}_*, e^{1,B}_*, e^{0,B}_*, p^B_*)` with
`e^{1,A}_*, e^{1,B}_* ∈ (0,1)`,
`e^{0,B}_* ∈ (0, e^{1,B}_*)` and `p^B_* ∈ (0,1)`. No model inputs are assumed. -/
theorem lem_uniqueSS1p {r : ℝ} (hr : 0 < r) :
    ∃! x : ℝ × ℝ × ℝ × ℝ, IsCrit r x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  obtain ⟨a, b, c, q, h, -⟩ := exists_crit hr
  refine ⟨(a, b, c, q), h, ?_⟩
  rintro ⟨a', b', c', q'⟩ h'
  obtain ⟨rfl, rfl, rfl, rfl⟩ := IsCrit.unique hr h' h
  rfl

/-- At the critical point, `e^{1,B}_* < e^{11}_C = z*` (proof of `lem:uniqueSS1p`). -/
theorem IsCrit.e1B_lt_zstar {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    e1B < zStar r := by
  obtain ⟨a, b, c, q, h', -, hb⟩ := exists_crit hr
  rw [(IsCrit.unique hr h h').2.1]; exact hb

/-! ### Inequalities at the critical point (Lemma SE.7 `lem:e1ASS`) -/

/-- `e^{1,A}_* < e^{1,B}_*` (proof of `lem:uniqueSS1p`). -/
theorem IsCrit.e1A_lt_e1B {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    e1A < e1B := by
  rw [← h.psi_e1B]; exact (zstar_spec hr).2.2.2 _ h.e1B_pos.le (h.e1B_lt_zstar hr)

/-- `e^{0,B}_* < e^{1,A}_*` (proof of `lem:uniqueSS1p`). -/
theorem IsCrit.e0B_lt_e1A {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    e0B < e1A := by
  rw [← h.psi_e1A]
  exact (zstar_spec hr).2.2.2 _ h.e1A_pos.le ((h.e1A_lt_e1B hr).trans (h.e1B_lt_zstar hr))

/-- `½ < e^{1,A}_*` (Lemma `lem:e1ASS` (i)). For `r ≥ 1/4` this is immediate; for `r < 1/4` it
uses `ẑ = ψ⁻¹(1/2)` and the monotonicity of `Γ` as in the paper. (The paper does not split
cases; for `r > 1/4`, `ψ(ψ(ẑ)) < 0` and `ẑ` lies outside the range where `Γ` is monotone.) -/
theorem IsCrit.half_lt_e1A {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    1 / 2 < e1A := by
  have P1 := h.poly1
  have hA0 := h.e1A_pos; have hA1 := h.e1A_lt; have hB0 := h.e0B_pos
  by_contra hc
  replace hc := not_lt.1 hc
  rcases le_or_gt (1 / 4) r with hr4 | hr4
  · nlinarith
  · -- `ẑ = ψ⁻¹(1/2)`
    obtain ⟨hz0, hz1, hz⟩ := psiInv_spec (r := r) (y := 1 / 2) (by linarith)
    set zh := psiInv r (1 / 2)
    have hle : e1B ≤ zh := le_of_psi_le_psi hz0 h.e1B_lt (by rw [h.psi_e1B, hz]; exact hc)
    have hG : 1 ≤ Gam r zh := by
      rcases hle.lt_or_eq with hl | hl
      · have := gam_lt hr h.e1B_pos hl hz1 (by rw [h.psi_e1B]; exact hA0) (by rw [hz]; norm_num)
          (by rw [h.psi_e1B, h.psi_e1A]; exact hB0.le)
        rw [h.gam] at this; exact this.le
      · rw [← hl, h.gam]
    -- `Γ(ẑ) = (5/16 − r − r²)/ẑ² < 1`
    have Ez := psi_mul (r := r) hz1
    rw [hz] at Ez
    have hpsi_half : psi r (1 / 2) = 1 / 4 - r := by simp [psi]; norm_num
    rw [Gam, hz, hpsi_half] at hG
    have hm : 0 < 1 - zh := by linarith
    have hzh : 0 < zh := by
      rcases hz0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at Ez; nlinarith
    have h6 : 3 / 5 < zh := by nlinarith
    have hq : (1 / 4 - r) ^ 2 + (1 + 2 * r) * (1 / 4 - r) < zh ^ 2 := by nlinarith
    rw [div_pow, div_add_div _ _ (by positivity) hm.ne', le_div_iff₀ (by positivity)] at hG
    nlinarith [mul_lt_mul_of_pos_left hq hm]

/-- **Lemma SE.7 `lem:e1ASS`.** At the critical point:
(i) `v^{1,B} < v^{1,A} < ½ < e^{1,A} < e^{1,B}` (with `v^{1,k} = 1 − e^{1,k}`);
(ii) `e^{0,B} > e^{1,B} v^{1,B}`; (iii) `r + e^{1,A} + e^{0,B} > e^{1,B}`. -/
theorem lem_e1ASS {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    (1 - e1B < 1 - e1A ∧ 1 - e1A < 1 / 2 ∧ 1 / 2 < e1A ∧ e1A < e1B) ∧
    e1B * (1 - e1B) < e0B ∧ e1B < r + e1A + e0B := by
  have hAB := h.e1A_lt_e1B hr
  have hA := h.half_lt_e1A hr
  have hB0 := h.e1B_pos; have hB1 := h.e1B_lt; have hc0 := h.e0B_pos
  have hii : e1B * (1 - e1B) < e0B := by
    by_contra hc
    replace hc := not_lt.1 hc
    have h3 := h.eq3
    have k1 : e0B / e1B ≤ 1 - e1B := by rw [div_le_iff₀ hB0]; linarith
    have k2 : e0B / (1 - e1B) ≤ e1B := by rw [div_le_iff₀ (by linarith)]; linarith
    have k3 : (e0B / e1B) ^ 2 ≤ (1 - e1B) ^ 2 :=
      pow_le_pow_left₀ (div_pos hc0 hB0).le k1 2
    nlinarith
  refine ⟨⟨by linarith, by linarith, hA, hAB⟩, hii, ?_⟩
  have P2 := h.poly2
  have : e1B ^ 2 < r + e1A := by nlinarith
  nlinarith

/-! ### Proposition 6 `prop:e1Ae1B` at the critical point -/

/-- **Proposition 6 `prop:e1Ae1B`, critical-point part.** At the critical point the
informed firm `B` exerts more effort, `e^{1,A}_* < e^{1,B}_*`, has a lower continuation value,
`v^{1,A}_* > v^{1,B}_*`, but from an informed party's perspective is better off. With
`χ(z) = z − z²/2` and the informed-perspective equation
(`−v̇^{1,A/B} = χ(e^{1,A}) − (r + e^{1,A} + e^{1,B}) v^{1,A/B}`), the stationary values are
`v^{1,A/B}_* = χ(e^{1,A}_*)/(r + e^{1,A}_* + e^{1,B}_*) < χ(e^{1,B}_*)/(r + e^{1,A}_* + e^{1,B}_*)
= 1 − e^{1,B}_* = v^{1,B}_*`. -/
theorem prop_e1Ae1B_crit {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    e1A < e1B ∧ 1 - e1B < 1 - e1A ∧
    (e1A - 1 / 2 * e1A ^ 2) / (r + e1A + e1B) < (e1B - 1 / 2 * e1B ^ 2) / (r + e1A + e1B) ∧
    (e1B - 1 / 2 * e1B ^ 2) / (r + e1A + e1B) = 1 - e1B := by
  have hAB := h.e1A_lt_e1B hr
  have hA0 := h.e1A_pos
  have hB1 := h.e1B_lt
  have hk : 0 < r + e1A + e1B := by linarith
  refine ⟨hAB, by linarith, ?_, ?_⟩
  · rw [div_lt_div_iff_of_pos_right hk]
    nlinarith [mul_pos (sub_pos.2 hAB) (by linarith : (0:ℝ) < 2 - e1A - e1B)]
  · rw [div_eq_iff hk.ne']; linarith [h.poly2]

/-! ### Linearization at the critical point (Lemmas SE.1 `lem:uniquenu1p`, SE.8 `lem:nunu1p`) -/

/-- The paper's Jacobian `J_A` (proof of `lem:uniquenu1p`), written with
`w_A = r + e^{1,A} + e^{0,B}`, `h^B_A = e^{1,B} − e^{0,B}`, `v^{1,A} = 1 − e^{1,A}`,
`v^{1,B} = 1 − e^{1,B}` substituted. Defined over any commutative ring so that it can be read
over `ℝ` and over `ℂ`. -/
def JA {R : Type*} [CommRing R] (r e1A e1B e0B p : R) : Matrix (Fin 4) (Fin 4) R :=
  !![r + e1A + e0B, -(p * (1 - e1A)), 0, -(e1B * (1 - e1A));
     -(1 - e1B), r + e1A + e0B + (e1B - e0B), 0, 0;
     e0B, -e1B, r + e1A + e0B, 0;
     0, -(p * (1 - p)), 1 - p, -(e1B * (1 - p))]

/-- **The paper's Jacobian is correct.** At the critical point, the Jacobian computed from the
vector field (`jac`, certified by `hasFDerivAt_field`) equals the paper's matrix `J_A`. -/
theorem jac_eq_JA {r e1A e1B e0B p : ℝ} (h : IsCrit r e1A e1B e0B p) :
    jac r ![e1A, e1B, e0B, p] = JA r e1A e1B e0B p := by
  have he := h.e0B_eq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac, JA, he] <;> ring

/-- The Fréchet derivative of the vector field at the critical point is (the linear map of) the
paper's `J_A`. -/
theorem hasFDerivAt_field_crit {r e1A e1B e0B p : ℝ} (h : IsCrit r e1A e1B e0B p) :
    HasFDerivAt (field r) (LinearMap.toContinuousLinearMap (Matrix.toLin' (JA r e1A e1B e0B p)))
      ![e1A, e1B, e0B, p] := by
  rw [← jac_eq_JA h]; exact hasFDerivAt_field r _

/-- The characteristic polynomial `Q_A(λ) = det(J_A − λ I)` in the expanded form of the proof of
`lem:uniquenu1p` (with `w_A + h^B_A = r + e^{1,A} + e^{1,B}`). -/
def QA {R : Type*} [CommRing R] (r e1A e1B e0B p l : R) : R :=
  (r + e1A + e0B - l) ^ 2 * (r + e1A + e1B - l) * (-(e1B - e0B) - l)
  + (1 - e1A) * (1 - e1B) * (e1B * (e1B - e0B) + p * (r + e1A + e0B - l) * l)
  - (1 - e1A) * e0B * (e1B - e0B) * (r + e1A + e1B - l)

/-- The paper's expansion of `det(J_A − λ I)` is correct (using `e^{0,B} = p^B e^{1,B}`). -/
theorem det_JA_sub {R : Type*} [CommRing R] (r e1A e1B p l : R) :
    (JA r e1A e1B (p * e1B) p - l • (1 : Matrix (Fin 4) (Fin 4) R)).det =
      QA r e1A e1B (p * e1B) p l := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, JA, QA, Fin.succAbove, Matrix.submatrix,
    Matrix.one_apply]
  ring

/-- A monic quartic `λ⁴ − d₃ λ³ + d₂ λ² − d₁ λ + d₀`. -/
def quart {R : Type*} [CommRing R] (d3 d2 d1 d0 l : R) : R :=
  l ^ 4 - d3 * l ^ 3 + d2 * l ^ 2 - d1 * l + d0

/-- Division of a quartic by `x² − s x + q`. -/
theorem quart_factor {R : Type*} [CommRing R] (d3 d2 d1 d0 s q x : R) :
    quart d3 d2 d1 d0 x = (x ^ 2 - s * x + q) * (x ^ 2 + (s - d3) * x + (d2 + s * (s - d3) - q))
      + (-d1 + s * (d2 + s * (s - d3) - q) - q * (s - d3)) * x
      + (d0 - q * (d2 + s * (s - d3) - q)) := by
  unfold quart; ring

theorem hasDerivAt_quart (d3 d2 d1 d0 x : ℝ) :
    HasDerivAt (quart d3 d2 d1 d0) (4 * x ^ 3 - 3 * d3 * x ^ 2 + 2 * d2 * x - d1) x := by
  have H := ((((hasDerivAt_pow 4 x).sub ((hasDerivAt_pow 3 x).const_mul d3)).add
    ((hasDerivAt_pow 2 x).const_mul d2)).sub ((hasDerivAt_id x).const_mul d1)).add_const d0
  convert H using 1
  · ext l; simp [quart]
  · simp; ring

/-- A quartic with `d₃ > 0`, `d₂ > 0`, `d₀ < 0` has exactly one non-positive real root `λ₁`;
it is negative and simple (`Q'(λ₁) < 0`). The paper argues via the third derivative on
`(−∞, 0]`; here uniqueness uses the second divided difference
`Q[x, y, 0] = x² + xy + y² − d₃(x + y) + d₂ > 0`. -/
theorem quart_neg_root {d3 d2 d1 d0 : ℝ} (h3 : 0 < d3) (h2 : 0 < d2) (h0 : d0 < 0) :
    ∃ l₁, l₁ < 0 ∧ quart d3 d2 d1 d0 l₁ = 0 ∧
      (∀ l, l ≤ 0 → quart d3 d2 d1 d0 l = 0 → l = l₁) ∧
      4 * l₁ ^ 3 - 3 * d3 * l₁ ^ 2 + 2 * d2 * l₁ - d1 < 0 := by
  set M := 1 + |d1| + |d0| with hMdef
  have ha1 := abs_nonneg d1; have ha0 := abs_nonneg d0
  have hM : 1 ≤ M := by linarith
  have hQM : 0 < quart d3 d2 d1 d0 (-M) := by
    unfold quart
    have k1 : -|d1| * M ≤ d1 * M := mul_le_mul_of_nonneg_right (neg_abs_le d1) (by linarith)
    have k2 : -|d0| ≤ d0 := neg_abs_le d0
    have k3 : 1 + |d1| * M + |d0| ≤ M ^ 2 := by nlinarith
    have k4 : M ^ 2 ≤ M ^ 4 := by
      have : 1 ≤ M ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg M)]
    have k5 : 0 ≤ d3 * M ^ 3 := by positivity
    have k6 : 0 ≤ d2 * M ^ 2 := by positivity
    nlinarith
  have hQ0 : quart d3 d2 d1 d0 0 = d0 := by simp [quart]
  have hc : ContinuousOn (quart d3 d2 d1 d0) (Icc (-M) 0) := by
    unfold quart; fun_prop
  obtain ⟨l₁, ⟨hl1, hl2⟩, hl⟩ :=
    intermediate_value_Ioo' (by linarith) hc ⟨by rw [hQ0]; exact h0, hQM⟩
  -- divided differences
  have dd : ∀ x y : ℝ, y * quart d3 d2 d1 d0 x - x * quart d3 d2 d1 d0 y + (x - y) * d0
      = x * y * (x - y) * (x ^ 2 + x * y + y ^ 2 - d3 * (x + y) + d2) := by
    intro x y; unfold quart; ring
  have dq : ∀ x : ℝ, d0 - quart d3 d2 d1 d0 x + x * (4 * x ^ 3 - 3 * d3 * x ^ 2 + 2 * d2 * x - d1)
      = x ^ 2 * (3 * x ^ 2 - 2 * d3 * x + d2) := by
    intro x; unfold quart; ring
  refine ⟨l₁, hl2, hl, ?_, ?_⟩
  · intro l hl0 hlq
    have hl0' : l < 0 := by
      rcases hl0.lt_or_eq with h' | h'
      · exact h'
      · rw [h', hQ0] at hlq; linarith
    by_contra hne
    have := dd l l₁
    rw [hl, hlq] at this
    have hR : 0 < l ^ 2 + l * l₁ + l₁ ^ 2 - d3 * (l + l₁) + d2 := by nlinarith
    have hll : 0 < l * l₁ := mul_pos_of_neg_of_neg hl0' hl2
    have hsub : l - l₁ ≠ 0 := sub_ne_zero.2 hne
    have : d0 = l * l₁ * (l ^ 2 + l * l₁ + l₁ ^ 2 - d3 * (l + l₁) + d2) := by
      apply mul_left_cancel₀ hsub; linear_combination this
    have : 0 < d0 := by rw [this]; exact mul_pos hll hR
    linarith
  · have := dq l₁
    rw [hl] at this
    have hR : 0 < l₁ ^ 2 * (3 * l₁ ^ 2 - 2 * d3 * l₁ + d2) := by
      have k1 : 0 < 3 * l₁ ^ 2 - 2 * d3 * l₁ + d2 := by nlinarith
      have k2 : 0 < l₁ ^ 2 := by nlinarith
      exact mul_pos k2 k1
    nlinarith

/-- A quartic with real coefficients, `d₃ > 0`, `d₀ < 0` and `Q(d₃) > 0` has no non-real complex
root with non-positive real part. This is the Vieta argument of the paper made explicit: such a
root `z` forces the factorization `Q(x) = |x − z|² (x² + (2 Re z − d₃) x + d)` on `ℝ` with `d < 0`,
whence `Q(d₃) < 0`. -/
theorem quart_complex_root {d3 d2 d1 d0 : ℝ} (h3 : 0 < d3) (h0 : d0 < 0)
    (hQ : 0 < quart d3 d2 d1 d0 d3) (z : ℂ) (hz : quart (d3 : ℂ) d2 d1 d0 z = 0)
    (hre : z.re ≤ 0) : z.im = 0 := by
  by_contra him
  set a := z.re with ha
  set b := z.im with hb
  have key := quart_factor (d3 : ℂ) d2 d1 d0 (2 * a : ℝ) (a ^ 2 + b ^ 2 : ℝ) z
  have hz2 : z ^ 2 - ((2 * a : ℝ) : ℂ) * z + ((a ^ 2 + b ^ 2 : ℝ) : ℂ) = 0 := by
    apply Complex.ext <;> simp [pow_two, ha, hb] <;> ring
  rw [hz2, zero_mul, zero_add, hz] at key
  set α : ℝ := -d1 + 2 * a * (d2 + 2 * a * (2 * a - d3) - (a ^ 2 + b ^ 2))
    - (a ^ 2 + b ^ 2) * (2 * a - d3) with hα
  set β : ℝ := d0 - (a ^ 2 + b ^ 2) * (d2 + 2 * a * (2 * a - d3) - (a ^ 2 + b ^ 2)) with hβ
  push_cast at key
  have hkey : (α : ℂ) * z + β = 0 := by rw [hα, hβ]; push_cast; linear_combination -key
  have him' := congrArg Complex.im hkey
  have hre' := congrArg Complex.re hkey
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
    Complex.zero_re] at him' hre'
  have hα0 : α = 0 := (mul_eq_zero.1 him').resolve_right him
  rw [hα0, zero_mul, zero_add] at hre'
  have hq : 0 < a ^ 2 + b ^ 2 := by have := sq_pos_of_ne_zero him; positivity
  -- real factorization at `x = 0` and `x = d₃`
  have e0 := quart_factor d3 d2 d1 d0 (2 * a) (a ^ 2 + b ^ 2) 0
  have e3 := quart_factor d3 d2 d1 d0 (2 * a) (a ^ 2 + b ^ 2) d3
  rw [← hα, ← hβ, hα0, hre'] at e0 e3
  have hd : d2 + 2 * a * (2 * a - d3) - (a ^ 2 + b ^ 2) < 0 := by
    simp [quart] at e0; nlinarith
  have : quart d3 d2 d1 d0 d3 < 0 := by
    rw [e3]
    have k1 : 0 < d3 ^ 2 - 2 * a * d3 + (a ^ 2 + b ^ 2) := by nlinarith
    have k2 : d3 ^ 2 + (2 * a - d3) * d3 + (d2 + 2 * a * (2 * a - d3) - (a ^ 2 + b ^ 2)) < 0 := by
      nlinarith
    nlinarith
  linarith

/-- Eigenvalues of a matrix are the zeros of `det(M − μ I)`. -/
theorem hasEigenvalue_iff_det {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n K) (μ : K) :
    Module.End.HasEigenvalue (Matrix.toLin' M) μ ↔ (M - μ • (1 : Matrix n n K)).det = 0 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hne⟩
    refine ⟨v, hne, ?_⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hv
    rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  · rintro ⟨v, hne, hv⟩
    refine ⟨v, ?_, hne⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv

/-- Coefficients of `Q_A(λ) = λ⁴ − d₃ λ³ + d₂ λ² − d₁ λ + d₀` (proof of `lem:uniquenu1p`), with
`w = w_A`, `h = h^B_A`: `d₃ = 3w`. -/
def cd3 {R : Type*} [CommRing R] (r e1A _e1B e0B _p : R) : R := 3 * (r + e1A + e0B)

/-- `d₂ = 3w² − h² − h w − v^{1,A} v^{1,B} p^B`. -/
def cd2 {R : Type*} [CommRing R] (r e1A e1B e0B p : R) : R :=
  3 * (r + e1A + e0B) ^ 2 - (e1B - e0B) ^ 2 - (e1B - e0B) * (r + e1A + e0B)
    - (1 - e1A) * (1 - e1B) * p

/-- `d₁ = w³ − 2wh(w + h) − v^{1,A} v^{1,B} p^B w − v^{1,A} e^{0,B} h`. -/
def cd1 {R : Type*} [CommRing R] (r e1A e1B e0B p : R) : R :=
  (r + e1A + e0B) ^ 3 - 2 * (r + e1A + e0B) * (e1B - e0B) * (r + e1A + e1B)
    - (1 - e1A) * (1 - e1B) * p * (r + e1A + e0B) - (1 - e1A) * e0B * (e1B - e0B)

/-- `d₀ = Q_A(0) = h [−w²(w + h) + v^{1,A} v^{1,B} e^{1,B} − v^{1,A} e^{0,B} (w + h)]`. -/
def cd0 {R : Type*} [CommRing R] (r e1A e1B e0B _p : R) : R :=
  (e1B - e0B) * (-(r + e1A + e0B) ^ 2 * (r + e1A + e1B) + (1 - e1A) * (1 - e1B) * e1B
    - (1 - e1A) * e0B * (r + e1A + e1B))

theorem QA_eq_quart {R : Type*} [CommRing R] (r e1A e1B e0B p l : R) :
    QA r e1A e1B e0B p l = quart (cd3 r e1A e1B e0B p) (cd2 r e1A e1B e0B p)
      (cd1 r e1A e1B e0B p) (cd0 r e1A e1B e0B p) l := by
  unfold QA quart cd3 cd2 cd1 cd0; ring

/-- Signs of the coefficients at the critical point (proof of `lem:uniquenu1p`):
`d₃ > 0`, `d₂ > 0`, `d₀ < 0` and `Q_A(3 w_A) > 0`. -/
theorem IsCrit.coeff_signs {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    0 < cd3 r e1A e1B e0B p ∧ 0 < cd2 r e1A e1B e0B p ∧ cd0 r e1A e1B e0B p < 0 ∧
      0 < QA r e1A e1B e0B p (cd3 r e1A e1B e0B p) := by
  obtain ⟨⟨hvv, hvA, hA, hAB⟩, hii, hiii⟩ := lem_e1ASS hr h
  have hB1 := h.e1B_lt; have hc0 := h.e0B_pos; have hcB := h.e0B_lt
  have hp0 := h.p_pos; have hp1 := h.p_lt
  set w := r + e1A + e0B with hw
  set hh := e1B - e0B with hhh
  set vA := 1 - e1A with hvA_def
  set vB := 1 - e1B with hvB_def
  have hw0 : 0 < w := by linarith
  have hh0 : 0 < hh := by linarith
  have hhw : hh < w := by linarith
  have hvB0 : 0 < vB := by linarith
  have hvAw : vA < w := by linarith
  have hvBw : vB < w := by linarith
  have hvv' : vA * vB < w ^ 2 := by nlinarith
  have hvvp : vA * vB * p < w ^ 2 := by nlinarith [mul_pos (by linarith : (0:ℝ) < vA) hvB0]
  have hvAB0 : 0 < vA * vB := mul_pos (by linarith) hvB0
  refine ⟨by simp only [cd3]; linarith, ?_, ?_, ?_⟩
  · simp only [cd2]
    rw [← hw, ← hhh, ← hvA_def, ← hvB_def]
    nlinarith
  · simp only [cd0]
    have e1 : r + e1A + e1B = w + hh := by rw [hw, hhh]; ring
    rw [← hw, ← hhh, ← hvA_def, ← hvB_def, e1]
    have k1 : vA * vB * e1B < w ^ 2 * (w + hh) := by
      have : e1B < w + hh := by linarith
      calc vA * vB * e1B < w ^ 2 * e1B := mul_lt_mul_of_pos_right hvv' (by linarith)
        _ < w ^ 2 * (w + hh) := mul_lt_mul_of_pos_left this (by positivity)
    have k2 : 0 < vA * e0B * (w + hh) := by
      have : 0 < vA := by linarith
      have : 0 < w + hh := by linarith
      positivity
    have : -w ^ 2 * (w + hh) + vA * vB * e1B - vA * e0B * (w + hh) < 0 := by linarith
    nlinarith
  · simp only [QA, cd3]
    have e1 : r + e1A + e1B = w + hh := by rw [hw, hhh]; ring
    rw [← hw, ← hhh, ← hvA_def, ← hvB_def, e1]
    have expand : (w - 3 * w) ^ 2 * (w + hh - 3 * w) * (-hh - 3 * w)
        + vA * vB * (e1B * hh + p * (w - 3 * w) * (3 * w))
        - vA * e0B * hh * (w + hh - 3 * w)
        = 4 * w ^ 2 * ((2 * w - hh) * (3 * w + hh)) + vA * vB * e1B * hh
          - 6 * w ^ 2 * (vA * vB * p) + vA * e0B * hh * (2 * w - hh) := by ring
    rw [expand]
    have T1 : w * (3 * w) < (2 * w - hh) * (3 * w + hh) := by nlinarith
    have T1' : 4 * w ^ 2 * (w * (3 * w)) < 4 * w ^ 2 * ((2 * w - hh) * (3 * w + hh)) :=
      mul_lt_mul_of_pos_left T1 (by positivity)
    have T2 : 0 < vA * vB * e1B * hh := by
      have := h.e1B_pos; positivity
    have T3 : 6 * w ^ 2 * (vA * vB * p) < 6 * w ^ 2 * w ^ 2 :=
      mul_lt_mul_of_pos_left hvvp (by positivity)
    have T4 : 0 < vA * e0B * hh * (2 * w - hh) := by
      have : 0 < vA := by linarith
      have : 0 < 2 * w - hh := by linarith
      positivity
    nlinarith

/-- **Lemma SE.1 `lem:uniquenu1p`.** At the critical point, the Jacobian `J_A`
(which is the derivative of the vector field there: `hasFDerivAt_field_crit`) has exactly one
eigenvalue with non-positive real part, `λ₁ < 0`; it is real and a simple root of
`det(J_A − λ I)`. All other (complex) eigenvalues have positive real part, so, counted with
algebraic multiplicity, `J_A` has one negative eigenvalue and three with positive real part.
No model inputs are assumed. -/
theorem lem_uniquenu1p {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    ∃ l₁ : ℝ, l₁ < 0 ∧
      Module.End.HasEigenvalue (Matrix.toLin' (JA r e1A e1B e0B p)) l₁ ∧
      (∀ l : ℝ, l ≤ 0 → Module.End.HasEigenvalue (Matrix.toLin' (JA r e1A e1B e0B p)) l →
        l = l₁) ∧
      (∀ z : ℂ, Module.End.HasEigenvalue
          (Matrix.toLin' (JA (r : ℂ) (e1A : ℂ) (e1B : ℂ) (e0B : ℂ) (p : ℂ))) z →
          z = (l₁ : ℂ) ∨ 0 < z.re) ∧
      ∃ q', HasDerivAt (fun l : ℝ => (JA r e1A e1B e0B p - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det)
        q' l₁ ∧ q' < 0 := by
  obtain ⟨hd3, hd2, hd0, hQ⟩ := h.coeff_signs hr
  rw [QA_eq_quart] at hQ
  have he := h.e0B_eq
  have hdet : ∀ l : ℝ, (JA r e1A e1B e0B p - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det =
      quart (cd3 r e1A e1B e0B p) (cd2 r e1A e1B e0B p) (cd1 r e1A e1B e0B p)
        (cd0 r e1A e1B e0B p) l := by
    intro l; rw [← QA_eq_quart, he, det_JA_sub]
  have hdetC : ∀ z : ℂ, (JA (r : ℂ) (e1A : ℂ) (e1B : ℂ) (e0B : ℂ) (p : ℂ) -
      z • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      quart ((cd3 r e1A e1B e0B p : ℝ) : ℂ) (cd2 r e1A e1B e0B p : ℝ) (cd1 r e1A e1B e0B p : ℝ)
        (cd0 r e1A e1B e0B p : ℝ) z := by
    intro z
    have heC : (e0B : ℂ) = (p : ℂ) * e1B := by rw [he]; push_cast; ring
    rw [heC, det_JA_sub, QA_eq_quart, he]
    simp only [cd3, cd2, cd1, cd0]; push_cast; ring_nf
  obtain ⟨l₁, hl1, hroot, huniq, hder⟩ := quart_neg_root hd3 hd2 hd0
  refine ⟨l₁, hl1, ?_, ?_, ?_, ?_⟩
  · rw [hasEigenvalue_iff_det, hdet]; exact hroot
  · intro l hl hev
    rw [hasEigenvalue_iff_det, hdet] at hev
    exact huniq l hl hev
  · intro z hz
    rw [hasEigenvalue_iff_det, hdetC] at hz
    rcases le_or_gt z.re 0 with hre | hre
    · left
      have him := quart_complex_root hd3 hd0 hQ z hz hre
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have hreal : quart (cd3 r e1A e1B e0B p) (cd2 r e1A e1B e0B p) (cd1 r e1A e1B e0B p)
          (cd0 r e1A e1B e0B p) z.re = 0 := by
        have := hz; rw [hz'] at this; unfold quart at this ⊢; exact_mod_cast this
      rw [hz', huniq z.re hre hreal]
    · right; exact hre
  · refine ⟨_, ?_, hder⟩
    have : (fun l : ℝ => (JA r e1A e1B e0B p - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det) =
        quart (cd3 r e1A e1B e0B p) (cd2 r e1A e1B e0B p) (cd1 r e1A e1B e0B p)
          (cd0 r e1A e1B e0B p) := funext hdet
    rw [this]; exact hasDerivAt_quart _ _ _ _ _

/-- **Lemma SE.8 `lem:nunu1p`.** An eigenvector `μ = (μ^{1,A}, μ^{1,B}, μ^{0,B}, μ^{p,B})`
of `J_A` for a negative eigenvalue `λ` (in particular for `λ₁` of `lem_uniquenu1p`) has
`μ^{p,B} ≠ 0`, `μ^{1,A}/μ^{p,B} > 0`, `μ^{1,B}/μ^{p,B} > 0` and `μ^{0,B}/μ^{p,B} < 0`. -/
theorem lem_nunu1p {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) {l : ℝ}
    (hl : l < 0) {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r e1A e1B e0B p).mulVec μ = l • μ) :
    μ 3 ≠ 0 ∧ 0 < μ 0 / μ 3 ∧ 0 < μ 1 / μ 3 ∧ μ 2 / μ 3 < 0 := by
  obtain ⟨⟨hvv, hvA, hA, hAB⟩, hii, hiii⟩ := lem_e1ASS hr h
  have hB1 := h.e1B_lt; have hc0 := h.e0B_pos; have hcB := h.e0B_lt
  have hp0 := h.p_pos; have hp1 := h.p_lt; have hB0 := h.e1B_pos
  have c0 := congrFun hev 0
  have c1 := congrFun hev 1
  have c2 := congrFun hev 2
  simp only [Matrix.mulVec, dotProduct, JA, neg_sub, add_add_sub_cancel, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Fin.sum_univ_four, Matrix.cons_val_one, neg_mul, Matrix.cons_val, zero_mul, add_zero,
    Pi.smul_apply, smul_eq_mul] at c0 c1 c2
  set w := r + e1A + e0B with hw
  set vA := 1 - e1A with hvA_def
  set vB := 1 - e1B with hvB_def
  have hvB0 : 0 < vB := by linarith
  have hvA0 : 0 < vA := by linarith
  have hwl : w < w - l := by linarith
  have hwhl : 1 < r + e1A + e1B - l := by linarith
  have hK : 0 < (w - l) * (r + e1A + e1B - l) - p * vA * vB := by
    have k1 : w ^ 2 < (w - l) * (r + e1A + e1B - l) := by nlinarith
    have k2 : p * vA * vB < w ^ 2 := by nlinarith [mul_pos hvA0 hvB0]
    linarith
  set K := (w - l) * (r + e1A + e1B - l) - p * vA * vB with hK_def
  have eqA : K * μ 1 = e1B * vA * vB * μ 3 := by
    rw [hK_def, hw, hvA_def, hvB_def]; linear_combination (1 - e1B) * c0 + (r + e1A + e0B - l) * c1
  have eqB : vB * μ 0 = (r + e1A + e1B - l) * μ 1 := by
    rw [hvB_def]; linear_combination -c1
  have eqC : (e0B * (r + e1A + e1B - l) - e1B * vB) * μ 1 + (w - l) * vB * μ 2 = 0 := by
    rw [hw, hvB_def]; linear_combination (1 - e1B) * c2 + e0B * c1
  have hD : 0 < e0B * (r + e1A + e1B - l) - e1B * vB := by nlinarith
  have h3 : μ 3 ≠ 0 := by
    intro h3
    rw [h3, mul_zero] at eqA
    have m1 : μ 1 = 0 := (mul_eq_zero.1 eqA).resolve_left hK.ne'
    rw [m1, mul_zero] at eqB
    have m0 : μ 0 = 0 := (mul_eq_zero.1 eqB).resolve_left hvB0.ne'
    rw [m1, mul_zero, zero_add] at eqC
    have m2 : μ 2 = 0 :=
      (mul_eq_zero.1 eqC).resolve_left (mul_pos (by linarith : (0:ℝ) < w - l) hvB0).ne'
    apply hμ
    funext i; fin_cases i <;> simp [m0, m1, m2, h3]
  have r1 : μ 1 / μ 3 = e1B * vA * vB / K := by
    rw [div_eq_div_iff h3 hK.ne']; linarith
  have r1pos : 0 < μ 1 / μ 3 := by rw [r1]; positivity
  have r0 : μ 0 / μ 3 = (r + e1A + e1B - l) / vB * (μ 1 / μ 3) := by
    have : μ 0 = (r + e1A + e1B - l) * μ 1 / vB := by
      rw [eq_div_iff hvB0.ne']; linarith
    rw [this]; ring
  have r2 : μ 2 / μ 3 =
      -((e0B * (r + e1A + e1B - l) - e1B * vB) / ((w - l) * vB)) * (μ 1 / μ 3) := by
    have hwlvB : (w - l) * vB ≠ 0 := (mul_pos (by linarith : (0:ℝ) < w - l) hvB0).ne'
    have : μ 2 = -((e0B * (r + e1A + e1B - l) - e1B * vB) * μ 1) / ((w - l) * vB) := by
      rw [eq_div_iff hwlvB]; linarith
    rw [this]; ring
  refine ⟨h3, ?_, r1pos, ?_⟩
  · rw [r0]; have : 0 < r + e1A + e1B - l := by linarith
    positivity
  · rw [r2]
    have : 0 < (e0B * (r + e1A + e1B - l) - e1B * vB) / ((w - l) * vB) := by
      have : 0 < w - l := by linarith
      positivity
    nlinarith

/-- `ψ(z)/z` is strictly increasing on `(0, 1)`, in cross-multiplied form. -/
theorem psi_mul_lt {r b b' : ℝ} (hr : 0 < r) (hb : 0 < b) (hbb : b < b') (hb1 : b' < 1) :
    psi r b * b' < psi r b' * b := by
  have E1 := psi_mul (r := r) (hbb.trans hb1)
  have E2 := psi_mul (r := r) hb1
  have : 4 * (1 - b) * (1 - b') * (psi r b * b' - psi r b' * b)
      = -2 * b * b' * (b' - b) - 4 * r * (1 - b) * (1 - b') * (b' - b) := by
    linear_combination (2 * (1 - b') * b') * E1 + (-2 * (1 - b) * b) * E2
  have h1 : 0 < 1 - b := by linarith
  have h2 : 0 < 1 - b' := by linarith
  have h3 : 0 < b' - b := by linarith
  have hpos : 0 < 4 * (1 - b) * (1 - b') := by positivity
  have hneg : -2 * b * b' * (b' - b) - 4 * r * (1 - b) * (1 - b') * (b' - b) < 0 := by
    have : 0 < b * b' * (b' - b) := by have := hb.trans hbb; positivity
    have : 0 < r * (1 - b) * (1 - b') * (b' - b) := by positivity
    linarith
  nlinarith

end

end RevealingRR.Asymmetric
