import RevealingRR.CertCheckFamChart

/-!
# CertCheckFamRhoX: the polygon and constant sub-fields of `RhoXIneqs`

`N7bT.RhoXIneqs` (`N7bRhoXTube.lean`) has,
besides its five cube fields (`CertCheckFam` §6), ten sub-fields about constants and affine
functions of `ρ`:

* `poly_shape`, `signs`, `pts`, `left1`, `left2`, `right`: rational or linear in the data; at the
  data they are `norm_num` / `linarith` one-liners;
* `top`, `GMc`, `J`: nonlinear (products, `1/k`, `1/d`) but monotone on their boxes; `top_of`,
  `gmc_of`, `j_of` reduce each to one rational vertex inequality (`norm_num`);
* `pS_loc`: `ρ < ρ_S(p_lo(ρ))`, `ρ_S(φ(ρ)) ≤ ρ` with `ρ_S = Tube.rhoSq` are rational functions of
  `ρ`; `pSlocGoal` is the goal (a Lean term), `pSloc_of` the glue (`checkGA_sound`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.FamRhoX

open Set RevealingRR.Tube RevealingRR.CertCheck

/-- **`top`** from its minimum vertex: `−k(φ + fX) + H h ≥ −k_h(φ_h + f_l X_R) + H_l h`. -/
theorem top_of {kl kh φl φh fl fh Xtl XR Hl Hh h : ℝ} (hkl : 0 < kl) (hfl : 0 < fl) (hXR : XR < 0)
    (hh : 0 < h) (hM : 0 ≤ φh + fl * XR) (hv : 0 < -kh * (φh + fl * XR) + Hl * h) :
    ∀ k ∈ Icc kl kh, ∀ φ ∈ Icc φl φh, ∀ f ∈ Icc fl fh, ∀ X ∈ Icc Xtl XR, ∀ H ∈ Icc Hl Hh,
      0 < -k * (φ + f * X) + H * h := by
  intro k hk φ hφ f hf X hX H hH
  have hk0 : 0 < k := hkl.trans_le hk.1
  have hX0 : X < 0 := hX.2.trans_lt hXR
  have e1 : f * X ≤ fl * X := mul_le_mul_of_nonpos_right hf.1 hX0.le
  have e2 : fl * X ≤ fl * XR := mul_le_mul_of_nonneg_left hX.2 hfl.le
  have hm : φ + f * X ≤ φh + fl * XR := by linarith [hφ.2]
  have e3 : k * (φ + f * X) ≤ k * (φh + fl * XR) := mul_le_mul_of_nonneg_left hm hk0.le
  have e4 : k * (φh + fl * XR) ≤ kh * (φh + fl * XR) := mul_le_mul_of_nonneg_right hk.2 hM
  have e5 : Hl * h ≤ H * h := mul_le_mul_of_nonneg_right hH.1 hh.le
  nlinarith

/-- **`GMc`** from its minimum vertex: `γ + gX − h(1 + 1/k) ≥ γ_l + g_h X_R − h(1 + 1/k_l)`
(`g ≤ g_h < 0`, `X ≤ X_R < 0`, `k ≥ k_l > 0`). -/
theorem gmc_of {γl γh gl gh XL XR kl kh h : ℝ} (hgh : gh < 0) (hXR : XR < 0) (hkl : 0 < kl)
    (hh : 0 < h) (hv : 0 < γl + gh * XR - h * (1 + 1 / kl)) :
    ∀ γ ∈ Icc γl γh, ∀ g ∈ Icc gl gh, ∀ X ∈ Icc XL XR, ∀ k ∈ Icc kl kh,
      0 < γ + g * X - h * (1 + 1 / k) := by
  intro γ hγ g hg X hX k hk
  have hk0 : 0 < k := hkl.trans_le hk.1
  have hX0 : X < 0 := hX.2.trans_lt hXR
  have e1 : gh * X ≤ g * X := mul_le_mul_of_nonpos_right hg.2 hX0.le
  have e2 : gh * XR ≤ gh * X := mul_le_mul_of_nonpos_left hX.2 hgh.le
  have e3 : 1 / k ≤ 1 / kl := one_div_le_one_div_of_le hkl hk.1
  have e4 : h * (1 + 1 / k) ≤ h * (1 + 1 / kl) := mul_le_mul_of_nonneg_left (by linarith) hh.le
  linarith [hγ.1]

/-- **`J`** from its vertices: `1/d ∈ [1/d_h, 1/d_l]` (`d_l ≤ d ≤ d_h < 0`), `σ < 0 < Q`, and
`(1/d) σ Q ≤ (1/d_h) σ_l Q_h`. -/
theorem j_of {dl dh σl σh Ql Qh Xtl XR h : ℝ} (hdh : dh < 0) (hσh : σh < 0) (hQl : 0 < Ql)
    (hv1 : Xtl < 1 / dh) (hv2 : 1 / dl < XR) (hv3 : 1 / dh * σl * Qh < h) :
    ∀ d ∈ Icc dl dh, ∀ σ ∈ Icc σl σh, ∀ Q ∈ Icc Ql Qh,
      Xtl < 1 / d ∧ 1 / d < XR ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < h := by
  intro d hd σ hσ Q hQ
  have hd0 : d < 0 := hd.2.trans_lt hdh
  have i1 : 1 / dh ≤ 1 / d := one_div_le_one_div_of_neg_of_le hdh hd.2
  have i2 : 1 / d ≤ 1 / dl := one_div_le_one_div_of_neg_of_le hd0 hd.1
  have hid : 1 / d < 0 := by rw [one_div]; exact inv_lt_zero.2 hd0
  have hσ0 : σ < 0 := hσ.2.trans_lt hσh
  have hQ0 : 0 < Q := hQl.trans_le hQ.1
  have hp : 0 < 1 / d * σ := mul_pos_of_neg_of_neg hid hσ0
  refine ⟨hv1.trans_le i1, i2.trans_lt hv2, mul_pos hp hQ0, ?_⟩
  -- (−1/d)(−σ) Q ≤ (−1/d_h)(−σ_l) Q_h
  have a1 : 0 ≤ -(1 / d) := by linarith
  have a2 : -(1 / d) ≤ -(1 / dh) := by linarith
  have b2 : -σ ≤ -σl := by linarith [hσ.1]
  have b1 : 0 ≤ -σ := by linarith
  have c1 : -(1 / d) * -σ ≤ -(1 / dh) * -σl := mul_le_mul a2 b2 b1 (by linarith)
  have c2 : -(1 / d) * -σ * Q ≤ -(1 / dh) * -σl * Qh :=
    mul_le_mul c1 hQ.2 hQ0.le (by nlinarith)
  have e : 1 / d * σ * Q = -(1 / d) * -σ * Q := by ring
  have e' : 1 / dh * σl * Qh = -(1 / dh) * -σl * Qh := by ring
  linarith

/-! ## `pS_loc`: the two `rhoSq` conjuncts -/

/-- `rhoSq` as an expression (verbatim `Tube.rhoSq`). -/
def rhoSqEx (q : Ex) : Ex :=
  .div (.mul (.sub .one (.pow q 2)) (.sub .one (.mul (.nat 3) (.pow q 2))))
    (.mul (.mul (.nat 2) q) (.sub (.add .one q) (.pow q 2)))

theorem rhoSqEx_eval (q : Ex) (env : List ℝ) : (rhoSqEx q).eval env = rhoSq (q.eval env) := by
  simp only [rhoSqEx, Ex.eval, rhoSq]
  push_cast
  ring

/-- An affine function `c₀ + c₁ ρ` of `ρ = var 0`. -/
def affEx (c0 c1 : ℚ) : Ex := .add (.rat c0) (.mul (.rat c1) (.var 0))

/-- **The goal of the `rhoSq` part of `pS_loc`** on `ρ ∈ [a, b]`: `ρ_S(p_lo(ρ)) − ρ > 0` and
`ρ − ρ_S(φ(ρ)) > 0`. -/
def pSlocGoal (l0 l1 f0 f1 : ℚ) : Goal :=
  .and (.pos (.sub (rhoSqEx (affEx l0 l1)) (.var 0))) (.pos (.sub (.var 0) (rhoSqEx (affEx f0 f1))))

/-- **`pS_loc`, the `rhoSq` conjuncts**, for affine `plo`, `phi`, from the goal `pSlocGoal`. -/
theorem pSloc_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (plo phi : ℝ → ℝ)
    (l0 l1 f0 f1 : ℚ) (hl : ∀ ρ, plo ρ = (l0 : ℝ) + (l1 : ℝ) * ρ)
    (hf : ∀ ρ, phi ρ = (f0 : ℝ) + (f1 : ℝ) * ρ)
    (H : ∀ ρ : ℝ, ρ ∈ Icc a b → (pSlocGoal l0 l1 f0 f1).holds [ρ]) :
    ∀ ρ ∈ K, ρ < rhoSq (plo ρ) ∧ rhoSq (phi ρ) ≤ ρ := by
  intro ρ hρ
  obtain ⟨g1, g2⟩ := H ρ (hK ρ hρ)
  change 0 < (rhoSqEx (affEx l0 l1)).eval [ρ] - ρ at g1
  change 0 < ρ - (rhoSqEx (affEx f0 f1)).eval [ρ] at g2
  rw [rhoSqEx_eval] at g1 g2
  have e1 : (affEx l0 l1).eval [ρ] = plo ρ := by rw [hl]; rfl
  have e2 : (affEx f0 f1).eval [ρ] = phi ρ := by rw [hf]; rfl
  rw [e1] at g1
  rw [e2] at g2
  exact ⟨by linarith, by linarith⟩

end RevealingRR.CertCheck.FamRhoX
