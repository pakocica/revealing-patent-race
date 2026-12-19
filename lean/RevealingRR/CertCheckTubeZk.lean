import RevealingRR.CertCheckTubeZ

/-!
# CertCheckTubeZk: the natural-fraction residual check on chart tubes with `k > 0`

`CertCheckTubeZ.residual_of_resChkF` covers `θ₀` constant (`k = 0`). The unbounded chart tubes
(design (a) `S`, `A`; srcnc `T7S`, `T7A`, `T8`) have `θ₀ = chartθ₀ θ₀_z k ρ = θ₀_z s^k`: here the
same glue with the second polynomial variable `x = s = σ₀ + σ₁ v = sChart ρ`, the bound
`Σᵢ hᵢ² ≤ (Σᵢ bᵢ) s^{2k}` of `sqSum_le_of_chksF`, and `Σᵢ bᵢ ≤ θ₀_z²`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
open RevealingRR.CertCheck.PolyZ

/-- **(H1) on a chart tube from the natural-fraction check**, `θ₀ = chartθ₀ θ₀_z k`, one kernel
declaration per component (`resChkF σ₀ σ₁ k`), `σ₀ + σ₁ vOf = s = sChart ρ`. -/
theorem residual_of_resChkFk {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax : ℝ → ℝ} (σ0 σ1 : ℚ) (k : ℕ) (es : List Ex) (envP : List LF) (bs : List (ℕ × ℕ))
    (θz : ℝ) (hchk : List.Forall₂ (fun e b => resChkF σ0 σ1 k e envP b.1 b.2 = true) es bs)
    (uOf vOf : ℝ → ℝ → ℝ) (envOf : ℝ → ℝ → List ℝ) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (hS : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), (σ0 : ℝ) + σ1 * vOf ρ p = sChart ρ)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun y => evLF y (uOf ρ p) (sChart ρ)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : bsum bs ≤ θz ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ chartθ₀ θz k ρ ^ 2 := by
  intro ρ hρ p hp
  have hs : 0 < sChart ρ := by unfold sChart; have := hJ ρ hρ; positivity
  have hs' : (σ0 : ℝ) + σ1 * vOf ρ p ≠ 0 := by rw [hS ρ hρ p hp]; exact hs.ne'
  have h := sqSum_le_of_chksF σ0 σ1 k envP (hu ρ hρ p hp) (hv ρ hρ p hp) hs' es bs hchk
  rw [hS ρ hρ p hp, henv ρ hρ p hp] at h
  refine (hreify ρ hρ p hp).trans (h.trans ?_)
  unfold chartθ₀
  rw [mul_pow, ← pow_mul, mul_comm k 2]
  exact mul_le_mul_of_nonneg_right hθ (by positivity)

end RevealingRR.CertCheck.TubeCert
