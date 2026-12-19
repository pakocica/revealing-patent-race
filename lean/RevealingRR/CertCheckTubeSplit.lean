import RevealingRR.CertCheckTubeChart

/-!
# CertCheckTubeSplit: plain-box residual (H1), one kernel declaration per component

`CertCheckTube.residual_of_resCheck` checks `Σᵢ hᵢ²` in one kernel declaration; for the larger
centres (degree (16, 8), srcnc `W1`–`W5`) the peak memory of one declaration is that of all three
residual polynomials. Here the check is split as in `CertCheckTubeChart` §5 (chart version):
`resCheck [hᵢ] env bᵢ` per component and `Σ bᵢ ≤ θ₀²`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-- `Σᵢ eᵢ² ≤ Σ bᵢ` from one plain `resCheck [eᵢ] env bᵢ` per component. -/
theorem sqSum_le_of_checks (envP : List P2) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    ∀ (es : List Ex) (bs : List ℚ), List.Forall₂ (fun e b => resCheck [e] envP b = true) es bs →
      sqSum es (envP.map fun P => ev2 P u v) ≤ (bs.sum : ℝ)
  | [], [], _ => by simp [sqSum]
  | e :: es, b :: bs, .cons h hs => by
      change e.eval _ ^ 2 + sqSum es _ ≤ (((b :: bs).sum : ℚ) : ℝ)
      rw [List.sum_cons, Rat.cast_add]
      exact add_le_add (sq_le_of_resCheck1 e envP b h hu hv)
        (sqSum_le_of_checks envP hu hv es bs hs)

/-- **(H1) on a plain box, one kernel check per component** (`residual_of_resCheck` split). -/
theorem residual_of_resChecks {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax θ₀ : ℝ → ℝ} (es : List Ex) (envP : List P2) (bs : List ℚ)
    (hchk : List.Forall₂ (fun e b => resCheck [e] envP b = true) es bs) (uOf vOf : ℝ → ℝ → ℝ)
    (envOf : ℝ → ℝ → List ℝ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun P => ev2 P (uOf ρ p) (vOf ρ p)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : ∀ ρ ∈ J, (bs.sum : ℝ) ≤ θ₀ ρ ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ θ₀ ρ ^ 2 := by
  intro ρ hρ p hp
  have h := sqSum_le_of_checks envP (hu ρ hρ p hp) (hv ρ hρ p hp) es bs hchk
  rw [henv ρ hρ p hp] at h
  exact (hreify ρ hρ p hp).trans (h.trans (hθ ρ hρ))

/-- The plain box coordinate `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1 ∈ [−1, 1]` for `ρ ∈ [ρ_a, ρ_b]`
(`N7bT.centerPlain`). -/
theorem abs_vPlain_le {ρ ρa ρb : ℝ} (hab : ρa < ρb) (hρ : ρ ∈ Icc ρa ρb) :
    |2 * (ρ - ρa) / (ρb - ρa) - 1| ≤ 1 := by
  have hd : 0 < ρb - ρa := by linarith
  rw [abs_le]
  constructor
  · have : 0 ≤ 2 * (ρ - ρa) / (ρb - ρa) := div_nonneg (by linarith [hρ.1]) hd.le
    linarith
  · have : 2 * (ρ - ρa) / (ρb - ρa) ≤ 2 := by
      rw [div_le_iff₀ hd]; linarith [hρ.2]
    linarith

end RevealingRR.CertCheck.TubeCert
