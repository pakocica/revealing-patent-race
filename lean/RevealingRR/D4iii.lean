import RevealingRR.N7bJunction
import RevealingRR.SMProof

/-!
# Lemma F.2 (i) (`lem:postponeRcor`): `V^{1,A}_A(p_T) = V^1_S(p_T)`

Lemma `lem:postponeRcor` (i): in a symmetric equilibrium that involves randomization, with
`T = inf {T₀ : g_t = 0 for all t ≥ T₀}`, `V^{1,A}_A(p_T) = V^1_S(p_T)`. The paper's proof: after
`T` the continuation is the private-information game, so `v¹_T = V^1_S(p_T)`; before `T` the firm
reveals at times arbitrarily close to `T`, where it is indifferent, `v¹_t = V^{1,A}_A(p_t)`; and
"`v¹_t` has to be continuous in `t`, as it is associated to a fixed state".

## Status in Lean
The statement is proved, for every `ρ > 0`, as part of Proposition 12 `prop:charmix` (i)
(`N7b.junction`, and `MainTheorem.charmix_main`, `Revelation.prop_charmix_core` below `ρ_I`);
this file states it on its own (`lem_postponeRcor_iii`). The proof uses
* `MixedEqPath.v1_cont` (continuity of `v¹` on `[0, ∞)`), a **field of the equilibrium
  definition** (`IsEqPath.path`). It is exactly the paper's informal sentence, made part of the
  model: the other fields give `v¹` only *right* derivatives, and right derivatives everywhere do
  not give continuity (`rderiv_not_continuous`: a unit step has right derivative `0` at every
  point). So it is a modelling assumption of the equilibrium notion, not a gap: a continuation value
  of a fixed state cannot jump at a deterministic date.
* `MixedEqPath.indiff` and `G_rcont` (equilibrium conditions) and `revEnd_spec` (`g > 0` at times
  arbitrarily close to `T` from the left);
* `IsEqPath.v1_eq` (proved: Proposition 2 `prop:uniqeq` applied to the tail, `hNR`);
* continuity of `V^{1,A}_A` on `[0, p*_S]` (proved, `Regularity.hRegC_of_SM`);
* `hstop`: revelation stops at a finite time, Lemma F.3 `nlem:mixing` (i), which Lemma F.2 (i)
  presupposes (`T < ∞`). It is formalized separately (`D4ii.lean`, `N7bJunction.stops_of_noSteady`,
  `N7bX0.lean`).
* `hrand`: the path randomizes at some date, so `T > 0`; for a no-revelation path `T = 0` and the
  equality would say `D(0) = 0`, which fails whenever `V^{1,A}_A(0) < V^1_S(0)`. Proposition 12
  `prop:charmix`, the only user, assumes randomization.
-/

namespace RevealingRR.D4iii

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

noncomputable section

/-- **Lemma `lem:postponeRcor` (i)** for every `ρ > 0`. Let an equilibrium path (`IsEqPath`)
randomize at some date and stop revealing at a finite time (Lemma F.3 `nlem:mixing` (i)), and let
`T = revEnd g = inf {T₀ ≥ 0 : g_t = 0 for t ≥ T₀}`. Then `T > 0`, `v¹_T = V^{1,A}_A(p_T)`,
`v¹_T = V^1_S(p_T)`, hence `V^{1,A}_A(p_T) = V^1_S(p_T)`. -/
theorem lem_postponeRcor_iii {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) :
    0 < revEnd (fun t => G (p t)) ∧
      v1 (revEnd fun t => G (p t)) = V1A ρ (p (revEnd fun t => G (p t))) ∧
      v1 (revEnd fun t => G (p t)) = V1S ρ (p (revEnd fun t => G (p t))) ∧
      V1A ρ (p (revEnd fun t => G (p t))) = V1S ρ (p (revEnd fun t => G (p t))) := by
  obtain ⟨hT, hzero, -, hv1A, hD, -, -⟩ :=
    N7b.junction oneDimStableManifoldStatement hρ hP hrand hstop
  have hv1S := hP.v1_eq oneDimStableManifoldStatement hρ hT.le hzero le_rfl
  refine ⟨hT, hv1A, hv1S, ?_⟩
  simp only [D] at hD
  linarith

/-- **Right derivatives do not give continuity**: the unit step `1_{[1, ∞)}` has right derivative
`0` at every point but is not continuous at `1`. So the field `MixedEqPath.v1_cont` is not implied
by the right-derivative field `MixedEqPath.v1_deriv`; it is a separate modelling assumption. -/
theorem rderiv_not_continuous :
    ∃ f : ℝ → ℝ, (∀ t, HasDerivWithinAt f 0 (Ici t) t) ∧ ¬ ContinuousAt f 1 := by
  set f : ℝ → ℝ := fun t => if 1 ≤ t then 1 else 0 with hf
  refine ⟨f, fun t => ?_, fun hc => ?_⟩
  · rcases le_or_gt 1 t with h | h
    · refine (hasDerivWithinAt_const t (Ici t) (1 : ℝ)).congr (fun s hs => ?_) ?_
      · have : 1 ≤ s := h.trans hs
        simp only [hf, this, ite_true]
      · simp only [hf, h, ite_true]
    · have hev : f =ᶠ[𝓝[Ici t] t] fun _ => (0 : ℝ) := by
        filter_upwards [Ico_mem_nhdsGE h] with s hs
        have : ¬ 1 ≤ s := not_le.2 hs.2
        simp only [hf, this, ite_false]
      exact (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq hev
        (by have : ¬ 1 ≤ t := not_le.2 h
            simp only [hf, this, ite_false])
  · -- the left limit is `0`, the value is `1`
    have hl : Tendsto f (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ 1 ≤ s := not_le.2 (mem_Iio.1 hs)
      simp only [hf, this, ite_false]
    have h1 : Tendsto f (𝓝[<] 1) (𝓝 (f 1)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have := tendsto_nhds_unique h1 hl
    simp only [hf, le_refl, ite_true] at this
    norm_num at this

end

end RevealingRR.D4iii
