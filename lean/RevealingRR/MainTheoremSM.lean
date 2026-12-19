import RevealingRR.Regularity
import RevealingRR.RegularityReductions
import RevealingRR.D4ii

-- statements are verbatim copies of `MainTheorem`'s; long lines kept for diffability
set_option linter.style.longLine false

/-!
# Proposition 8 `nprop:alleq` with the regularity hypotheses discharged

`prop_alleq` and `prop_alleq_pure` (in `MainTheorem.lean`) take the regularity facts `hRegS`, `hRegA`,
`hRegC`, `hRegB` (and `prop_alleq` the step `hD4ii`) as hypotheses because `Regularity.lean` must import `MainTheorem` for its definitions. Here they are
discharged from `hSM` by `Regularity.hRegS_of_SM`, `hRegA_of_SM`, `hRegC_of_SM`,
`hRegB_of_SM`, and `hD4ii` by `D4ii.hD4ii_of_N5hi` (from `hN5_hi`); the statements are
otherwise verbatim copies.
-/

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

/-- `prop_alleq_pure` with `hRegS`, `hRegA`, `hRegC` discharged from `hSM`. -/
theorem prop_alleq_pure_SM (hSM : OneDimStableManifoldStatement)
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') :=
  prop_alleq_pure (hSM := hSM) (hN1 := hN1) (hN1_tail := hN1_tail) (hN2 := hN2) (hN3 := hN3) (hN3_tail := hN3_tail)
    (hRegS := Regularity.hRegS_of_SM hSM) (hRegA := Regularity.hRegA_of_SM hSM)
    (hRegC := Regularity.hRegC_of_SM hSM)

/-- `prop_alleq` with `hRegS`, `hRegA`, `hRegC`, `hRegB` discharged from `hSM`, and `hD4ii` from
`hSM`, N3 and `hN5_hi` (`D4ii.hD4ii_of_N5hi`). -/
theorem prop_alleq_SM (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]` and for `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4: on the lower branch, `ρ ∈ [0, 3]`
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: proved in `F234LemmaC.lean` (`n5Split`)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b): in this form a hypothesis; `prop_alleq_SM'` (`MainTheoremN7b.lean`) derives it
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    -- N5 above `p*_S` (input of Lemma F.3 `nlem:mixing` (i), `hD4ii`)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) :=
  prop_alleq (hSM := hSM) (hN1 := hN1) (hN1_tail := hN1_tail) (hN2 := hN2) (hN3 := hN3) (hN3_tail := hN3_tail) (hN4 := hN4) (hN5 := hN5) (hN5_low := hN5_low) (hN7_J2 := hN7_J2) (hN7a := hN7a) (hN7b := hN7b) (hRegB := Regularity.hRegB_of_SM hSM) (hD4ii := D4ii.hD4ii_of_N5hi hSM hN3.2.1 hN3_tail hN5_hi)
    (hRegS := Regularity.hRegS_of_SM hSM) (hRegA := Regularity.hRegA_of_SM hSM)
    (hRegC := Regularity.hRegC_of_SM hSM)

/-- **Proposition 8 (`nprop:alleq`), N4 only where used**: `prop_alleq_SM` with `hN4` weakened to N4 on
`[0, p̄]` below the zeros `p̄ ∈ (0, p*_{BA})` of `D` for `ρ ∈ (0.1113, 0.1707)` (as in
`prop_alleq_N4z`, which this applies). -/
theorem prop_alleq_SM_N4z (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]` and for `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4 on `[0, p̄]` below every zero `p̄ ∈ (0, p*_{BA})` of `D`, `ρ ∈ (0.1113, 0.1707)`
    -- (`prop_alleq_N4z`): `N4z_of_N4` or `N7a.N4z_of_N4u`
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: proved in `F234LemmaC.lean` (`n5Split`)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b): in this form a hypothesis; `prop_alleq_SM'` (`MainTheoremN7b.lean`) derives it
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    -- N5 above `p*_S` (input of Lemma F.3 `nlem:mixing` (i), `hD4ii`)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) :=
  prop_alleq_N4z (hSM := hSM) (hN1 := hN1) (hN1_tail := hN1_tail) (hN2 := hN2) (hN3 := hN3) (hN3_tail := hN3_tail) (hN4 := hN4) (hN5 := hN5) (hN5_low := hN5_low) (hN7_J2 := hN7_J2) (hN7a := hN7a) (hN7b := hN7b) (hRegB := Regularity.hRegB_of_SM hSM) (hD4ii := D4ii.hD4ii_of_N5hi hSM hN3.2.1 hN3_tail hN5_hi)
    (hRegS := Regularity.hRegS_of_SM hSM) (hRegA := Regularity.hRegA_of_SM hSM)
    (hRegC := Regularity.hRegC_of_SM hSM)

end RevealingRR.MainTheorem
