import RevealingRR.N7aBarrier
import RevealingRR.N7aBandODE
import RevealingRR.N7aBand
import RevealingRR.N7aPoint
import RevealingRR.MainTheoremN7bConcrete

-- statement copied from `MainTheoremN7bConcrete.prop_alleq_SM''`; long lines kept for diffability
set_option linter.style.longLine false

/-!
# Proposition 8 `nprop:alleq` with N7(a) derived (`prop_alleq_SM'''`)

`prop_alleq_SM''` takes N7(a) (the backward mixing solution `V⁰_M` on `[0, p̄]` with `G_M > 0`,
slack `> 0`, `0 < V⁰_M < V^{1,A}_A`) as the hypothesis `hN7a`. Here it is proved
(`N7a.n7a_of_certs`) by a barrier argument, assembled from four pieces:

| piece | file | theorem |
|---|---|---|
| A, band ODE (Picard–Lindelöf on the clamped field) | `N7aBandODE.lean` | `N7a.bandODE` |
| B, the band `v⁰_s + ε ≤ v⁰ ≤ m` and `ε` | `N7aBand.lean` | `N7a.bandData` |
| C, `ρ`-range and pointwise facts on `[0, p̄]` | `N7aPoint.lean` | `N7a.rhoRange`, `N7a.pointFacts` |
| D, the three barriers | `N7aBarrier.lean` | `N7a.barrier`, `N7a.n7a_of_statements` |

The inputs are existing hypotheses of `prop_alleq_SM''` (`hN1`, `hN2`, `hN3`,
`hN3_tail`, `hN4`, `hN5`, `hN7_J2`) and two new ones: `hN2P : N7a.N2PCert` (every zero of `D` lies
below `1/8`) and `hEta : N7a.EtaCert` (the hazard barrier H_g, `etaP > 0` on `[0, 1/8]`).
`prop_alleq_SM'''` is `prop_alleq_SM''` with `hN7a` replaced by `hN2P`, `hEta`.
-/

namespace RevealingRR.N7a

open Set RevealingRR.MainTheorem RevealingRR.N7b

/-- **N7(a) from the certificates** (Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`; the
hypothesis `hN7a` of `MainTheorem.prop_alleq_SM''`): `n7a_of_statements` with pieces A
(`bandODE`), B (`bandData`), C (`pointFacts`, `rhoRange`) instantiated. Inputs: the
hypotheses `hN1`, `hN2`, `hN3`, `hN3_tail`, `hN4`, `hN5`, `hN7_J2` of `prop_alleq_SM''` (verbatim)
and the new `hN2P : N2PCert`, `hEta : EtaCert`. -/
theorem n7a_of_certs
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N2PCert) (hEta : EtaCert) : N7aStatement :=
  n7a_of_statements bandODE bandData pointFacts rhoRange hN1 hN2 hN3 hN3_tail hN4 hN5 hN7_J2
    hN2P hEta

/-- **N4 below the zeros of `D` from N4 on `p ≤ 1/8` and N2P**
(Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`, `nlem:crossingPoint`): a zero `p̄ ∈ (0, p*_{BA})`
of `D` lies below `1/8` (`N2PCert`: `D < 0` on `[1/8, p*_S]`, and `p*_{BA} < p*_S`, Proposition 7
`prop:compSS`), so N4 at `p ≤ 1/8` for `ρ ∈ [0.1113, 0.1707]` (the type `F234.HN4u`) gives N4 on
`[0, p̄]`, the hypothesis `hN4` of `MainTheorem.prop_alleq_N4z`. -/
theorem N4z_of_N4u
    (hN4 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), p ≤ 1 / 8 →
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p) (hN2P : N2PCert) :
    ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p := by
  intro ρ hρ pb hpb hD p hp
  have hρI : ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000) := ⟨hρ.1.le, hρ.2.le⟩
  have hpb8 : pb < 1 / 8 := by
    by_contra h
    exact (hN2P ρ hρI pb ⟨not_lt.1 h,
      (hpb.2.trans (pStarA_lt_pStarS (by linarith [hρ.1]))).le⟩).ne hD
  exact hN4 ρ hρI p ⟨hp.1, hp.2.trans_lt hpb.2⟩ (by linarith [hp.2])

/-- **N7(a) from the certificates, N4 only where used** (Proposition 12 `prop:charmix`, Proposition 8
`nprop:alleq`): `n7a_of_certs` with `hN4` weakened to N4 on `[0, p̄]` below the zeros
`p̄ ∈ (0, p*_{BA})` of `D` for `ρ ∈ (0.1113, 0.1707)` (`n7a_of_statements_N4z`, `pointFacts_N4z`). -/
theorem n7a_of_certs_N4z
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N2PCert) (hEta : EtaCert) : N7aStatement :=
  n7a_of_statements_N4z bandODE bandData pointFacts_N4z rhoRange hN1 hN2 hN3 hN3_tail hN4 hN5
    hN7_J2 hN2P hEta

end RevealingRR.N7a

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq`, N7(a) derived.** `prop_alleq_SM''` with the hypothesis
`hN7a` (N7(a), Proposition 12 `prop:charmix`, Lemma F.3 `nlem:mixing` (ii)) removed: it is proved by
`N7a.n7a_of_certs` (barrier argument) from the hypotheses already
present and the two new inputs `hN2P` (N2P) and `hEta` (H_g). Hypotheses: `hSM` (proved:
`oneDimStableManifoldStatement`; `Unconditional.prop_alleq'''` is this theorem without it) and the
numerical facts, each on the range stated here and taken as a hypothesis in this theorem. Later
modules replace them by polynomial certificates checked in Lean (`MainTheoremTube.lean`,
`MainTheoremF234.lean`, `MainTheoremPoly.lean`); `Unconditional.prop_alleq_inLean`
(`MainTheoremInLean.lean`) is Proposition 8 with no hypothesis. -/
theorem prop_alleq_SM''' (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, and for `ρ ≥ 6`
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
    -- N5 below `0.1113`, on `[0, 0.1113]`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N2P (every zero of `D` lies below `1/8`)
    (hN2P : N7a.N2PCert)
    -- H_g (`etaP > 0` on `[0, 1/8]`)
    (hEta : N7a.EtaCert)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I`, the source property (on `[0.17, 10]`
    -- and for `ρ ≥ 10`)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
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
  prop_alleq_SM'' hSM hN1 hN1_tail hN2 hN3 hN3_tail hN4 hN5 hN5_low hN7_J2
    (N7a.n7a_of_certs hN1 hN2 hN3 hN3_tail hN4 hN5 hN7_J2 hN2P hEta) hN7b_nocand hN7b_strip
    hN7b_cone hN7b_rhox hN7b_source hN5_hi

/-- **Proposition 8 `nprop:alleq`, N7(a) derived, N4 only where used.** `prop_alleq_SM'''`
with `hN4` (N4, strategic substitutes on the lower branch, `ρ ∈ (0, 3]`) weakened to N4 at
`p ≤ 1/8` for `ρ ∈ [0.1113, 0.1707]` (the type `F234.HN4u`). N2P (`hN2P`, already a hypothesis)
puts every zero `p̄` of `D` below `1/8`, so this gives N4 on `[0, p̄]`, which is all that Proposition 12
`prop:charmix`, the junction (J1), (J2) and N7(a) use (`N7a.N4z_of_N4u`; `prop_alleq_SM''_N4z`,
`N7a.n7a_of_certs_N4z`). Every other hypothesis and the conclusion are
those of `prop_alleq_SM'''`, verbatim. -/
theorem prop_alleq_SM'''_N4u (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, and for `ρ ≥ 6`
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
    -- N4 where it is used, `ρ ∈ [0.1113, 0.1707]`, `p ≤ 1/8` (`F234.HN4u`; with `hN2P`, N4 below
    -- the zeros of `D`, `N7a.N4z_of_N4u`): from F3 of the F2–F4 certificate (`F234.HN4w`)
    (hN4 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), p ≤ 1 / 8 →
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`, on `[0, 0.1113]`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N2P (every zero of `D` lies below `1/8`)
    (hN2P : N7a.N2PCert)
    -- H_g (`etaP > 0` on `[0, 1/8]`)
    (hEta : N7a.EtaCert)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I`, the source property (on `[0.17, 10]`
    -- and for `ρ ≥ 10`)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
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
  prop_alleq_SM''_N4z hSM hN1 hN1_tail hN2 hN3 hN3_tail (N7a.N4z_of_N4u hN4 hN2P) hN5 hN5_low hN7_J2
    (N7a.n7a_of_certs_N4z hN1 hN2 hN3 hN3_tail (N7a.N4z_of_N4u hN4 hN2P) hN5 hN7_J2 hN2P hEta)
    hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox hN7b_source hN5_hi

end RevealingRR.MainTheorem
