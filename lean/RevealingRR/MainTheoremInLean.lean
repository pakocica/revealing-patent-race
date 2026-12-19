import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds
import RevealingRR.CertCheckF234
import RevealingRR.CertCheckOrbitFull
import RevealingRR.CertCheckSrcncFull
import RevealingRR.CertCheckStage2Full
import RevealingRR.CertCheckRhox
import RevealingRR.CertCheckRootbox
import RevealingRR.CertCheckN6
import RevealingRR.CertCheckProp5bFull
import RevealingRR.MainTheoremPoly
import RevealingRR.ModelMainPoly2
import RevealingRR.ModelMainAtoms
import RevealingRR.N6DataCert
import RevealingRR.Prop5FootnoteCert

/-!
# The headlines with no hypotheses

Every polynomial certificate the headlines take is a theorem checked by the Lean kernel
(`CertInLean.data*`; no new axiom, no `native_decide`):

| certificate | theorem | module |
|---|---|---|
| `Tube.Data_exclusive` (design (a), Theorem S) | `dataExclusive` | `CertCheckExclusive` |
| `Tube.Data_thresholds` (design (d), N1, N3) | `dataThresholds` | `CertCheckThresholds` |
| `F234.Data_F234` | `dataF234` | `CertCheckF234` |
| `N7bT.Data_orbit` | `dataOrbitFull` | `CertCheckOrbitFull` |
| `N7bT.Data_srcnc` | `dataSrcncFull` | `CertCheckSrcncFull` |
| `N7bT.Data_stage2` | `dataStage2Full` | `CertCheckStage2Full` |
| `N7bT.Data_rhox` | `dataRhox` | `CertCheckRhox` |
| `RootBox.Data_rootbox` | `dataRootbox` | `CertCheckRootbox` |
| `N6.Data_n6` | `dataN6` | `CertCheckN6` |
| `Prop5Footnote.Data_prop5b` | `dataProp5bFull` | `CertCheckProp5bFull` |

This file feeds them to the certificate headlines (`*_poly`, `*_cert`); the results below have no
hypotheses beyond the statements' own quantifiers.
-/

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.F234 RevealingRR.Tube RevealingRR.N6
  RevealingRR.Revelation RevealingRR.CertInLean

/-- **Proposition 8 (`nprop:alleq`), all certificates checked in Lean**: `prop_alleq_poly` with its eight
certificates discharged by the kernel-checked theorems `CertInLean.data*`. -/
theorem prop_alleq_inLean : F234.Prop12Conclusion :=
  prop_alleq_poly dataExclusive dataThresholds dataF234 dataOrbitFull dataSrcncFull dataStage2Full
    dataRhox dataRootbox

/-- **The thresholds (N1, N3; `nlem:singleCrossing`, `prop:NR`, `prop:IR`), all
certificates checked in Lean**: `RootBox.thresholds_of_certs` with the exclusivity, thresholds and
root-box certificates discharged. -/
theorem thresholds_inLean : RootBox.ThresholdsAt :=
  RootBox.thresholds_of_certs dataExclusive dataThresholds
    (RootBox.Data_rootbox.hN1Pair dataRootbox) (RootBox.Data_rootbox.hN3Pair dataRootbox)

/-- **Proposition 12 (ii), (iii) `prop:charmix` and Lemma F.3 (iii) `nlem:mixing` in the mixed
region, all certificates checked in Lean** (`gdec_mixed_cert`): for `ρ` with `Δ_N(ρ) > 0` and `Δ_I(ρ) > 0`,
every equilibrium path randomizes, and its hazard is positive and strictly decreasing on the
mixing phase `[0, T)`, `T > 0`, and `0` after `T`. -/
theorem gdec_mixed_inLean {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < ΔN ρ) (hI : 0 < ΔI ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) :=
  gdec_mixed_cert dataExclusive dataThresholds dataF234 dataN6 hρ hN hI hP

/-- **Proposition 12 (ii), (iii) `prop:charmix` / Lemma F.3 (iii) `nlem:mixing`, headline form, all
certificates checked in Lean** (`prop11ii_cert`, thresholds by `thresholds_inLean`): there are
`ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)` with the sign characterizations of
`F234.Prop12Conclusion` such that for every `ρ ∈ (ρ_N, ρ_I)` every equilibrium path randomizes
and its hazard is positive and strictly decreasing on the mixing phase `[0, T)`,
`T = revEnd g > 0`, and `0` after `T`. -/
theorem prop11ii_inLean :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ ∈ Ioo ρN ρI, ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
          (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
          StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
          (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) :=
  prop11ii_cert dataExclusive dataThresholds dataF234 thresholds_inLean dataN6

/-- **The footnote to Proposition 5 `prop:1peff`, for the Markov strategies, all certificates
checked in Lean** (`prop_1peff_footnote_cert`): for every `ρ > 0`, `E^{0,B}_A` is strictly
decreasing on `[0, p*_BA)` and `E^{0,B}_A < E^{1,B}_A` there. -/
theorem prop_1peff_footnote_inLean {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ∀ q ∈ Ico 0 (pStarA ρ), E0B ρ q < E1B ρ q :=
  prop_1peff_footnote_cert dataExclusive dataProp5bFull hρ

/-- **The footnote to Proposition 5 `prop:1peff`, along the equilibrium path, all certificates
checked in Lean** (`prop_1peff_footnote_cert_path`): for every `ρ > 0` and every prior
`p̂ ∈ [0, p*_BA)`, the solution of Problem S1 `prob:ODE1pe` has `ė^{0,B}_t < 0` and `e^{0,B}_t < e^{1,B}_t`
for all `t ≥ 0`, and `t ↦ e^{0,B}_t` is strictly decreasing. -/
theorem prop_1peff_footnote_path_inLean {r : ℝ} (hr : 0 < r) {ph : ℝ} (hph0 : 0 ≤ ph)
    (hph : ph < pStarA r) {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol r ph x) :
    (∀ t, 0 ≤ t → Asymmetric.field r (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
      StrictAntiOn (fun t => x t 2) (Ici 0) :=
  prop_1peff_footnote_cert_path dataExclusive dataProp5bFull hr hph0 hph hx

end RevealingRR.Unconditional

namespace RevealingRR.Model

open RevealingRR.CertInLean

/-- **Proposition 8 (`nprop:alleq`) for the optional-revelation game (`a = v = 1`, `r = ρ`), all
certificates checked in Lean** (`gameProp12_poly`). -/
theorem gameProp12_inLean : GameProp12Statement :=
  gameProp12_poly dataExclusive dataThresholds dataF234 dataOrbitFull dataSrcncFull dataStage2Full
    dataRhox dataRootbox

/-- **Proposition 8 (`nprop:alleq`) for the whole game with the `(1,1)` subgame (`a = v = 1`), all
certificates checked in Lean** (`gameProp12Full_poly`). -/
theorem gameProp12Full_inLean : GameProp12FullStatement :=
  gameProp12Full_poly dataExclusive dataThresholds dataF234 dataOrbitFull dataSrcncFull
    dataStage2Full dataRhox dataRootbox

/-- **Proposition 8 (`nprop:alleq`) for all `a, v, r > 0`, regimes in `ρ = a r / v`, whole game with the
`(1,1)` subgame, all certificates checked in Lean** (`gameProp12General_poly`). -/
theorem gameProp12General_inLean : GameProp12GeneralStatement :=
  gameProp12General_poly dataExclusive dataThresholds dataF234 dataOrbitFull dataSrcncFull
    dataStage2Full dataRhox dataRootbox

/-- **Proposition 8 (`nprop:alleq`) for the game with atoms of revelation in both stages (`a = v = 1`),
all certificates checked in Lean** (`AtomsPost.gameProp12Atom2_poly`). -/
theorem gameProp12Atom2_inLean : AtomsPost.GameProp12Atom2Statement :=
  AtomsPost.gameProp12Atom2_poly dataExclusive dataThresholds dataF234 dataOrbitFull dataSrcncFull
    dataStage2Full dataRhox dataRootbox

/-- **Proposition 8 (`nprop:alleq`) for all `a, v, r > 0`, whole game with the `(1,1)` subgame, atoms of
revelation in both stages, all certificates checked in Lean**
(`AtomsPost.gameProp12GeneralAtom2_poly`). -/
theorem gameProp12GeneralAtom2_inLean : AtomsPost.GameProp12GeneralAtom2Statement :=
  AtomsPost.gameProp12GeneralAtom2_poly dataExclusive dataThresholds dataF234 dataOrbitFull
    dataSrcncFull dataStage2Full dataRhox dataRootbox

end RevealingRR.Model
