import RevealingRR.CertCheckSmall
import RevealingRR.CertCheckSingle
import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds
import RevealingRR.CertCheckF234
import RevealingRR.MainTheoremF234

/-!
# The side results of designs (b) and (e) with no hypotheses

The two side certificates that no headline uses are theorems checked by the Lean kernel too:

| certificate | theorem | module |
|---|---|---|
| `Tube.Data_small` (design (e), patient firms, `ρ ≤ 1/50`) | `dataSmall` | `CertCheckSmall` |
| `Tube.Data_single` (design (b), `ρ = 1/7`) | `dataSingle` | `CertCheckSingle` |

(theorems in namespace `CertInLean`).

This file feeds them to their consumers in `TubeThresholds.lean` (`Data_small.Certificate.signs`,
`.no_instant`, `.noRev`) and `TubeMain.lean` (`Data_single.Certificate.signs`, `.no_pure_eq`); the
twins below have no certificate hypothesis. `patientFirms_inLean` also discharges the N2 premise of
`noRev` (`N2Shape ρ`) by `F234.HN2` (`F234.f234` with the kernel-checked certificates
`dataExclusive`, `dataThresholds`, `dataF234`), so it has no hypothesis beyond `ρ ∈ (0, 1/50]`.
-/

namespace RevealingRR.Unconditional

open Set RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.Revelation RevealingRR.CertInLean

/-- **Patient firms, signs** (N1, N3 on `(0, 1/50]`), the
certificate checked in Lean: `Data_small.Certificate.signs dataSmall`. For every `ρ ∈ (0, 1/50]`,
`Δ_N(ρ) < 0` and `Δ_I(ρ) > 0`. -/
theorem small_signs_inLean : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), ΔN ρ < 0 ∧ 0 < ΔI ρ :=
  dataSmall.signs

/-- **Patient firms do not reveal instantly** (Proposition 11 `prop:IR`, sign form), the certificate
checked in Lean: `Data_small.Certificate.no_instant dataSmall`. -/
theorem small_no_instant_inLean : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), ¬ ∃ e0 v0, IsIREq ρ e0 v0 :=
  dataSmall.no_instant

/-- **Patient firms: no revelation is an equilibrium given N2 at `ρ`** (Proposition 10 `prop:NR` with
Lemma F.1 `nlem:singleCrossing`, sign form), the certificate checked in Lean:
`Data_small.Certificate.noRev dataSmall`. -/
theorem small_noRev_inLean :
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), N2Shape ρ → IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) :=
  dataSmall.noRev

/-- **N2 on `(0, 0.1707]`** (`F234.HN2`, the N2 input of Lemma F.1 `nlem:crossingPoint`), all
certificates checked in Lean: `F234.f234` with `F234.dataToCert dataExclusive dataThresholds
dataF234` and `Δ_I > 0` on `(0, 0.1706]` (`Data_thresholds.Certificate.hN3_signs`). -/
theorem hN2_inLean : F234.HN2 :=
  (F234.f234 (F234.dataToCert _ _ _ _ _ dataExclusive dataThresholds dataF234)
    (dataThresholds.hN3_signs dataExclusive).1).1

/-- **Patient firms** (Propositions 10 `prop:NR` and 11 `prop:IR` with Lemma F.1
`nlem:singleCrossing`, sign form), **no hypotheses**: for every `ρ ∈ (0, 1/50]`, `Δ_N(ρ) < 0`,
`Δ_I(ρ) > 0`, no revelation is an equilibrium, and there is no instant-revelation equilibrium.
Certificates `dataSmall` (design (e)) and, for N2 at `ρ`, `hN2_inLean`. -/
theorem patientFirms_inLean : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50),
    ΔN ρ < 0 ∧ 0 < ΔI ρ ∧ IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ∧ ¬ ∃ e0 v0, IsIREq ρ e0 v0 :=
  fun ρ hρ =>
    ⟨(small_signs_inLean ρ hρ).1, (small_signs_inLean ρ hρ).2,
      small_noRev_inLean ρ hρ (hN2_inLean ρ ⟨hρ.1, le_trans hρ.2 (by norm_num)⟩),
      small_no_instant_inLean ρ hρ⟩

/-- **`Δ_N(1/7) > 0` and `Δ_I(1/7) > 0`** (N1, N3 at one point; `nlem:singleCrossing`,
`prop:NR`, `prop:IR`), the certificate checked in Lean: `Data_single.Certificate.signs
dataSingle`. -/
theorem single_signs_inLean : 0 < ΔN (1 / 7) ∧ 0 < ΔI (1 / 7) :=
  dataSingle.signs

/-- **At `ρ = 1/7` neither pure equilibrium exists** (Propositions 10 `prop:NR` and 11 `prop:IR`,
sign form), the certificate checked in Lean: `Data_single.Certificate.no_pure_eq dataSingle`. So
every equilibrium at `ρ = 1/7` randomizes (`nprop:alleq`, mixed region). -/
theorem single_no_pure_eq_inLean :
    ¬ IsNoRevEq (pS (1 / 7)) (V1S (1 / 7)) (V1A (1 / 7)) ∧ ¬ ∃ e0 v0, IsIREq (1 / 7) e0 v0 :=
  dataSingle.no_pure_eq

end RevealingRR.Unconditional
