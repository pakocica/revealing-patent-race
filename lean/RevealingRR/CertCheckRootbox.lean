import RevealingRR.CertCheckDDExtN
import RevealingRR.CertCheckRBExt
import RevealingRR.CertCheckRBResSN
import RevealingRR.CertCheckRBResAN
import RevealingRR.CertCheckRBResAI
import RevealingRR.CertCheckRBPairSN
import RevealingRR.CertCheckRBPairAN
import RevealingRR.CertCheckRBPairAI
import RevealingRR.CertCheckRBBridge
import RevealingRR.CertCheckRBCritPair
import RevealingRR.CertCheckTubeSN
import RevealingRR.CertCheckTubeAN
import RevealingRR.CertCheckTubeAI

/-!
# The root-box data certificate from its fields proved in Lean

`RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`; Proposition 8 `nprop:alleq`, N1, N3,
`nlem:singleCrossing`, `prop:NR`, `prop:IR`) has 24 fields. These are Lean theorems checked by the
kernel (`decide +kernel`; no `native_decide`, no new axiom):

| field | theorem |
|---|---|
| `SN_tube_box` | `CertCheck.TubeSN.SN_tube_box_field` |
| `SN_tube_crit` | `CertCheck.TubeSN.SN_tube_crit_field` |
| `SN_bridge` | `CertCheck.RBBridge.bridgeSN` |
| `SN_pair_residual` | `CertCheck.RBRes.residualSN` |
| `SN_pair_repulsion` | `CertCheck.RBPairSN.repulsion_field` |
| `SN_pair_coupling` | `CertCheck.RBPairSN.coupling_field` |
| `SN_critPair` | `CertCheck.RBCritPair.critPairSN` |
| `AN_tube_box` | `CertCheck.TubeAN.AN_tube_box_field` |
| `AN_tube_crit` | `CertCheck.TubeAN.AN_tube_crit_field` |
| `AN_bridge` | `CertCheck.RBBridge.bridgeAN` |
| `AN_pair_residual` | `CertCheck.RBRes.residualAN` |
| `AN_pair_repulsion` | `CertCheck.RBPairAN.repulsion_field` |
| `AN_pair_coupling` | `CertCheck.RBPairAN.coupling_field` |
| `AN_critPair` | `CertCheck.RBCritPair.critPairAN` |
| `AI_tube_box` | `CertCheck.TubeAI.AI_tube_box_field` |
| `AI_tube_crit` | `CertCheck.TubeAI.AI_tube_crit_field` |
| `AI_bridge` | `CertCheck.RBBridge.bridgeAI` |
| `AI_pair_residual` | `CertCheck.RBRes.residualAI` |
| `AI_pair_repulsion` | `CertCheck.RBPairAI.repulsion_field` |
| `AI_pair_coupling` | `CertCheck.RBPairAI.coupling_field` |
| `AI_critPair` | `CertCheck.RBCritPair.critPairAI` |
| `ext_N` | `CertCheck.DDExtN.extN_field` |
| `σ_pos` | `CertCheck.RBExt.sigma_field` |
| `ext_I` | `CertCheck.RBExt.extI_field` |
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox
  RevealingRR.CertCheck

/-- **The root-box data certificate, all fields proved in Lean** (table above). -/
theorem dataRootbox
    : Data_rootbox.Certificate where
  SN_tube_box := CertCheck.TubeSN.SN_tube_box_field
  SN_tube_crit := CertCheck.TubeSN.SN_tube_crit_field
  SN_bridge := CertCheck.RBBridge.bridgeSN
  SN_pair_residual := CertCheck.RBRes.residualSN
  SN_pair_repulsion := CertCheck.RBPairSN.repulsion_field
  SN_pair_coupling := CertCheck.RBPairSN.coupling_field
  SN_critPair := CertCheck.RBCritPair.critPairSN
  AN_tube_box := CertCheck.TubeAN.AN_tube_box_field
  AN_tube_crit := CertCheck.TubeAN.AN_tube_crit_field
  AN_bridge := CertCheck.RBBridge.bridgeAN
  AN_pair_residual := CertCheck.RBRes.residualAN
  AN_pair_repulsion := CertCheck.RBPairAN.repulsion_field
  AN_pair_coupling := CertCheck.RBPairAN.coupling_field
  AN_critPair := CertCheck.RBCritPair.critPairAN
  AI_tube_box := CertCheck.TubeAI.AI_tube_box_field
  AI_tube_crit := CertCheck.TubeAI.AI_tube_crit_field
  AI_bridge := CertCheck.RBBridge.bridgeAI
  AI_pair_residual := CertCheck.RBRes.residualAI
  AI_pair_repulsion := CertCheck.RBPairAI.repulsion_field
  AI_pair_coupling := CertCheck.RBPairAI.coupling_field
  AI_critPair := CertCheck.RBCritPair.critPairAI
  ext_N := CertCheck.DDExtN.extN_field
  σ_pos := CertCheck.RBExt.sigma_field
  ext_I := CertCheck.RBExt.extI_field

/-- **`HN1Pair` with no certificate hypothesis** (N1, `nlem:singleCrossing`, `prop:NR`; Proposition 8
`nprop:alleq`): `Data_rootbox.hN1Pair dataRootbox`. -/
theorem hN1Pair_data : HN1Pair := Data_rootbox.hN1Pair dataRootbox

/-- **`HN3Pair` with no certificate hypothesis** (N3, `prop:IR`, `nlem:singleCrossing`; Proposition 8
`nprop:alleq`): `Data_rootbox.hN3Pair dataRootbox`. -/
theorem hN3Pair_data : HN3Pair := Data_rootbox.hN3Pair dataRootbox

end RevealingRR.CertInLean
