import RevealingRR.CertCheckTubeTECrit
import RevealingRR.N7bTubeDataStage2

set_option linter.style.longLine false

/-!
# The C¹ tube TE: field `critQAEnuTE` of `N7bT.Data_stage2.Certificate`, proved in Lean

`critQAEnuTE_field` (`CritQAEnu`): a ball `Goal` on the compact box `(q, g, w) ∈ [0, 1] × [0, 3] ×
[0, 1]` (`ν = −w/(1 − w)`, `CertCheckTubeTECrit`, `CertCheckTubeC1.lean`). The residual and repulsion
fields `boxTE` are not covered here.
-/

namespace RevealingRR.CertCheck.TubeTE

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_stage2

/-- **`N7bT.Data_stage2.Certificate.critQAEnuTE`, proved in Lean.** -/
theorem critQAEnuTE_field : CritQAEnu JTE centerTE pmaxFTE RFTE :=
  TubeTECrit.critQAEnu_field

end RevealingRR.CertCheck.TubeTE
