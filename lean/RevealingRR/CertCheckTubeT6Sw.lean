import RevealingRR.CertCheckTubeT6SwRes
import RevealingRR.CertCheckTubeT6SwRep
import RevealingRR.CertCheckTubeT6SwCrit

set_option linter.style.longLine false

/-!
# The chart tube T6S_w of `N7bT.Data_stage2.Certificate`: its tube fields, proved in Lean

`boxT6S_w` (residual by exact natural-fraction polynomials, `CertCheckTubeT6SwRes`; repulsion by a ball `Goal`,
`CertCheckTubeT6SwRep`) and `critQST6S_w` (`CertCheckTubeT6SwCrit`), each verbatim the type of the
certificate field, with no external certificate. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_w

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`N7bT.Data_stage2.Certificate.boxT6S_w`, proved in Lean.** -/
theorem boxT6S_w_field :
    TubeBoxIneqs symS (Icc Data_stage2.ρaT6S_w Data_stage2.ρbT6S_w) (centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w) (chartPmax Data_stage2.qmaxT6S_w)
      (chartθ₀ Data_stage2.θ₀zT6S_w 0) (chartμ Data_stage2.μzT6S_w) (chartR Data_stage2.RzT6S_w) :=
  ⟨TubeT6S_wRes.residual_field, TubeT6S_wRep.repulsion_field⟩

/-- **`N7bT.Data_stage2.Certificate.critQST6S_w`, proved in Lean.** -/
theorem critQST6S_w_field :
    CritQS (Icc Data_stage2.ρaT6S_w Data_stage2.ρbT6S_w) (centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w) (chartPmax Data_stage2.qmaxT6S_w) (chartR Data_stage2.RzT6S_w) :=
  TubeT6S_wCrit.crit_field

end RevealingRR.CertCheck.TubeT6S_w
