import RevealingRR.CertCheckTubeT6ShiRes
import RevealingRR.CertCheckTubeT6ShiRep
import RevealingRR.CertCheckTubeT6ShiCrit

set_option linter.style.longLine false

/-!
# The chart tube T6S_hi of `N7bT.Data_orbit.Certificate`: its tube fields, proved in Lean

`boxT6S_hi` (residual by exact natural-fraction polynomials, `CertCheckTubeT6ShiRes`; repulsion by a ball `Goal`,
`CertCheckTubeT6ShiRep`) and `critQST6S_hi` (`CertCheckTubeT6ShiCrit`), each verbatim the type of the
certificate field, with no external certificate. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_hi

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`N7bT.Data_orbit.Certificate.boxT6S_hi`, proved in Lean.** -/
theorem boxT6S_hi_field :
    TubeBoxIneqs symS (Icc Data_orbit.ρaT6S_hi Data_orbit.ρbT6S_hi) (centerChart Data_orbit.rowsT6S_hi Data_orbit.qmaxT6S_hi Data_orbit.saT6S_hi Data_orbit.sbT6S_hi) (chartPmax Data_orbit.qmaxT6S_hi)
      (chartθ₀ Data_orbit.θ₀zT6S_hi 0) (chartμ Data_orbit.μzT6S_hi) (chartR Data_orbit.RzT6S_hi) :=
  ⟨TubeT6S_hiRes.residual_field, TubeT6S_hiRep.repulsion_field⟩

/-- **`N7bT.Data_orbit.Certificate.critQST6S_hi`, proved in Lean.** -/
theorem critQST6S_hi_field :
    CritQS (Icc Data_orbit.ρaT6S_hi Data_orbit.ρbT6S_hi) (centerChart Data_orbit.rowsT6S_hi Data_orbit.qmaxT6S_hi Data_orbit.saT6S_hi Data_orbit.sbT6S_hi) (chartPmax Data_orbit.qmaxT6S_hi) (chartR Data_orbit.RzT6S_hi) :=
  TubeT6S_hiCrit.crit_field

end RevealingRR.CertCheck.TubeT6S_hi
