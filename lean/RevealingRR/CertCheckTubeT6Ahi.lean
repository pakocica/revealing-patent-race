import RevealingRR.CertCheckTubeT6AhiRes
import RevealingRR.CertCheckTubeT6AhiRep
import RevealingRR.CertCheckTubeT6AhiCrit

set_option linter.style.longLine false

/-!
# The chart tube T6A_hi of `N7bT.Data_orbit.Certificate`: its tube fields, proved in Lean

`boxT6A_hi` (residual by exact natural-fraction polynomials, `CertCheckTubeT6AhiRes`; repulsion by a ball `Goal`,
`CertCheckTubeT6AhiRep`) and `critQAT6A_hi` (`CertCheckTubeT6AhiCrit`), each verbatim the type of the
certificate field, with no external certificate. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6A_hi

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`N7bT.Data_orbit.Certificate.boxT6A_hi`, proved in Lean.** -/
theorem boxT6A_hi_field :
    TubeBoxIneqs symA (Icc Data_orbit.ρaT6A_hi Data_orbit.ρbT6A_hi) (centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi) (chartPmax Data_orbit.qmaxT6A_hi)
      (chartθ₀ Data_orbit.θ₀zT6A_hi 0) (chartμ Data_orbit.μzT6A_hi) (chartR Data_orbit.RzT6A_hi) :=
  ⟨TubeT6A_hiRes.residual_field, TubeT6A_hiRep.repulsion_field⟩

/-- **`N7bT.Data_orbit.Certificate.critQAT6A_hi`, proved in Lean.** -/
theorem critQAT6A_hi_field :
    CritQA (Icc Data_orbit.ρaT6A_hi Data_orbit.ρbT6A_hi) (centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi) (chartPmax Data_orbit.qmaxT6A_hi) (chartR Data_orbit.RzT6A_hi) :=
  TubeT6A_hiCrit.crit_field

end RevealingRR.CertCheck.TubeT6A_hi
