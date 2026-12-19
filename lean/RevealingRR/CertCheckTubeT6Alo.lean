import RevealingRR.CertCheckTubeT6AloRes
import RevealingRR.CertCheckTubeT6AloRep
import RevealingRR.CertCheckTubeT6AloCrit

set_option linter.style.longLine false

/-!
# The chart tube T6A_lo of `N7bT.Data_orbit.Certificate`: its tube fields, proved in Lean

`boxT6A_lo` (residual by exact natural-fraction polynomials, `CertCheckTubeT6AloRes`; repulsion by a ball `Goal`,
`CertCheckTubeT6AloRep`) and `critQAT6A_lo` (`CertCheckTubeT6AloCrit`), each verbatim the type of the
certificate field, with no external certificate. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6A_lo

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`N7bT.Data_orbit.Certificate.boxT6A_lo`, proved in Lean.** -/
theorem boxT6A_lo_field :
    TubeBoxIneqs symA (Icc Data_orbit.ρaT6A_lo Data_orbit.ρbT6A_lo) (centerChart Data_orbit.rowsT6A_lo Data_orbit.qmaxT6A_lo Data_orbit.saT6A_lo Data_orbit.sbT6A_lo) (chartPmax Data_orbit.qmaxT6A_lo)
      (chartθ₀ Data_orbit.θ₀zT6A_lo 0) (chartμ Data_orbit.μzT6A_lo) (chartR Data_orbit.RzT6A_lo) :=
  ⟨TubeT6A_loRes.residual_field, TubeT6A_loRep.repulsion_field⟩

/-- **`N7bT.Data_orbit.Certificate.critQAT6A_lo`, proved in Lean.** -/
theorem critQAT6A_lo_field :
    CritQA (Icc Data_orbit.ρaT6A_lo Data_orbit.ρbT6A_lo) (centerChart Data_orbit.rowsT6A_lo Data_orbit.qmaxT6A_lo Data_orbit.saT6A_lo Data_orbit.sbT6A_lo) (chartPmax Data_orbit.qmaxT6A_lo) (chartR Data_orbit.RzT6A_lo) :=
  TubeT6A_loCrit.crit_field

end RevealingRR.CertCheck.TubeT6A_lo
