import RevealingRR.CertCheckTubeT6SloRes
import RevealingRR.CertCheckTubeT6SloRep
import RevealingRR.CertCheckTubeT6SloCrit

set_option linter.style.longLine false

/-!
# The chart tube T6S_lo of `N7bT.Data_orbit.Certificate`: its tube fields, proved in Lean

`boxT6S_lo` (residual by exact natural-fraction polynomials, `CertCheckTubeT6SloRes`; repulsion by a ball `Goal`,
`CertCheckTubeT6SloRep`) and `critQST6S_lo` (`CertCheckTubeT6SloCrit`), each verbatim the type of the
certificate field, with no external certificate. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_lo

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`N7bT.Data_orbit.Certificate.boxT6S_lo`, proved in Lean.** -/
theorem boxT6S_lo_field :
    TubeBoxIneqs symS (Icc Data_orbit.ρaT6S_lo Data_orbit.ρbT6S_lo) (centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo) (chartPmax Data_orbit.qmaxT6S_lo)
      (chartθ₀ Data_orbit.θ₀zT6S_lo 0) (chartμ Data_orbit.μzT6S_lo) (chartR Data_orbit.RzT6S_lo) :=
  ⟨TubeT6S_loRes.residual_field, TubeT6S_loRep.repulsion_field⟩

/-- **`N7bT.Data_orbit.Certificate.critQST6S_lo`, proved in Lean.** -/
theorem critQST6S_lo_field :
    CritQS (Icc Data_orbit.ρaT6S_lo Data_orbit.ρbT6S_lo) (centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo) (chartPmax Data_orbit.qmaxT6S_lo) (chartR Data_orbit.RzT6S_lo) :=
  TubeT6S_loCrit.crit_field

end RevealingRR.CertCheck.TubeT6S_lo
