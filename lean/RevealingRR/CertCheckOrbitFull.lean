import RevealingRR.CertCheckOrbit
import RevealingRR.CertCheckTubeT6Slo
import RevealingRR.CertCheckTubeT6Alo
import RevealingRR.CertCheckTubeT6Shi
import RevealingRR.CertCheckTubeT6Ahi

/-!
# The orbit data certificate `N7bT.Data_orbit.Certificate`, proved in Lean

`dataOrbit` (`CertCheckOrbit.lean`) proves the
86 pointwise fields with the kernel's affine checker and takes the 8 tube fields as hypotheses.
Here those are supplied by the tube theorems of `CertCheckTubeT6Slo.lean`,
`CertCheckTubeT6Alo.lean`, `CertCheckTubeT6Shi.lean` and `CertCheckTubeT6Ahi.lean`, which leaves
no hypothesis and no external certificate.
-/

namespace RevealingRR.CertInLean

open RevealingRR.CertCheck

/-- **The orbit data certificate, proved in Lean** (Proposition 8 `nprop:alleq`, N7(b) by tubes): the
86 pointwise fields from `dataOrbit` and the 8 tube fields of the chart tubes T6S_lo, T6A_lo,
T6S_hi, T6A_hi. -/
theorem dataOrbitFull : N7bT.Data_orbit.Certificate :=
  dataOrbit TubeT6S_lo.boxT6S_lo_field TubeT6S_lo.critQST6S_lo_field
    TubeT6A_lo.boxT6A_lo_field TubeT6A_lo.critQAT6A_lo_field
    TubeT6S_hi.boxT6S_hi_field TubeT6S_hi.critQST6S_hi_field
    TubeT6A_hi.boxT6A_hi_field TubeT6A_hi.critQAT6A_hi_field

end RevealingRR.CertInLean
