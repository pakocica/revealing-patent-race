import RevealingRR.CertCheckSmallFields
import RevealingRR.CertCheckSmallTubeS0
import RevealingRR.CertCheckSmallTubeA0

/-!
# The patient-firms certificate in Lean: `CertInLean.dataSmall`

`Tube.Data_small.Certificate` (design (e), `TubeThresholds.lean`, `ρ ∈ (0, 1/50]`; N1, N3
on `(0, 1/50]`, `prop:NR`, `prop:IR`) assembled from Lean theorems:

* the pointwise fields `nNeg`, `iPos`: affine arithmetic in the kernel
  (`CertCheckSmallFields.lean`, through the families library);
* the tube `S0` (`boxS`, `critQS`): `CertCheck.SmallTubeS0.boxS_field`,
  `CertCheck.SmallTubeS0Crit.critQS_field`;
* the tube `A0` (`boxA`, `critQA`): `CertCheck.SmallTubeA0.boxA_field`,
  `CertCheck.SmallTubeA0Crit.critQA_field`.

No hypothesis remains: every field is checked by the kernel.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.Tube.Data_small

/-- **The patient-firms data certificate, proved in Lean** (`Tube.Data_small.Certificate`;
design (e)): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataSmall : Data_small.Certificate where
  boxS := CertCheck.SmallTubeS0.boxS_field
  critQS := CertCheck.SmallTubeS0Crit.critQS_field
  boxA := CertCheck.SmallTubeA0.boxA_field
  critQA := CertCheck.SmallTubeA0Crit.critQA_field
  nNeg := Small.nNeg_field
  iPos := Small.iPos_field

end RevealingRR.CertInLean
