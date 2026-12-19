import RevealingRR.CertCheckSingleFields
import RevealingRR.CertCheckSingleTubeS
import RevealingRR.CertCheckSingleTubeA

/-!
# The design-(b) certificate in Lean: `CertInLean.dataSingle`

`Tube.Data_single.Certificate` (design (b), `TubeMain.lean`, the point `ρ = 1/7`; N1, N3 at
one point, `prop:NR`, `prop:IR`) assembled from Lean theorems:

* the pointwise fields `nPos`, `iPos`: affine arithmetic in the kernel
  (`CertCheckSingleFields.lean`, through the families library, on the point box `ρ ∈ [1/7, 1/7]`);
* the tube `S` (`boxS`, `critQS`): `CertCheck.SingleTubeS.boxS_field`,
  `CertCheck.SingleTubeSCrit.critQS_field`;
* the tube `A` (`boxA`, `critQA`): `CertCheck.SingleTubeA.boxA_field`,
  `CertCheck.SingleTubeACrit.critQA_field`.

All these modules are generated files. No hypothesis remains: every field is checked by the kernel.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.Tube.Data_single

/-- **The design-(b) data certificate, proved in Lean** (`Tube.Data_single.Certificate`; the
point `ρ = 1/7`): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataSingle : Data_single.Certificate where
  boxS := CertCheck.SingleTubeS.boxS_field
  critQS := CertCheck.SingleTubeSCrit.critQS_field
  boxA := CertCheck.SingleTubeA.boxA_field
  critQA := CertCheck.SingleTubeACrit.critQA_field
  nPos := Single.nPos_field
  iPos := Single.iPos_field

end RevealingRR.CertInLean
