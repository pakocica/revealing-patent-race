import RevealingRR.CertCheckThresholdsFields
import RevealingRR.CertCheckThresholdsINeg2
import RevealingRR.CertCheckTubeThAw
import RevealingRR.CertCheckTubeThSn

/-!
# The thresholds certificate in Lean: `CertInLean.dataThresholds`

`Tube.Data_thresholds.Certificate` (`TubeThresholds.lean`; N1, N3,
`nlem:singleCrossing`, `prop:NR`, `prop:IR`, `nprop:alleq`) assembled from Lean theorems:

* the five bounded sign fields `nNeg1`, `nNeg2`, `nPos`, `iPos`, `iNeg1`: affine arithmetic in the
  kernel (`CertCheckThresholdsFields.lean`, a generated file);
* `iNeg2` (`Δ_I < 0` on `[0.19, ∞)`, chart `s = 1/(1 + ρ)`): exact divisions and a bounded goal in
  the kernel (`CertCheckThresholdsINeg2.lean`, glue `CertCheckFamINegChart.lean`);
* the tube `Aw` (`boxA`, `critQA`): `CertCheck.TubeThAw.boxA_field`,
  `CertCheck.TubeThAwCrit.critQA_field`;
* the tube `Sn` (`boxS`, `critQS`): `CertCheck.TubeThSn.boxS_field`,
  `CertCheck.TubeThSnCrit.critQS_field` (`CertCheckTubeThSn*.lean`, generated files).

No hypothesis remains: every field is checked by the kernel.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.Tube.Data_thresholds

/-- **The thresholds data certificate, proved in Lean** (`Tube.Data_thresholds.Certificate`;
design (d)): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataThresholds : Data_thresholds.Certificate where
  boxS := CertCheck.TubeThSn.boxS_field
  critQS := CertCheck.TubeThSnCrit.critQS_field
  boxA := CertCheck.TubeThAw.boxA_field
  critQA := CertCheck.TubeThAwCrit.critQA_field
  nNeg1 := Thresholds.nNeg1_field
  nNeg2 := Thresholds.nNeg2_field
  nPos := Thresholds.nPos_field
  iPos := Thresholds.iPos_field
  iNeg1 := Thresholds.iNeg1_field
  iNeg2 := ThresholdsINeg2.iNeg2_field

end RevealingRR.CertInLean
