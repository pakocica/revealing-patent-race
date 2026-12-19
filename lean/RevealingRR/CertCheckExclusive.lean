import RevealingRR.CertCheckExclusiveFields
import RevealingRR.CertCheckChartNPosEx
import RevealingRR.CertCheckTubeExA
import RevealingRR.CertCheckTubeExS

/-!
# The exclusivity certificate in Lean: `CertInLean.dataExclusive`

`Tube.Data_exclusive.Certificate` (design (a), `TubeMain.lean` §6; Theorem S, Propositions 10
`prop:NR` and 11 `prop:IR`, Proposition 8 `nprop:alleq`) assembled from Lean theorems:

* `nPos` (`Δ_N > 0` margin on `Ici (1/7)`, chart): `CertCheck.ChartNPosEx.nPos_field`;
* `iPos` (`Δ_I > 0` cube test on `Ioc 0 (1/7)`): `CertInLean.Exclusive.iPos_field` (affine
  arithmetic in the kernel, `CertCheckExclusiveFields.lean`);
* the tubes `S` and `A` (`boxS`, `critQS`, `boxA`, `critQA`): `CertCheck.TubeExS.boxS_field`,
  `critQS_field`, `CertCheck.TubeExA.boxA_field`, `critQA_field`.

No hypothesis remains: every field is checked by the kernel.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.Tube.Data_exclusive

/-- **The exclusivity data certificate, proved in Lean** (`Tube.Data_exclusive.Certificate`;
Theorem S): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataExclusive : Data_exclusive.Certificate where
  boxS := CertCheck.TubeExS.boxS_field
  critQS := CertCheck.TubeExS.critQS_field
  boxA := CertCheck.TubeExA.boxA_field
  critQA := CertCheck.TubeExA.critQA_field
  nPos := CertCheck.ChartNPosEx.nPos_field
  iPos := Exclusive.iPos_field

end RevealingRR.CertInLean
