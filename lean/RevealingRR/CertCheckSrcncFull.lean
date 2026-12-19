import RevealingRR.CertCheckSrcnc
import RevealingRR.CertCheckTubeT7S
import RevealingRR.CertCheckTubeT7A
import RevealingRR.CertCheckTubeW1
import RevealingRR.CertCheckTubeW2
import RevealingRR.CertCheckTubeW3
import RevealingRR.CertCheckTubeW4
import RevealingRR.CertCheckTubeW5
import RevealingRR.CertCheckTubeT8
import RevealingRR.CertCheckChartDecT8

/-!
# The source/no-candidate certificate in Lean, with no hypothesis: `CertInLean.dataSrcncFull`

`N7bT.Data_srcnc.Certificate` (N7(b) by tubes; Proposition 8 `nprop:alleq`) as a plain Lean theorem:
`CertInLean.dataSrcnc` (`CertCheckSrcnc.lean`: `decW1`–`decW5`, `dposN1`) with its seventeen
hypotheses discharged:

* the sixteen tube-validity fields of `T7S`, `T7A`, `W1`–`W5`, `T8`:
  `CertCheck.Tube<name>.box<name>_field`, `critQS…_field` / `critQA…_field`
  (`CertCheckTube<name>.lean`);
* `decT8`, the source property on `Ici 10`: `CertCheck.ChartDecT8.decT8_field`
  (`CertCheckChartDecT8.lean`).
-/

namespace RevealingRR.CertInLean

/-- **The source/no-candidate data certificate, proved in Lean** (`N7bT.Data_srcnc.Certificate`;
Proposition 8 `nprop:alleq`): every field checked by the kernel, no external certificate, no
hypothesis. -/
theorem dataSrcncFull : N7bT.Data_srcnc.Certificate :=
  dataSrcnc CertCheck.TubeT7S.boxT7S_field CertCheck.TubeT7S.critQST7S_field
    CertCheck.TubeT7A.boxT7A_field CertCheck.TubeT7A.critQAT7A_field
    CertCheck.TubeW1.boxW1_field CertCheck.TubeW1.critQAW1_field
    CertCheck.TubeW2.boxW2_field CertCheck.TubeW2.critQAW2_field
    CertCheck.TubeW3.boxW3_field CertCheck.TubeW3.critQAW3_field
    CertCheck.TubeW4.boxW4_field CertCheck.TubeW4.critQAW4_field
    CertCheck.TubeW5.boxW5_field CertCheck.TubeW5.critQAW5_field
    CertCheck.TubeT8.boxT8_field CertCheck.TubeT8.critQAT8_field
    CertCheck.ChartDecT8.decT8_field

end RevealingRR.CertInLean
