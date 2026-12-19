import RevealingRR.CertCheckStage2
import RevealingRR.CertCheckTubeT6Sw
import RevealingRR.CertCheckTubeTEBox
import RevealingRR.CertCheckTubeTE

/-!
# The stage-2 certificate in Lean, with no hypothesis: `CertInLean.dataStage2Full`

`N7bT.Data_stage2.Certificate` (N7(b) by tubes, stage 2; Proposition 8 `nprop:alleq`) as a plain
Lean theorem: `CertInLean.dataStage2` (`CertCheckStage2.lean`, the 19 pointwise fields) with its
four tube-validity hypotheses discharged:

* `boxT6S_w`, `critQST6S_w` (chart tube `T6S_w` of `symS`): `CertCheck.TubeT6S_w.boxT6S_w_field`,
  `critQST6S_w_field` (`CertCheckTubeT6Sw.lean`);
* `boxTE`, `critQAEnuTE` (C¹ tube `TE` of `symAE`): `CertCheck.TubeTE.boxTE_field`
  (`CertCheckTubeTEBox.lean`), `CertCheck.TubeTE.critQAEnuTE_field` (`CertCheckTubeTE.lean`).
-/

namespace RevealingRR.CertInLean

/-- **The stage-2 data certificate, proved in Lean** (`N7bT.Data_stage2.Certificate`; Proposition 8
`nprop:alleq`): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataStage2Full : N7bT.Data_stage2.Certificate :=
  dataStage2 CertCheck.TubeT6S_w.boxT6S_w_field CertCheck.TubeT6S_w.critQST6S_w_field
    CertCheck.TubeTE.boxTE_field CertCheck.TubeTE.critQAEnuTE_field

end RevealingRR.CertInLean
