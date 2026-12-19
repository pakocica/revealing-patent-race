import RevealingRR.MainTheoremInLean
import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds
import RevealingRR.CertCheckF234
import RevealingRR.CertCheckOrbitFull
import RevealingRR.CertCheckSrcnc
import RevealingRR.CertCheckSrcncFull
import RevealingRR.CertCheckStage2
import RevealingRR.CertCheckStage2Full
import RevealingRR.CertCheckRhox
import RevealingRR.CertCheckRootbox
import RevealingRR.CertCheckN6
import RevealingRR.CertCheckProp5b
import RevealingRR.CertCheckProp5bFull
import RevealingRR.CertCheckPhi
import RevealingRR.EffCompInLean
import RevealingRR.WelfareEffInLean

/-!
# Every certificate checked in Lean, and the hypothesis-free headlines: one build target

`lake build RevealingRR.CertInLeanAll` builds every in-Lean certificate module (`CertCheck*.lean`)
and `MainTheoremInLean` (the headlines with no hypotheses).

The imports are the top-level certificate modules; every other `CertCheck*` module (parts, data,
fields, goals, tube residual/repulsion/criticality, chart glue, libraries) is imported by them.
Two modules are not on the headline path and are imported here so that they are built too:
`CertCheckProp5b` (the certificate for the footnote to Proposition 5 `prop:1peff` with its two fields as hypotheses, superseded by
`CertCheckProp5bFull`) and `CertCheckPhi` (the field `phi` of `F234.Data` by plain fixed-point
balls; `CertCheckF234` uses the affine-arithmetic proof `CertCheckAAPhi` instead).
`EffCompInLean` applies six of the certificates to the effort comparison of
Section 7 (`Unconditional.effcomp_inLean`, Figure `fig:effcomp`). `WelfareEffInLean`
applies two of them to the effort comparisons of the welfare paragraph, Section 7.4
(`Unconditional.welfare_efforts_inLean`, Figure `fig:ET`).
-/
