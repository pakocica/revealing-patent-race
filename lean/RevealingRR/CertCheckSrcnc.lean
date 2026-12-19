import RevealingRR.CertCheckSrcncFields
import RevealingRR.CertCheckChartDposN1

/-!
# The source/no-candidate certificate in Lean: `N7bT.Data_srcnc.Certificate`

The source/no-candidate data certificate of N7(b) by
tubes (`N7bTubeDataSrcNc.lean`, Proposition 8 `nprop:alleq`). Proved in Lean by the kernel:

* the five bounded `SourceDecIneq` fields `decW1`–`decW5` (pieces `S_W1`–`S_W5`;
  `CertCheckSrcncFields.lean`: affine arithmetic, `checkGA_sound`, glue
  `CertCheck.Fam.sourceDec_of`; generated file);
* `dposN1` on the unbounded `Ici (291/200)` (piece N1; `CertCheckChartDposN1.lean`, chart glue
  `CertCheck.FamChart.dPos_chart_of`).

Explicit hypotheses, each exactly the field's `Prop`:

* the sixteen tube-validity fields (`TubeBoxIneqs`, `CritQS`/`CritQA` of `T7S`, `T7A`, `W1`–`W5`,
  `T8`), proved in `CertCheckSrcncFull.lean`;
* `decT8`, the `SourceDecIneq` on the unbounded `Ici 10` (piece `S_T8`, fixed-`p` chart centre
  `centerFixedP`), proved in `CertCheckSrcncFull.lean`.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **The source/no-candidate data certificate in Lean** (`N7bT.Data_srcnc.Certificate`;
Proposition 8 `nprop:alleq`): `decW1`–`decW5` and `dposN1` are kernel-checked theorems; the
sixteen tube-validity fields and `decT8` are the hypotheses, each the field's statement verbatim. -/
theorem dataSrcnc
    (hboxT7S : TubeBoxIneqs symS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2))
      (chartPmax (3 / 5)) (chartθ₀ θ₀zT7S 4) (chartμ μzT7S) (chartR RzT7S))
    (hcritQST7S : CritQS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2))
      (chartPmax (3 / 5)) (chartR RzT7S))
    (hboxT7A : TubeBoxIneqs symA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2))
      (chartPmax (3 / 5)) (chartθ₀ θ₀zT7A 4) (chartμ μzT7A) (chartR RzT7A))
    (hcritQAT7A : CritQA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2))
      (chartPmax (3 / 5)) (chartR RzT7A))
    (hboxW1 : TubeBoxIneqs symA (Icc (853 / 5000 : ℝ) (1 / 2))
      (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20) (fun _ => θ₀W1)
      (fun _ => μW1) (fun _ => RW1))
    (hcritQAW1 : CritQA (Icc (853 / 5000 : ℝ) (1 / 2))
      (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20) (fun _ => RW1))
    (hboxW2 : TubeBoxIneqs symA (Icc (1 / 2 : ℝ) (179 / 200))
      (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20) (fun _ => θ₀W2)
      (fun _ => μW2) (fun _ => RW2))
    (hcritQAW2 : CritQA (Icc (1 / 2 : ℝ) (179 / 200))
      (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20) (fun _ => RW2))
    (hboxW3 : TubeBoxIneqs symA (Icc (91 / 100 : ℝ) (2))
      (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20) (fun _ => θ₀W3)
      (fun _ => μW3) (fun _ => RW3))
    (hcritQAW3 : CritQA (Icc (91 / 100 : ℝ) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2))
      (fun _ => 19 / 20) (fun _ => RW3))
    (hboxW4 : TubeBoxIneqs symA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2))
      (fun _ => 19 / 20) (fun _ => θ₀W4) (fun _ => μW4) (fun _ => RW4))
    (hcritQAW4 : CritQA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2))
      (fun _ => 19 / 20) (fun _ => RW4))
    (hboxW5 : TubeBoxIneqs symA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10))
      (fun _ => 19 / 20) (fun _ => θ₀W5) (fun _ => μW5) (fun _ => RW5))
    (hcritQAW5 : CritQA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10))
      (fun _ => 19 / 20) (fun _ => RW5))
    (hboxT8 : TubeBoxIneqs symA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20)
      (chartθ₀ θ₀zT8 5) (chartμ μzT8) (chartR RzT8))
    (hcritQAT8 : CritQA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20)
      (chartR RzT8))
    (hdecT8 : SourceDecIneq (Ici (10 : ℝ)) tubeT8.c tubeT8.θ' (fun _ => 0) (fun _ => 19 / 20)) :
    N7bT.Data_srcnc.Certificate where
  boxT7S := hboxT7S
  critQST7S := hcritQST7S
  boxT7A := hboxT7A
  critQAT7A := hcritQAT7A
  boxW1 := hboxW1
  critQAW1 := hcritQAW1
  boxW2 := hboxW2
  critQAW2 := hcritQAW2
  boxW3 := hboxW3
  critQAW3 := hcritQAW3
  boxW4 := hboxW4
  critQAW4 := hcritQAW4
  boxW5 := hboxW5
  critQAW5 := hcritQAW5
  boxT8 := hboxT8
  critQAT8 := hcritQAT8
  dposN1 := CertCheck.ChartDposN1.dposN1_field
  decW1 := Srcnc.decW1_field
  decW2 := Srcnc.decW2_field
  decW3 := Srcnc.decW3_field
  decW4 := Srcnc.decW4_field
  decW5 := Srcnc.decW5_field
  decT8 := hdecT8

end RevealingRR.CertInLean
