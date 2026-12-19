import RevealingRR.CertCheckStage2Fields
import RevealingRR.N7bTubeDataStage2

/-!
# Stage-2 certificate in Lean: `N7bT.Data_stage2.Certificate`

The stage-2 data certificate of N7(b) by tubes
(`N7bTubeDataStage2.lean`, Proposition 8 `nprop:alleq`), with its 19 pointwise fields proved in Lean by
the kernel (`CertCheckStage2Fields.lean`: affine arithmetic, `checkGA_sound`, glue
`CertCheck.Fam.<family>_of`; generated files):

* `SepIneq`, `VJuncIneq1`, `VRegionIneq1` of the six pieces `W00`–`W05` (18 fields);
* `SourceDecIneq1` of the piece `SW0`.

The four tube fields (validity of the chart tube `T6S_w` of `symS` and of the C¹ tube `TE` of
`symAE`: `boxT6S_w`, `critQST6S_w`, `boxTE`, `critQAEnuTE`) are proved in `CertCheckTube*.lean`;
they enter `dataStage2` as explicit hypotheses, each exactly the field's `Prop`, and are discharged
in `CertCheckStage2Full.lean`.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_stage2

/-- **The stage-2 data certificate in Lean** (`N7bT.Data_stage2.Certificate`;
Proposition 8 `nprop:alleq`): the 19 pointwise fields are kernel-checked theorems
(`CertInLean.Stage2.<field>_field`); the four tube-validity fields of `T6S_w` (`symS`, chart) and
`TE` (`symAE`, C¹) are the hypotheses, each the field's statement verbatim. -/
theorem dataStage2
    (hboxT6S_w : TubeBoxIneqs symS (Icc ρaT6S_w ρbT6S_w) (centerChart rowsT6S_w qmaxT6S_w saT6S_w
      sbT6S_w) (chartPmax qmaxT6S_w) (chartθ₀ θ₀zT6S_w 0) (chartμ μzT6S_w) (chartR RzT6S_w))
    (hcritQST6S_w : CritQS (Icc ρaT6S_w ρbT6S_w) (centerChart rowsT6S_w qmaxT6S_w saT6S_w sbT6S_w)
      (chartPmax qmaxT6S_w) (chartR RzT6S_w))
    (hboxTE : TubeBoxIneqs symAE JTE centerTE pmaxFTE θ₀FTE μFTE RFTE)
    (hcritQAEnuTE : CritQAEnu JTE centerTE pmaxFTE RFTE) :
    N7bT.Data_stage2.Certificate where
  boxT6S_w := hboxT6S_w
  critQST6S_w := hcritQST6S_w
  boxTE := hboxTE
  critQAEnuTE := hcritQAEnuTE
  sepW00 := Stage2.sepW00_field
  juncW00 := Stage2.juncW00_field
  regionW00 := Stage2.regionW00_field
  sepW01 := Stage2.sepW01_field
  juncW01 := Stage2.juncW01_field
  regionW01 := Stage2.regionW01_field
  sepW02 := Stage2.sepW02_field
  juncW02 := Stage2.juncW02_field
  regionW02 := Stage2.regionW02_field
  sepW03 := Stage2.sepW03_field
  juncW03 := Stage2.juncW03_field
  regionW03 := Stage2.regionW03_field
  sepW04 := Stage2.sepW04_field
  juncW04 := Stage2.juncW04_field
  regionW04 := Stage2.regionW04_field
  sepW05 := Stage2.sepW05_field
  juncW05 := Stage2.juncW05_field
  regionW05 := Stage2.regionW05_field
  decSW0 := Stage2.decSW0_field

end RevealingRR.CertInLean
