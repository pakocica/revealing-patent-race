import RevealingRR.TubeDataN7bOrbit

/-!
# N7(b) by tubes, stage 1: the cone and v0-barrier fields of `N7bTubeCert` from the data

The orbit half of the data for the interface `N7bTubeInterface.lean` §4 (`ConePiece`,
`VConePiece`, `N7bTubeCert.cone`, `N7bTubeCert.vcone`). Part of the stage-1 proof of
Proposition 8 (`nprop:alleq`) with N7(b) from polynomial tubes (`N7bT.stage1Headline`,
`N7bTubeStage1.lean`).

* `Data_orbit.Certificate`: the 94 polynomial/rational inequalities for the data of
  `TubeDataN7bOrbit.lean` (field 1 for the tubes, fields 2–8 for the pieces): per tube
  `TubeBoxIneqs` and `CritQS`/`CritQA` (8 fields); for the cone piece `Q00`
  `SepIneq`, `CJuncIneq`, `CRegionIneq`, `CMVTIneq`, `SigmaZeroIneq` (5); for each of the 27
  v0-barrier pieces `SepIneq`, `VJuncIneq`, `VRegionIneq` (81). Each field is the corresponding
  field of `ConePiece`/`VConePiece` at the piece's data. The premises of `chart_consts` and the
  field-12 checks (`subS`, `subA`, `pmax_le`, `rho_le`, `lo_pos`, `hi_lt`, `m_pos`, `pv_nonneg`,
  `pv_lt`, `lo_le`, including `ρ < ρ_S(hi ρ)`) are not
  fields: they are proved here (`norm_num`, `linarith`, `lt_rhoSq_of_le`).
* `Data_orbit.pieceQ00`, `pieceC00` … `pieceC13`, `pieceV00` … `pieceV12`: the 28 ρ-pieces;
* `Data_orbit.cone`, `Data_orbit.vcone`: the `cone` and `vcone` fields of `N7bTubeCert` (covers of
  `Icc (853/5000) (1827/10000)` and `Icc (363/2000) (43/50) ∪ Icc (23/25) (36/25)` by interval
  case splits at the piece end points).
-/

namespace RevealingRR.N7bT

open Set RevealingRR.Tube RevealingRR.F234

namespace Data_orbit

/-! ## 1. The concrete data certificate -/

/-- **The orbit data certificate** (fields 1–8; Proposition 8 `nprop:alleq`): the 94
inequalities for the four tubes and 28 pieces of `TubeDataN7bOrbit.lean`. Each piece field is the
corresponding field of `ConePiece`/`VConePiece` at the piece data. -/
structure Certificate : Prop where
  /-- T6S_lo (system S, `J = [853/5000, 43/50]`), field 1: (H1) residual and (H2′) repulsion. -/
  boxT6S_lo : TubeBoxIneqs symS (Icc ρaT6S_lo ρbT6S_lo) (centerChart rowsT6S_lo qmaxT6S_lo saT6S_lo
    sbT6S_lo) (chartPmax qmaxT6S_lo) (chartθ₀ θ₀zT6S_lo 0) (chartμ μzT6S_lo) (chartR RzT6S_lo)
  /-- T6S_lo, field 1: the critical point. -/
  critQST6S_lo : CritQS (Icc ρaT6S_lo ρbT6S_lo) (centerChart rowsT6S_lo qmaxT6S_lo saT6S_lo
    sbT6S_lo) (chartPmax qmaxT6S_lo) (chartR RzT6S_lo)
  /-- T6A_lo (system A, `J = [853/5000, 43/50]`), field 1: (H1) residual and (H2′) repulsion. -/
  boxT6A_lo : TubeBoxIneqs symA (Icc ρaT6A_lo ρbT6A_lo) (centerChart rowsT6A_lo qmaxT6A_lo saT6A_lo
    sbT6A_lo) (chartPmax qmaxT6A_lo) (chartθ₀ θ₀zT6A_lo 0) (chartμ μzT6A_lo) (chartR RzT6A_lo)
  /-- T6A_lo, field 1: the critical point. -/
  critQAT6A_lo : CritQA (Icc ρaT6A_lo ρbT6A_lo) (centerChart rowsT6A_lo qmaxT6A_lo saT6A_lo
    sbT6A_lo) (chartPmax qmaxT6A_lo) (chartR RzT6A_lo)
  /-- T6S_hi (system S, `J = [23/25, 36/25]`), field 1: (H1) residual and (H2′) repulsion. -/
  boxT6S_hi : TubeBoxIneqs symS (Icc ρaT6S_hi ρbT6S_hi) (centerChart rowsT6S_hi qmaxT6S_hi saT6S_hi
    sbT6S_hi) (chartPmax qmaxT6S_hi) (chartθ₀ θ₀zT6S_hi 0) (chartμ μzT6S_hi) (chartR RzT6S_hi)
  /-- T6S_hi, field 1: the critical point. -/
  critQST6S_hi : CritQS (Icc ρaT6S_hi ρbT6S_hi) (centerChart rowsT6S_hi qmaxT6S_hi saT6S_hi
    sbT6S_hi) (chartPmax qmaxT6S_hi) (chartR RzT6S_hi)
  /-- T6A_hi (system A, `J = [23/25, 36/25]`), field 1: (H1) residual and (H2′) repulsion. -/
  boxT6A_hi : TubeBoxIneqs symA (Icc ρaT6A_hi ρbT6A_hi) (centerChart rowsT6A_hi qmaxT6A_hi saT6A_hi
    sbT6A_hi) (chartPmax qmaxT6A_hi) (chartθ₀ θ₀zT6A_hi 0) (chartμ μzT6A_hi) (chartR RzT6A_hi)
  /-- T6A_hi, field 1: the critical point. -/
  critQAT6A_hi : CritQA (Icc ρaT6A_hi ρbT6A_hi) (centerChart rowsT6A_hi qmaxT6A_hi saT6A_hi
    sbT6A_hi) (chartPmax qmaxT6A_hi) (chartR RzT6A_hi)
  /-- Q00 (cone, `[853/5000, 1827/10000]`): the separation fields. -/
  sepQ00 : SepIneq KQ00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loQ00 hiQ00
    tubeT6S_lo.pmax
  /-- Q00 (cone, `[853/5000, 1827/10000]`): the junction field. -/
  juncQ00 : CJuncIneq KQ00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loQ00 hiQ00 mQ00
  /-- Q00 (cone, `[853/5000, 1827/10000]`): the region field. -/
  regionQ00 : CRegionIneq KQ00 tubeT6A_lo.c tubeT6A_lo.θ' mQ00 hiQ00
  /-- Q00 (cone, `[853/5000, 1827/10000]`): the mean-value field. -/
  mvtQ00 : CMVTIneq KQ00 tubeT6A_lo.c tubeT6A_lo.θ' mQ00 hiQ00
  /-- Q00 (cone, `[853/5000, 1827/10000]`): the sigma field. -/
  sigmaQ00 : SigmaZeroIneq KQ00 tubeT6A_lo.c tubeT6A_lo.θ'
  /-- C00 (corner, `[363/2000, 21/100]`): the separation fields. -/
  sepC00 : SepIneq KC00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC00 hiC00
    tubeT6S_lo.pmax
  /-- C00 (corner, `[363/2000, 21/100]`): the junction field. -/
  juncC00 : VJuncIneq KC00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC00 hiC00 pvC00
    mC00
  /-- C00 (corner, `[363/2000, 21/100]`): the region field. -/
  regionC00 : VRegionIneq KC00 tubeT6A_lo.c tubeT6A_lo.θ' pvC00 mC00 hiC00 sgC00
  /-- C01 (corner, `[21/100, 6/25]`): the separation fields. -/
  sepC01 : SepIneq KC01 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC01 hiC01
    tubeT6S_lo.pmax
  /-- C01 (corner, `[21/100, 6/25]`): the junction field. -/
  juncC01 : VJuncIneq KC01 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC01 hiC01 pvC01
    mC01
  /-- C01 (corner, `[21/100, 6/25]`): the region field. -/
  regionC01 : VRegionIneq KC01 tubeT6A_lo.c tubeT6A_lo.θ' pvC01 mC01 hiC01 sgC01
  /-- C02 (corner, `[6/25, 27/100]`): the separation fields. -/
  sepC02 : SepIneq KC02 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC02 hiC02
    tubeT6S_lo.pmax
  /-- C02 (corner, `[6/25, 27/100]`): the junction field. -/
  juncC02 : VJuncIneq KC02 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC02 hiC02 pvC02
    mC02
  /-- C02 (corner, `[6/25, 27/100]`): the region field. -/
  regionC02 : VRegionIneq KC02 tubeT6A_lo.c tubeT6A_lo.θ' pvC02 mC02 hiC02 sgC02
  /-- C03 (corner, `[27/100, 3/10]`): the separation fields. -/
  sepC03 : SepIneq KC03 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC03 hiC03
    tubeT6S_lo.pmax
  /-- C03 (corner, `[27/100, 3/10]`): the junction field. -/
  juncC03 : VJuncIneq KC03 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC03 hiC03 pvC03
    mC03
  /-- C03 (corner, `[27/100, 3/10]`): the region field. -/
  regionC03 : VRegionIneq KC03 tubeT6A_lo.c tubeT6A_lo.θ' pvC03 mC03 hiC03 sgC03
  /-- C04 (corner, `[3/10, 17/50]`): the separation fields. -/
  sepC04 : SepIneq KC04 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC04 hiC04
    tubeT6S_lo.pmax
  /-- C04 (corner, `[3/10, 17/50]`): the junction field. -/
  juncC04 : VJuncIneq KC04 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC04 hiC04 pvC04
    mC04
  /-- C04 (corner, `[3/10, 17/50]`): the region field. -/
  regionC04 : VRegionIneq KC04 tubeT6A_lo.c tubeT6A_lo.θ' pvC04 mC04 hiC04 sgC04
  /-- C05 (corner, `[17/50, 19/50]`): the separation fields. -/
  sepC05 : SepIneq KC05 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC05 hiC05
    tubeT6S_lo.pmax
  /-- C05 (corner, `[17/50, 19/50]`): the junction field. -/
  juncC05 : VJuncIneq KC05 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC05 hiC05 pvC05
    mC05
  /-- C05 (corner, `[17/50, 19/50]`): the region field. -/
  regionC05 : VRegionIneq KC05 tubeT6A_lo.c tubeT6A_lo.θ' pvC05 mC05 hiC05 sgC05
  /-- C06 (corner, `[19/50, 43/100]`): the separation fields. -/
  sepC06 : SepIneq KC06 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC06 hiC06
    tubeT6S_lo.pmax
  /-- C06 (corner, `[19/50, 43/100]`): the junction field. -/
  juncC06 : VJuncIneq KC06 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC06 hiC06 pvC06
    mC06
  /-- C06 (corner, `[19/50, 43/100]`): the region field. -/
  regionC06 : VRegionIneq KC06 tubeT6A_lo.c tubeT6A_lo.θ' pvC06 mC06 hiC06 sgC06
  /-- C07 (corner, `[43/100, 12/25]`): the separation fields. -/
  sepC07 : SepIneq KC07 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC07 hiC07
    tubeT6S_lo.pmax
  /-- C07 (corner, `[43/100, 12/25]`): the junction field. -/
  juncC07 : VJuncIneq KC07 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC07 hiC07 pvC07
    mC07
  /-- C07 (corner, `[43/100, 12/25]`): the region field. -/
  regionC07 : VRegionIneq KC07 tubeT6A_lo.c tubeT6A_lo.θ' pvC07 mC07 hiC07 sgC07
  /-- C08 (corner, `[12/25, 27/50]`): the separation fields. -/
  sepC08 : SepIneq KC08 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC08 hiC08
    tubeT6S_lo.pmax
  /-- C08 (corner, `[12/25, 27/50]`): the junction field. -/
  juncC08 : VJuncIneq KC08 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC08 hiC08 pvC08
    mC08
  /-- C08 (corner, `[12/25, 27/50]`): the region field. -/
  regionC08 : VRegionIneq KC08 tubeT6A_lo.c tubeT6A_lo.θ' pvC08 mC08 hiC08 sgC08
  /-- C09 (corner, `[27/50, 3/5]`): the separation fields. -/
  sepC09 : SepIneq KC09 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC09 hiC09
    tubeT6S_lo.pmax
  /-- C09 (corner, `[27/50, 3/5]`): the junction field. -/
  juncC09 : VJuncIneq KC09 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC09 hiC09 pvC09
    mC09
  /-- C09 (corner, `[27/50, 3/5]`): the region field. -/
  regionC09 : VRegionIneq KC09 tubeT6A_lo.c tubeT6A_lo.θ' pvC09 mC09 hiC09 sgC09
  /-- C10 (corner, `[3/5, 67/100]`): the separation fields. -/
  sepC10 : SepIneq KC10 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC10 hiC10
    tubeT6S_lo.pmax
  /-- C10 (corner, `[3/5, 67/100]`): the junction field. -/
  juncC10 : VJuncIneq KC10 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC10 hiC10 pvC10
    mC10
  /-- C10 (corner, `[3/5, 67/100]`): the region field. -/
  regionC10 : VRegionIneq KC10 tubeT6A_lo.c tubeT6A_lo.θ' pvC10 mC10 hiC10 sgC10
  /-- C11 (corner, `[67/100, 37/50]`): the separation fields. -/
  sepC11 : SepIneq KC11 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC11 hiC11
    tubeT6S_lo.pmax
  /-- C11 (corner, `[67/100, 37/50]`): the junction field. -/
  juncC11 : VJuncIneq KC11 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC11 hiC11 pvC11
    mC11
  /-- C11 (corner, `[67/100, 37/50]`): the region field. -/
  regionC11 : VRegionIneq KC11 tubeT6A_lo.c tubeT6A_lo.θ' pvC11 mC11 hiC11 sgC11
  /-- C12 (corner, `[37/50, 4/5]`): the separation fields. -/
  sepC12 : SepIneq KC12 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC12 hiC12
    tubeT6S_lo.pmax
  /-- C12 (corner, `[37/50, 4/5]`): the junction field. -/
  juncC12 : VJuncIneq KC12 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC12 hiC12 pvC12
    mC12
  /-- C12 (corner, `[37/50, 4/5]`): the region field. -/
  regionC12 : VRegionIneq KC12 tubeT6A_lo.c tubeT6A_lo.θ' pvC12 mC12 hiC12 sgC12
  /-- C13 (corner, `[4/5, 43/50]`): the separation fields. -/
  sepC13 : SepIneq KC13 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC13 hiC13
    tubeT6S_lo.pmax
  /-- C13 (corner, `[4/5, 43/50]`): the junction field. -/
  juncC13 : VJuncIneq KC13 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC13 hiC13 pvC13
    mC13
  /-- C13 (corner, `[4/5, 43/50]`): the region field. -/
  regionC13 : VRegionIneq KC13 tubeT6A_lo.c tubeT6A_lo.θ' pvC13 mC13 hiC13 sgC13
  /-- V00 (vertex, `[23/25, 24/25]`): the separation fields. -/
  sepV00 : SepIneq KV00 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV00 hiV00
    tubeT6S_hi.pmax
  /-- V00 (vertex, `[23/25, 24/25]`): the junction field. -/
  juncV00 : VJuncIneq KV00 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV00 hiV00 pvV00
    mV00
  /-- V00 (vertex, `[23/25, 24/25]`): the region field. -/
  regionV00 : VRegionIneq KV00 tubeT6A_hi.c tubeT6A_hi.θ' pvV00 mV00 hiV00 sgV00
  /-- V01 (vertex, `[24/25, 1]`): the separation fields. -/
  sepV01 : SepIneq KV01 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV01 hiV01
    tubeT6S_hi.pmax
  /-- V01 (vertex, `[24/25, 1]`): the junction field. -/
  juncV01 : VJuncIneq KV01 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV01 hiV01 pvV01
    mV01
  /-- V01 (vertex, `[24/25, 1]`): the region field. -/
  regionV01 : VRegionIneq KV01 tubeT6A_hi.c tubeT6A_hi.θ' pvV01 mV01 hiV01 sgV01
  /-- V02 (vertex, `[1, 26/25]`): the separation fields. -/
  sepV02 : SepIneq KV02 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV02 hiV02
    tubeT6S_hi.pmax
  /-- V02 (vertex, `[1, 26/25]`): the junction field. -/
  juncV02 : VJuncIneq KV02 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV02 hiV02 pvV02
    mV02
  /-- V02 (vertex, `[1, 26/25]`): the region field. -/
  regionV02 : VRegionIneq KV02 tubeT6A_hi.c tubeT6A_hi.θ' pvV02 mV02 hiV02 sgV02
  /-- V03 (vertex, `[26/25, 27/25]`): the separation fields. -/
  sepV03 : SepIneq KV03 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV03 hiV03
    tubeT6S_hi.pmax
  /-- V03 (vertex, `[26/25, 27/25]`): the junction field. -/
  juncV03 : VJuncIneq KV03 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV03 hiV03 pvV03
    mV03
  /-- V03 (vertex, `[26/25, 27/25]`): the region field. -/
  regionV03 : VRegionIneq KV03 tubeT6A_hi.c tubeT6A_hi.θ' pvV03 mV03 hiV03 sgV03
  /-- V04 (vertex, `[27/25, 28/25]`): the separation fields. -/
  sepV04 : SepIneq KV04 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV04 hiV04
    tubeT6S_hi.pmax
  /-- V04 (vertex, `[27/25, 28/25]`): the junction field. -/
  juncV04 : VJuncIneq KV04 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV04 hiV04 pvV04
    mV04
  /-- V04 (vertex, `[27/25, 28/25]`): the region field. -/
  regionV04 : VRegionIneq KV04 tubeT6A_hi.c tubeT6A_hi.θ' pvV04 mV04 hiV04 sgV04
  /-- V05 (vertex, `[28/25, 29/25]`): the separation fields. -/
  sepV05 : SepIneq KV05 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV05 hiV05
    tubeT6S_hi.pmax
  /-- V05 (vertex, `[28/25, 29/25]`): the junction field. -/
  juncV05 : VJuncIneq KV05 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV05 hiV05 pvV05
    mV05
  /-- V05 (vertex, `[28/25, 29/25]`): the region field. -/
  regionV05 : VRegionIneq KV05 tubeT6A_hi.c tubeT6A_hi.θ' pvV05 mV05 hiV05 sgV05
  /-- V06 (vertex, `[29/25, 6/5]`): the separation fields. -/
  sepV06 : SepIneq KV06 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV06 hiV06
    tubeT6S_hi.pmax
  /-- V06 (vertex, `[29/25, 6/5]`): the junction field. -/
  juncV06 : VJuncIneq KV06 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV06 hiV06 pvV06
    mV06
  /-- V06 (vertex, `[29/25, 6/5]`): the region field. -/
  regionV06 : VRegionIneq KV06 tubeT6A_hi.c tubeT6A_hi.θ' pvV06 mV06 hiV06 sgV06
  /-- V07 (vertex, `[6/5, 31/25]`): the separation fields. -/
  sepV07 : SepIneq KV07 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV07 hiV07
    tubeT6S_hi.pmax
  /-- V07 (vertex, `[6/5, 31/25]`): the junction field. -/
  juncV07 : VJuncIneq KV07 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV07 hiV07 pvV07
    mV07
  /-- V07 (vertex, `[6/5, 31/25]`): the region field. -/
  regionV07 : VRegionIneq KV07 tubeT6A_hi.c tubeT6A_hi.θ' pvV07 mV07 hiV07 sgV07
  /-- V08 (vertex, `[31/25, 32/25]`): the separation fields. -/
  sepV08 : SepIneq KV08 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV08 hiV08
    tubeT6S_hi.pmax
  /-- V08 (vertex, `[31/25, 32/25]`): the junction field. -/
  juncV08 : VJuncIneq KV08 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV08 hiV08 pvV08
    mV08
  /-- V08 (vertex, `[31/25, 32/25]`): the region field. -/
  regionV08 : VRegionIneq KV08 tubeT6A_hi.c tubeT6A_hi.θ' pvV08 mV08 hiV08 sgV08
  /-- V09 (vertex, `[32/25, 33/25]`): the separation fields. -/
  sepV09 : SepIneq KV09 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV09 hiV09
    tubeT6S_hi.pmax
  /-- V09 (vertex, `[32/25, 33/25]`): the junction field. -/
  juncV09 : VJuncIneq KV09 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV09 hiV09 pvV09
    mV09
  /-- V09 (vertex, `[32/25, 33/25]`): the region field. -/
  regionV09 : VRegionIneq KV09 tubeT6A_hi.c tubeT6A_hi.θ' pvV09 mV09 hiV09 sgV09
  /-- V10 (vertex, `[33/25, 34/25]`): the separation fields. -/
  sepV10 : SepIneq KV10 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV10 hiV10
    tubeT6S_hi.pmax
  /-- V10 (vertex, `[33/25, 34/25]`): the junction field. -/
  juncV10 : VJuncIneq KV10 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV10 hiV10 pvV10
    mV10
  /-- V10 (vertex, `[33/25, 34/25]`): the region field. -/
  regionV10 : VRegionIneq KV10 tubeT6A_hi.c tubeT6A_hi.θ' pvV10 mV10 hiV10 sgV10
  /-- V11 (vertex, `[34/25, 7/5]`): the separation fields. -/
  sepV11 : SepIneq KV11 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV11 hiV11
    tubeT6S_hi.pmax
  /-- V11 (vertex, `[34/25, 7/5]`): the junction field. -/
  juncV11 : VJuncIneq KV11 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV11 hiV11 pvV11
    mV11
  /-- V11 (vertex, `[34/25, 7/5]`): the region field. -/
  regionV11 : VRegionIneq KV11 tubeT6A_hi.c tubeT6A_hi.θ' pvV11 mV11 hiV11 sgV11
  /-- V12 (vertex, `[7/5, 36/25]`): the separation fields. -/
  sepV12 : SepIneq KV12 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV12 hiV12
    tubeT6S_hi.pmax
  /-- V12 (vertex, `[7/5, 36/25]`): the junction field. -/
  juncV12 : VJuncIneq KV12 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV12 hiV12 pvV12
    mV12
  /-- V12 (vertex, `[7/5, 36/25]`): the region field. -/
  regionV12 : VRegionIneq KV12 tubeT6A_hi.c tubeT6A_hi.θ' pvV12 mV12 hiV12 sgV12

/-! ## 2. The constants ((H4), proved) -/

/-- T6S_lo: the premises of `chart_consts`. -/
theorem constsT6S_lo :
    (0 < θzT6S_lo ∧ θzT6S_lo ≤ RzT6S_lo ∧ 0 ≤ θ₀zT6S_lo ∧ θ₀zT6S_lo < μzT6S_lo * θzT6S_lo : Prop) :=
  by norm_num [θzT6S_lo, RzT6S_lo, θ₀zT6S_lo, μzT6S_lo]

/-- T6A_lo: the premises of `chart_consts`. -/
theorem constsT6A_lo :
    (0 < θzT6A_lo ∧ θzT6A_lo ≤ RzT6A_lo ∧ 0 ≤ θ₀zT6A_lo ∧ θ₀zT6A_lo < μzT6A_lo * θzT6A_lo : Prop) :=
  by norm_num [θzT6A_lo, RzT6A_lo, θ₀zT6A_lo, μzT6A_lo]

/-- T6S_hi: the premises of `chart_consts`. -/
theorem constsT6S_hi :
    (0 < θzT6S_hi ∧ θzT6S_hi ≤ RzT6S_hi ∧ 0 ≤ θ₀zT6S_hi ∧ θ₀zT6S_hi < μzT6S_hi * θzT6S_hi : Prop) :=
  by norm_num [θzT6S_hi, RzT6S_hi, θ₀zT6S_hi, μzT6S_hi]

/-- T6A_hi: the premises of `chart_consts`. -/
theorem constsT6A_hi :
    (0 < θzT6A_hi ∧ θzT6A_hi ≤ RzT6A_hi ∧ 0 ≤ θ₀zT6A_hi ∧ θ₀zT6A_hi < μzT6A_hi * θzT6A_hi : Prop) :=
  by norm_num [θzT6A_hi, RzT6A_hi, θ₀zT6A_hi, μzT6A_hi]

/-- **`ρ < ρ_S(h)` from one rational check** (field 12, `hi_lt`, proved): for
`0 < h ≤ H ≤ 1/2` and `0 ≤ ρ ≤ P`, `P · 2H(1 + H − H²) < (1 − H²)(1 − 3H²)` gives `ρ < ρ_S(h)`, since the denominator `2h(1 + h − h²)` of `Tube.rhoSq` increases and its numerator
`(1 − h²)(1 − 3h²)` decreases on `[0, 1/2]`. -/
theorem lt_rhoSq_of_le {ρ P h H : ℝ} (hρ : 0 ≤ ρ) (hρP : ρ ≤ P) (h0 : 0 < h) (hH : h ≤ H)
    (hH2 : H ≤ 1 / 2) (hc : P * (2 * H * (1 + H - H ^ 2)) < (1 - H ^ 2) * (1 - 3 * H ^ 2)) :
    ρ < Tube.rhoSq h := by
  unfold Tube.rhoSq
  have hD : 0 < 2 * h * (1 + h - h ^ 2) := by nlinarith
  rw [lt_div_iff₀ hD]
  have k1 : 0 ≤ 1 + H + h - H ^ 2 - H * h - h ^ 2 := by nlinarith
  have hDH : 2 * h * (1 + h - h ^ 2) ≤ 2 * H * (1 + H - H ^ 2) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hH) k1]
  have k2 : 0 ≤ (H - h) * (H + h) := mul_nonneg (sub_nonneg.2 hH) (by linarith)
  have k3 : 0 ≤ 4 - 3 * H ^ 2 - 3 * h ^ 2 := by nlinarith
  have hN : (1 - H ^ 2) * (1 - 3 * H ^ 2) ≤ (1 - h ^ 2) * (1 - 3 * h ^ 2) := by
    nlinarith [mul_nonneg k2 k3]
  calc ρ * (2 * h * (1 + h - h ^ 2)) ≤ P * (2 * H * (1 + H - H ^ 2)) :=
        mul_le_mul hρP hDH hD.le (le_trans hρ hρP)
    _ < (1 - H ^ 2) * (1 - 3 * H ^ 2) := hc
    _ ≤ (1 - h ^ 2) * (1 - 3 * h ^ 2) := hN

/-- `chart_consts` with its four premises bundled (the form of `constsT6S_lo`, …). -/
theorem chart_consts_of {θz Rz θ₀z μz : ℝ} (k : ℕ)
    (h : 0 < θz ∧ θz ≤ Rz ∧ 0 ≤ θ₀z ∧ θ₀z < μz * θz) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < chartθ' θz k ρ ∧ chartθ' θz k ρ ≤ chartR Rz ρ ∧ 0 ≤ chartθ₀ θ₀z k ρ ∧
      chartθ₀ θ₀z k ρ < chartμ μz ρ * chartθ' θz k ρ :=
  chart_consts k h.1 h.2.1 h.2.2.1 h.2.2.2 hρ

/-- `p_max` of the two lower tubes agree (`q_max = 3/5`). -/
theorem pmax_le_lo (ρ : ℝ) : tubeT6S_lo.pmax ρ ≤ tubeT6A_lo.pmax ρ :=
  le_of_eq (congrArg (fun q => chartPmax q ρ) (by norm_num [qmaxT6S_lo, qmaxT6A_lo]))

/-- `p_max` of the two upper tubes agree (`q_max = 3/5`). -/
theorem pmax_le_hi (ρ : ℝ) : tubeT6S_hi.pmax ρ ≤ tubeT6A_hi.pmax ρ :=
  le_of_eq (congrArg (fun q => chartPmax q ρ) (by norm_num [qmaxT6S_hi, qmaxT6A_hi]))

/-! ## 3. The four tubes are valid -/

variable (h : Certificate)
include h

/-- T6S_lo (field 1): `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT6S_lo`,
`chart_consts` (`k = 0`, `ρ ≥ 853/5000 > 0`) and `critQST6S_lo`. -/
theorem validT6S_lo : tubeT6S_lo.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT6S_lo.tubeIneqsS
    (fun _ hρ => chart_consts_of 0 constsT6S_lo (le_trans (by norm_num [ρaT6S_lo]) hρ.1))
    h.critQST6S_lo⟩

/-- T6A_lo (field 1): `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT6A_lo`,
`chart_consts` (`k = 0`, `ρ ≥ 853/5000 > 0`) and `critQAT6A_lo`. -/
theorem validT6A_lo : tubeT6A_lo.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT6A_lo.tubeIneqsA
    (fun _ hρ => chart_consts_of 0 constsT6A_lo (le_trans (by norm_num [ρaT6A_lo]) hρ.1))
    h.critQAT6A_lo⟩

/-- T6S_hi (field 1): `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT6S_hi`,
`chart_consts` (`k = 0`, `ρ ≥ 23/25 > 0`) and `critQST6S_hi`. -/
theorem validT6S_hi : tubeT6S_hi.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT6S_hi.tubeIneqsS
    (fun _ hρ => chart_consts_of 0 constsT6S_hi (le_trans (by norm_num [ρaT6S_hi]) hρ.1))
    h.critQST6S_hi⟩

/-- T6A_hi (field 1): `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT6A_hi`,
`chart_consts` (`k = 0`, `ρ ≥ 23/25 > 0`) and `critQAT6A_hi`. -/
theorem validT6A_hi : tubeT6A_hi.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT6A_hi.tubeIneqsA
    (fun _ hρ => chart_consts_of 0 constsT6A_hi (le_trans (by norm_num [ρaT6A_hi]) hρ.1))
    h.critQAT6A_hi⟩

/-! ## 4. The 28 ρ-pieces (field 12 in Lean: `norm_num`, `linarith`, `lt_rhoSq_of_le`) -/

/-- **Piece Q00** (`hN7b_cone` on `[853/5000, 1827/10000]`; fields 2–6, 12;
Proposition 8 `nprop:alleq`): `ConePiece` on the tubes `T6S_lo`, `T6A_lo`. -/
theorem pieceQ00 : ConePiece KQ00 tubeT6S_lo tubeT6A_lo mQ00 loQ00 hiQ00 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  rho_le := fun ρ hρ => by
    simp only [KQ00, mem_Icc] at hρ
    linarith [hρ.1, hρ.2]
  lo_pos := fun ρ hρ => by
    simp only [KQ00, mem_Icc] at hρ
    simp only [loQ00]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KQ00, mem_Icc] at hρ
    simp only [hiQ00]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KQ00, mem_Icc] at hρ
    simp only [mQ00]
    linarith [hρ.1, hρ.2]
  sep := h.sepQ00
  junc := h.juncQ00
  region := h.regionQ00
  mvt := h.mvtQ00
  sigma := h.sigmaQ00

/-- **Piece C00** (corner; v0-barrier on `[363/2000, 21/100]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 36711/400000`. -/
theorem pieceC00 : VConePiece KC00 tubeT6S_lo tubeT6A_lo pvC00 mC00 loC00 hiC00 sgC00 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC00, mem_Icc] at hρ
    simp only [pvC00]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC00, mem_Icc] at hρ
    simp only [pvC00, loC00]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC00, mem_Icc] at hρ
    simp only [loC00, hiC00]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC00, mem_Icc] at hρ
    simp only [hiC00]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (36711 / 400000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC00, mem_Icc] at hρ
    simp only [mC00]
    linarith [hρ.1, hρ.2]
  sep := h.sepC00
  junc := h.juncC00
  region := h.regionC00

/-- **Piece C01** (corner; v0-barrier on `[21/100, 6/25]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 222159/2000000`. -/
theorem pieceC01 : VConePiece KC01 tubeT6S_lo tubeT6A_lo pvC01 mC01 loC01 hiC01 sgC01 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC01, mem_Icc] at hρ
    simp only [pvC01]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC01, mem_Icc] at hρ
    simp only [pvC01, loC01]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC01, mem_Icc] at hρ
    simp only [loC01, hiC01]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC01, mem_Icc] at hρ
    simp only [hiC01]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (222159 / 2000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC01, mem_Icc] at hρ
    simp only [mC01]
    linarith [hρ.1, hρ.2]
  sep := h.sepC01
  junc := h.juncC01
  region := h.regionC01

/-- **Piece C02** (corner; v0-barrier on `[6/25, 27/100]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 19947/156250`. -/
theorem pieceC02 : VConePiece KC02 tubeT6S_lo tubeT6A_lo pvC02 mC02 loC02 hiC02 sgC02 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC02, mem_Icc] at hρ
    simp only [pvC02]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC02, mem_Icc] at hρ
    simp only [pvC02, loC02]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC02, mem_Icc] at hρ
    simp only [loC02, hiC02]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC02, mem_Icc] at hρ
    simp only [hiC02]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (19947 / 156250 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC02, mem_Icc] at hρ
    simp only [mC02]
    linarith [hρ.1, hρ.2]
  sep := h.sepC02
  junc := h.juncC02
  region := h.regionC02

/-- **Piece C03** (corner; v0-barrier on `[27/100, 3/10]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 142017/1000000`. -/
theorem pieceC03 : VConePiece KC03 tubeT6S_lo tubeT6A_lo pvC03 mC03 loC03 hiC03 sgC03 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC03, mem_Icc] at hρ
    simp only [pvC03]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC03, mem_Icc] at hρ
    simp only [pvC03, loC03]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC03, mem_Icc] at hρ
    simp only [loC03, hiC03]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC03, mem_Icc] at hρ
    simp only [hiC03]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (142017 / 1000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC03, mem_Icc] at hρ
    simp only [mC03]
    linarith [hρ.1, hρ.2]
  sep := h.sepC03
  junc := h.juncC03
  region := h.regionC03

/-- **Piece C04** (corner; v0-barrier on `[3/10, 17/50]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1584681/10000000`. -/
theorem pieceC04 : VConePiece KC04 tubeT6S_lo tubeT6A_lo pvC04 mC04 loC04 hiC04 sgC04 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC04, mem_Icc] at hρ
    simp only [pvC04]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC04, mem_Icc] at hρ
    simp only [pvC04, loC04]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC04, mem_Icc] at hρ
    simp only [loC04, hiC04]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC04, mem_Icc] at hρ
    simp only [hiC04]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1584681 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC04, mem_Icc] at hρ
    simp only [mC04]
    linarith [hρ.1, hρ.2]
  sep := h.sepC04
  junc := h.juncC04
  region := h.regionC04

/-- **Piece C05** (corner; v0-barrier on `[17/50, 19/50]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1720357/10000000`. -/
theorem pieceC05 : VConePiece KC05 tubeT6S_lo tubeT6A_lo pvC05 mC05 loC05 hiC05 sgC05 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC05, mem_Icc] at hρ
    simp only [pvC05]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC05, mem_Icc] at hρ
    simp only [pvC05, loC05]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC05, mem_Icc] at hρ
    simp only [loC05, hiC05]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC05, mem_Icc] at hρ
    simp only [hiC05]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1720357 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC05, mem_Icc] at hρ
    simp only [mC05]
    linarith [hρ.1, hρ.2]
  sep := h.sepC05
  junc := h.juncC05
  region := h.regionC05

/-- **Piece C06** (corner; v0-barrier on `[19/50, 43/100]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1861189/10000000`. -/
theorem pieceC06 : VConePiece KC06 tubeT6S_lo tubeT6A_lo pvC06 mC06 loC06 hiC06 sgC06 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC06, mem_Icc] at hρ
    simp only [pvC06]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC06, mem_Icc] at hρ
    simp only [pvC06, loC06]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC06, mem_Icc] at hρ
    simp only [loC06, hiC06]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC06, mem_Icc] at hρ
    simp only [hiC06]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1861189 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC06, mem_Icc] at hρ
    simp only [mC06]
    linarith [hρ.1, hρ.2]
  sep := h.sepC06
  junc := h.juncC06
  region := h.regionC06

/-- **Piece C07** (corner; v0-barrier on `[43/100, 12/25]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1973407/10000000`. -/
theorem pieceC07 : VConePiece KC07 tubeT6S_lo tubeT6A_lo pvC07 mC07 loC07 hiC07 sgC07 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC07, mem_Icc] at hρ
    simp only [pvC07]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC07, mem_Icc] at hρ
    simp only [pvC07, loC07]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC07, mem_Icc] at hρ
    simp only [loC07, hiC07]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC07, mem_Icc] at hρ
    simp only [hiC07]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1973407 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC07, mem_Icc] at hρ
    simp only [mC07]
    linarith [hρ.1, hρ.2]
  sep := h.sepC07
  junc := h.juncC07
  region := h.regionC07

/-- **Piece C08** (corner; v0-barrier on `[12/25, 27/50]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2081241/10000000`. -/
theorem pieceC08 : VConePiece KC08 tubeT6S_lo tubeT6A_lo pvC08 mC08 loC08 hiC08 sgC08 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC08, mem_Icc] at hρ
    simp only [pvC08]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC08, mem_Icc] at hρ
    simp only [pvC08, loC08]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC08, mem_Icc] at hρ
    simp only [loC08, hiC08]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC08, mem_Icc] at hρ
    simp only [hiC08]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2081241 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC08, mem_Icc] at hρ
    simp only [mC08]
    linarith [hρ.1, hρ.2]
  sep := h.sepC08
  junc := h.juncC08
  region := h.regionC08

/-- **Piece C09** (corner; v0-barrier on `[27/50, 3/5]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1081841/5000000`. -/
theorem pieceC09 : VConePiece KC09 tubeT6S_lo tubeT6A_lo pvC09 mC09 loC09 hiC09 sgC09 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC09, mem_Icc] at hρ
    simp only [pvC09]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC09, mem_Icc] at hρ
    simp only [pvC09, loC09]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC09, mem_Icc] at hρ
    simp only [loC09, hiC09]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC09, mem_Icc] at hρ
    simp only [hiC09]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1081841 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC09, mem_Icc] at hρ
    simp only [mC09]
    linarith [hρ.1, hρ.2]
  sep := h.sepC09
  junc := h.juncC09
  region := h.regionC09

/-- **Piece C10** (corner; v0-barrier on `[3/5, 67/100]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 279627/1250000`. -/
theorem pieceC10 : VConePiece KC10 tubeT6S_lo tubeT6A_lo pvC10 mC10 loC10 hiC10 sgC10 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC10, mem_Icc] at hρ
    simp only [pvC10]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC10, mem_Icc] at hρ
    simp only [pvC10, loC10]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC10, mem_Icc] at hρ
    simp only [loC10, hiC10]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC10, mem_Icc] at hρ
    simp only [hiC10]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (279627 / 1250000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC10, mem_Icc] at hρ
    simp only [mC10]
    linarith [hρ.1, hρ.2]
  sep := h.sepC10
  junc := h.juncC10
  region := h.regionC10

/-- **Piece C11** (corner; v0-barrier on `[67/100, 37/50]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 572373/2500000`. -/
theorem pieceC11 : VConePiece KC11 tubeT6S_lo tubeT6A_lo pvC11 mC11 loC11 hiC11 sgC11 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC11, mem_Icc] at hρ
    simp only [pvC11]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC11, mem_Icc] at hρ
    simp only [pvC11, loC11]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC11, mem_Icc] at hρ
    simp only [loC11, hiC11]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC11, mem_Icc] at hρ
    simp only [hiC11]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (572373 / 2500000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC11, mem_Icc] at hρ
    simp only [mC11]
    linarith [hρ.1, hρ.2]
  sep := h.sepC11
  junc := h.juncC11
  region := h.regionC11

/-- **Piece C12** (corner; v0-barrier on `[37/50, 4/5]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2321523/10000000`. -/
theorem pieceC12 : VConePiece KC12 tubeT6S_lo tubeT6A_lo pvC12 mC12 loC12 hiC12 sgC12 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC12, mem_Icc] at hρ
    simp only [pvC12]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC12, mem_Icc] at hρ
    simp only [pvC12, loC12]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC12, mem_Icc] at hρ
    simp only [loC12, hiC12]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC12, mem_Icc] at hρ
    simp only [hiC12]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2321523 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC12, mem_Icc] at hρ
    simp only [mC12]
    linarith [hρ.1, hρ.2]
  sep := h.sepC12
  junc := h.juncC12
  region := h.regionC12

/-- **Piece C13** (corner; v0-barrier on `[4/5, 43/50]` ⊆ `[363/2000, 43/50]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_lo`, `T6A_lo`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1172439/5000000`. -/
theorem pieceC13 : VConePiece KC13 tubeT6S_lo tubeT6A_lo pvC13 mC13 loC13 hiC13 sgC13 where
  validS := validT6S_lo h
  validA := validT6A_lo h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_lo]) (by norm_num [ρbT6S_lo])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_lo]) (by norm_num [ρbT6A_lo])
  pmax_le := fun ρ _ => pmax_le_lo ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KC13, mem_Icc] at hρ
    simp only [pvC13]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KC13, mem_Icc] at hρ
    simp only [pvC13, loC13]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KC13, mem_Icc] at hρ
    simp only [loC13, hiC13]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KC13, mem_Icc] at hρ
    simp only [hiC13]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1172439 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KC13, mem_Icc] at hρ
    simp only [mC13]
    linarith [hρ.1, hρ.2]
  sep := h.sepC13
  junc := h.juncC13
  region := h.regionC13

/-- **Piece V00** (vertex; v0-barrier on `[23/25, 24/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2367093/10000000`. -/
theorem pieceV00 : VConePiece KV00 tubeT6S_hi tubeT6A_hi pvV00 mV00 loV00 hiV00 sgV00 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV00, mem_Icc] at hρ
    simp only [pvV00]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV00, mem_Icc] at hρ
    simp only [pvV00, loV00]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV00, mem_Icc] at hρ
    simp only [loV00, hiV00]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV00, mem_Icc] at hρ
    simp only [hiV00]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2367093 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV00, mem_Icc] at hρ
    simp only [mV00]
    linarith [hρ.1, hρ.2]
  sep := h.sepV00
  junc := h.juncV00
  region := h.regionV00

/-- **Piece V01** (vertex; v0-barrier on `[24/25, 1]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 592901/2500000`. -/
theorem pieceV01 : VConePiece KV01 tubeT6S_hi tubeT6A_hi pvV01 mV01 loV01 hiV01 sgV01 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV01, mem_Icc] at hρ
    simp only [pvV01]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV01, mem_Icc] at hρ
    simp only [pvV01, loV01]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV01, mem_Icc] at hρ
    simp only [loV01, hiV01]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV01, mem_Icc] at hρ
    simp only [hiV01]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (592901 / 2500000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV01, mem_Icc] at hρ
    simp only [mV01]
    linarith [hρ.1, hρ.2]
  sep := h.sepV01
  junc := h.juncV01
  region := h.regionV01

/-- **Piece V02** (vertex; v0-barrier on `[1, 26/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 474787/2000000`. -/
theorem pieceV02 : VConePiece KV02 tubeT6S_hi tubeT6A_hi pvV02 mV02 loV02 hiV02 sgV02 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV02, mem_Icc] at hρ
    simp only [pvV02]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV02, mem_Icc] at hρ
    simp only [pvV02, loV02]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV02, mem_Icc] at hρ
    simp only [loV02, hiV02]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV02, mem_Icc] at hρ
    simp only [hiV02]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (474787 / 2000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV02, mem_Icc] at hρ
    simp only [mV02]
    linarith [hρ.1, hρ.2]
  sep := h.sepV02
  junc := h.juncV02
  region := h.regionV02

/-- **Piece V03** (vertex; v0-barrier on `[26/25, 27/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1187169/5000000`. -/
theorem pieceV03 : VConePiece KV03 tubeT6S_hi tubeT6A_hi pvV03 mV03 loV03 hiV03 sgV03 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV03, mem_Icc] at hρ
    simp only [pvV03]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV03, mem_Icc] at hρ
    simp only [pvV03, loV03]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV03, mem_Icc] at hρ
    simp only [loV03, hiV03]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV03, mem_Icc] at hρ
    simp only [hiV03]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1187169 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV03, mem_Icc] at hρ
    simp only [mV03]
    linarith [hρ.1, hρ.2]
  sep := h.sepV03
  junc := h.juncV03
  region := h.regionV03

/-- **Piece V04** (vertex; v0-barrier on `[27/25, 28/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 296789/1250000`. -/
theorem pieceV04 : VConePiece KV04 tubeT6S_hi tubeT6A_hi pvV04 mV04 loV04 hiV04 sgV04 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV04, mem_Icc] at hρ
    simp only [pvV04]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV04, mem_Icc] at hρ
    simp only [pvV04, loV04]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV04, mem_Icc] at hρ
    simp only [loV04, hiV04]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV04, mem_Icc] at hρ
    simp only [hiV04]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (296789 / 1250000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV04, mem_Icc] at hρ
    simp only [mV04]
    linarith [hρ.1, hρ.2]
  sep := h.sepV04
  junc := h.juncV04
  region := h.regionV04

/-- **Piece V05** (vertex; v0-barrier on `[28/25, 29/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 593253/2500000`. -/
theorem pieceV05 : VConePiece KV05 tubeT6S_hi tubeT6A_hi pvV05 mV05 loV05 hiV05 sgV05 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV05, mem_Icc] at hρ
    simp only [pvV05]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV05, mem_Icc] at hρ
    simp only [pvV05, loV05]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV05, mem_Icc] at hρ
    simp only [loV05, hiV05]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV05, mem_Icc] at hρ
    simp only [hiV05]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (593253 / 2500000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV05, mem_Icc] at hρ
    simp only [mV05]
    linarith [hρ.1, hρ.2]
  sep := h.sepV05
  junc := h.juncV05
  region := h.regionV05

/-- **Piece V06** (vertex; v0-barrier on `[29/25, 6/5]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2370201/10000000`. -/
theorem pieceV06 : VConePiece KV06 tubeT6S_hi tubeT6A_hi pvV06 mV06 loV06 hiV06 sgV06 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV06, mem_Icc] at hρ
    simp only [pvV06]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV06, mem_Icc] at hρ
    simp only [pvV06, loV06]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV06, mem_Icc] at hρ
    simp only [loV06, hiV06]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV06, mem_Icc] at hρ
    simp only [hiV06]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2370201 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV06, mem_Icc] at hρ
    simp only [mV06]
    linarith [hρ.1, hρ.2]
  sep := h.sepV06
  junc := h.juncV06
  region := h.regionV06

/-- **Piece V07** (vertex; v0-barrier on `[6/5, 31/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 47321/200000`. -/
theorem pieceV07 : VConePiece KV07 tubeT6S_hi tubeT6A_hi pvV07 mV07 loV07 hiV07 sgV07 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV07, mem_Icc] at hρ
    simp only [pvV07]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV07, mem_Icc] at hρ
    simp only [pvV07, loV07]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV07, mem_Icc] at hρ
    simp only [loV07, hiV07]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV07, mem_Icc] at hρ
    simp only [hiV07]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (47321 / 200000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV07, mem_Icc] at hρ
    simp only [mV07]
    linarith [hρ.1, hρ.2]
  sep := h.sepV07
  junc := h.juncV07
  region := h.regionV07

/-- **Piece V08** (vertex; v0-barrier on `[31/25, 32/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2360713/10000000`. -/
theorem pieceV08 : VConePiece KV08 tubeT6S_hi tubeT6A_hi pvV08 mV08 loV08 hiV08 sgV08 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV08, mem_Icc] at hρ
    simp only [pvV08]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV08, mem_Icc] at hρ
    simp only [pvV08, loV08]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV08, mem_Icc] at hρ
    simp only [loV08, hiV08]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV08, mem_Icc] at hρ
    simp only [hiV08]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2360713 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV08, mem_Icc] at hρ
    simp only [mV08]
    linarith [hρ.1, hρ.2]
  sep := h.sepV08
  junc := h.juncV08
  region := h.regionV08

/-- **Piece V09** (vertex; v0-barrier on `[32/25, 33/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 588581/2500000`. -/
theorem pieceV09 : VConePiece KV09 tubeT6S_hi tubeT6A_hi pvV09 mV09 loV09 hiV09 sgV09 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV09, mem_Icc] at hρ
    simp only [pvV09]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV09, mem_Icc] at hρ
    simp only [pvV09, loV09]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV09, mem_Icc] at hρ
    simp only [loV09, hiV09]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV09, mem_Icc] at hρ
    simp only [hiV09]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (588581 / 2500000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV09, mem_Icc] at hρ
    simp only [mV09]
    linarith [hρ.1, hρ.2]
  sep := h.sepV09
  junc := h.juncV09
  region := h.regionV09

/-- **Piece V10** (vertex; v0-barrier on `[33/25, 34/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2347003/10000000`. -/
theorem pieceV10 : VConePiece KV10 tubeT6S_hi tubeT6A_hi pvV10 mV10 loV10 hiV10 sgV10 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV10, mem_Icc] at hρ
    simp only [pvV10]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV10, mem_Icc] at hρ
    simp only [pvV10, loV10]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV10, mem_Icc] at hρ
    simp only [loV10, hiV10]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV10, mem_Icc] at hρ
    simp only [hiV10]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2347003 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV10, mem_Icc] at hρ
    simp only [mV10]
    linarith [hρ.1, hρ.2]
  sep := h.sepV10
  junc := h.juncV10
  region := h.regionV10

/-- **Piece V11** (vertex; v0-barrier on `[34/25, 7/5]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 1169429/5000000`. -/
theorem pieceV11 : VConePiece KV11 tubeT6S_hi tubeT6A_hi pvV11 mV11 loV11 hiV11 sgV11 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV11, mem_Icc] at hρ
    simp only [pvV11]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV11, mem_Icc] at hρ
    simp only [pvV11, loV11]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV11, mem_Icc] at hρ
    simp only [loV11, hiV11]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV11, mem_Icc] at hρ
    simp only [hiV11]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (1169429 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV11, mem_Icc] at hρ
    simp only [mV11]
    linarith [hρ.1, hρ.2]
  sep := h.sepV11
  junc := h.juncV11
  region := h.regionV11

/-- **Piece V12** (vertex; v0-barrier on `[7/5, 36/25]` ⊆ `[23/25, 36/25]`;
fields 7, 8, 12; Proposition 8 `nprop:alleq`): `VConePiece` on the tubes
`T6S_hi`, `T6A_hi`; `ρ < ρ_S(hi ρ)` by `lt_rhoSq_of_le` with `H = 2329983/10000000`. -/
theorem pieceV12 : VConePiece KV12 tubeT6S_hi tubeT6A_hi pvV12 mV12 loV12 hiV12 sgV12 where
  validS := validT6S_hi h
  validA := validT6A_hi h
  subS := Icc_subset_Icc (by norm_num [ρaT6S_hi]) (by norm_num [ρbT6S_hi])
  subA := Icc_subset_Icc (by norm_num [ρaT6A_hi]) (by norm_num [ρbT6A_hi])
  pmax_le := fun ρ _ => pmax_le_hi ρ
  pv_nonneg := fun ρ hρ => by
    simp only [KV12, mem_Icc] at hρ
    simp only [pvV12]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KV12, mem_Icc] at hρ
    simp only [pvV12, loV12]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KV12, mem_Icc] at hρ
    simp only [loV12, hiV12]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KV12, mem_Icc] at hρ
    simp only [hiV12]
    refine ⟨by linarith [hρ.1, hρ.2],
      lt_rhoSq_of_le (H := (2329983 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  m_pos := fun ρ hρ => by
    simp only [KV12, mem_Icc] at hρ
    simp only [mV12]
    linarith [hρ.1, hρ.2]
  sep := h.sepV12
  junc := h.juncV12
  region := h.regionV12

/-! ## 5. The `cone` and `vcone` fields of `N7bTubeCert` -/

/-- **The `cone` field of `N7bTubeCert`** (field 12; Proposition 8,
`nprop:alleq`): `[853/5000, 1827/10000]` is the piece `Q00` itself. -/
theorem cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2,
    ∃ TA : CTube 3, ∃ m lo hi : ℝ → ℝ, ρ ∈ K ∧ ConePiece K TS TA m lo hi :=
  fun _ hρ => ⟨KQ00, tubeT6S_lo, tubeT6A_lo, mQ00, loQ00, hiQ00, hρ, pieceQ00 h⟩

/-- **The `vcone` field of `N7bTubeCert`** (field 12; Proposition 8,
`nprop:alleq`): `[363/2000, 43/50]` by the corner pieces `C00`–`C13` and `[23/25, 36/25]` by the
vertex pieces `V00`–`V12` (consecutive closed pieces share their end points), by interval case
splits. -/
theorem vcone : ∀ ρ ∈ Icc (363 / 2000 : ℝ) (43 / 50) ∪ Icc (23 / 25) (36 / 25), ∃ K : Set ℝ,
    ∃ TS : CTube 2, ∃ TA : CTube 3, ∃ pv m lo hi sg : ℝ → ℝ,
      ρ ∈ K ∧ VConePiece K TS TA pv m lo hi sg := by
  rintro ρ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases le_or_gt ρ (21 / 100) with hC00 | hC00'
    · exact ⟨KC00, tubeT6S_lo, tubeT6A_lo, pvC00, mC00, loC00, hiC00, sgC00,
        ⟨h1, hC00⟩, pieceC00 h⟩
    rcases le_or_gt ρ (6 / 25) with hC01 | hC01'
    · exact ⟨KC01, tubeT6S_lo, tubeT6A_lo, pvC01, mC01, loC01, hiC01, sgC01,
        ⟨hC00'.le, hC01⟩, pieceC01 h⟩
    rcases le_or_gt ρ (27 / 100) with hC02 | hC02'
    · exact ⟨KC02, tubeT6S_lo, tubeT6A_lo, pvC02, mC02, loC02, hiC02, sgC02,
        ⟨hC01'.le, hC02⟩, pieceC02 h⟩
    rcases le_or_gt ρ (3 / 10) with hC03 | hC03'
    · exact ⟨KC03, tubeT6S_lo, tubeT6A_lo, pvC03, mC03, loC03, hiC03, sgC03,
        ⟨hC02'.le, hC03⟩, pieceC03 h⟩
    rcases le_or_gt ρ (17 / 50) with hC04 | hC04'
    · exact ⟨KC04, tubeT6S_lo, tubeT6A_lo, pvC04, mC04, loC04, hiC04, sgC04,
        ⟨hC03'.le, hC04⟩, pieceC04 h⟩
    rcases le_or_gt ρ (19 / 50) with hC05 | hC05'
    · exact ⟨KC05, tubeT6S_lo, tubeT6A_lo, pvC05, mC05, loC05, hiC05, sgC05,
        ⟨hC04'.le, hC05⟩, pieceC05 h⟩
    rcases le_or_gt ρ (43 / 100) with hC06 | hC06'
    · exact ⟨KC06, tubeT6S_lo, tubeT6A_lo, pvC06, mC06, loC06, hiC06, sgC06,
        ⟨hC05'.le, hC06⟩, pieceC06 h⟩
    rcases le_or_gt ρ (12 / 25) with hC07 | hC07'
    · exact ⟨KC07, tubeT6S_lo, tubeT6A_lo, pvC07, mC07, loC07, hiC07, sgC07,
        ⟨hC06'.le, hC07⟩, pieceC07 h⟩
    rcases le_or_gt ρ (27 / 50) with hC08 | hC08'
    · exact ⟨KC08, tubeT6S_lo, tubeT6A_lo, pvC08, mC08, loC08, hiC08, sgC08,
        ⟨hC07'.le, hC08⟩, pieceC08 h⟩
    rcases le_or_gt ρ (3 / 5) with hC09 | hC09'
    · exact ⟨KC09, tubeT6S_lo, tubeT6A_lo, pvC09, mC09, loC09, hiC09, sgC09,
        ⟨hC08'.le, hC09⟩, pieceC09 h⟩
    rcases le_or_gt ρ (67 / 100) with hC10 | hC10'
    · exact ⟨KC10, tubeT6S_lo, tubeT6A_lo, pvC10, mC10, loC10, hiC10, sgC10,
        ⟨hC09'.le, hC10⟩, pieceC10 h⟩
    rcases le_or_gt ρ (37 / 50) with hC11 | hC11'
    · exact ⟨KC11, tubeT6S_lo, tubeT6A_lo, pvC11, mC11, loC11, hiC11, sgC11,
        ⟨hC10'.le, hC11⟩, pieceC11 h⟩
    rcases le_or_gt ρ (4 / 5) with hC12 | hC12'
    · exact ⟨KC12, tubeT6S_lo, tubeT6A_lo, pvC12, mC12, loC12, hiC12, sgC12,
        ⟨hC11'.le, hC12⟩, pieceC12 h⟩
    exact ⟨KC13, tubeT6S_lo, tubeT6A_lo, pvC13, mC13, loC13, hiC13, sgC13,
      ⟨hC12'.le, h2⟩, pieceC13 h⟩
  · rcases le_or_gt ρ (24 / 25) with hV00 | hV00'
    · exact ⟨KV00, tubeT6S_hi, tubeT6A_hi, pvV00, mV00, loV00, hiV00, sgV00,
        ⟨h1, hV00⟩, pieceV00 h⟩
    rcases le_or_gt ρ 1 with hV01 | hV01'
    · exact ⟨KV01, tubeT6S_hi, tubeT6A_hi, pvV01, mV01, loV01, hiV01, sgV01,
        ⟨hV00'.le, hV01⟩, pieceV01 h⟩
    rcases le_or_gt ρ (26 / 25) with hV02 | hV02'
    · exact ⟨KV02, tubeT6S_hi, tubeT6A_hi, pvV02, mV02, loV02, hiV02, sgV02,
        ⟨hV01'.le, hV02⟩, pieceV02 h⟩
    rcases le_or_gt ρ (27 / 25) with hV03 | hV03'
    · exact ⟨KV03, tubeT6S_hi, tubeT6A_hi, pvV03, mV03, loV03, hiV03, sgV03,
        ⟨hV02'.le, hV03⟩, pieceV03 h⟩
    rcases le_or_gt ρ (28 / 25) with hV04 | hV04'
    · exact ⟨KV04, tubeT6S_hi, tubeT6A_hi, pvV04, mV04, loV04, hiV04, sgV04,
        ⟨hV03'.le, hV04⟩, pieceV04 h⟩
    rcases le_or_gt ρ (29 / 25) with hV05 | hV05'
    · exact ⟨KV05, tubeT6S_hi, tubeT6A_hi, pvV05, mV05, loV05, hiV05, sgV05,
        ⟨hV04'.le, hV05⟩, pieceV05 h⟩
    rcases le_or_gt ρ (6 / 5) with hV06 | hV06'
    · exact ⟨KV06, tubeT6S_hi, tubeT6A_hi, pvV06, mV06, loV06, hiV06, sgV06,
        ⟨hV05'.le, hV06⟩, pieceV06 h⟩
    rcases le_or_gt ρ (31 / 25) with hV07 | hV07'
    · exact ⟨KV07, tubeT6S_hi, tubeT6A_hi, pvV07, mV07, loV07, hiV07, sgV07,
        ⟨hV06'.le, hV07⟩, pieceV07 h⟩
    rcases le_or_gt ρ (32 / 25) with hV08 | hV08'
    · exact ⟨KV08, tubeT6S_hi, tubeT6A_hi, pvV08, mV08, loV08, hiV08, sgV08,
        ⟨hV07'.le, hV08⟩, pieceV08 h⟩
    rcases le_or_gt ρ (33 / 25) with hV09 | hV09'
    · exact ⟨KV09, tubeT6S_hi, tubeT6A_hi, pvV09, mV09, loV09, hiV09, sgV09,
        ⟨hV08'.le, hV09⟩, pieceV09 h⟩
    rcases le_or_gt ρ (34 / 25) with hV10 | hV10'
    · exact ⟨KV10, tubeT6S_hi, tubeT6A_hi, pvV10, mV10, loV10, hiV10, sgV10,
        ⟨hV09'.le, hV10⟩, pieceV10 h⟩
    rcases le_or_gt ρ (7 / 5) with hV11 | hV11'
    · exact ⟨KV11, tubeT6S_hi, tubeT6A_hi, pvV11, mV11, loV11, hiV11, sgV11,
        ⟨hV10'.le, hV11⟩, pieceV11 h⟩
    exact ⟨KV12, tubeT6S_hi, tubeT6A_hi, pvV12, mV12, loV12, hiV12, sgV12,
      ⟨hV11'.le, h2⟩, pieceV12 h⟩

end Data_orbit

end RevealingRR.N7bT
