import RevealingRR.CertCheckOrbitFieldsQ
import RevealingRR.CertCheckOrbitFieldsM
import RevealingRR.CertCheckOrbitFieldsC0
import RevealingRR.CertCheckOrbitFieldsC1
import RevealingRR.CertCheckOrbitFieldsV0
import RevealingRR.CertCheckOrbitFieldsV1

set_option linter.style.longLine false

/-!
# The orbit data certificate `N7bT.Data_orbit.Certificate` in Lean

The 86 pointwise fields of the certificate
(`N7bTubeDataOrbit.lean`: for the cone piece `Q00` `SepIneq`, `CJuncIneq`, `CRegionIneq`, `CMVTIneq`,
`SigmaZeroIneq`; for each of the 27 v0-barrier pieces `SepIneq`, `VJuncIneq`, `VRegionIneq`) are
plain Lean theorems, checked by the kernel with affine arithmetic (`CertCheckAA.lean`, P = 128;
44015 leaf boxes in all, modules `CertCheckOrbitPart*`, `CertCheckOrbitFields*`). The 8 tube fields
(`TubeBoxIneqs`, `CritQS`, `CritQA` of the four chart tubes T6S_lo, T6A_lo, T6S_hi, T6A_hi) are
statements of tube validity and enter `dataOrbit` as explicit hypotheses.

Generated file; do not edit.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit

/-- **The orbit data certificate from its 8 tube fields** (Proposition 8 `nprop:alleq`, N7(b) by
tubes): every pointwise field is proved in Lean (`Orbit.sepQ00`, …, `Orbit.regionV12`); the tube
fields are the hypotheses. -/
theorem dataOrbit
    (hboxT6S_lo : TubeBoxIneqs symS (Icc ρaT6S_lo ρbT6S_lo) (centerChart rowsT6S_lo qmaxT6S_lo saT6S_lo sbT6S_lo) (chartPmax qmaxT6S_lo) (chartθ₀ θ₀zT6S_lo 0) (chartμ μzT6S_lo) (chartR RzT6S_lo))
    (hcritQST6S_lo : CritQS (Icc ρaT6S_lo ρbT6S_lo) (centerChart rowsT6S_lo qmaxT6S_lo saT6S_lo sbT6S_lo) (chartPmax qmaxT6S_lo) (chartR RzT6S_lo))
    (hboxT6A_lo : TubeBoxIneqs symA (Icc ρaT6A_lo ρbT6A_lo) (centerChart rowsT6A_lo qmaxT6A_lo saT6A_lo sbT6A_lo) (chartPmax qmaxT6A_lo) (chartθ₀ θ₀zT6A_lo 0) (chartμ μzT6A_lo) (chartR RzT6A_lo))
    (hcritQAT6A_lo : CritQA (Icc ρaT6A_lo ρbT6A_lo) (centerChart rowsT6A_lo qmaxT6A_lo saT6A_lo sbT6A_lo) (chartPmax qmaxT6A_lo) (chartR RzT6A_lo))
    (hboxT6S_hi : TubeBoxIneqs symS (Icc ρaT6S_hi ρbT6S_hi) (centerChart rowsT6S_hi qmaxT6S_hi saT6S_hi sbT6S_hi) (chartPmax qmaxT6S_hi) (chartθ₀ θ₀zT6S_hi 0) (chartμ μzT6S_hi) (chartR RzT6S_hi))
    (hcritQST6S_hi : CritQS (Icc ρaT6S_hi ρbT6S_hi) (centerChart rowsT6S_hi qmaxT6S_hi saT6S_hi sbT6S_hi) (chartPmax qmaxT6S_hi) (chartR RzT6S_hi))
    (hboxT6A_hi : TubeBoxIneqs symA (Icc ρaT6A_hi ρbT6A_hi) (centerChart rowsT6A_hi qmaxT6A_hi saT6A_hi sbT6A_hi) (chartPmax qmaxT6A_hi) (chartθ₀ θ₀zT6A_hi 0) (chartμ μzT6A_hi) (chartR RzT6A_hi))
    (hcritQAT6A_hi : CritQA (Icc ρaT6A_hi ρbT6A_hi) (centerChart rowsT6A_hi qmaxT6A_hi saT6A_hi sbT6A_hi) (chartPmax qmaxT6A_hi) (chartR RzT6A_hi)) :
    N7bT.Data_orbit.Certificate :=
  {
    boxT6S_lo := hboxT6S_lo,
    critQST6S_lo := hcritQST6S_lo,
    boxT6A_lo := hboxT6A_lo,
    critQAT6A_lo := hcritQAT6A_lo,
    boxT6S_hi := hboxT6S_hi,
    critQST6S_hi := hcritQST6S_hi,
    boxT6A_hi := hboxT6A_hi,
    critQAT6A_hi := hcritQAT6A_hi,
    sepQ00 := Orbit.sepQ00,
    juncQ00 := Orbit.juncQ00,
    regionQ00 := Orbit.regionQ00,
    mvtQ00 := Orbit.mvtQ00,
    sigmaQ00 := Orbit.sigmaQ00,
    sepC00 := Orbit.sepC00,
    juncC00 := Orbit.juncC00,
    regionC00 := Orbit.regionC00,
    sepC01 := Orbit.sepC01,
    juncC01 := Orbit.juncC01,
    regionC01 := Orbit.regionC01,
    sepC02 := Orbit.sepC02,
    juncC02 := Orbit.juncC02,
    regionC02 := Orbit.regionC02,
    sepC03 := Orbit.sepC03,
    juncC03 := Orbit.juncC03,
    regionC03 := Orbit.regionC03,
    sepC04 := Orbit.sepC04,
    juncC04 := Orbit.juncC04,
    regionC04 := Orbit.regionC04,
    sepC05 := Orbit.sepC05,
    juncC05 := Orbit.juncC05,
    regionC05 := Orbit.regionC05,
    sepC06 := Orbit.sepC06,
    juncC06 := Orbit.juncC06,
    regionC06 := Orbit.regionC06,
    sepC07 := Orbit.sepC07,
    juncC07 := Orbit.juncC07,
    regionC07 := Orbit.regionC07,
    sepC08 := Orbit.sepC08,
    juncC08 := Orbit.juncC08,
    regionC08 := Orbit.regionC08,
    sepC09 := Orbit.sepC09,
    juncC09 := Orbit.juncC09,
    regionC09 := Orbit.regionC09,
    sepC10 := Orbit.sepC10,
    juncC10 := Orbit.juncC10,
    regionC10 := Orbit.regionC10,
    sepC11 := Orbit.sepC11,
    juncC11 := Orbit.juncC11,
    regionC11 := Orbit.regionC11,
    sepC12 := Orbit.sepC12,
    juncC12 := Orbit.juncC12,
    regionC12 := Orbit.regionC12,
    sepC13 := Orbit.sepC13,
    juncC13 := Orbit.juncC13,
    regionC13 := Orbit.regionC13,
    sepV00 := Orbit.sepV00,
    juncV00 := Orbit.juncV00,
    regionV00 := Orbit.regionV00,
    sepV01 := Orbit.sepV01,
    juncV01 := Orbit.juncV01,
    regionV01 := Orbit.regionV01,
    sepV02 := Orbit.sepV02,
    juncV02 := Orbit.juncV02,
    regionV02 := Orbit.regionV02,
    sepV03 := Orbit.sepV03,
    juncV03 := Orbit.juncV03,
    regionV03 := Orbit.regionV03,
    sepV04 := Orbit.sepV04,
    juncV04 := Orbit.juncV04,
    regionV04 := Orbit.regionV04,
    sepV05 := Orbit.sepV05,
    juncV05 := Orbit.juncV05,
    regionV05 := Orbit.regionV05,
    sepV06 := Orbit.sepV06,
    juncV06 := Orbit.juncV06,
    regionV06 := Orbit.regionV06,
    sepV07 := Orbit.sepV07,
    juncV07 := Orbit.juncV07,
    regionV07 := Orbit.regionV07,
    sepV08 := Orbit.sepV08,
    juncV08 := Orbit.juncV08,
    regionV08 := Orbit.regionV08,
    sepV09 := Orbit.sepV09,
    juncV09 := Orbit.juncV09,
    regionV09 := Orbit.regionV09,
    sepV10 := Orbit.sepV10,
    juncV10 := Orbit.juncV10,
    regionV10 := Orbit.regionV10,
    sepV11 := Orbit.sepV11,
    juncV11 := Orbit.juncV11,
    regionV11 := Orbit.regionV11,
    sepV12 := Orbit.sepV12,
    juncV12 := Orbit.juncV12,
    regionV12 := Orbit.regionV12
  }

end RevealingRR.CertInLean
