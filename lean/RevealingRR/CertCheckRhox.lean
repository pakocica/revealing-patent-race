import RevealingRR.CertCheckRhoxFields
import RevealingRR.CertCheckRhoXConsts
import RevealingRR.CertCheckTubeSE

/-!
# The `ρ_x` certificate in Lean: `CertInLean.dataRhox`

`N7bT.Data_rhox.Certificate` (`N7bTubeDataRhoX.lean`; N7(b) near `ρ_x`, Proposition 8 `nprop:alleq`,
Lemma F.3 `nlem:mixing` (iv)) assembled from Lean theorems. For each piece `X00`–`X04` the
`RhoXIneqs` field is proved outright:

* the five cube sub-fields (`D_pos_low`, `D_u_pos`, `dD`, `coeffs`, `phigam`) by affine arithmetic
  in the kernel (`CertCheckRhoxFields.lean`, a generated file; 4,107 leaves in all);
* the ten constant sub-fields (`pS_loc`, `pts`, `poly_shape`, `signs`, `top`, `left1`, `left2`,
  `right`, `GMc`, `J`) in `CertCheckRhoXConsts.lean`.

* the C¹ symmetric tube `SE` (`boxSE`, `critQSEnuSE`): `CertCheck.TubeSE.boxSE_field`,
  `critQSEnuSE_field`.

No hypothesis remains: every field is checked by the kernel. (The A side of the pieces, the stage-1
tube `Data_srcnc.tubeW3`, is not a field of this certificate; its validity is
`CertCheck.TubeW3.tubeW3_valid`.)
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck.RhoXConsts RevealingRR.CertInLean.Rhox

/-- **`Data_rhox.Certificate.ineqsX00`, proved in Lean** (piece `X00`, `ρ ∈ [7/5, 71/50]`). -/
theorem ineqsX00_field :
    RhoXIneqs (Icc (7 / 5 : ℝ) (71 / 50)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
      Data_srcnc.tubeW3.θ' u0X00 uX00 pKX00 ploX00 phiX00 XLX00 XtlX00 XRX00 hX00 ℓX00
      (fun _ => klX00) (fun _ => khX00) (fun _ => flX00) (fun _ => fhX00) (fun _ => glX00)
      (fun _ => ghX00) (fun _ => HlX00) (fun _ => HhX00) (fun _ => φlX00) (fun _ => φhX00)
      (fun _ => γlX00) (fun _ => γhX00) (fun _ => dlX00) (fun _ => dhX00) (fun _ => σlX00)
      (fun _ => σhX00) (fun _ => QlX00) (fun _ => QhX00) where
  pS_loc := pSlocX00
  pts := ptsX00
  D_pos_low := dPosLowX00_field
  D_u_pos := dUPosX00_field
  dD := dDX00_field
  coeffs := coeffsX00_field
  phigam := phigamX00_field
  poly_shape := polyShapeX00
  signs := signsX00
  top := topX00
  left1 := left1X00
  left2 := left2X00
  right := rightX00
  GMc := GMcX00
  J := JX00

/-- **`Data_rhox.Certificate.ineqsX01`, proved in Lean** (piece `X01`, `ρ ∈ [71/50, 36/25]`). -/
theorem ineqsX01_field :
    RhoXIneqs (Icc (71 / 50 : ℝ) (36 / 25)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
      Data_srcnc.tubeW3.θ' u0X01 uX01 pKX01 ploX01 phiX01 XLX01 XtlX01 XRX01 hX01 ℓX01
      (fun _ => klX01) (fun _ => khX01) (fun _ => flX01) (fun _ => fhX01) (fun _ => glX01)
      (fun _ => ghX01) (fun _ => HlX01) (fun _ => HhX01) (fun _ => φlX01) (fun _ => φhX01)
      (fun _ => γlX01) (fun _ => γhX01) (fun _ => dlX01) (fun _ => dhX01) (fun _ => σlX01)
      (fun _ => σhX01) (fun _ => QlX01) (fun _ => QhX01) where
  pS_loc := pSlocX01
  pts := ptsX01
  D_pos_low := dPosLowX01_field
  D_u_pos := dUPosX01_field
  dD := dDX01_field
  coeffs := coeffsX01_field
  phigam := phigamX01_field
  poly_shape := polyShapeX01
  signs := signsX01
  top := topX01
  left1 := left1X01
  left2 := left2X01
  right := rightX01
  GMc := GMcX01
  J := JX01

/-- **`Data_rhox.Certificate.ineqsX02`, proved in Lean** (piece `X02`, `ρ ∈ [36/25, 73/50]`). -/
theorem ineqsX02_field :
    RhoXIneqs (Icc (36 / 25 : ℝ) (73 / 50)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
      Data_srcnc.tubeW3.θ' u0X02 uX02 pKX02 ploX02 phiX02 XLX02 XtlX02 XRX02 hX02 ℓX02
      (fun _ => klX02) (fun _ => khX02) (fun _ => flX02) (fun _ => fhX02) (fun _ => glX02)
      (fun _ => ghX02) (fun _ => HlX02) (fun _ => HhX02) (fun _ => φlX02) (fun _ => φhX02)
      (fun _ => γlX02) (fun _ => γhX02) (fun _ => dlX02) (fun _ => dhX02) (fun _ => σlX02)
      (fun _ => σhX02) (fun _ => QlX02) (fun _ => QhX02) where
  pS_loc := pSlocX02
  pts := ptsX02
  D_pos_low := dPosLowX02_field
  D_u_pos := dUPosX02_field
  dD := dDX02_field
  coeffs := coeffsX02_field
  phigam := phigamX02_field
  poly_shape := polyShapeX02
  signs := signsX02
  top := topX02
  left1 := left1X02
  left2 := left2X02
  right := rightX02
  GMc := GMcX02
  J := JX02

/-- **`Data_rhox.Certificate.ineqsX03`, proved in Lean** (piece `X03`, `ρ ∈ [73/50, 37/25]`). -/
theorem ineqsX03_field :
    RhoXIneqs (Icc (73 / 50 : ℝ) (37 / 25)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
      Data_srcnc.tubeW3.θ' u0X03 uX03 pKX03 ploX03 phiX03 XLX03 XtlX03 XRX03 hX03 ℓX03
      (fun _ => klX03) (fun _ => khX03) (fun _ => flX03) (fun _ => fhX03) (fun _ => glX03)
      (fun _ => ghX03) (fun _ => HlX03) (fun _ => HhX03) (fun _ => φlX03) (fun _ => φhX03)
      (fun _ => γlX03) (fun _ => γhX03) (fun _ => dlX03) (fun _ => dhX03) (fun _ => σlX03)
      (fun _ => σhX03) (fun _ => QlX03) (fun _ => QhX03) where
  pS_loc := pSlocX03
  pts := ptsX03
  D_pos_low := dPosLowX03_field
  D_u_pos := dUPosX03_field
  dD := dDX03_field
  coeffs := coeffsX03_field
  phigam := phigamX03_field
  poly_shape := polyShapeX03
  signs := signsX03
  top := topX03
  left1 := left1X03
  left2 := left2X03
  right := rightX03
  GMc := GMcX03
  J := JX03

/-- **`Data_rhox.Certificate.ineqsX04`, proved in Lean** (piece `X04`, `ρ ∈ [37/25, 3/2]`). -/
theorem ineqsX04_field :
    RhoXIneqs (Icc (37 / 25 : ℝ) (3 / 2)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
      Data_srcnc.tubeW3.θ' u0X04 uX04 pKX04 ploX04 phiX04 XLX04 XtlX04 XRX04 hX04 ℓX04
      (fun _ => klX04) (fun _ => khX04) (fun _ => flX04) (fun _ => fhX04) (fun _ => glX04)
      (fun _ => ghX04) (fun _ => HlX04) (fun _ => HhX04) (fun _ => φlX04) (fun _ => φhX04)
      (fun _ => γlX04) (fun _ => γhX04) (fun _ => dlX04) (fun _ => dhX04) (fun _ => σlX04)
      (fun _ => σhX04) (fun _ => QlX04) (fun _ => QhX04) where
  pS_loc := pSlocX04
  pts := ptsX04
  D_pos_low := dPosLowX04_field
  D_u_pos := dUPosX04_field
  dD := dDX04_field
  coeffs := coeffsX04_field
  phigam := phigamX04_field
  poly_shape := polyShapeX04
  signs := signsX04
  top := topX04
  left1 := left1X04
  left2 := left2X04
  right := rightX04
  GMc := GMcX04
  J := JX04

/-- **The `ρ_x` data certificate, proved in Lean** (`N7bT.Data_rhox.Certificate`;
Proposition 8 `nprop:alleq`): every field checked by the kernel, no external certificate, no hypothesis. -/
theorem dataRhox : N7bT.Data_rhox.Certificate where
  boxSE := CertCheck.TubeSE.boxSE_field
  critQSEnuSE := CertCheck.TubeSE.critQSEnuSE_field
  ineqsX00 := ineqsX00_field
  ineqsX01 := ineqsX01_field
  ineqsX02 := ineqsX02_field
  ineqsX03 := ineqsX03_field
  ineqsX04 := ineqsX04_field

end RevealingRR.CertInLean
