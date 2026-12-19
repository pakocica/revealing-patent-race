import RevealingRR.TubeDataN7bRhoX
import RevealingRR.N7bTubeDataSrcNc

/-!
# N7(b) near `ρ_x`: `RhoXRangeStatement (7/5) (3/2)` from the certified data

Lean definitions `N7bRhoXTube.lean` (`RhoXIneqs`, `RhoXPiece`, `rhoXPiece`,
`RhoXRangeStatement`) and `N7bC1TubeS.lean` (`symSE`, `c1PriorS_of_box`, `critQSE_of_nu`). It
removes the last ODE input of N7(b) (`hX` of `stage2HeadlineRhoX`; Proposition 8 `nprop:alleq`,
Lemma F.3 `nlem:mixing` (iv)).

* `Data_rhox.Certificate`: the 7 inequalities checked for the data of
  `TubeDataN7bRhoX.lean` (proved in Lean in `CertCheckRhox.lean`): `TubeBoxIneqs symSE` and
  `CritQSEnu` of the C¹ symmetric tube `SE`, and `RhoXIneqs` of each piece `X00`–`X04`. The A side
  is the stage-1 tube `Data_srcnc.tubeW3`, valid by `Data_srcnc.validW3` from
  `Data_srcnc.Certificate` (its fields are not repeated here). The other certified Props are
  rational and proved here: the consts of `SE` (`constsSE`), and per piece
  `phi ≤ tubeW3.pmax` (`pmaxLe…`), `K ⊆ tubeW3.J` (`subA…`) and `K ⊆ SE.J` (`subSE…`).
* `Data_rhox.c1PriorSE` (piece E1-S at the data), the pieces `pieceX00` … `pieceX04`, and
  `Data_rhox.rhoXRange : RhoXRangeStatement (7/5) (3/2)` (through `rhoXPiece`).
-/

namespace RevealingRR.N7bT

open Set RevealingRR.Tube RevealingRR.F234

namespace Data_rhox

/-! ## 1. The concrete data certificate -/

/-- **The `ρ_x` data certificate** (Proposition 8 `nprop:alleq`): the 7 inequalities
for the tube `SE` and the five pieces of `TubeDataN7bRhoX.lean`. -/
structure Certificate : Prop where
  /-- SE: residual and repulsion. -/
  boxSE : TubeBoxIneqs symSE (Icc (7 / 5 : ℝ) (3 / 2)) (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2))
    (fun _ => 1 / 4) (fun _ => θ₀SE) (fun _ => μSE) (fun _ => RSE)
  /-- SE: `CritQSEnu`. -/
  critQSEnuSE : CritQSEnu (Icc (7 / 5 : ℝ) (3 / 2)) (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2))
    (fun _ => 1 / 4) (fun _ => RSE)
  /-- Piece X00 (`[7/5, 71/50]`). -/
  ineqsX00 : RhoXIneqs (Icc (7 / 5 : ℝ) (71 / 50)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
    Data_srcnc.tubeW3.θ' u0X00 uX00 pKX00 ploX00 phiX00 XLX00 XtlX00 XRX00 hX00 ℓX00 (fun _ =>
    klX00) (fun _ => khX00) (fun _ => flX00) (fun _ => fhX00) (fun _ => glX00) (fun _ => ghX00) (fun
    _ => HlX00) (fun _ => HhX00) (fun _ => φlX00) (fun _ => φhX00) (fun _ => γlX00) (fun _ => γhX00)
    (fun _ => dlX00) (fun _ => dhX00) (fun _ => σlX00) (fun _ => σhX00) (fun _ => QlX00) (fun _ =>
    QhX00)
  /-- Piece X01 (`[71/50, 36/25]`). -/
  ineqsX01 : RhoXIneqs (Icc (71 / 50 : ℝ) (36 / 25)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
    Data_srcnc.tubeW3.θ' u0X01 uX01 pKX01 ploX01 phiX01 XLX01 XtlX01 XRX01 hX01 ℓX01 (fun _ =>
    klX01) (fun _ => khX01) (fun _ => flX01) (fun _ => fhX01) (fun _ => glX01) (fun _ => ghX01) (fun
    _ => HlX01) (fun _ => HhX01) (fun _ => φlX01) (fun _ => φhX01) (fun _ => γlX01) (fun _ => γhX01)
    (fun _ => dlX01) (fun _ => dhX01) (fun _ => σlX01) (fun _ => σhX01) (fun _ => QlX01) (fun _ =>
    QhX01)
  /-- Piece X02 (`[36/25, 73/50]`). -/
  ineqsX02 : RhoXIneqs (Icc (36 / 25 : ℝ) (73 / 50)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
    Data_srcnc.tubeW3.θ' u0X02 uX02 pKX02 ploX02 phiX02 XLX02 XtlX02 XRX02 hX02 ℓX02 (fun _ =>
    klX02) (fun _ => khX02) (fun _ => flX02) (fun _ => fhX02) (fun _ => glX02) (fun _ => ghX02) (fun
    _ => HlX02) (fun _ => HhX02) (fun _ => φlX02) (fun _ => φhX02) (fun _ => γlX02) (fun _ => γhX02)
    (fun _ => dlX02) (fun _ => dhX02) (fun _ => σlX02) (fun _ => σhX02) (fun _ => QlX02) (fun _ =>
    QhX02)
  /-- Piece X03 (`[73/50, 37/25]`). -/
  ineqsX03 : RhoXIneqs (Icc (73 / 50 : ℝ) (37 / 25)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
    Data_srcnc.tubeW3.θ' u0X03 uX03 pKX03 ploX03 phiX03 XLX03 XtlX03 XRX03 hX03 ℓX03 (fun _ =>
    klX03) (fun _ => khX03) (fun _ => flX03) (fun _ => fhX03) (fun _ => glX03) (fun _ => ghX03) (fun
    _ => HlX03) (fun _ => HhX03) (fun _ => φlX03) (fun _ => φhX03) (fun _ => γlX03) (fun _ => γhX03)
    (fun _ => dlX03) (fun _ => dhX03) (fun _ => σlX03) (fun _ => σhX03) (fun _ => QlX03) (fun _ =>
    QhX03)
  /-- Piece X04 (`[37/25, 3/2]`). -/
  ineqsX04 : RhoXIneqs (Icc (37 / 25 : ℝ) (3 / 2)) cSE Data_srcnc.tubeW3.c (fun _ => θ'SE)
    Data_srcnc.tubeW3.θ' u0X04 uX04 pKX04 ploX04 phiX04 XLX04 XtlX04 XRX04 hX04 ℓX04 (fun _ =>
    klX04) (fun _ => khX04) (fun _ => flX04) (fun _ => fhX04) (fun _ => glX04) (fun _ => ghX04) (fun
    _ => HlX04) (fun _ => HhX04) (fun _ => φlX04) (fun _ => φhX04) (fun _ => γlX04) (fun _ => γhX04)
    (fun _ => dlX04) (fun _ => dhX04) (fun _ => σlX04) (fun _ => σhX04) (fun _ => QlX04) (fun _ =>
    QhX04)

/-! ## 2. The rational certified Props, proved -/

/-- SE: (H4), the `hk` of `c1PriorS_of_box`. -/
theorem constsSE : ∀ ρ ∈ Icc (7 / 5 : ℝ) (3 / 2), 0 < (fun _ => θ'SE) ρ ∧ (fun _ => θ'SE) ρ ≤ (fun _
    => RSE) ρ ∧ 0 ≤ (fun _ => θ₀SE) ρ ∧ (fun _ => θ₀SE) ρ < (fun _ => μSE) ρ * (fun _ => θ'SE) ρ :=
  fun _ _ => by norm_num [θ'SE, RSE, θ₀SE, μSE]

/-- Piece X00: `pmax_le` (`phi ρ ≤ tubeW3.pmax ρ = 19/20`). -/
theorem pmaxLeX00 : ∀ ρ ∈ Icc (7 / 5 : ℝ) (71 / 50), phiX00 ρ ≤ Data_srcnc.tubeW3.pmax ρ := by
  intro ρ hρ
  simp only [Data_srcnc.tubeW3, phiX00, mem_Icc] at hρ ⊢
  linarith [hρ.1, hρ.2]

/-- Piece X00: `subA` (`K ⊆ tubeW3.J`). -/
theorem subAX00 : Icc (7 / 5 : ℝ) (71 / 50) ⊆ Data_srcnc.tubeW3.J :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X00: `K ⊆ SE.J`. -/
theorem subSEX00 : Icc (7 / 5 : ℝ) (71 / 50) ⊆ Icc (7 / 5 : ℝ) (3 / 2) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X01: `pmax_le` (`phi ρ ≤ tubeW3.pmax ρ = 19/20`). -/
theorem pmaxLeX01 : ∀ ρ ∈ Icc (71 / 50 : ℝ) (36 / 25), phiX01 ρ ≤ Data_srcnc.tubeW3.pmax ρ := by
  intro ρ hρ
  simp only [Data_srcnc.tubeW3, phiX01, mem_Icc] at hρ ⊢
  linarith [hρ.1, hρ.2]

/-- Piece X01: `subA` (`K ⊆ tubeW3.J`). -/
theorem subAX01 : Icc (71 / 50 : ℝ) (36 / 25) ⊆ Data_srcnc.tubeW3.J :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X01: `K ⊆ SE.J`. -/
theorem subSEX01 : Icc (71 / 50 : ℝ) (36 / 25) ⊆ Icc (7 / 5 : ℝ) (3 / 2) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X02: `pmax_le` (`phi ρ ≤ tubeW3.pmax ρ = 19/20`). -/
theorem pmaxLeX02 : ∀ ρ ∈ Icc (36 / 25 : ℝ) (73 / 50), phiX02 ρ ≤ Data_srcnc.tubeW3.pmax ρ := by
  intro ρ hρ
  simp only [Data_srcnc.tubeW3, phiX02, mem_Icc] at hρ ⊢
  linarith [hρ.1, hρ.2]

/-- Piece X02: `subA` (`K ⊆ tubeW3.J`). -/
theorem subAX02 : Icc (36 / 25 : ℝ) (73 / 50) ⊆ Data_srcnc.tubeW3.J :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X02: `K ⊆ SE.J`. -/
theorem subSEX02 : Icc (36 / 25 : ℝ) (73 / 50) ⊆ Icc (7 / 5 : ℝ) (3 / 2) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X03: `pmax_le` (`phi ρ ≤ tubeW3.pmax ρ = 19/20`). -/
theorem pmaxLeX03 : ∀ ρ ∈ Icc (73 / 50 : ℝ) (37 / 25), phiX03 ρ ≤ Data_srcnc.tubeW3.pmax ρ := by
  intro ρ hρ
  simp only [Data_srcnc.tubeW3, phiX03, mem_Icc] at hρ ⊢
  linarith [hρ.1, hρ.2]

/-- Piece X03: `subA` (`K ⊆ tubeW3.J`). -/
theorem subAX03 : Icc (73 / 50 : ℝ) (37 / 25) ⊆ Data_srcnc.tubeW3.J :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X03: `K ⊆ SE.J`. -/
theorem subSEX03 : Icc (73 / 50 : ℝ) (37 / 25) ⊆ Icc (7 / 5 : ℝ) (3 / 2) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X04: `pmax_le` (`phi ρ ≤ tubeW3.pmax ρ = 19/20`). -/
theorem pmaxLeX04 : ∀ ρ ∈ Icc (37 / 25 : ℝ) (3 / 2), phiX04 ρ ≤ Data_srcnc.tubeW3.pmax ρ := by
  intro ρ hρ
  simp only [Data_srcnc.tubeW3, phiX04, mem_Icc] at hρ ⊢
  linarith [hρ.1, hρ.2]

/-- Piece X04: `subA` (`K ⊆ tubeW3.J`). -/
theorem subAX04 : Icc (37 / 25 : ℝ) (3 / 2) ⊆ Data_srcnc.tubeW3.J :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-- Piece X04: `K ⊆ SE.J`. -/
theorem subSEX04 : Icc (37 / 25 : ℝ) (3 / 2) ⊆ Icc (7 / 5 : ℝ) (3 / 2) :=
  Icc_subset_Icc (by norm_num) (by norm_num)

/-! ## 3. Piece E1-S at the data and the five pieces -/

variable (h : Certificate)

include h in
/-- **Piece E1-S at the data** (Proposition 8 `nprop:alleq`): the C¹ symmetric tube `SE`
contains the symmetric branch with its slopes on `[0, p*_S)`, and `p*_S ≤ 1/4`, from `boxSE`,
`constsSE` and `critQSEnuSE` (`c1PriorS_of_box`, `critQSE_of_nu`). -/
theorem c1PriorSE :
    C1PriorStatementS (Icc (7 / 5 : ℝ) (3 / 2)) cSE (fun _ => 1 / 4) (fun _ => θ'SE) :=
  c1PriorS_of_box (poly2Deriv _ _ _ _ _) h.boxSE constsSE (critQSE_of_nu h.critQSEnuSE)

variable (hsn : Data_srcnc.Certificate)
include h hsn

/-- **Piece X00** (`RhoXCert` on `[7/5, 71/50]`; Proposition 8 `nprop:alleq`):
`validS` by restriction of `c1PriorSE`, `derivS` by `poly2Deriv`, `validA` by
`Data_srcnc.validW3`, the rational fields by `pmaxLeX00`, `subAX00`, and `ineqsX00` of the
certificate. -/
theorem pieceX00 : RhoXPiece (Icc (7 / 5 : ℝ) (71 / 50)) cSE (fun _ => 1 / 4) (fun _ => θ'SE)
    Data_srcnc.tubeW3 u0X00 uX00 pKX00 ploX00 phiX00 XLX00 XtlX00 XRX00 hX00 ℓX00 (fun _ => klX00)
    (fun _ => khX00) (fun _ => flX00) (fun _ => fhX00) (fun _ => glX00) (fun _ => ghX00) (fun _ =>
    HlX00) (fun _ => HhX00) (fun _ => φlX00) (fun _ => φhX00) (fun _ => γlX00) (fun _ => γhX00) (fun
    _ => dlX00) (fun _ => dhX00) (fun _ => σlX00) (fun _ => σhX00) (fun _ => QlX00) (fun _ => QhX00)
    where
  validS := fun ρ hρ => c1PriorSE h ρ (subSEX00 hρ)
  derivS := poly2Deriv _ _ _ _ _
  validA := Data_srcnc.validW3 hsn
  subA := subAX00
  pmax_le := pmaxLeX00
  ineqs := h.ineqsX00

/-- **Piece X01** (`RhoXCert` on `[71/50, 36/25]`; Proposition 8 `nprop:alleq`):
`validS` by restriction of `c1PriorSE`, `derivS` by `poly2Deriv`, `validA` by
`Data_srcnc.validW3`, the rational fields by `pmaxLeX01`, `subAX01`, and `ineqsX01` of the
certificate. -/
theorem pieceX01 : RhoXPiece (Icc (71 / 50 : ℝ) (36 / 25)) cSE (fun _ => 1 / 4) (fun _ => θ'SE)
    Data_srcnc.tubeW3 u0X01 uX01 pKX01 ploX01 phiX01 XLX01 XtlX01 XRX01 hX01 ℓX01 (fun _ => klX01)
    (fun _ => khX01) (fun _ => flX01) (fun _ => fhX01) (fun _ => glX01) (fun _ => ghX01) (fun _ =>
    HlX01) (fun _ => HhX01) (fun _ => φlX01) (fun _ => φhX01) (fun _ => γlX01) (fun _ => γhX01) (fun
    _ => dlX01) (fun _ => dhX01) (fun _ => σlX01) (fun _ => σhX01) (fun _ => QlX01) (fun _ => QhX01)
    where
  validS := fun ρ hρ => c1PriorSE h ρ (subSEX01 hρ)
  derivS := poly2Deriv _ _ _ _ _
  validA := Data_srcnc.validW3 hsn
  subA := subAX01
  pmax_le := pmaxLeX01
  ineqs := h.ineqsX01

/-- **Piece X02** (`RhoXCert` on `[36/25, 73/50]`; Proposition 8 `nprop:alleq`):
`validS` by restriction of `c1PriorSE`, `derivS` by `poly2Deriv`, `validA` by
`Data_srcnc.validW3`, the rational fields by `pmaxLeX02`, `subAX02`, and `ineqsX02` of the
certificate. -/
theorem pieceX02 : RhoXPiece (Icc (36 / 25 : ℝ) (73 / 50)) cSE (fun _ => 1 / 4) (fun _ => θ'SE)
    Data_srcnc.tubeW3 u0X02 uX02 pKX02 ploX02 phiX02 XLX02 XtlX02 XRX02 hX02 ℓX02 (fun _ => klX02)
    (fun _ => khX02) (fun _ => flX02) (fun _ => fhX02) (fun _ => glX02) (fun _ => ghX02) (fun _ =>
    HlX02) (fun _ => HhX02) (fun _ => φlX02) (fun _ => φhX02) (fun _ => γlX02) (fun _ => γhX02) (fun
    _ => dlX02) (fun _ => dhX02) (fun _ => σlX02) (fun _ => σhX02) (fun _ => QlX02) (fun _ => QhX02)
    where
  validS := fun ρ hρ => c1PriorSE h ρ (subSEX02 hρ)
  derivS := poly2Deriv _ _ _ _ _
  validA := Data_srcnc.validW3 hsn
  subA := subAX02
  pmax_le := pmaxLeX02
  ineqs := h.ineqsX02

/-- **Piece X03** (`RhoXCert` on `[73/50, 37/25]`; Proposition 8 `nprop:alleq`):
`validS` by restriction of `c1PriorSE`, `derivS` by `poly2Deriv`, `validA` by
`Data_srcnc.validW3`, the rational fields by `pmaxLeX03`, `subAX03`, and `ineqsX03` of the
certificate. -/
theorem pieceX03 : RhoXPiece (Icc (73 / 50 : ℝ) (37 / 25)) cSE (fun _ => 1 / 4) (fun _ => θ'SE)
    Data_srcnc.tubeW3 u0X03 uX03 pKX03 ploX03 phiX03 XLX03 XtlX03 XRX03 hX03 ℓX03 (fun _ => klX03)
    (fun _ => khX03) (fun _ => flX03) (fun _ => fhX03) (fun _ => glX03) (fun _ => ghX03) (fun _ =>
    HlX03) (fun _ => HhX03) (fun _ => φlX03) (fun _ => φhX03) (fun _ => γlX03) (fun _ => γhX03) (fun
    _ => dlX03) (fun _ => dhX03) (fun _ => σlX03) (fun _ => σhX03) (fun _ => QlX03) (fun _ => QhX03)
    where
  validS := fun ρ hρ => c1PriorSE h ρ (subSEX03 hρ)
  derivS := poly2Deriv _ _ _ _ _
  validA := Data_srcnc.validW3 hsn
  subA := subAX03
  pmax_le := pmaxLeX03
  ineqs := h.ineqsX03

/-- **Piece X04** (`RhoXCert` on `[37/25, 3/2]`; Proposition 8 `nprop:alleq`):
`validS` by restriction of `c1PriorSE`, `derivS` by `poly2Deriv`, `validA` by
`Data_srcnc.validW3`, the rational fields by `pmaxLeX04`, `subAX04`, and `ineqsX04` of the
certificate. -/
theorem pieceX04 : RhoXPiece (Icc (37 / 25 : ℝ) (3 / 2)) cSE (fun _ => 1 / 4) (fun _ => θ'SE)
    Data_srcnc.tubeW3 u0X04 uX04 pKX04 ploX04 phiX04 XLX04 XtlX04 XRX04 hX04 ℓX04 (fun _ => klX04)
    (fun _ => khX04) (fun _ => flX04) (fun _ => fhX04) (fun _ => glX04) (fun _ => ghX04) (fun _ =>
    HlX04) (fun _ => HhX04) (fun _ => φlX04) (fun _ => φhX04) (fun _ => γlX04) (fun _ => γhX04) (fun
    _ => dlX04) (fun _ => dhX04) (fun _ => σlX04) (fun _ => σhX04) (fun _ => QlX04) (fun _ => QhX04)
    where
  validS := fun ρ hρ => c1PriorSE h ρ (subSEX04 hρ)
  derivS := poly2Deriv _ _ _ _ _
  validA := Data_srcnc.validW3 hsn
  subA := subAX04
  pmax_le := pmaxLeX04
  ineqs := h.ineqsX04

/-! ## 4. `RhoXCert` on `[7/5, 3/2]` -/

/-- **`RhoXCert` on `[7/5, 3/2]` from the data** (Proposition 8 `nprop:alleq`, Lemma F.3
`nlem:mixing` (iv)): the closed pieces `X00`–`X04` share their end points; on each, `rhoXPiece`.
This is `hX` of `stage2HeadlineRhoX (a := 7/5) (b := 3/2)`. -/
theorem rhoXRange : RhoXRangeStatement (7 / 5) (3 / 2) := by
  intro ρ hρ
  have hp : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ.1
  rcases le_or_gt ρ (71 / 50) with hX00 | hX00'
  · exact rhoXPiece _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (pieceX00 h hsn) ρ ⟨hρ.1, hX00⟩ hp
  rcases le_or_gt ρ (36 / 25) with hX01 | hX01'
  · exact rhoXPiece _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (pieceX01 h hsn) ρ ⟨hX00'.le, hX01⟩ hp
  rcases le_or_gt ρ (73 / 50) with hX02 | hX02'
  · exact rhoXPiece _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (pieceX02 h hsn) ρ ⟨hX01'.le, hX02⟩ hp
  rcases le_or_gt ρ (37 / 25) with hX03 | hX03'
  · exact rhoXPiece _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (pieceX03 h hsn) ρ ⟨hX02'.le, hX03⟩ hp
  exact rhoXPiece _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (pieceX04 h hsn) ρ ⟨hX03'.le, hρ.2⟩ hp

end Data_rhox

end RevealingRR.N7bT
