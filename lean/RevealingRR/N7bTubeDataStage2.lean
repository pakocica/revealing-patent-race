import RevealingRR.TubeDataN7bStage2
import RevealingRR.N7bTubeDataSrcNc
import RevealingRR.N7bTubeDataOrbit

/-!
# N7(b) by tubes, stage 2: `N7bTubeCert2` from the three data certificates

Interface `N7bTubeInterface.lean` §7 (`VConePiece1`, `SourcePiece1`, `N7bTubeCert2`) and
`N7bC1Tube.lean` (`c1Prior_of_box`, `critQAE_of_nu`). Part of the stage-2 proof of Proposition 8
(`nprop:alleq`) with N7(b) from polynomial tubes (`N7bT.stage2Headline`,
`MainTheoremN7bTube2.lean`).

* `Data_stage2.Certificate`: the 23 inequalities certified for the data of
  `TubeDataN7bStage2.lean`: `TubeBoxIneqs`, `CritQS` of the
  chart tube `T6S_w`; `TubeBoxIneqs symAE`, `CritQAEnu` of the C¹ tube `TE`; `SepIneq`,
  `VJuncIneq1`, `VRegionIneq1` of the six pieces `W00`–`W05`; `SourceDecIneq1` of `SW0`. The
  constants and the checks (`subS`, `K ⊆ TE.J`, `pmax_le`, `pv_nonneg`, `pv_lt`,
  `lo_le`, `hi_lt` including `ρ < ρ_S(hi ρ)`, `m_pos`, `pmax_ge`) are proved here.
* `Data_stage2.c1PriorTE` (piece E1 at the data: `C1PriorStatement JTE centerTE pmaxFTE θFTE`),
  the pieces `pieceW00` … `pieceW05`, `pieceSW0`, and their covers `vcone1` of `[171/200, 37/40]`
  and `source1` of `[89/100, 183/200]`;
* `N7bT.tubeCert2_of_data`: `N7bTubeCert2` from `Data_srcnc.Certificate`, `Data_orbit.Certificate`
  and `Data_stage2.Certificate` (stage-1 pieces off the windows `(43/50, 23/25)` and
  `(179/200, 91/100)`, stage-2 pieces on them).
-/

namespace RevealingRR.N7bT

open Set RevealingRR.Tube RevealingRR.F234

namespace Data_stage2

/-! ## 1. The concrete data certificate -/

/-- **The stage-2 data certificate** (Proposition 8 `nprop:alleq`): the 23
inequalities certified for the tubes `T6S_w`, `TE` and the seven pieces of
`TubeDataN7bStage2.lean`. -/
structure Certificate : Prop where
  /-- Tube T6S_w: box inequalities. -/
  boxT6S_w : TubeBoxIneqs symS (Icc ρaT6S_w ρbT6S_w) (centerChart rowsT6S_w qmaxT6S_w saT6S_w
    sbT6S_w) (chartPmax qmaxT6S_w) (chartθ₀ θ₀zT6S_w 0) (chartμ μzT6S_w) (chartR RzT6S_w)
  /-- Tube T6S_w: `CritQS`. -/
  critQST6S_w : CritQS (Icc ρaT6S_w ρbT6S_w) (centerChart rowsT6S_w qmaxT6S_w saT6S_w sbT6S_w)
    (chartPmax qmaxT6S_w) (chartR RzT6S_w)
  /-- Tube TE: box inequalities. -/
  boxTE : TubeBoxIneqs symAE JTE centerTE pmaxFTE θ₀FTE μFTE RFTE
  /-- Tube TE: `CritQAEnu`. -/
  critQAEnuTE : CritQAEnu JTE centerTE pmaxFTE RFTE
  /-- Piece W00 (`[171/200, 87/100]`): separation below and above. -/
  sepW00 : SepIneq KW00 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW00 hiW00 tubeT6S_w.pmax
  /-- Piece W00 (`[171/200, 87/100]`): junction. -/
  juncW00 : VJuncIneq1 KW00 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW00 hiW00 pvW00 mW00
  /-- Piece W00 (`[171/200, 87/100]`): region. -/
  regionW00 : VRegionIneq1 KW00 centerTE θFTE pvW00 mW00 hiW00
  /-- Piece W01 (`[87/100, 22/25]`): separation below and above. -/
  sepW01 : SepIneq KW01 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW01 hiW01 tubeT6S_w.pmax
  /-- Piece W01 (`[87/100, 22/25]`): junction. -/
  juncW01 : VJuncIneq1 KW01 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW01 hiW01 pvW01 mW01
  /-- Piece W01 (`[87/100, 22/25]`): region. -/
  regionW01 : VRegionIneq1 KW01 centerTE θFTE pvW01 mW01 hiW01
  /-- Piece W02 (`[22/25, 89/100]`): separation below and above. -/
  sepW02 : SepIneq KW02 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW02 hiW02 tubeT6S_w.pmax
  /-- Piece W02 (`[22/25, 89/100]`): junction. -/
  juncW02 : VJuncIneq1 KW02 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW02 hiW02 pvW02 mW02
  /-- Piece W02 (`[22/25, 89/100]`): region. -/
  regionW02 : VRegionIneq1 KW02 centerTE θFTE pvW02 mW02 hiW02
  /-- Piece W03 (`[89/100, 9/10]`): separation below and above. -/
  sepW03 : SepIneq KW03 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW03 hiW03 tubeT6S_w.pmax
  /-- Piece W03 (`[89/100, 9/10]`): junction. -/
  juncW03 : VJuncIneq1 KW03 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW03 hiW03 pvW03 mW03
  /-- Piece W03 (`[89/100, 9/10]`): region. -/
  regionW03 : VRegionIneq1 KW03 centerTE θFTE pvW03 mW03 hiW03
  /-- Piece W04 (`[9/10, 91/100]`): separation below and above. -/
  sepW04 : SepIneq KW04 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW04 hiW04 tubeT6S_w.pmax
  /-- Piece W04 (`[9/10, 91/100]`): junction. -/
  juncW04 : VJuncIneq1 KW04 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW04 hiW04 pvW04 mW04
  /-- Piece W04 (`[9/10, 91/100]`): region. -/
  regionW04 : VRegionIneq1 KW04 centerTE θFTE pvW04 mW04 hiW04
  /-- Piece W05 (`[91/100, 37/40]`): separation below and above. -/
  sepW05 : SepIneq KW05 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW05 hiW05 tubeT6S_w.pmax
  /-- Piece W05 (`[91/100, 37/40]`): junction. -/
  juncW05 : VJuncIneq1 KW05 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW05 hiW05 pvW05 mW05
  /-- Piece W05 (`[91/100, 37/40]`): region. -/
  regionW05 : VRegionIneq1 KW05 centerTE θFTE pvW05 mW05 hiW05
  /-- Piece SW0 (`[89/100, 183/200]`): decrease. -/
  decSW0 : SourceDecIneq1 KSW0 centerTE θFTE

/-! ## 2. The constants ((H4), proved) -/

/-- T6S_w: the premises of `chart_consts`. -/
theorem constsT6S_w :
    0 < θzT6S_w ∧ θzT6S_w ≤ RzT6S_w ∧ 0 ≤ θ₀zT6S_w ∧ θ₀zT6S_w < μzT6S_w * θzT6S_w := by
  norm_num [θzT6S_w, RzT6S_w, θ₀zT6S_w, μzT6S_w]

/-- TE: (H4) for the constant radii. -/
theorem constsTE : 0 < θTE ∧ θTE ≤ RTE ∧ 0 ≤ θ₀TE ∧ θ₀TE < μTE * θTE := by
  norm_num [θTE, RTE, θ₀TE, μTE]

/-! ## 3. The two tubes are valid -/

variable (h : Certificate)
include h

/-- T6S_w: `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT6S_w`,
`chart_consts` (`k = 0`, `ρ ≥ 171/200 > 0`) and `critQST6S_w`. -/
theorem validT6S_w : tubeT6S_w.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT6S_w.tubeIneqsS
    (fun _ hρ => Data_orbit.chart_consts_of 0 constsT6S_w
      (le_trans (by norm_num [ρaT6S_w]) hρ.1))
    h.critQST6S_w⟩

/-- **Piece E1 at the data** (Proposition 8 `nprop:alleq`): the C¹ tube `TE` contains
every branch point with its true slopes, from `boxTE`, `constsTE` and `critQAEnuTE`
(`c1Prior_of_box`, `critQAE_of_nu`). -/
theorem c1PriorTE : C1PriorStatement JTE centerTE pmaxFTE θFTE :=
  c1Prior_of_box (poly2Deriv _ _ _ _ _) h.boxTE (fun _ _ => constsTE) (critQAE_of_nu h.critQAEnuTE)

/-- `c1PriorTE` restricted to a piece `K = [a, b] ⊆ JTE`. -/
theorem c1Prior_of_le {a b : ℝ} (ha : 171 / 200 ≤ a) (hb : b ≤ 37 / 40) :
    C1PriorStatement (Icc a b) centerTE pmaxFTE θFTE := fun ρ hρ =>
  c1PriorTE h ρ ⟨le_trans (by norm_num [ρaTE]) (le_trans ha hρ.1),
    le_trans (le_trans hρ.2 hb) (by norm_num [ρbTE])⟩

/-! ## 4. The seven ρ-pieces (field 12 in Lean) -/

/-- **Piece W00** (v0-barrier through `p*_{BA}`, stage 2, on `[171/200, 87/100]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 586757/2500000`. -/
theorem pieceW00 : VConePiece1 KW00 tubeT6S_w centerTE pmaxFTE θFTE pvW00 mW00 loW00 hiW00 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    simp only [pvW00]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    simp only [pvW00, loW00]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    simp only [loW00, hiW00]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    simp only [mW00]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW00, mem_Icc] at hρ
    simp only [hiW00]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (586757 / 2500000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW00
  junc := h.juncW00
  region := h.regionW00

/-- **Piece W01** (v0-barrier through `p*_{BA}`, stage 2, on `[87/100, 22/25]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 1174967/5000000`. -/
theorem pieceW01 : VConePiece1 KW01 tubeT6S_w centerTE pmaxFTE θFTE pvW01 mW01 loW01 hiW01 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    simp only [pvW01]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    simp only [pvW01, loW01]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    simp only [loW01, hiW01]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    simp only [mW01]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW01, mem_Icc] at hρ
    simp only [hiW01]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (1174967 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW01
  junc := h.juncW01
  region := h.regionW01

/-- **Piece W02** (v0-barrier through `p*_{BA}`, stage 2, on `[22/25, 89/100]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 1176337/5000000`. -/
theorem pieceW02 : VConePiece1 KW02 tubeT6S_w centerTE pmaxFTE θFTE pvW02 mW02 loW02 hiW02 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    simp only [pvW02]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    simp only [pvW02, loW02]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    simp only [loW02, hiW02]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    simp only [mW02]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW02, mem_Icc] at hρ
    simp only [hiW02]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (1176337 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW02
  junc := h.juncW02
  region := h.regionW02

/-- **Piece W03** (v0-barrier through `p*_{BA}`, stage 2, on `[89/100, 9/10]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 1177611/5000000`. -/
theorem pieceW03 : VConePiece1 KW03 tubeT6S_w centerTE pmaxFTE θFTE pvW03 mW03 loW03 hiW03 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    simp only [pvW03]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    simp only [pvW03, loW03]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    simp only [loW03, hiW03]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    simp only [mW03]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW03, mem_Icc] at hρ
    simp only [hiW03]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (1177611 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW03
  junc := h.juncW03
  region := h.regionW03

/-- **Piece W04** (v0-barrier through `p*_{BA}`, stage 2, on `[9/10, 91/100]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 2357583/10000000`. -/
theorem pieceW04 : VConePiece1 KW04 tubeT6S_w centerTE pmaxFTE θFTE pvW04 mW04 loW04 hiW04 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    simp only [pvW04]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    simp only [pvW04, loW04]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    simp only [loW04, hiW04]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    simp only [mW04]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW04, mem_Icc] at hρ
    simp only [hiW04]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (2357583 / 10000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW04
  junc := h.juncW04
  region := h.regionW04

/-- **Piece W05** (v0-barrier through `p*_{BA}`, stage 2, on `[91/100, 37/40]`;
Proposition 8 `nprop:alleq`): `VConePiece1` on `T6S_w` and the C¹ tube `TE`;
`ρ < ρ_S(hi ρ)` by `Data_orbit.lt_rhoSq_of_le` with `H = 1180407/5000000`. -/
theorem pieceW05 : VConePiece1 KW05 tubeT6S_w centerTE pmaxFTE θFTE pvW05 mW05 loW05 hiW05 where
  validS := validT6S_w h
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  subS := Icc_subset_Icc (by norm_num [ρaT6S_w]) (by norm_num [ρbT6S_w])
  pmax_le := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    change chartPmax (3 / 5) ρ ≤ 19 / 20
    exact F234.chartPmax_le (by linarith [hρ.1, hρ.2])
  pv_nonneg := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    simp only [pvW05]
    linarith [hρ.1, hρ.2]
  pv_lt := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    simp only [pvW05, loW05]
    linarith [hρ.1, hρ.2]
  lo_le := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    simp only [loW05, hiW05]
    linarith [hρ.1, hρ.2]
  m_pos := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    simp only [mW05]
    linarith [hρ.1, hρ.2]
  hi_lt := fun ρ hρ => by
    simp only [KW05, mem_Icc] at hρ
    simp only [hiW05]
    refine ⟨by linarith [hρ.1, hρ.2],
      Data_orbit.lt_rhoSq_of_le (H := (1180407 / 5000000 : ℝ)) ?_ hρ.2 ?_ ?_ ?_ ?_⟩
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · linarith [hρ.1, hρ.2]
    · norm_num
    · norm_num
  sep := h.sepW05
  junc := h.juncW05
  region := h.regionW05

/-- **Piece SW0** (source property through `p*_{BA}`, stage 2, on `[89/100, 183/200]`;
Proposition 8 `nprop:alleq`): `SourcePiece1` on the C¹ tube `TE`. -/
theorem pieceSW0 : SourcePiece1 KSW0 centerTE pmaxFTE θFTE where
  valid1 := c1Prior_of_le h (by norm_num) (by norm_num)
  pmax_ge := fun _ _ => Data_srcnc.pmax_ge_aux
  dec := h.decSW0

/-! ## 5. The covers of the two windows -/

/-- **The stage-2 v0-barrier pieces cover `[171/200, 37/40] ⊇ [43/50, 23/25]`** (Proposition 8,
`nprop:alleq`): consecutive closed pieces `W00`–`W05` share their end points. -/
theorem vcone1 : ∀ ρ ∈ Icc (171 / 200 : ℝ) (37 / 40), ∃ K : Set ℝ, ∃ TS : CTube 2,
    ∃ c : TubeCenter 6, ∃ pmax θ pv m lo hi : ℝ → ℝ,
      ρ ∈ K ∧ VConePiece1 K TS c pmax θ pv m lo hi := by
  rintro ρ ⟨h1, h2⟩
  rcases le_or_gt ρ (87 / 100) with hW00 | hW00'
  · exact ⟨KW00, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW00, mW00, loW00, hiW00,
      ⟨h1, hW00⟩, pieceW00 h⟩
  rcases le_or_gt ρ (22 / 25) with hW01 | hW01'
  · exact ⟨KW01, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW01, mW01, loW01, hiW01,
      ⟨hW00'.le, hW01⟩, pieceW01 h⟩
  rcases le_or_gt ρ (89 / 100) with hW02 | hW02'
  · exact ⟨KW02, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW02, mW02, loW02, hiW02,
      ⟨hW01'.le, hW02⟩, pieceW02 h⟩
  rcases le_or_gt ρ (9 / 10) with hW03 | hW03'
  · exact ⟨KW03, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW03, mW03, loW03, hiW03,
      ⟨hW02'.le, hW03⟩, pieceW03 h⟩
  rcases le_or_gt ρ (91 / 100) with hW04 | hW04'
  · exact ⟨KW04, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW04, mW04, loW04, hiW04,
      ⟨hW03'.le, hW04⟩, pieceW04 h⟩
  exact ⟨KW05, tubeT6S_w, centerTE, pmaxFTE, θFTE, pvW05, mW05, loW05, hiW05,
    ⟨hW04'.le, h2⟩, pieceW05 h⟩

/-- **The stage-2 source piece covers `[89/100, 183/200] ⊇ [179/200, 91/100]`** (Proposition 8,
`nprop:alleq`). -/
theorem source1 : ∀ ρ ∈ Icc (89 / 100 : ℝ) (183 / 200), ∃ K : Set ℝ, ∃ c : TubeCenter 6,
    ∃ pmax θ : ℝ → ℝ, ρ ∈ K ∧ SourcePiece1 K c pmax θ :=
  fun _ hρ => ⟨KSW0, centerTE, pmaxFTE, θFTE, hρ, pieceSW0 h⟩

end Data_stage2

/-! ## 6. `N7bTubeCert2` from the three data certificates -/

/-- **`N7bTubeCert2` from the certified data** (Proposition 8 `nprop:alleq`):
`cone` and `nocand` as in stage 1 (`Data_orbit.cone`, `Data_srcnc.nocand`); `vcone` on
`[363/2000, 36/25]` by the stage-1 pieces (`Data_orbit.vcone`) on `[363/2000, 43/50]` and
`[23/25, 36/25]` and the stage-2 pieces (`Data_stage2.vcone1`) on `(43/50, 23/25)`; `source` on
`[853/5000, ∞)` by the stage-1 pieces (`Data_srcnc.source`) on `[853/5000, 179/200]` and
`[91/100, ∞)` and the stage-2 piece (`Data_stage2.source1`) on `(179/200, 91/100)`. -/
theorem tubeCert2_of_data (hsrcnc : Data_srcnc.Certificate) (horbit : Data_orbit.Certificate)
    (hstage2 : Data_stage2.Certificate) : N7bTubeCert2 where
  cone := Data_orbit.cone horbit
  vcone := fun ρ hρ => by
    rcases le_or_gt ρ (43 / 50) with h1 | h1
    · exact Or.inl (Data_orbit.vcone horbit ρ (Or.inl ⟨hρ.1, h1⟩))
    rcases lt_or_ge ρ (23 / 25) with h2 | h2
    · exact Or.inr (Data_stage2.vcone1 hstage2 ρ ⟨by linarith, by linarith⟩)
    · exact Or.inl (Data_orbit.vcone horbit ρ (Or.inr ⟨h2, hρ.2⟩))
  nocand := Data_srcnc.nocand hsrcnc
  source := fun ρ hρ => by
    rcases le_or_gt ρ (179 / 200) with h1 | h1
    · exact Or.inl (Data_srcnc.source hsrcnc ρ (Or.inl ⟨hρ, h1⟩))
    rcases lt_or_ge ρ (91 / 100) with h2 | h2
    · exact Or.inr (Data_stage2.source1 hstage2 ρ ⟨by linarith, by linarith⟩)
    · exact Or.inl (Data_srcnc.source hsrcnc ρ (Or.inr h2))

end RevealingRR.N7bT
