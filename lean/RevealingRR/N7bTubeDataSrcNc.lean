import RevealingRR.TubeDataN7bSrcNc

/-!
# N7(b) by tubes, stage 1: the no-candidate and source fields of `N7bTubeCert` from the data

Interface: `N7bTubeInterface.lean` §4 (`NoCandPiece`, `SourcePiece`,
`N7bTubeCert.nocand`, `N7bTubeCert.source`). Part of the stage-1 proof of Proposition 8 (`nprop:alleq`)
with N7(b) from polynomial tubes (`N7bT.stage1Headline`, `N7bTubeStage1.lean`).

* `Data_srcnc.Certificate`: the 23 polynomial/rational inequalities for the data of
  `TubeDataN7bSrcNc.lean`: per tube `TubeBoxIneqs` and `CritQS`/`CritQA` (16 fields), `DPosIneq`
  for piece N1 and `SourceDecIneq` for the six source pieces. The eight constants
  (the premises of `Tube.chart_consts`, resp. the constant (H4)) are not fields: they are Lean
  theorems here (`constsT7S` …, by `norm_num`).
* `Data_srcnc.pieceN1`, `pieceSW1` … `pieceSW5`, `pieceST8`: the seven ρ-pieces, with validity
  (`poly2Deriv`, `TubeBoxIneqs.tubeIneqsS`/`tubeIneqsA`), the side conditions (`subS`,
  `subA`, `pmax_le`, `pmax_ge`) proved in Lean;
* `Data_srcnc.nocand`, `Data_srcnc.source`: the `nocand` and `source` fields of `N7bTubeCert`
  (covers of `Ici (291/200)` and `Icc (853/5000) (179/200) ∪ Ici (91/100)` by interval case
  splits); `Data_srcnc.tubeCert_of_cone_vcone`: `N7bTubeCert` from this certificate and the two
  orbit fields `cone`, `vcone`.
-/

namespace RevealingRR.N7bT

open Set RevealingRR.Tube RevealingRR.F234

namespace Data_srcnc

/-! ## 1. The concrete data certificate -/

/-- **The no-candidate / source data certificate** (Proposition 8 `nprop:alleq`): the 23
inequalities for the eight tubes of `TubeDataN7bSrcNc.lean`. -/
structure Certificate : Prop where
  /-- T7S: `TubeBoxIneqs` (chart box `s ∈ [0, 1/2]`). -/
  boxT7S : TubeBoxIneqs symS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2))
    (chartPmax (3 / 5)) (chartθ₀ θ₀zT7S 4) (chartμ μzT7S) (chartR RzT7S)
  /-- T7S: `CritQS`. -/
  critQST7S : CritQS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2))
    (chartPmax (3 / 5)) (chartR RzT7S)
  /-- T7A: `TubeBoxIneqs` (chart box `s ∈ [0, 1/2]`). -/
  boxT7A : TubeBoxIneqs symA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2))
    (chartPmax (3 / 5)) (chartθ₀ θ₀zT7A 4) (chartμ μzT7A) (chartR RzT7A)
  /-- T7A: `CritQA`. -/
  critQAT7A : CritQA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2))
    (chartPmax (3 / 5)) (chartR RzT7A)
  /-- W1: `TubeBoxIneqs`. -/
  boxW1 : TubeBoxIneqs symA (Icc (853 / 5000 : ℝ) (1 / 2))
    (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20) (fun _ => θ₀W1)
    (fun _ => μW1) (fun _ => RW1)
  /-- W1: `CritQA`. -/
  critQAW1 : CritQA (Icc (853 / 5000 : ℝ) (1 / 2))
    (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20) (fun _ => RW1)
  /-- W2: `TubeBoxIneqs`. -/
  boxW2 : TubeBoxIneqs symA (Icc (1 / 2 : ℝ) (179 / 200))
    (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20) (fun _ => θ₀W2)
    (fun _ => μW2) (fun _ => RW2)
  /-- W2: `CritQA`. -/
  critQAW2 : CritQA (Icc (1 / 2 : ℝ) (179 / 200))
    (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20) (fun _ => RW2)
  /-- W3: `TubeBoxIneqs`. -/
  boxW3 : TubeBoxIneqs symA (Icc (91 / 100 : ℝ) (2))
    (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20) (fun _ => θ₀W3)
    (fun _ => μW3) (fun _ => RW3)
  /-- W3: `CritQA`. -/
  critQAW3 : CritQA (Icc (91 / 100 : ℝ) (2))
    (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20) (fun _ => RW3)
  /-- W4: `TubeBoxIneqs`. -/
  boxW4 : TubeBoxIneqs symA (Icc (2 : ℝ) (9 / 2))
    (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20) (fun _ => θ₀W4)
    (fun _ => μW4) (fun _ => RW4)
  /-- W4: `CritQA`. -/
  critQAW4 : CritQA (Icc (2 : ℝ) (9 / 2))
    (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20) (fun _ => RW4)
  /-- W5: `TubeBoxIneqs`. -/
  boxW5 : TubeBoxIneqs symA (Icc (9 / 2 : ℝ) (10))
    (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20) (fun _ => θ₀W5)
    (fun _ => μW5) (fun _ => RW5)
  /-- W5: `CritQA`. -/
  critQAW5 : CritQA (Icc (9 / 2 : ℝ) (10))
    (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20) (fun _ => RW5)
  /-- T8: `TubeBoxIneqs` (fixed-`p` chart, `s ∈ [0, 1/11]`). -/
  boxT8 : TubeBoxIneqs symA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20)
    (chartθ₀ θ₀zT8 5) (chartμ μzT8) (chartR RzT8)
  /-- T8: `CritQA`. -/
  critQAT8 : CritQA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20)
    (chartR RzT8)
  /-- Piece N1: `DPosIneq`. -/
  dposN1 : DPosIneq (Ici (291 / 200 : ℝ)) tubeT7S.c tubeT7A.c tubeT7S.θ' tubeT7A.θ'
    tubeT7S.pmax
  /-- Piece S_W1: `SourceDecIneq`. -/
  decW1 : SourceDecIneq (Icc (853 / 5000 : ℝ) (1 / 2)) tubeW1.c tubeW1.θ' (fun _ => 0)
    (fun _ => 19 / 20)
  /-- Piece S_W2: `SourceDecIneq`. -/
  decW2 : SourceDecIneq (Icc (1 / 2 : ℝ) (179 / 200)) tubeW2.c tubeW2.θ' (fun _ => 0)
    (fun _ => 19 / 20)
  /-- Piece S_W3: `SourceDecIneq`. -/
  decW3 : SourceDecIneq (Icc (91 / 100 : ℝ) (2)) tubeW3.c tubeW3.θ' (fun _ => 0)
    (fun _ => 19 / 20)
  /-- Piece S_W4: `SourceDecIneq`. -/
  decW4 : SourceDecIneq (Icc (2 : ℝ) (9 / 2)) tubeW4.c tubeW4.θ' (fun _ => 0)
    (fun _ => 19 / 20)
  /-- Piece S_W5: `SourceDecIneq`. -/
  decW5 : SourceDecIneq (Icc (9 / 2 : ℝ) (10)) tubeW5.c tubeW5.θ' (fun _ => 0)
    (fun _ => 19 / 20)
  /-- Piece S_T8: `SourceDecIneq`. -/
  decT8 : SourceDecIneq (Ici (10 : ℝ)) tubeT8.c tubeT8.θ' (fun _ => 0) (fun _ => 19 / 20)

/-! ## 2. The constants ((H4), proved) -/

/-- T7S: the premises of `chart_consts`. -/
theorem constsT7S :
    (0 < θ'zT7S ∧ θ'zT7S ≤ RzT7S ∧ 0 ≤ θ₀zT7S ∧ θ₀zT7S < μzT7S * θ'zT7S : Prop) := by
  norm_num [θ'zT7S, RzT7S, θ₀zT7S, μzT7S]

/-- T7A: the premises of `chart_consts`. -/
theorem constsT7A :
    (0 < θ'zT7A ∧ θ'zT7A ≤ RzT7A ∧ 0 ≤ θ₀zT7A ∧ θ₀zT7A < μzT7A * θ'zT7A : Prop) := by
  norm_num [θ'zT7A, RzT7A, θ₀zT7A, μzT7A]

/-- W1: (H4) for the constant radii. -/
theorem constsW1 :
    (0 < θ'W1 ∧ θ'W1 ≤ RW1 ∧ 0 ≤ θ₀W1 ∧ θ₀W1 < μW1 * θ'W1 : Prop) := by
  norm_num [θ'W1, RW1, θ₀W1, μW1]

/-- W2: (H4) for the constant radii. -/
theorem constsW2 :
    (0 < θ'W2 ∧ θ'W2 ≤ RW2 ∧ 0 ≤ θ₀W2 ∧ θ₀W2 < μW2 * θ'W2 : Prop) := by
  norm_num [θ'W2, RW2, θ₀W2, μW2]

/-- W3: (H4) for the constant radii. -/
theorem constsW3 :
    (0 < θ'W3 ∧ θ'W3 ≤ RW3 ∧ 0 ≤ θ₀W3 ∧ θ₀W3 < μW3 * θ'W3 : Prop) := by
  norm_num [θ'W3, RW3, θ₀W3, μW3]

/-- W4: (H4) for the constant radii. -/
theorem constsW4 :
    (0 < θ'W4 ∧ θ'W4 ≤ RW4 ∧ 0 ≤ θ₀W4 ∧ θ₀W4 < μW4 * θ'W4 : Prop) := by
  norm_num [θ'W4, RW4, θ₀W4, μW4]

/-- W5: (H4) for the constant radii. -/
theorem constsW5 :
    (0 < θ'W5 ∧ θ'W5 ≤ RW5 ∧ 0 ≤ θ₀W5 ∧ θ₀W5 < μW5 * θ'W5 : Prop) := by
  norm_num [θ'W5, RW5, θ₀W5, μW5]

/-- T8: the premises of `chart_consts`. -/
theorem constsT8 :
    (0 < θ'zT8 ∧ θ'zT8 ≤ RzT8 ∧ 0 ≤ θ₀zT8 ∧ θ₀zT8 < μzT8 * θ'zT8 : Prop) := by
  norm_num [θ'zT8, RzT8, θ₀zT8, μzT8]

/-- `chart_consts` with its four premises bundled (the form of `constsT7S`, …). -/
theorem chart_consts_of {θz Rz θ₀z μz : ℝ} (k : ℕ)
    (h : 0 < θz ∧ θz ≤ Rz ∧ 0 ≤ θ₀z ∧ θ₀z < μz * θz) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < chartθ' θz k ρ ∧ chartθ' θz k ρ ≤ chartR Rz ρ ∧ 0 ≤ chartθ₀ θ₀z k ρ ∧
      chartθ₀ θ₀z k ρ < chartμ μz ρ * chartθ' θz k ρ :=
  chart_consts k h.1 h.2.1 h.2.2.1 h.2.2.2 hρ

/-- `p_max = 19/20` of the whole-manifold tubes: `19/20 ≤ 19/20 < 1`. -/
theorem pmax_ge_aux : (19 / 20 : ℝ) ≤ 19 / 20 ∧ (19 / 20 : ℝ) < 1 := ⟨le_rfl, by norm_num⟩

/-! ## 3. The eight tubes are valid -/

variable (h : Certificate)
include h

/-- T7S: `IsDeriv` by `poly2Deriv`; `TubeIneqs` from `boxT7S`,
`chart_consts` (`ρ ≥ 291/200 ≥ 0`) and `critQST7S`. -/
theorem validT7S : tubeT7S.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT7S.tubeIneqsS
    (fun _ hρ => chart_consts_of 4 constsT7S (le_trans (by norm_num) (mem_Ici.1 hρ)))
    h.critQST7S⟩

/-- T7A. -/
theorem validT7A : tubeT7A.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT7A.tubeIneqsA
    (fun _ hρ => chart_consts_of 4 constsT7A (le_trans (by norm_num) (mem_Ici.1 hρ)))
    h.critQAT7A⟩

/-- W1. -/
theorem validW1 : tubeW1.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxW1.tubeIneqsA (fun _ _ => constsW1) h.critQAW1⟩

/-- W2. -/
theorem validW2 : tubeW2.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxW2.tubeIneqsA (fun _ _ => constsW2) h.critQAW2⟩

/-- W3. -/
theorem validW3 : tubeW3.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxW3.tubeIneqsA (fun _ _ => constsW3) h.critQAW3⟩

/-- W4. -/
theorem validW4 : tubeW4.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxW4.tubeIneqsA (fun _ _ => constsW4) h.critQAW4⟩

/-- W5. -/
theorem validW5 : tubeW5.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxW5.tubeIneqsA (fun _ _ => constsW5) h.critQAW5⟩

/-- T8: `chart_consts` with `k = 5` (`ρ ≥ 10 ≥ 0`). -/
theorem validT8 : tubeT8.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT8.tubeIneqsA
    (fun _ hρ => chart_consts_of 5 constsT8 (le_trans (by norm_num) (mem_Ici.1 hρ)))
    h.critQAT8⟩

/-! ## 4. The seven ρ-pieces (`subS`, `subA`, `pmax_le`, `pmax_ge` in Lean) -/

/-- **Piece N1** (`hN7b_nocand` and the strip above `ρ_x`;
Proposition 8 `nprop:alleq`): `K = Ici (291/200) = T7S.J = T7A.J`, both `p_max = chartPmax (3/5)`. -/
theorem pieceN1 : NoCandPiece (Ici (291 / 200 : ℝ)) tubeT7S tubeT7A where
  validS := validT7S h
  validA := validT7A h
  subS := subset_rfl
  subA := subset_rfl
  pmax_le := fun _ _ => le_rfl
  dpos := h.dposN1

/-- **Piece S_W1** (`hN7b_source` on `[853/5000, 1/2]`;
Proposition 8 `nprop:alleq`). -/
theorem pieceSW1 : SourcePiece (Icc (853 / 5000 : ℝ) (1 / 2)) tubeW1 where
  validA := validW1 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decW1

/-- **Piece S_W2** (`hN7b_source` on `[1/2, 179/200]`). -/
theorem pieceSW2 : SourcePiece (Icc (1 / 2 : ℝ) (179 / 200)) tubeW2 where
  validA := validW2 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decW2

/-- **Piece S_W3** (`hN7b_source` on `[91/100, 2]`). -/
theorem pieceSW3 : SourcePiece (Icc (91 / 100 : ℝ) (2)) tubeW3 where
  validA := validW3 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decW3

/-- **Piece S_W4** (`hN7b_source` on `[2, 9/2]`). -/
theorem pieceSW4 : SourcePiece (Icc (2 : ℝ) (9 / 2)) tubeW4 where
  validA := validW4 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decW4

/-- **Piece S_W5** (`hN7b_source` on `[9/2, 10]`). -/
theorem pieceSW5 : SourcePiece (Icc (9 / 2 : ℝ) (10)) tubeW5 where
  validA := validW5 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decW5

/-- **Piece S_T8** (`hN7b_source` on `[10, ∞)`). -/
theorem pieceST8 : SourcePiece (Ici (10 : ℝ)) tubeT8 where
  validA := validT8 h
  subA := subset_rfl
  pmax_ge := fun _ _ => pmax_ge_aux
  dec := h.decT8

/-! ## 5. The `nocand` and `source` fields of `N7bTubeCert` -/

/-- **The `nocand` field of `N7bTubeCert`** (Proposition 8 `nprop:alleq`): `Ici (291/200)` is the piece N1 itself. -/
theorem nocand : ∀ ρ ∈ Ici (291 / 200 : ℝ), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ρ ∈ K ∧ NoCandPiece K TS TA :=
  fun _ hρ => ⟨_, _, _, hρ, pieceN1 h⟩

/-- **The `source` field of `N7bTubeCert`** (Proposition 8 `nprop:alleq`):
`[853/5000, 179/200] = [853/5000, 1/2] ∪ [1/2, 179/200]` (W1, W2) and
`[91/100, ∞) = [91/100, 2] ∪ [2, 9/2] ∪ [9/2, 10] ∪ [10, ∞)` (W3, W4, W5, T8), by interval case
splits. -/
theorem source : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (179 / 200) ∪ Ici (91 / 100), ∃ K : Set ℝ,
    ∃ TA : CTube 3, ρ ∈ K ∧ SourcePiece K TA := by
  rintro ρ (⟨h1, h2⟩ | h1)
  · rcases le_or_gt ρ (1 / 2) with h3 | h3
    · exact ⟨Icc (853 / 5000) (1 / 2), tubeW1, ⟨h1, h3⟩, pieceSW1 h⟩
    · exact ⟨Icc (1 / 2) (179 / 200), tubeW2, ⟨h3.le, h2⟩, pieceSW2 h⟩
  · rw [mem_Ici] at h1
    rcases le_or_gt ρ 2 with h3 | h3
    · exact ⟨Icc (91 / 100) 2, tubeW3, ⟨h1, h3⟩, pieceSW3 h⟩
    rcases le_or_gt ρ (9 / 2) with h4 | h4
    · exact ⟨Icc 2 (9 / 2), tubeW4, ⟨h3.le, h4⟩, pieceSW4 h⟩
    rcases le_or_gt ρ 10 with h5 | h5
    · exact ⟨Icc (9 / 2) 10, tubeW5, ⟨h4.le, h5⟩, pieceSW5 h⟩
    · exact ⟨Ici 10, tubeT8, mem_Ici.2 h5.le, pieceST8 h⟩

/-- **`N7bTubeCert` from this certificate and the two orbit fields** (Proposition 8 `nprop:alleq`):
`nocand` and `source` from `Data_srcnc.Certificate`; `cone` and `vcone` (the orbit
certificate `Data_orbit`) as hypotheses, in the types of `N7bTubeCert` verbatim. -/
theorem tubeCert_of_cone_vcone
    (hcone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2,
      ∃ TA : CTube 3, ∃ m lo hi : ℝ → ℝ, ρ ∈ K ∧ ConePiece K TS TA m lo hi)
    (hvcone : ∀ ρ ∈ Icc (363 / 2000 : ℝ) (43 / 50) ∪ Icc (23 / 25) (36 / 25), ∃ K : Set ℝ,
      ∃ TS : CTube 2, ∃ TA : CTube 3, ∃ pv m lo hi sg : ℝ → ℝ,
        ρ ∈ K ∧ VConePiece K TS TA pv m lo hi sg) :
    N7bTubeCert :=
  ⟨hcone, hvcone, nocand h, source h⟩

end Data_srcnc

end RevealingRR.N7bT
