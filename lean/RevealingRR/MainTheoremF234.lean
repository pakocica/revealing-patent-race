import RevealingRR.TubeDataF234
import RevealingRR.F234Prior
import RevealingRR.F234Pieces
import RevealingRR.F234LemmaC

/-!
# Proposition 8 `nprop:alleq` with F2–F4 from polynomial tubes (`Unconditional.prop_alleq_F234`, `prop_alleq_F234'`)

Interface: `F234Interface.lean` §4–§6.

`Unconditional.prop_alleq_tube` (`MainTheoremTube.lean`; Proposition 8 `nprop:alleq`) takes seven
numerical hypotheses:
`hN2` (N2, `nlem:crossingPoint`), `hN7_J2` (the junction (J2)), `hN2P` (`N7a.N2PCert`), `hEta`
(H_g, `N7a.EtaCert`), `hN5`, `hN5_low` and `hN5_hi` (N5, Lemma F.3 (i) `nlem:mixing`). Here
they are Lean theorems from one certificate whose fields are polynomial or rational inequalities
on boxes, `F234.Data` (12 fields), proved for the data of `TubeDataF234.lean` in
`CertCheckF234.lean`.

* `dataToCert : DataToCertStatement` (E1): the data certificate, with the two certified designs
  `Tube.Data_exclusive.Certificate` (design (a), Theorem S) and `Tube.Data_thresholds.Certificate`
  (design (d)), gives `F234Cert`: five ρ-pieces, each with valid tubes (`poly2Deriv`, the tubes'
  `TubeIneqs`; T5 through `TubeBoxIneqs.tubeIneqsA`), the trivial inclusions and `p_max` bounds,
  and the certified fields;
* `f234 : F234Statement` (E): `F234Cert` and `HN3pos` give the seven hypotheses verbatim, and the
  weakened N4 `HN4w` (for stage 2), by pieces A (`F234Prior.lean`), B (`F234PropZ.lean`),
  C (`F234Pieces.lean`) and D (`F234LemmaC.lean`);
* `Unconditional.prop_alleq_F234` (stage 1, exactly `F234.Stage1Headline`, `stage1Headline`):
  `prop_alleq_tube` with the seven hypotheses replaced by `hF : F234Cert`; and
  `Unconditional.prop_alleq_F234_data`, the same with `hF` replaced by the certified data
  `F234.Data_F234.Certificate` itself. `hN4` (N4 on `(0, 3]`) is still a hypothesis: verbatim it
  is not a constant-radius tube fact near the apex;
* `Unconditional.prop_alleq_F234'` (stage 2, exactly `F234.Stage2Headline`, `stage2Headline`) and
  `prop_alleq_F234_data'`: the same without `hN4`. The proof uses N4 only at beliefs `p ≤ p̄_M`
  below the zero of `D` in the mixed region, and `p̄_M < 1/8` by N2P; there N4 is F3 of the
  certificate (`HN4w`, `HN4u_of_HN4w`). The chain that takes N4 in this form
  (`MainTheorem.prop_alleq_N4z` … `prop_alleq_SM'''_N4u`, `Unconditional.prop_alleq_tube_N4u`)
  sits next to the original one, whose statements are unchanged.
-/

namespace RevealingRR.F234

open Set RevealingRR.MainTheorem RevealingRR.Tube

/-! ## 1. The concrete data certificate -/

namespace Data_F234

/-- **The F2–F4 data certificate**: the twelve fields of `F234.Data` for the tube T5
of `TubeDataF234.lean` (`rowsT5`, `θ₀ = 1/40000`, `μ = 3/10`, `θ′ = 9/100000`, `R = 1/1000`),
proved in Lean in `CertCheckF234.lean` (`CertInLean.dataF234`). The field `constsT5` is also a Lean
theorem (`Data_F234.constsT5`). -/
abbrev Certificate : Prop := Data rowsT5 θ₀T5 μT5 θ'T5 RT5

/-- The field `constsT5` of the certificate ((H4) of T5), proved: `0 < 9/100000 ≤ 1/1000` and
`0 ≤ 1/40000 < 3/10 · 9/100000`. -/
theorem constsT5 : 0 < θ'T5 ∧ θ'T5 ≤ RT5 ∧ 0 ≤ θ₀T5 ∧ θ₀T5 < μT5 * θ'T5 := by
  norm_num [θ'T5, RT5, θ₀T5, μT5]

end Data_F234

/-! ## 2. The four tubes are valid -/

/-- Design (d) `Sn` (`Data_thresholds.Certificate.tubeSn`). -/
theorem tubeSn_valid (hth : Data_thresholds.Certificate) : tubeSn.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, hth.tubeSn⟩

/-- Design (a) `S` (`Data_exclusive.Certificate.tubeS`). -/
theorem tubeSex_valid (hex : Data_exclusive.Certificate) : tubeSex.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, hex.tubeS⟩

/-- Design (a) `A` (`Data_exclusive.Certificate.tubeA`). -/
theorem tubeAex_valid (hex : Data_exclusive.Certificate) : tubeAex.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, hex.tubeA⟩

/-- The whole-manifold tube T5: (H1), (H2′) from `boxT5`, (H4) from `constsT5`, the critical point
from `critQAT5` (`TubeBoxIneqs.tubeIneqsA`). -/
theorem tubeT5_valid {rows : Fin 3 → List (List ℚ)} {θ₀ μ θ' R : ℝ} (h : Data rows θ₀ μ θ' R) :
    (tubeT5 rows θ₀ μ θ' R).Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, h.boxT5.tubeIneqsA (fun _ _ => h.constsT5) h.critQAT5⟩

/-! ## 3. The five ρ-pieces -/

/-- `p_max = (3/5)/(1 + ρ) ≤ 19/20` of the two S tubes, for `ρ ≥ 0`. -/
theorem chartPmax_le {ρ : ℝ} (hρ : 0 ≤ ρ) : chartPmax (3 / 5) ρ ≤ 19 / 20 := by
  unfold chartPmax sChart
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  nlinarith

variable {rows : Fin 3 → List (List ℚ)} {θ₀ μ θ' R : ℝ}

/-- **F2 on `(0, 1/7]`** (`Sn` × T5; fields `dNeg1`, `f2b1`). -/
theorem f2Piece₁ (hth : Data_thresholds.Certificate) (h : Data rows θ₀ μ θ' R) :
    F2Piece (Ioc 0 (1 / 7)) tubeSn (tubeT5 rows θ₀ μ θ' R) where
  validS := tubeSn_valid hth
  validA := tubeT5_valid h
  subS := subset_rfl
  subA := Ioc_subset_Ioc_right (by norm_num)
  pmax_le := fun _ hρ => chartPmax_le hρ.1.le
  dNeg := h.dNeg1
  f2b := h.f2b1

/-- **F2 on `[1/7, 0.1707]`** (design (a) `S` × T5; fields `dNeg2`, `f2b2`). -/
theorem f2Piece₂ (hex : Data_exclusive.Certificate) (h : Data rows θ₀ μ θ' R) :
    F2Piece (Icc (1 / 7) (1707 / 10000)) tubeSex (tubeT5 rows θ₀ μ θ' R) where
  validS := tubeSex_valid hex
  validA := tubeT5_valid h
  subS := Icc_subset_Ici_self
  subA := fun _ hρ => ⟨lt_of_lt_of_le (by norm_num) hρ.1, hρ.2⟩
  pmax_le := fun _ hρ => chartPmax_le (le_trans (by norm_num) hρ.1)
  dNeg := h.dNeg2
  f2b := h.f2b2

/-- **F3 on `[0.1113, 0.1707]`** (design (a) `A`; fields `n4`, `eta`). -/
theorem f3Piece (hex : Data_exclusive.Certificate) (h : Data rows θ₀ μ θ' R) :
    F3Piece (Icc (1113 / 10000) (1707 / 10000)) tubeAex where
  validA := tubeAex_valid hex
  subA := fun _ hρ => mem_Ioi.2 (lt_of_lt_of_le (by norm_num) hρ.1)
  n4 := h.n4
  eta := h.eta

/-- **F4 below `1/8` on `(0, 0.1707]`** (design (a) `A`; fields `sigma`, `dphi`). -/
theorem f4LowPiece (hex : Data_exclusive.Certificate) (h : Data rows θ₀ μ θ' R) :
    F4LowPiece (Ioc 0 (1707 / 10000)) tubeAex where
  validA := tubeAex_valid hex
  subA := Ioc_subset_Ioi_self
  sigma := h.sigma
  dphi := h.dphi

/-- **F4 on `[1/8, 19/20]`, `(0, 0.1707]`** (T5; field `phi`). -/
theorem f4HighPiece (h : Data rows θ₀ μ θ' R) :
    F4HighPiece (Ioc 0 (1707 / 10000)) (tubeT5 rows θ₀ μ θ' R) where
  validA := tubeT5_valid h
  subA := subset_rfl
  pmax_ge := fun _ _ => le_rfl
  phi := h.phi

/-! ## 4. Piece E -/

/-- **E1**: the F2–F4 data certificate, with the certified designs (a) and (d),
gives `F234Cert`. The covers are interval case splits: F2 by `ρ ≤ 1/7 ∨ 1/7 < ρ` (`f2Piece₁`,
`f2Piece₂`), F3, F4 one piece each. -/
theorem dataToCert : DataToCertStatement := by
  intro rows θ₀ μ θ' R hex hth h
  refine
    { f2 := fun ρ hρ => ?_
      f3 := fun ρ hρ => ⟨Icc (1113 / 10000) (1707 / 10000), tubeAex, hρ, f3Piece hex h⟩
      f4lo := fun ρ hρ => ⟨Ioc 0 (1707 / 10000), tubeAex, hρ, f4LowPiece hex h⟩
      f4hi := fun ρ hρ => ⟨Ioc 0 (1707 / 10000), tubeT5 rows θ₀ μ θ' R, hρ, f4HighPiece h⟩ }
  rcases le_or_gt ρ (1 / 7) with h7 | h7
  · exact ⟨Ioc 0 (1 / 7), tubeSn, tubeT5 rows θ₀ μ θ' R, ⟨hρ.1, h7⟩, f2Piece₁ hth h⟩
  · exact ⟨Icc (1 / 7) (1707 / 10000), tubeSex, tubeT5 rows θ₀ μ θ' R, ⟨h7.le, hρ.2⟩,
      f2Piece₂ hex h⟩

/-- **E**: `F234Cert` and `Δ_I > 0` on `(0, 0.1706]` (`HN3pos`; `prop:IR`) give
the seven numerical hypotheses of `prop_alleq_tube` verbatim and the weakened N4:
* F2 (`hN2`, the N2 input of Lemma F.1 `nlem:crossingPoint`; `hN7_J2`, the junction (J2) of
  Proposition 8 `nprop:alleq`; `N7a.N2PCert`): piece C2 on each ρ-piece, then Proposition Z (`propZ`);
* F3 (`N7a.EtaCert`, H_g; `HN4w`, N4 of Proposition 12 `prop:charmix` on the used range): piece C3;
* F4 (`hN5`, `hN5_low`, `hN5_hi`, N5 of Lemma F.3 (i) `nlem:mixing`): piece C4, Lemma C
  (`lemmaC`, the merged N5) and its split (`n5Split`).
Pieces A (`priorInTubeS`, `priorInTubeA`), B (`lemmaP`) and D1 (`etaState`) discharge the
hypotheses of piece C. -/
theorem f234 : F234Statement := by
  intro hF hN3
  have hF2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), F2At ρ := fun ρ hρ => by
    obtain ⟨K, TS, TA, hρK, hK⟩ := hF.f2 ρ hρ
    exact f2PieceStatement_of priorInTubeS priorInTubeA lemmaP K TS TA hK ρ hρK hρ.1 hρ.2
  have hF3 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), F3At ρ := fun ρ hρ => by
    obtain ⟨K, TA, hρK, hK⟩ := hF.f3 ρ hρ
    exact f3PieceStatement_of priorInTubeA lemmaP etaState K TA hK ρ hρK
      (lt_of_lt_of_le (by norm_num) hρ.1) hρ.2
  have hlow : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), F4LowAt ρ := fun ρ hρ => by
    obtain ⟨K, TA, hρK, hK⟩ := hF.f4lo ρ hρ
    exact (f4PieceStatement_of priorInTubeA lemmaP).1 K TA hK ρ hρK hρ.1 hρ.2
  have hhigh : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), F4HighAt ρ := fun ρ hρ => by
    obtain ⟨K, TA, hρK, hK⟩ := hF.f4hi ρ hρ
    exact (f4PieceStatement_of priorInTubeA lemmaP).2 K TA hK ρ hρK hρ.1
  have hM : HN5merged := fun ρ hρ hI p hp =>
    lemmaC ρ hρ.1 hρ.2 (hlow ρ hρ) (hhigh ρ hρ) hI p hp
  obtain ⟨h2, hJ2, h2P⟩ := propZ hF2
  obtain ⟨h5, h5l, h5h⟩ := n5Split hM hhigh hN3
  exact ⟨h2, hJ2, h2P, fun ρ hρ q hq => (hF3 ρ hρ q hq).2, h5, h5l, h5h,
    fun ρ hρ p hp => (hF3 ρ hρ p hp).1⟩

/-- **N4 in the form of the stage-2 chain**: the weakened N4 of F3 (`HN4w`, N4 for
`ρ ∈ [0.1113, 0.1707]`, `p ∈ [0, 1/8]`; Proposition 12 `prop:charmix`) gives `HN4u`, the type of `hN4` in
`MainTheorem.prop_alleq_SM'''_N4u` and `Unconditional.prop_alleq_tube_N4u`. -/
theorem HN4u_of_HN4w (h : HN4w) : HN4u := fun ρ hρ p hp hp8 => h ρ hρ p ⟨hp.1, hp8⟩

end RevealingRR.F234

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq`, thresholds and F2–F4 from polynomial tubes (stage 1).**
`Unconditional.prop_alleq_tube` (`MainTheoremTube.lean`) with the hypotheses `hN2` (N2,
`nlem:crossingPoint`), `hN7_J2` (J2), `hN2P` (`N7a.N2PCert`), `hEta` (H_g, `N7a.EtaCert`), `hN5`,
`hN5_low`, `hN5_hi` (N5, Lemma F.3 (i) `nlem:mixing`) replaced by `hF : F234.F234Cert`
(`F234.f234`, with `Δ_I > 0` on `(0, 0.1706]` from `hth.hN3_signs hex`); every other hypothesis
and the conclusion verbatim. This is `F234.Stage1Headline` (`F234.stage1Headline`). `hF` follows
from the certified data by `F234.dataToCert` (`prop_alleq_F234_data`). -/
theorem prop_alleq_F234
    -- Theorem S, design (a)
    (hex : Tube.Data_exclusive.Certificate)
    -- design (d), the thresholds
    (hth : Tube.Data_thresholds.Certificate)
    -- N1, the `C¹` root box (`hN1.2.2` of `prop_alleq_SM'''`)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    -- N3, the `C¹` root box (`hN3.2.2` of `prop_alleq_SM'''`): as `hN1_root`
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    -- N4 (lower branch, `ρ ∈ [0, 3]`)
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]`
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 (i) `nlem:mixing` above `ρ_I`, the source property
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- F2–F4 (N2, J2, N2P, H_g, N5): `F234.dataToCert` from the data certificate
    (hF : F234.F234Cert) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) →
                G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) := by
  obtain ⟨hN2, hN7_J2, hN2P, hEta, hN5, hN5_low, hN5_hi, -⟩ := F234.f234 hF (hth.hN3_signs hex).1
  exact prop_alleq_tube hex hth hN1_root hN2 hN3_root hN4 hN5 hN5_low hN7_J2 hN2P hEta hN7b_nocand
    hN7b_strip hN7b_cone hN7b_rhox hN7b_source hN5_hi

/-- **Proposition 8 (`nprop:alleq`), stage 1, from the certified data**: `prop_alleq_F234` with
`hF : F234Cert` replaced by the F2–F4 data certificate itself (`F234.Data_F234.Certificate`, the
twelve fields of `F234.Data` for the T5 data of `TubeDataF234.lean`; proved in
`CertCheckF234.lean`), through `F234.dataToCert`. Hypotheses: the
three box certificates `hex`, `hth`, `hf234`, the two `C¹` root boxes, `hN4`, and the five N7(b)
certificates. -/
theorem prop_alleq_F234_data (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN4 : F234.HN4)
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1) :
    F234.Prop12Conclusion :=
  prop_alleq_F234 hex hth hN1_root hN3_root hN4 hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox
    hN7b_source (F234.dataToCert _ _ _ _ _ hex hth hf234)

/-- **Proposition 8 `nprop:alleq`, thresholds and F2–F4 from polynomial tubes (stage 2).**
`prop_alleq_F234` without `hN4` (N4, strategic substitutes on the lower branch): N4 is used only in
the mixed region at beliefs below the zero `p̄_M` of `D` (Proposition 12 `prop:charmix`, the junction
(J1), (J2) and N7(a)), and `p̄_M < 1/8` by N2P; there it is F3 of `hF` (`F234.HN4w`,
`F234.HN4u_of_HN4w`). So this is `Unconditional.prop_alleq_tube_N4u` with `hN2`, `hN7_J2`, `hN2P`,
`hEta`, `hN5`, `hN5_low`, `hN5_hi` and `hN4` all from `hF : F234.F234Cert` (`F234.f234`, with
`Δ_I > 0` on `(0, 0.1706]` from `hth.hN3_signs hex`); every other hypothesis and the conclusion
verbatim. This is `F234.Stage2Headline` (`F234.stage2Headline`). `hF` follows from the certified
data by `F234.dataToCert` (`prop_alleq_F234_data'`). -/
theorem prop_alleq_F234'
    -- Theorem S, design (a)
    (hex : Tube.Data_exclusive.Certificate)
    -- design (d), the thresholds
    (hth : Tube.Data_thresholds.Certificate)
    -- N1, the `C¹` root box (`hN1.2.2` of `prop_alleq_SM'''`)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    -- N3, the `C¹` root box (`hN3.2.2` of `prop_alleq_SM'''`): as `hN1_root`
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]`
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 (i) `nlem:mixing` above `ρ_I`, the source property
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- F2–F4 (N2, J2, N2P, N4, H_g, N5): `F234.dataToCert` from the data certificate
    (hF : F234.F234Cert) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) →
                G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) := by
  obtain ⟨hN2, hN7_J2, hN2P, hEta, hN5, hN5_low, hN5_hi, hN4w⟩ :=
    F234.f234 hF (hth.hN3_signs hex).1
  exact prop_alleq_tube_N4u hex hth hN1_root hN2 hN3_root (F234.HN4u_of_HN4w hN4w) hN5 hN5_low
    hN7_J2 hN2P hEta hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox hN7b_source hN5_hi

/-- **Proposition 8 (`nprop:alleq`), stage 2, from the certified data**: `prop_alleq_F234'` with
`hF : F234Cert` replaced by the F2–F4 data certificate itself (`F234.Data_F234.Certificate`, the
twelve fields of `F234.Data` for the T5 data of `TubeDataF234.lean`; proved in
`CertCheckF234.lean`), through `F234.dataToCert`. Hypotheses: the
three box certificates `hex`, `hth`, `hf234`, the two `C¹` root boxes and the five N7(b)
certificates. -/
theorem prop_alleq_F234_data' (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1) :
    F234.Prop12Conclusion :=
  prop_alleq_F234' hex hth hN1_root hN3_root hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox
    hN7b_source (F234.dataToCert _ _ _ _ _ hex hth hf234)

end RevealingRR.Unconditional

namespace RevealingRR.F234

/-- **The stage-1 headline of the interface** (`Stage1Headline`, `F234Interface.lean` §6) is
`Unconditional.prop_alleq_F234`. -/
theorem stage1Headline : Stage1Headline := Unconditional.prop_alleq_F234

/-- **The stage-2 headline of the interface** (`Stage2Headline`, `F234Interface.lean` §6; Proposition 8
`nprop:alleq` without `hN4`) is `Unconditional.prop_alleq_F234'`. -/
theorem stage2Headline : Stage2Headline := Unconditional.prop_alleq_F234'

end RevealingRR.F234
