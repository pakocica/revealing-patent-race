import RevealingRR.RootBoxPair
import RevealingRR.N7bTubeStage1

/-!
# Proposition 8 `nprop:alleq` with the root boxes in two-point form: the twins of the headlines

Definitions: `RootBoxPair.lean`. The root boxes are N1, N3 (`nlem:singleCrossing`,
`prop:NR`, `prop:IR`). No existing statement is changed.

The existing chain takes the root boxes `hN1_root`, `hN3_root` as the third conjuncts of `hN1`,
`hN3` and uses them only in `MainTheorem.prop_alleq_pure` (through `threshold_N`, `threshold_I`);
`N7a.n7a_of_statements_N4z` carries them in its type but uses only the sign conjuncts. Here the
chain is re-entered at the thresholds:

* §1 `prop_alleq_pure_thr`, `prop_alleq_N4z_thr`, `prop_alleq_SM_N4z_thr`: `prop_alleq_pure`,
  `prop_alleq_N4z`, `prop_alleq_SM_N4z` with `hN1`, `hN1_tail`, `hN3`, `hN3_tail` replaced by
  `hthr : ThresholdsAt` (the bodies are those of the originals; the sign conjuncts `hN3.2.1`,
  `hN3_tail` used for Lemma F.3 (i) `nlem:mixing` follow from `ThresholdsAt`);
* §2 `n7a_thr`: `N7a.n7a_of_certs_N4z` with `hthr` (body of `n7a_of_statements_N4z`);
* §3 `genHeadline_thr` (piece H at the thresholds) and the twin `RootBox.GenHeadline` of
  `N7bT.GenHeadline` with `hN1_pair : HN1Pair`, `hN3_pair : HN3Pair` (`genHeadline`);
  `genHeadline_of_root` re-proves `N7bT.GenHeadline` through `ThresholdsAt`;
* §4 the twin `RootBox.Stage1Headline` of `N7bT.Stage1Headline` (`stage1Headline`, from the six
  proved stage-1 pieces), through `genHeadline_orbit_thr`, `prop12_of_sets_thr`;
* §5 the twin `RootBox.prop_alleq_F234_data'` of `Unconditional.prop_alleq_F234_data'`
  (`MainTheoremF234.lean`): the five N7(b) certificates give `OrbitAt` on the cover of
  `(0.1706, ∞)`, then `genHeadline_orbit_thr`.

The two-point inputs (`RootBoxPair.lean` §3), verbatim:
* `HN1Pair := ∃ m M, 0 < m ∧ ∀ ρ₁ ρ₂ ∈ [0.1113, 0.1114], ρ₁ < ρ₂ →
  m (ρ₂ − ρ₁) ≤ ΔN ρ₂ − ΔN ρ₁ ≤ M (ρ₂ − ρ₁)`;
* `HN3Pair := (∀ ρ ∈ [0.1706, 0.1707], 0 < sigmaI0 ρ) ∧ ∃ m M, 0 < m ∧ ∀ ρ₁ ρ₂ ∈ [0.1706, 0.1707],
  ρ₁ < ρ₂ → m (ρ₂ − ρ₁) ≤ PiI0 ρ₁ − PiI0 ρ₂ ≤ M (ρ₂ − ρ₁)`.
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-! ## 1. Proposition 8 `nprop:alleq` from the thresholds -/

/-- **Proposition 8 `nprop:alleq`, pure-strategy part, from the thresholds** (`prop:NR` with
Lemma F.1 `nlem:singleCrossing`, `prop:IR`): `MainTheorem.prop_alleq_pure` with `hN1`, `hN1_tail`,
`hN3`, `hN3_tail` replaced by `hthr : ThresholdsAt` (which is all `prop_alleq_pure` takes from them). -/
theorem prop_alleq_pure_thr (hSM : OneDimStableManifoldStatement) (hthr : ThresholdsAt)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hRegS : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ),
      HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ),
      HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ))) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') := by
  obtain ⟨⟨ρN, hρN, hN⟩, ⟨ρI, hρI, hI⟩⟩ := hthr
  refine ⟨ρN, hρN, ρI, hρI, hN, hI, fun ρ hρ => ?_⟩
  obtain ⟨-, -, hNgt⟩ := hN ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI ρ hρ
  obtain ⟨hV1A0, hV1A1, hV1B0, hV1B1, hV0B0⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  have hN2' : ∀ (hsmall : ρ ≤ 1707 / 10000), _ := fun hsmall =>
    D_shape hρ (hN2 ρ ⟨hρ, hsmall⟩).1 (hN2 ρ ⟨hρ, hsmall⟩).2 (hRegS ρ hρ) (hRegA ρ hρ)
      (hRegC ρ hρ)
  refine ⟨?_, ?_, ?_⟩
  · -- no revelation: `prop_NR_threshold` with N1 and N2
    obtain ⟨hc, hmono, h0, hlt, hlim, -⟩ := pS_props hSM hρ
    have hN1' : V1A ρ 0 ≤ V1S ρ 0 ↔ ρ ≤ ρN := by
      have : V1A ρ 0 ≤ V1S ρ 0 ↔ ΔN ρ ≤ 0 := by simp only [ΔN, D, sub_nonpos]
      rw [this, ← not_lt, hNgt, not_lt]
    refine prop_NR_threshold hc hmono h0 hlt hlim hN1' fun h0' q hq => ?_
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hN1'.1 h0', hρN.2]
    have := ((hN2' hsmall).1 (by simp only [D]; linarith)).1 q ⟨hq.1, hq.2.le⟩
    simp only [D] at this; linarith
  · -- instant revelation: `prop_IR_threshold` with N3
    refine prop_IR_threshold one_pos one_pos hρ hV1A0 hV1A1 hV1B0.le hV1B1 hV0B0.le
      fun e he hq => ?_
    have hee : e = e0I ρ := qIR_pos_root_unique one_pos hρ hV1A0 he he0I hq hqI
    rw [hee]
    change ΔI ρ ≤ 0 ↔ ρI ≤ ρ
    rw [← not_lt, hIgt, not_lt]
  · -- the instant-revelation equilibrium is unique
    intro e0 v0 e0' v0' h h'
    obtain ⟨a1, b1, c1⟩ := h.e0_root one_pos hρ hV1A0
    obtain ⟨a2, b2, c2⟩ := h'.e0_root one_pos hρ hV1A0
    have := qIR_pos_root_unique one_pos hρ hV1A0 a1 a2 b1 b2
    exact ⟨this, by rw [c1, c2, this]⟩

/-- **Proposition 8 (`nprop:alleq`) from the thresholds, N4 only where used**:
`MainTheorem.prop_alleq_N4z` with `hN1`, `hN1_tail`, `hN3`, `hN3_tail` replaced by
`hthr : ThresholdsAt`; every other hypothesis verbatim, conclusion `F234.Prop12Conclusion`
(verbatim that of `prop_alleq_N4z`). The proof is the original one with `prop_alleq_pure_thr` in
place of `prop_alleq_pure`. -/
theorem prop_alleq_N4z_thr (hSM : OneDimStableManifoldStatement) (hthr : ThresholdsAt)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    (hRegS : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ),
      HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ),
      HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ)))
    (hRegB : ∀ ρ, 0 < ρ → ContinuousOn (E1B ρ) (Ico 0 (pStarA ρ)) ∧
      ContinuousOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ContinuousOn (slopeA ρ) (Ico 0 (pStarA ρ)))
    (hD4ii : ∀ ρ, 0 < ρ → 0 < ΔI ρ → D ρ (pStarS ρ) < 0 →
      (∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
      ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) :
    F234.Prop12Conclusion := by
  unfold F234.Prop12Conclusion
  obtain ⟨ρN, hρN, ρI, hρI, hN, hI, hpure⟩ :=
    prop_alleq_pure_thr hSM hthr hN2 hRegS hRegA hRegC
  refine ⟨ρN, hρN, ρI, hρI, hN, hI, fun ρ hρ => ?_⟩
  obtain ⟨hNR, hIR, hIRu⟩ := hpure ρ hρ
  obtain ⟨-, -, hNgt⟩ := hN ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI ρ hρ
  have hNI : ρN < ρI := by linarith [hρN.2, hρI.1]
  have hV1Ac : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ)) := continuousOn_const.sub (hRegC ρ hρ)
  -- small `ρ`: the certified N2 applies
  have hN2' : ∀ (hsmall : ρ ≤ 1707 / 10000), _ := fun hsmall =>
    D_shape hρ (hN2 ρ ⟨hρ, hsmall⟩).1 (hN2 ρ ⟨hρ, hsmall⟩).2 (hRegS ρ hρ) (hRegA ρ hρ)
      (hRegC ρ hρ)
  -- Lemma F.3 (i) `nlem:mixing` for `ρ < ρ_I`, fed by N5 and N2(a)
  have hstop : ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
      ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
    intro hlt
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hΦ : ∀ q ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ q := by
      rcases lt_or_ge ρ (1113 / 10000) with h | h
      · exact hN5_low ρ ⟨hρ, h⟩
      · exact hN5 ρ ⟨h, hsmall⟩ (hIgt.2 hlt)
    exact hD4ii ρ hρ (hIgt.2 hlt) ((hN2 ρ ⟨hρ, hsmall⟩).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩) hΦ
  -- a path that never reveals is the no-revelation equilibrium
  have hnotNR : ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → ¬ Randomizes p G →
      ρ ≤ ρN := fun p E0 E1 G v0 v1 hP hnr => by
    refine hNR.1 ((isNoRevEq_iff hSM hρ).2 ⟨p, E0, E1, G, v0, v1, hP, fun t ht => ?_⟩)
    exact le_antisymm (not_lt.1 fun h => hnr ⟨t, ht, h⟩) (hP.path.G_nonneg t ht)
  -- the mixed region: Proposition 12 `prop:charmix` along any equilibrium path
  have hmixpath : ρN < ρ → ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
      Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
        p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧ D ρ (p (revEnd fun t => G (p t))) = 0 ∧
        (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
        ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
          (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t) := by
    intro h1 h2 p E0 E1 G v0 v1 hP
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hrand : Randomizes p G := by
      by_contra hnr; exact absurd (hnotNR p E0 E1 G v0 v1 hP hnr) (not_le.2 h1)
    have hN2ρ := hN2 ρ ⟨hρ, hsmall⟩
    obtain ⟨hTpos, hzero, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
      (hstop h2 p E0 E1 G v0 v1 hP) hV1Ac (hN2ρ.1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
    set T := revEnd fun t => G (p t)
    have hpTA : p T < pStarA ρ := by
      by_contra h; push Not at h; linarith [hN2ρ.1 (p T) ⟨h, hpT.le⟩]
    refine ⟨hrand, hTpos, ⟨hpT0, hpTA⟩, hDT, hzero, fun t ht hpos => ?_⟩
    have hB := hP.path.belief
    have hptT : p t ≤ p T := hB.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hTpos.le) ht.2.le
    have hpt : p t ∈ Ico 0 (pStarA ρ) := ⟨hB.nonneg t (mem_Ici.2 ht.1), hptT.trans_lt hpTA⟩
    refine charmix_formula hP ht.1 ht.2 hpos (hRegA ρ hρ (p t) hpt) ?_
    have := hN4 ρ ⟨by linarith [hρN.1], by linarith [hρI.2]⟩ (p T) ⟨hpT0, hpTA⟩ hDT (p t)
      ⟨hpt.1, hptT⟩
    simp only [VBar, V1A, V1B]; linarith
  refine ⟨hNR, hIR, hIRu, fun p E0 E1 G v0 v1 hP => ⟨fun hle t ht => ?_,
    fun h1 h2 => hmixpath h1 h2 p E0 E1 G v0 v1 hP,
    fun hge => ?_⟩, fun h1 h2 => ?_⟩
  · -- (a): no randomization, so the path is the private-information path
    have hlt : ρ < ρI := by linarith
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hD0 : D ρ 0 ≤ 0 := by
      have : ΔN ρ ≤ 0 := by rw [← not_lt, hNgt, not_lt]; exact hle
      exact this
    have hnr : ¬ Randomizes p G := by
      intro hrand
      obtain ⟨-, -, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
        (hstop hlt p E0 E1 G v0 v1 hP) hV1Ac
        ((hN2 ρ ⟨hρ, hsmall⟩).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
      linarith [((hN2' hsmall).1 hD0).2 _ ⟨hpT0, hpT⟩]
    have hG0 : ∀ t, 0 ≤ t → G (p t) = 0 := fun t ht =>
      le_antisymm (not_lt.1 fun h => hnr ⟨t, ht, h⟩) (hP.path.G_nonneg t ht)
    obtain ⟨a, b, c⟩ := hP.nr_path hSM hρ hG0 ht
    exact ⟨hG0 t ht, a, b, c⟩
  · -- (c): no other equilibrium path
    by_cases hrand : Randomizes p G
    · have := hN7b ρ hρ (by rw [← not_lt, hIgt, not_lt]; exact hge) p E0 E1 G v0 v1 hP.path
        hP.v0_cont hP.cons hP.G_pw hrand
      rw [hP.path.belief.init] at this
      linarith [hP.notIR]
    · linarith [hnotNR p E0 E1 G v0 v1 hP hrand]
  · -- (b): the crossing, existence and uniqueness of the mixed equilibrium
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hΔN : 0 < ΔN ρ := hNgt.2 h1
    have hΔI : 0 < ΔI ρ := hIgt.2 h2
    obtain ⟨hex, huniq⟩ := (hN2' hsmall).2 hΔN
    obtain ⟨pb, hpb, hDpb⟩ := hex
    have hpbS : pb ∈ Ioo 0 (pStarS ρ) := ⟨hpb.1, hpb.2.trans (pStarA_lt_pStarS hρ)⟩
    obtain ⟨V0M, hterm, hder, hint, h0⟩ := hN7a ρ hρ hΔN hΔI pb hpb hDpb
    -- the junction of N7 at `p̄_M`: (J1) and (J2)
    -- the symmetric state at `p̄_M`
    obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
    have hpbmem : pb ∈ Ico 0 (pStarS ρ) := ⟨hpb.1.le, hpbS.2⟩
    have hSol := solS_spec hSM hρ hpbmem
    obtain ⟨-, -, -, -, -, -, hsig⟩ :=
      Symmetric.prop_eincdec hSM hρ hc he1s hps0.le hps1 hpb.1.le hpbS.2 hSol
    obtain ⟨hσ, -, -⟩ := hsig 0 le_rfl
    obtain ⟨c1, c2, c3, c4, -⟩ := hSol.cons 0 le_rfl
    have hE1S : E1S ρ pb = (solS ρ pb).1 0 := by simp [E1S, hpbS.2.ne]
    have hE0S : E0S ρ pb = (solS ρ pb).2.1 0 := by simp [E0S, hpbS.2.ne]
    have hpb0 : (solS ρ pb).2.2 0 = pb := hSol.init
    rw [hpb0, ← hE1S, ← hE0S] at hσ
    rw [← hE1S] at c1 c2 c4
    rw [← hE0S] at c3 c4
    have hEA : E1A ρ pb = E1S ρ pb := by
      have := hDpb; simp only [D, V1A, V1S] at this; linarith
    set e := E1S ρ pb
    set e0 := E0S ρ pb
    have hS : slopeS ρ pb * Symmetric.Fp ρ e e0 pb = Symmetric.F1 ρ e e0 pb := by
      simp only [slopeS]; exact div_mul_cancel₀ _ hσ.ne'
    have hρ4 : ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000) :=
      ⟨by linarith [hρN.1], by linarith [hρI.2]⟩
    have hN4pb : (1 - e) - (1 - pb) * slopeA ρ pb < 1 - E1B ρ pb := by
      have := hN4 ρ hρ4 pb hpb hDpb pb ⟨hpb.1.le, le_rfl⟩; rw [hEA] at this; linarith
    have hGeq : GM ρ pb (V0M pb) = thetaMix 1 ρ pb e0 e (1 - e)
        ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
      rw [hterm]; simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
    have hsig' : 0 < e0 - pb * e := by
      have : 0 < (1 - pb) * (e0 - pb * e) := hσ
      exact pos_of_mul_pos_right this (by linarith [hpb.2, pStarA_lt_one hρ])
    have hJ1 : 0 < GM ρ pb (V0M pb) := by
      rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
      exact (hN2 ρ ⟨hρ, hsmall⟩).2 pb ⟨hpb.1.le, hpb.2⟩ hDpb
    have hJ2 : 0 < slackM ρ pb (V0M pb) := by
      have h := (N7_J2_strict hS hN4pb (by linarith [hpb.2, pStarA_lt_one hρ]) hsig').2
        (by have := hN7_J2 ρ ⟨hρ, hsmall⟩ pb ⟨hpb.1.le, hpb.2⟩ hDpb; linarith)
      rw [← hGeq] at h
      have he0M : e0M ρ pb (V0M pb) = e0 := by
        rw [hterm]; simp only [e0M, V1A, V0S, hEA]; ring
      simp only [slackM, he0M, hEA]; linarith
    have hintI : ∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q) ∧ 0 < slackM ρ q (V0M q) ∧ 0 < V0M q ∧
        V0M q < V1A ρ q := by
      intro q hq
      rcases hq.2.lt_or_eq with h | h
      · exact hint q ⟨hq.1, h⟩
      · subst h
        refine ⟨hJ1, hJ2, ?_, ?_⟩ <;> rw [hterm] <;> simp only [V0S, V1A, hEA] <;> linarith
    have hpbA : Icc 0 pb ⊆ Ico 0 (pStarA ρ) := Icc_subset_Ico_right hpb.2
    have hMS : MixSol ρ pb V0M :=
      { pb_pos := hpb.1, pb_lt := hpb.2.trans (pStarA_lt_one hρ), term := hterm, deriv := hder
        GM_pos := fun q hq => (hintI q hq).1, slack_pos := fun q hq => (hintI q hq).2.1
        N4 := fun q hq => by
          have := hN4 ρ hρ4 pb hpb hDpb q hq; simp only [VBar, V1A, V1B]; linarith
        dA := fun q hq => hRegA ρ hρ q (hpbA hq), cB := (hRegB ρ hρ).1.mono hpbA
        c0B := (hRegB ρ hρ).2.1.mono hpbA, cS := (hRegB ρ hρ).2.2.mono hpbA }
    -- `D ≤ 0` on `[p̄_M, p*_S)` (the option to reveal after the mixing phase)
    have hDle : ∀ q ∈ Ico pb (pStarS ρ), D ρ q ≤ 0 := by
      intro q hq
      by_contra hpos
      push Not at hpos
      have hN2ρ := hN2 ρ ⟨hρ, hsmall⟩
      rcases lt_or_ge q (pStarA ρ) with hqA | hqA
      · have hsub : Icc q (pStarA ρ) ⊆ Icc 0 (pStarS ρ) :=
          Icc_subset_Icc (hpb.1.le.trans hq.1) (pStarA_lt_pStarS hρ).le
        have c1 : ContinuousOn (E1A ρ) (Icc q (pStarA ρ)) := (hRegC ρ hρ).mono hsub
        have c2 : ContinuousOn (E1S ρ) (Icc q (pStarA ρ)) := fun x hx =>
          (hRegS ρ hρ x ⟨(hsub hx).1, hx.2.trans_lt (pStarA_lt_pStarS hρ)⟩).continuousWithinAt.mono
            fun y hy => (hsub hy).1
        have hcD : ContinuousOn (D ρ) (Icc q (pStarA ρ)) :=
          (continuousOn_const.sub c1).sub (continuousOn_const.sub c2)
        obtain ⟨c, hc, hDc⟩ := intermediate_value_Icc' hqA.le hcD
          ⟨(hN2ρ.1 _ ⟨le_rfl, (pStarA_lt_pStarS hρ).le⟩).le, hpos.le⟩
        have hcpb := huniq c ⟨hpb.1.trans_le (hq.1.trans hc.1),
          hc.2.trans_lt (pStarA_lt_pStarS hρ)⟩ pb hpbS hDc hDpb
        have hqpb : q = pb := le_antisymm (hcpb ▸ hc.1) hq.1
        rw [hqpb] at hpos; linarith
      · linarith [hN2ρ.1 q ⟨hqA, hq.2.le⟩]
    refine ⟨⟨pb, ⟨hpbS, hDpb⟩, fun z hz => huniq z hz.1 pb hpbS hz.2 hDpb⟩,
      exists_mix_path hSM hρ hMS hpb.2 (fun q hq => (hintI q hq).2.2) h0 hDpb hDle, ?_⟩
    -- uniqueness: both paths end their mixing phase at `p̄_M` and follow `V⁰_M` before
    intro p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' hP hP'
    obtain ⟨-, hTp, hT, hDT, hz, -⟩ := hmixpath h1 h2 p E0 E1 G v0 v1 hP
    obtain ⟨-, hTp', hT', hDT', hz', -⟩ := hmixpath h1 h2 p' E0' E1' G' v0' v1' hP'
    have hpT := huniq _ ⟨hT.1, hT.2.trans (pStarA_lt_pStarS hρ)⟩ pb hpbS hDT hDpb
    have hpT' := huniq _ ⟨hT'.1, hT'.2.trans (pStarA_lt_pStarS hρ)⟩ pb hpbS hDT' hDpb
    have hv1T : v1 (revEnd fun t => G (p t)) = V1A ρ pb := by
      have := hP.v1_eq hSM hρ hTp.le hz le_rfl
      have hD := hDT; simp only [D] at hD; rw [this, ← hpT]; linarith
    have hv1T' : v1' (revEnd fun t => G' (p' t)) = V1A ρ pb := by
      have := hP'.v1_eq hSM hρ hTp'.le hz' le_rfl
      have hD := hDT'; simp only [D] at hD; rw [this, ← hpT']; linarith
    exact hP.mix_unique hSM hρ hMS hpbS.2 hP' hTp hTp' hpT hpT' hv1T hv1T' hz hz'

/-- **Proposition 8 (`nprop:alleq`) from the thresholds, regularity discharged**: `prop_alleq_N4z_thr`
with `hRegS`, `hRegA`, `hRegC`, `hRegB` from `hSM` (`Regularity.lean`) and Lemma F.3 (i)
(`nlem:mixing`) from `D4ii.hD4ii_of_N5hi`, whose sign inputs `Δ_I < 0` on `[0.1707, ∞)` come
from `hthr` (`ThresholdsAt.deltaI_neg`). The twin of `MainTheorem.prop_alleq_SM_N4z`. -/
theorem prop_alleq_SM_N4z_thr (hSM : OneDimStableManifoldStatement) (hthr : ThresholdsAt)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    F234.Prop12Conclusion :=
  prop_alleq_N4z_thr hSM hthr hN2 hN4 hN5 hN5_low hN7_J2 hN7a hN7b
    (Regularity.hRegS_of_SM hSM) (Regularity.hRegA_of_SM hSM) (Regularity.hRegC_of_SM hSM)
    (Regularity.hRegB_of_SM hSM)
    (D4ii.hD4ii_of_N5hi hSM (fun ρ hρ => hthr.deltaI_neg ρ hρ.1)
      (fun ρ hρ => hthr.deltaI_neg ρ (by linarith)) hN5_hi)

/-! ## 2. N7(a) from the thresholds -/

/-- **N7(a) from the certificates, at the thresholds** (Proposition 12 `prop:charmix`, Proposition 8
`nprop:alleq`): `N7a.n7a_of_certs_N4z` with `hN1`, `hN3`, `hN3_tail` replaced by `hthr`
(the original uses only their sign conjuncts, in `N7a.rhoRange`). Body of
`N7a.n7a_of_statements_N4z` with the proved pieces `bandODE`, `bandData`, `pointFacts_N4z`,
`rhoRange`, `barrier`. -/
theorem n7a_thr (hthr : ThresholdsAt)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N7a.N2PCert) (hEta : N7a.EtaCert) : N7a.N7aStatement := by
  intro ρ hρ hN hI pb hpb hD
  have hρr := N7a.rhoRange hthr.deltaN_neg (fun ρ hρ => hthr.deltaI_neg ρ hρ.1)
    (fun ρ hρ => hthr.deltaI_neg ρ (by linarith)) ρ hρ hN hI
  have hPF := N7a.pointFacts_N4z (fun ρ hρ => (hN2 ρ hρ).2) hN4 hN5 hN7_J2 hN2P hEta ρ pb hρr hI
    hpb hD
  obtain ⟨ε, hBD⟩ := N7a.bandData ρ pb hPF
  obtain ⟨V, hVb, hVd, hVp⟩ := N7a.barrier N7a.bandODE ρ pb ε hPF hBD
  refine ⟨V, hVb, hVd, fun p hp => hVp p (Ico_subset_Icc_self hp), ?_⟩
  obtain ⟨-, hsl, -, -⟩ := hVp 0 ⟨le_rfl, hPF.pb_pos.le⟩
  simp only [slackM, zero_mul, sub_zero] at hsl
  linarith

/-! ## 3. Piece H at the thresholds; the generic headline in two-point form -/

/-- **Piece H at the thresholds** (Proposition 8 `nprop:alleq`): `N7bT.genHeadline` with the two root
boxes replaced by `hthr : ThresholdsAt`. The proof is that of `N7bT.genHeadline` with
`prop_alleq_SM_N4z_thr` and `n7a_thr`. -/
theorem genHeadline_thr (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hthr : ThresholdsAt)
    (hnorand : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) ≠ 0 → N7bT.NoRandStop ρ)
    (hx0 : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) = 0 → N7b.RhoXCert ρ)
    (hsrc : N7bT.HN7bSource) : F234.Prop12Conclusion := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hN2, hN7_J2, hN2P, hEta, hN5, hN5_low, hN5_hi, hN4w⟩ :=
    F234.f234 (F234.dataToCert _ _ _ _ _ hex hth hf234) (hth.hN3_signs hex).1
  have hN4z := N7a.N4z_of_N4u (F234.HN4u_of_HN4w hN4w) hN2P
  refine prop_alleq_SM_N4z_thr hSM hthr hN2 hN4z hN5 hN5_low hN7_J2
    (n7a_thr hthr hN2 hN4z hN5 hN7_J2 hN2P hEta) ?_ hN5_hi
  intro ρ hρ hI p E0 E1 G v0 v1 hM hv0c hcons hpw hrand
  refine le_of_not_gt fun hlt => ?_
  have hP : IsEqPath ρ p E0 E1 G v0 v1 :=
    ⟨hM, hv0c, hcons, by rwa [hM.belief.init] at hlt, hpw⟩
  -- Lemma F.3 (i) `nlem:mixing` for limits with positive hazard: they are sources (`hsrc`)
  have hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False :=
    fun P g hg hP0 hPX hΦ hGc hpP hG hs => by
      by_cases hPA : P = pStarA ρ
      · subst hPA
        exact N7b.no_steady_cross hSM hρ hP hg hpP hG hs hΦ hGc
          (hsrc ρ hρ hI _ ⟨hP0, hPX⟩ hΦ (hGc ▸ hg))
      · exact N7b.no_steady hSM hρ hP hg hP0 (by linarith) hPA hΦ
          (N7b.sourceCert_of_G (hsrc ρ hρ hI P ⟨hP0, hPX⟩ hΦ (hGc ▸ hg) _ _ _
            (Or.inl ⟨hPA, rfl, rfl, rfl⟩))) hpP hG hs
  by_cases hδ0 : D ρ (pStarS ρ) = 0
  · obtain ⟨u0, u, pK, XL, Xtl, XR, h', ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl,
      dh, σl, σh, Ql, Qh, hd⟩ := hx0 ρ hρ hI hδ0
    exact hd.no_rand_x0 hSM hρ hδ0 hP hsteady hrand
  exact hnorand ρ hρ hI hδ0 p E0 E1 G v0 v1 hP hrand
    (N7b.stops_of_noSteady hSM hρ hδ0 hP hsteady)

set_option linter.unusedVariables false in
/-- **The generic headline with the root boxes in two-point form** (twin of `N7bT.GenHeadline`;
Proposition 8 `nprop:alleq`): `N7bT.GenHeadline` with
`hN1_root : ∀ ρ ∈ [0.1113, 0.1114], ∃ d > 0, HasDerivAt ΔN d ρ` and
`hN3_root : ∀ ρ ∈ [0.1706, 0.1707], ∃ d < 0, HasDerivAt ΔI d ρ` replaced by
`hN1_pair : HN1Pair` (secant slopes of `Δ_N` in `[m, M]`, `m > 0`) and `hN3_pair : HN3Pair`
(`σ > 0` and secant slopes of `Π` in `[−M, −m]`, `m > 0`); every other binder verbatim. -/
def GenHeadline : Prop :=
  ∀ (hex : Tube.Data_exclusive.Certificate) (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate) (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (hnorand : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) ≠ 0 → N7bT.NoRandStop ρ)
    (hx0 : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) = 0 → N7b.RhoXCert ρ)
    (hsrc : N7bT.HN7bSource), F234.Prop12Conclusion

/-- **The generic headline, two-point form** (`GenHeadline`; Proposition 8 `nprop:alleq`):
`genHeadline_thr` with the thresholds from the certified signs and the two-point forms
(`thresholds_of_certs`). -/
theorem genHeadline : GenHeadline := fun hex hth hf234 hN1 hN3 hnorand hx0 hsrc =>
  genHeadline_thr hex hth hf234 (thresholds_of_certs hex hth hN1 hN3) hnorand hx0 hsrc

/-- **The old generic headline through the thresholds** (`N7bT.GenHeadline`, Proposition 8
`nprop:alleq`): the root boxes give `ThresholdsAt` (`thresholds_of_root`), so the chain of this
file contains the existing one. -/
theorem genHeadline_of_root : N7bT.GenHeadline :=
  fun hex hth hf234 hN1_root hN3_root hnorand hx0 hsrc =>
    genHeadline_thr hex hth hf234
      (thresholds_of_root ⟨(hth.hN1_signs hex).1, (hth.hN1_signs hex).2, hN1_root⟩ hex.hN1_tail
        ⟨(hth.hN3_signs hex).1, (hth.hN3_signs hex).2, hN3_root⟩ (hth.hN3_tail hex))
      hnorand hx0 hsrc

/-! ## 4. The stage-1 headline in two-point form -/

/-- `N7bT.genHeadline_orbit` at the thresholds (Proposition 8 `nprop:alleq`): N7(b) as one fact per
`ρ` (`N7bT.OrbitAt`). -/
theorem genHeadline_orbit_thr (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hthr : ThresholdsAt) (horb : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → N7bT.OrbitAt ρ)
    (hsrc : N7bT.HN7bSource) : F234.Prop12Conclusion :=
  genHeadline_thr hex hth hf234 hthr (fun ρ hρ hI hδ => (horb ρ hρ hI).norand hρ hδ)
    (fun ρ hρ hI hδ => (horb ρ hρ hI).x0 hδ) hsrc

/-- No junction candidate in the weak form `D ≠ 0` on `[0, p*_S]` (`N7b.no_rand_of_noZero`; the
form of `hN7b_nocand`) gives `OrbitAt`. -/
theorem orbitAt_ne {ρ : ℝ} (hρ : 0 < ρ) (h : ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0) :
    N7bT.OrbitAt ρ :=
  Or.inr ⟨h _ ⟨(pStarS_pos hρ).le, le_rfl⟩, fun _ _ _ _ _ _ hP hrand hstop =>
    N7b.no_rand_of_noZero oneDimStableManifoldStatement hρ h hP hrand hstop⟩

/-- **`N7bT.prop12_of_sets` at the thresholds** (Proposition 8 `nprop:alleq`):
N7(b) certificates on free ρ-ranges with a cover of `(0.1706, ∞)`. The no-candidate input
is weakened to `D ≠ 0` (the form of `hN7b_nocand`). -/
theorem prop12_of_sets_thr (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hthr : ThresholdsAt) (Scone Svc Sst Srx Snc Ssrc SsrcW : Set ℝ)
    (hcone : ∀ ρ ∈ Scone, 0 < ρ → N7b.ConeCert ρ)
    (hvc : ∀ ρ ∈ Svc, 0 < ρ → N7bT.VConeCertReg ρ) (hV2 : N7bT.NoRandVConeRegStatement)
    (hst : ∀ ρ ∈ Sst, N7b.StripCert3 ρ) (hrx : ∀ ρ ∈ Srx, N7b.RhoXCert ρ)
    (hnc : ∀ ρ ∈ Snc, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hcover : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Scone ∨ ρ ∈ Svc ∨ ρ ∈ Sst ∨ ρ ∈ Srx ∨ ρ ∈ Snc)
    (hsrc : ∀ ρ ∈ Ssrc, 0 < ρ → N7bT.SourceAt ρ)
    (hsrcW : ∀ ρ ∈ SsrcW, ΔI ρ ≤ 0 → N7bT.SourceAt ρ)
    (hcoverS : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Ssrc ∨ ρ ∈ SsrcW) : F234.Prop12Conclusion := by
  have hgt := fun ρ (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) =>
    N7bT.gt_of_deltaI_nonpos (hth.hN3_signs hex).1 hρ hI
  refine genHeadline_orbit_thr hex hth hf234 hthr (fun ρ hρ hI => ?_) (fun ρ hρ hI => ?_)
  · rcases hcover ρ (hgt ρ hρ hI) with h | h | h | h | h
    · exact N7bT.orbitAt_cone hρ hI (hcone ρ h hρ)
    · exact N7bT.orbitAt_vcone hV2 hρ (hvc ρ h hρ)
    · exact N7bT.orbitAt_strip3 hρ (hst ρ h)
    · exact Or.inl (hrx ρ h)
    · exact orbitAt_ne hρ (hnc ρ h hρ)
  · rcases hcoverS ρ (hgt ρ hρ hI) with h | h
    · exact hsrc ρ h hρ
    · exact hsrcW ρ h hI

set_option linter.unusedVariables false in
/-- **The stage-1 headline with the root boxes in two-point form** (twin of `N7bT.Stage1Headline`;
Proposition 8 `nprop:alleq`): `N7bT.Stage1Headline` with `hN1_root`, `hN3_root` replaced by
`hN1_pair : HN1Pair`, `hN3_pair : HN3Pair`; every other binder verbatim (`hT : N7bTubeCert` and
the three small ODE windows of N7(b) stage 1). -/
def Stage1Headline : Prop :=
  ∀ (hex : Tube.Data_exclusive.Certificate) (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate) (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (hT : N7bT.N7bTubeCert)
    (hN7b_stripW : ∀ ρ ∈ Icc (43 / 50 : ℝ) (23 / 25) ∪ Icc (36 / 25) (145477 / 100000) ∪
      Icc (232769 / 160000) (291 / 200), N7b.StripCert3 ρ)
    (hN7b_rhox : N7bT.HN7bRhoX)
    (hN7b_sourceW : ∀ ρ ∈ Icc (179 / 200 : ℝ) (91 / 100), ΔI ρ ≤ 0 → N7bT.SourceAt ρ),
    F234.Prop12Conclusion

/-- **The stage-1 headline, two-point form** (`Stage1Headline`; Proposition 8 `nprop:alleq`):
`N7bT.stage1Headline_of_pieces` with the six proved pieces (`N7bT.rhoSq`
is used inside V1 and N), through `prop12_of_sets_thr` and the thresholds `thresholds_of_certs`. -/
theorem stage1Headline : Stage1Headline := by
  intro hex hth hf234 hN1 hN3 hT hN7b_stripW hN7b_rhox hN7b_sourceW
  refine prop12_of_sets_thr hex hth hf234 (thresholds_of_certs hex hth hN1 hN3) _ _ _ _ _ _ _
    (fun ρ h hρ => ?_) (fun ρ h hρ => ?_) N7bT.noRandVConeReg hN7b_stripW hN7b_rhox
    (fun ρ h hρ => ?_) N7bT.stage1_cover (fun ρ h hρ => ?_) hN7b_sourceW N7bT.source_cover
  · obtain ⟨K, TS, TA, m, lo, hi, hρK, hK⟩ := hT.cone ρ h
    exact N7bT.conePiece K TS TA m lo hi hK ρ hρK hρ
  · obtain ⟨K, TS, TA, pv, m, lo, hi, sg, hρK, hK⟩ := hT.vcone ρ h
    exact N7bT.vconePiece K TS TA pv m lo hi sg hK ρ hρK hρ
  · obtain ⟨K, TS, TA, hρK, hK⟩ := hT.nocand ρ h
    exact fun p hp => (N7bT.noCandPiece K TS TA hK ρ hρK hρ p hp).ne'
  · obtain ⟨K, TA, hρK, hK⟩ := hT.source ρ h
    exact N7bT.sourcePiece K TA hK ρ hρK hρ

/-! ## 5. The twin of `Unconditional.prop_alleq_F234_data'` -/

/-- **Proposition 8 (`nprop:alleq`), stage 2 of F2–F4, root boxes in two-point form**: the twin of
`Unconditional.prop_alleq_F234_data'` (`MainTheoremF234.lean`) with `hN1_root`, `hN3_root`
replaced by `hN1_pair : HN1Pair`, `hN3_pair : HN3Pair`; the three box certificates `hex`, `hth`,
`hf234` and the five N7(b) certificates verbatim. Proof: the N7(b) certificates give
`N7bT.OrbitAt` on the cover `[0.1706, 0.1827] ∪ [0.181465, 1.45477] ∪ [1.45476, 1.45481] ∪
[1.45480625, 1.46] ∪ [1.46, ∞)` of `{Δ_I ≤ 0} ⊆ (0.1706, ∞)` (the case split of
`MainTheorem.prop_alleq_SM'_N4z`), `hN7b_source` is `N7bT.HN7bSource`, and
`genHeadline_orbit_thr` with `thresholds_of_certs`. -/
theorem prop_alleq_F234_data' (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1) :
    F234.Prop12Conclusion := by
  refine genHeadline_orbit_thr hex hth hf234 (thresholds_of_certs hex hth hN1_pair hN3_pair)
    (fun ρ hρ hI => ?_) hN7b_source
  have h0 := N7bT.gt_of_deltaI_nonpos (hth.hN3_signs hex).1 hρ hI
  rcases le_or_gt ρ (1827 / 10000) with h1 | h1
  · exact N7bT.orbitAt_cone hρ hI (hN7b_cone ρ ⟨h0.le, h1⟩)
  rcases le_or_gt ρ (145477 / 100000) with h2 | h2
  · exact N7bT.orbitAt_strip3 hρ (hN7b_strip ρ (mem_union_left _ ⟨by linarith, h2⟩))
  rcases le_or_gt ρ (145481 / 100000) with h3 | h3
  · exact Or.inl (hN7b_rhox ρ ⟨by linarith, h3⟩)
  rcases le_or_gt ρ (73 / 50) with h4 | h4
  · exact N7bT.orbitAt_strip3 hρ (hN7b_strip ρ (mem_union_right _ ⟨by linarith, h4⟩))
  rcases le_or_gt ρ 6 with h5 | h5
  · exact orbitAt_ne hρ (hN7b_nocand ρ (mem_union_left _ ⟨h4.le, h5⟩))
  · exact orbitAt_ne hρ (hN7b_nocand ρ (mem_union_right _ (mem_Ici.2 h5.le)))

end RevealingRR.RootBox
