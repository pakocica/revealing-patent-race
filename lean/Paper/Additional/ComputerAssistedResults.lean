import RevealingRR.MainTheoremInLean
import RevealingRR.ModelMain
import RevealingRR.SMProof
import Paper.Essential

/-!
# The computer-assisted results in full

The paper marks Propositions 8 and 12 and Lemmas F.1 and F.3 as computer-assisted. In the paper
they are derived from the steps (C1) to (C6) of Supplementary Appendix SF, which are in
`Paper/Essential.lean` together with Lemma F.3. This file states Propositions 8 and 12 and Lemma
F.1 in full and proves each of them completely in Lean.

These theorems are not needed for the paper's argument beyond the steps: the paper derives them
from (C1) to (C6) and Lemma F.3 by the written proofs in Appendix F and Supplementary Appendix SF.
They are here so that a reader can see each result itself stated and proved in Lean.
-/

set_option linter.style.longLine false

namespace Paper

open RevealingRR RevealingRR.MainTheorem

/-- **Proposition 8** (Section 7). Computer-assisted in the paper: derived there from the steps (C1) to (C6); also proved in full in Lean.

Label: `nprop:alleq`.
Statement: The patent race with optional revelation admits a unique symmetric Markov perfect Bayesian equilibrium. Its type depends on the research difficulty ρ = a r / v: no revelation for ρ in (0, ρ_N], mixed revelation for ρ in (ρ_N, ρ_I), instant revelation for ρ ≥ ρ_I, where ρ_N ≈ 0.1113 and ρ_I ≈ 0.1706. The mixed-revelation equilibrium involves randomization over revelation only until some time T > 0, followed by no revelation from T onwards.
In Lean: Three parts. (1) For all a, v, r > 0, the whole game with optional revelation and the subgame after a revelation (`Model.IsFullGameMPBE`): an equilibrium exists; any two equilibria have the same belief path, revelation hazard and values at every date, and the same values after a revelation at every belief; and with thresholds ρ_N in (0.1113, 0.1114), ρ_I in (0.1706, 0.1707): for ρ ≤ ρ_N the hazard is 0 at every date, for ρ_N < ρ < ρ_I it is positive at some date, and for ρ ≥ ρ_I the belief stays at 0 and the firms reveal at once (G = E0 at belief 0). (2) The last sentence, at a = v = 1 for equilibrium paths (`IsEqPath`): every path that randomizes has T = `Revelation.revEnd` of its hazard positive and the hazard 0 from T on. (3) The link from equilibria of the game to these paths (`Model.Main.revNec`): every equilibrium before a revelation, with the subgame values of Section 6, is an equilibrium path or the instant-revelation equilibrium. Uniqueness is within strategies with G piecewise continuous and E0 - G Lipschitz at belief 0 (Section 7.3). Part (2) for other a, v needs the change of units `Model.Scale.isRevGameMPBE_scale` in addition; no theorem states it. The thresholds in (1) are not formally identified with those of (C1); they lie in the same intervals of width 0.0001. A version with atoms of revelation in both stages is `Model.gameProp12GeneralAtom2_inLean`. In the older modules this result is called Proposition 12, its number in the first submitted version.
Proof in the paper: Appendix F.5, from Propositions 9 to 12 and Lemmas F.1 to F.3; the steps (C1) to (C6) of Supplementary Appendix SF are established by computation.
Proof in Lean: `Model.gameProp12General_inLean`, `Unconditional.prop_alleq_inLean`, `Model.Main.revNec`.
-/
theorem proposition_8 :
    (∃ ρN ∈ Set.Ioo (1113 / 10000 : ℝ) (1114 / 10000),
      ∃ ρI ∈ Set.Ioo (1706 / 10000 : ℝ) (1707 / 10000),
        ∀ (a v r : ℝ),
          0 < a →
            0 < v →
              0 < r →
                (∃ (e11 : ℝ) (τ : Model.PostRevStrategy) (post : ℝ → Model.PostPath) (σ : Model.RevStrategy)
                    (p : ℝ → ℝ) (v0 : ℝ → ℝ) (v1 : ℝ → ℝ), Model.IsFullGameMPBE a v r e11 τ post σ p v0 v1) ∧
                  (∀ (e11 e11' : ℝ) (τ τ' : Model.PostRevStrategy) (post post' : ℝ → Model.PostPath)
                      (σ σ' : Model.RevStrategy) (p v0 v1 p' v0' v1' : ℝ → ℝ),
                      Model.IsFullGameMPBE a v r e11 τ post σ p v0 v1 →
                        Model.IsFullGameMPBE a v r e11' τ' post' σ' p' v0' v1' →
                          e11 = e11' ∧
                            (∀ (t : ℝ), 0 ≤ t → p t = p' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) ∧
                              ∀ (ph : ℝ),
                                0 ≤ ph →
                                  ph < 1 →
                                    (post ph).v1A 0 = (post' ph).v1A 0 ∧
                                      (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
                    ∀ (e11 : ℝ) (τ : Model.PostRevStrategy) (post : ℝ → Model.PostPath) (σ : Model.RevStrategy)
                      (p v0 v1 : ℝ → ℝ),
                      Model.IsFullGameMPBE a v r e11 τ post σ p v0 v1 →
                        (a * r / v ≤ ρN → ∀ (t : ℝ), 0 ≤ t → σ.G (p t) = 0) ∧
                          (ρN < a * r / v → a * r / v < ρI → ∃ (t : ℝ), 0 ≤ t ∧ 0 < σ.G (p t)) ∧
                            (ρI ≤ a * r / v → (∀ (t : ℝ), 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)) ∧
    (∀ ρ : ℝ, 0 < ρ → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → Randomizes p G →
      0 < Revelation.revEnd (fun t => G (p t)) ∧
        ∀ t : ℝ, Revelation.revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
    (∀ (ρ : ℝ) (σ : Model.RevStrategy) (p v0 v1 : ℝ → ℝ),
      0 < ρ →
        Model.SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) →
          Model.IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1 →
            IsEqPath ρ p σ.E0 σ.E1 σ.G v0 v1 ∨
              (∀ (t : ℝ), 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0 ∧ IsIREq ρ (σ.E0 0) (v0 0)) := by
  refine ⟨Model.gameProp12General_inLean, ?_, Model.Main.revNec⟩
  intro ρ hρ p E0 E1 G v0 v1 hP hR
  obtain ⟨ρN, -, ρI, -, -, -, hall⟩ := Unconditional.prop_alleq_inLean
  obtain ⟨-, -, -, hpath, -⟩ := hall ρ hρ
  obtain ⟨hlow, hmid, hhigh⟩ := hpath p E0 E1 G v0 v1 hP
  have h1 : ρN < ρ := by
    by_contra hle
    obtain ⟨t, ht, hpos⟩ := hR
    have := (hlow (not_lt.mp hle) t ht).1
    linarith
  have h2 : ρ < ρI := by
    by_contra hle
    exact hhigh (not_lt.mp hle)
  obtain ⟨-, hT0, -, -, hzero, -⟩ := hmid h1 h2
  exact ⟨hT0, hzero⟩

/-- **Proposition 12** (Section 7.3). Computer-assisted in the paper: derived there from the steps (C1) to (C6); also proved in full in Lean.

Label: `prop:charmix`.
Statement: Any symmetric equilibrium that involves randomization consists of a mixing phase and a no-revelation phase: there is a finite deadline T > 0 such that (i) V1A(p_T) = V1S(p_T) and p_T < p*_S; (ii) for t in [0, T) the firms randomize at a positive, decreasing hazard rate g_t that keeps a successful firm indifferent, given by formula (21); (iii) for t ≥ T the firms never reveal, and play coincides with the symmetric private-information race.
In Lean: At a = v = 1, r = ρ > 0, for equilibrium paths (`IsEqPath`), with thresholds ρ_N, ρ_I characterized by the sign changes of D(0) and ΔI (as in (C1)). For every path that randomizes (`Randomizes`): ρ_N < ρ < ρ_I, and with T = `Revelation.revEnd` of the hazard: (i) T > 0, V1A(p_T) = V1S(p_T), and 0 < p_T < p*_BA, which is stronger than the paper's p_T < p*_S because p*_BA < p*_S (Proposition 7); (ii) on [0, T) the hazard is positive, equals G_M(p_t) (formula (21), `GM`) at the value v0_t, and is strictly decreasing; (iii) the hazard is 0 from T on, and the path after T solves Problem 1 of Section 5 from the belief p_T (`Symmetric.Prob1Sol`), that is, it is the symmetric private-information race. The paper's "e1_t = E1A(p_t)" in (ii) is not restated. The link to the game is `Model.Main.revNec` (Proposition 8); other a, v need the change of units `Model.Scale.isRevGameMPBE_scale`. In the older modules this result is called Proposition 11, its number in the first submitted version.
Proof in the paper: Appendix F.4, from Lemmas F.1 to F.3; the steps (C1) to (C6) of Supplementary Appendix SF are established by computation.
Proof in Lean: `Unconditional.prop_alleq_inLean`, `Unconditional.prop11ii_inLean`, `MainTheorem.IsEqPath.tail`.
-/
theorem proposition_12 :
    ∃ ρN ∈ Set.Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Set.Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ : ℝ, 0 < ρ → (D ρ 0 < 0 ↔ ρ < ρN) ∧ (D ρ 0 = 0 ↔ ρ = ρN) ∧ (0 < D ρ 0 ↔ ρN < ρ)) ∧
      (∀ ρ : ℝ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → Randomizes p G →
        ∀ T : ℝ, T = Revelation.revEnd (fun t => G (p t)) →
          ρN < ρ ∧ ρ < ρI ∧
          -- (i)
          0 < T ∧ V1A ρ (p T) = V1S ρ (p T) ∧ p T ∈ Set.Ioo 0 (pStarA ρ) ∧
          -- (ii)
          (∀ t ∈ Set.Ico 0 T, 0 < G (p t) ∧ G (p t) = GM ρ (p t) (v0 t)) ∧
          StrictAntiOn (fun t => G (p t)) (Set.Ico 0 T) ∧
          -- (iii)
          (∀ t : ℝ, T ≤ t → G (p t) = 0) ∧
          Symmetric.Prob1Sol ρ (p T) (fun s => 1 - v1 (T + s)) (fun s => v1 (T + s) - v0 (T + s))
            (fun s => p (T + s)) := by
  obtain ⟨ρN, hN, ρI, hI, hΔN, hΔI, hall⟩ := Unconditional.prop_alleq_inLean
  obtain ⟨ρN', -, ρI', -, hΔN', hΔI', hmix⟩ := Unconditional.prop11ii_inLean
  have hρN : 0 < ρN := lt_trans (by norm_num) hN.1
  have hρI : 0 < ρI := lt_trans (by norm_num) hI.1
  have eN : ρN' = ρN := ((hΔN' ρN hρN).2.1.mp ((hΔN ρN hρN).2.1.mpr rfl)).symm
  have eI : ρI' = ρI := ((hΔI' ρI hρI).2.1.mp ((hΔI ρI hρI).2.1.mpr rfl)).symm
  subst eN eI
  refine ⟨ρN', hN, ρI', hI, hΔN, hΔI, ?_⟩
  intro ρ hρ p E0 E1 G v0 v1 hP hR T hT
  obtain ⟨-, -, -, hpath, -⟩ := hall ρ hρ
  obtain ⟨hlow, hmid, hhigh⟩ := hpath p E0 E1 G v0 v1 hP
  have h1 : ρN' < ρ := by
    by_contra hle
    obtain ⟨t, ht, hpos⟩ := hR
    have := (hlow (not_lt.mp hle) t ht).1
    linarith
  have h2 : ρ < ρI' := by
    by_contra hle
    exact hhigh (not_lt.mp hle)
  obtain ⟨-, hT0, hTp, hD, hzero, hGM⟩ := hmid h1 h2
  obtain ⟨-, -, hposm, hanti, -⟩ := hmix ρ ⟨h1, h2⟩ p E0 E1 G v0 v1 hP
  subst hT
  refine ⟨h1, h2, hT0, ?_, hTp, fun t ht => ⟨hposm t ht, hGM t ht fun s hs =>
    hposm s ⟨le_trans ht.1 hs.1, hs.2⟩⟩, hanti, hzero, MainTheorem.IsEqPath.tail hP hT0.le hzero⟩
  have := hD
  simp only [D] at this
  linarith

/-- **Lemma F.1** (Appendix F.2). Computer-assisted in the paper: derived there from the steps (C1) to (C6); also proved in full in Lean.

Label: `nlem:singleCrossing`.
Statement: There are thresholds ρ_N ≈ 0.1113 and ρ_I ≈ 0.1706, with ρ_N < ρ_I, such that condition (13) holds if and only if ρ ≥ ρ_I, and: (i) if ρ ≤ ρ_N, then D(0) ≤ 0 and D(p) < 0 for all p in (0, p*_S]; (ii) if ρ > ρ_N, then D(0) > 0; if in addition ρ < ρ_I, there is a unique p̄_M in (0, p*_S) with D(p̄_M) = 0, D > 0 below it and D < 0 on (p̄_M, p*_S].
In Lean: At a = v = 1 and every ρ > 0, with ρ_N in (0.1113, 0.1114), ρ_I in (0.1706, 0.1707) and the sign changes of D(0) and ΔI as in (C1): (13), that is ΔI ≤ 0, holds if and only if ρ ≥ ρ_I; (i) for ρ ≤ ρ_N, D(0) ≤ 0 and D(p) < 0 for all p in (0, p*_S]; (ii) for ρ > ρ_N, D(0) > 0, and for ρ_N < ρ < ρ_I there is a unique p̄ in (0, p*_S) with D(p̄) = 0, D(p) > 0 for p in [0, p̄) and D(p) < 0 for p in (p̄, p*_S]. This is the paper's statement; the belief p̄ is the paper's p̄_M.
Proof in the paper: Supplementary Appendix SF: from (C1) and (C2) by the continuity of D and the intermediate value theorem.
Proof in Lean: `Unconditional.prop_alleq_inLean` (thresholds and the unique zero), `Paper.C2`, `MainTheorem.D_shape` (with the regularity theorems `Regularity.hRegS_of_SM`, `Regularity.hRegA_of_SM`, `Regularity.hRegC_of_SM` and `oneDimStableManifoldStatement`), and the intermediate value theorem (`intermediate_value_Ioo'`) for the signs on either side of the zero.
-/
theorem lemma_F_1 :
    ∃ ρN ∈ Set.Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Set.Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      ρN < ρI ∧
      (∀ ρ : ℝ, 0 < ρ → (D ρ 0 < 0 ↔ ρ < ρN) ∧ (D ρ 0 = 0 ↔ ρ = ρN) ∧ (0 < D ρ 0 ↔ ρN < ρ)) ∧
      (∀ ρ : ℝ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ : ℝ, 0 < ρ →
        (ΔI ρ ≤ 0 ↔ ρI ≤ ρ) ∧
        -- (i)
        (ρ ≤ ρN → D ρ 0 ≤ 0 ∧ ∀ p ∈ Set.Ioc 0 (pStarS ρ), D ρ p < 0) ∧
        -- (ii)
        (ρN < ρ → 0 < D ρ 0) ∧
        (ρN < ρ → ρ < ρI → ∃! pb : ℝ, pb ∈ Set.Ioo 0 (pStarS ρ) ∧ D ρ pb = 0 ∧
          (∀ p ∈ Set.Ico 0 pb, 0 < D ρ p) ∧ ∀ p ∈ Set.Ioc pb (pStarS ρ), D ρ p < 0) := by
  obtain ⟨ρN, hN, ρI, hI, hΔN, hΔI, hall⟩ := Unconditional.prop_alleq_inLean
  obtain ⟨hC2, -⟩ := C2
  have hSM := oneDimStableManifoldStatement
  refine ⟨ρN, hN, ρI, hI, by linarith [hN.2, hI.1], hΔN, hΔI, fun ρ hρ => ?_⟩
  obtain ⟨-, -, -, -, hex⟩ := hall ρ hρ
  obtain ⟨a1, b1, c1⟩ := hΔI ρ hρ
  obtain ⟨a2, b2, c2⟩ := hΔN ρ hρ
  have hAS := pStarA_lt_pStarS hρ
  have hA0 := pStarA_pos hρ
  -- (C2) on its range, which contains every ρ < ρ_I
  have hN2 : ρ ≤ 1707 / 10000 → (∀ p ∈ Set.Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Set.Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0 := fun h =>
    ⟨(hC2 ρ ⟨hρ, h⟩).1, fun p hp hD => ((hC2 ρ ⟨hρ, h⟩).2 p hp hD).1⟩
  have hshape := fun h => D_shape hρ (hN2 h).1 (hN2 h).2 (Regularity.hRegS_of_SM hSM ρ hρ)
    (Regularity.hRegA_of_SM hSM ρ hρ) (Regularity.hRegC_of_SM hSM ρ hρ)
  -- continuity of D on [0, p*_BA]
  have hcont : ContinuousOn (D ρ) (Set.Icc 0 (pStarA ρ)) := by
    have h1 : ContinuousOn (E1A ρ) (Set.Icc 0 (pStarA ρ)) :=
      (Regularity.hRegC_of_SM hSM ρ hρ).mono (Set.Icc_subset_Icc le_rfl hAS.le)
    have h2 : ContinuousOn (E1S ρ) (Set.Icc 0 (pStarA ρ)) := fun x hx =>
      ((Regularity.hRegS_of_SM hSM ρ hρ x ⟨hx.1, hx.2.trans_lt hAS⟩).continuousWithinAt).mono
        (fun y hy => Set.mem_Ici.2 hy.1)
    have hDf : D ρ = fun p => E1S ρ p - E1A ρ p := by funext q; simp only [D, V1A, V1S]; ring
    rw [hDf]; exact h2.sub h1
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun h => ?_, fun h => c2.mpr h, fun h1 h2 => ?_⟩
  · by_contra h'
    have := a1.mpr (not_le.mp h')
    linarith
  · rcases h.lt_or_eq with h | h
    · exact (c1.mpr h).le
    · exact (b1.mpr h.symm).le
  · -- (i)
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hN.2]
    have h0 : D ρ 0 ≤ 0 := by
      rcases h.lt_or_eq with h | h
      · exact (a2.mpr h).le
      · exact (b2.mpr h).le
    refine ⟨h0, fun p hp => ?_⟩
    rcases hp.2.lt_or_eq with hlt | heq
    · exact ((hshape hsmall).1 h0).2 p ⟨hp.1, hlt⟩
    · exact (hN2 hsmall).1 p ⟨heq ▸ hAS.le, hp.2⟩
  · -- (ii)
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hI.2]
    have hD0 : 0 < D ρ 0 := c2.mpr h1
    obtain ⟨⟨pb, ⟨hpb, hDpb⟩, huniq⟩, -⟩ := hex h1 h2
    have hpbA : pb < pStarA ρ := by
      by_contra h
      linarith [(hN2 hsmall).1 pb ⟨not_lt.mp h, hpb.2.le⟩]
    refine ⟨pb, ⟨hpb, hDpb, fun p hp => ?_, fun p hp => ?_⟩, fun q hq => huniq q ⟨hq.1, hq.2.1⟩⟩
    · by_contra hle
      push Not at hle
      have hp0 : 0 < p := by
        rcases hp.1.lt_or_eq with h | h
        · exact h
        · rw [← h] at hle; linarith
      have hlt : D ρ p < 0 := by
        rcases hle.lt_or_eq with h | h
        · exact h
        · exact absurd (huniq p ⟨⟨hp0, hp.2.trans hpb.2⟩, h⟩) hp.2.ne
      obtain ⟨q, hq, hDq⟩ := intermediate_value_Ioo' hp.1 (hcont.mono
        (Set.Icc_subset_Icc le_rfl (hp.2.trans hpbA).le)) ⟨hlt, hD0⟩
      have := huniq q ⟨⟨hq.1, hq.2.trans (hp.2.trans hpb.2)⟩, hDq⟩
      linarith [hq.2, hp.2]
    · rcases le_or_gt (pStarA ρ) p with hpA | hpA
      · exact (hN2 hsmall).1 p ⟨hpA, hp.2⟩
      by_contra hge
      push Not at hge
      have hp0 : 0 < p := hpb.1.trans hp.1
      have hpos : 0 < D ρ p := by
        rcases hge.lt_or_eq with h | h
        · exact h
        · exact absurd (huniq p ⟨⟨hp0, hpA.trans hAS⟩, h.symm⟩) hp.1.ne'
      obtain ⟨q, hq, hDq⟩ := intermediate_value_Ioo' hpA.le (hcont.mono
        (Set.Icc_subset_Icc hp0.le le_rfl)) ⟨(hN2 hsmall).1 _ ⟨le_rfl, hAS.le⟩, hpos⟩
      have := huniq q ⟨⟨hp0.trans hq.1, hq.2.trans hAS⟩, hDq⟩
      linarith [hq.1, hp.1]

end Paper
