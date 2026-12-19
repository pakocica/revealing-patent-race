import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds
import RevealingRR.CertCheckF234
import RevealingRR.CertCheckOrbitFull
import RevealingRR.CertCheckSrcncFull
import RevealingRR.CertCheckStage2Full
import RevealingRR.CertCheckRhox
import RevealingRR.CertCheckRootbox
import RevealingRR.CertCheckN6
import RevealingRR.MainTheoremPoly
import RevealingRR.N6DataCert
import RevealingRR.MainTheoremF234
import RevealingRR.MainTheoremN7a
import RevealingRR.N7aPoint
import RevealingRR.N6Wiring
import RevealingRR.N6Hazard
import RevealingRR.MainTheoremN7bTube2
import RevealingRR.N7bTubeDataStage2
import RevealingRR.N7bTubeDataRhoX
import RevealingRR.N7bTubeVCone
import RevealingRR.N7bVConeT
import RevealingRR.N7bTubeCone
import RevealingRR.N7bTubeSource
import RevealingRR.N7bCone
import RevealingRR.N7bRhoX
import RevealingRR.D4ii
import RevealingRR.SMProof

/-!
# What the paper relies on: the computer-assisted steps (C1) to (C6) and Lemma F.3

The paper's argument depends on the computer at one place only: Supplementary Appendix SF lists six
groups of inequalities, (C1) to (C6), between value functions that have no closed form. Lemmas F.1
and F.3, and through them Propositions 8 and 12, rest on them. The paper also relies on Lean for
the derivation of parts (ii) to (iv) of Lemma F.3 from (C1) to (C6): "The barrier arguments that
derive parts (ii)--(iv) from (C1)--(C6) are part of the proof verified in Lean and are not
reproduced here."

This file states each step as the supplement states it, in terms of the paper's objects as far as
the Lean definitions allow, and then Lemma F.3. Each docstring says where the Lean statement
differs from the paper's wording.

Conventions. Lean works at a = v = 1 with r = ρ (the change of units of Lemma A.3); every claim
below is a sign and does not depend on the units. The paper's objects and their Lean names (all in
namespace `RevealingRR.MainTheorem` unless stated):
* efforts as functions of the belief: `E1S`, `E0S` (Section 5), `E1A`, `E1B`, `E0B` (Section 6);
  values `V1S = 1 - E1S`, `V0S`, `V1A = 1 - E1A`, `V1B = 1 - E1B`, `V0B`;
* the critical-point beliefs p*_S = `pStarS`, p*_BA = `pStarA`, and `critA` (the critical point of
  Section 6, first entry e1A*);
* the gain from revealing D(p) = V1A(p) - V1S(p) = `D`; D(0) = `ΔN`; its derivative on the lower
  branch is `slopeS - slopeA` (`slopeS`, `slopeA` are the derivatives of E1S, E1A, written through
  the right-hand sides of the differential equations);
* the left-hand side of condition (13) = `ΔI`, so (13) holds if and only if `ΔI ≤ 0`;
* V̄(p) = V1A(p) + (1 - p) V1A'(p) = `VBar`; G_M = `GM`; E0M - p E1A - G_M = `slackM`;
  the differential equation (36) for V0M = `mixRHS`; Φ = `PhiA`;
* T = `Revelation.revEnd` of the hazard; a symmetric equilibrium path other than instant revelation
  = `IsEqPath`; "randomizes" = `Randomizes` (the hazard is positive at some date).
-/

set_option linter.style.longLine false

namespace Paper

open RevealingRR RevealingRR.MainTheorem

/-- The thresholds of (C1), from the kernel-checked certificates (the term of
`Unconditional.thresholds_inLean`). -/
private theorem thresholds : RootBox.ThresholdsAt :=
  RootBox.thresholds_of_certs CertInLean.dataExclusive CertInLean.dataThresholds
    (RootBox.Data_rootbox.hN1Pair CertInLean.dataRootbox)
    (RootBox.Data_rootbox.hN3Pair CertInLean.dataRootbox)

/-- The certified inequalities behind (C2) to (C5) on their ranges, from the kernel-checked polynomial certificates (the term of `Unconditional.hN2_inLean`). -/
private theorem f234_all :
    F234.HN2 ∧ F234.HN7J2 ∧ N7a.N2PCert ∧ N7a.EtaCert ∧ F234.HN5 ∧ F234.HN5low ∧ F234.HN5hi ∧
      F234.HN4w :=
  F234.f234 (F234.dataToCert _ _ _ _ _ CertInLean.dataExclusive CertInLean.dataThresholds
    CertInLean.dataF234) (CertInLean.dataThresholds.hN3_signs CertInLean.dataExclusive).1

/-- **Step (C1)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: Thresholds. D(0) < 0 for 0 < ρ ≤ 0.1113 and D(0) > 0 for ρ ≥ 0.1114. The left-hand side of (13) is positive for 0 < ρ ≤ 0.1706 and negative for ρ ≥ 0.1707. Each changes sign exactly once in between, at ρ_N and at ρ_I.
In Lean: Exactly the step. D(0) is `D ρ 0`; the left-hand side of (13) is `ΔI ρ` (condition (13) evaluated at a = v = 1 with the subgame values at belief 0 and the effort e0_I). "Changes sign exactly once" is stated as: there is ρ_N in (0.1113, 0.1114) with D(0) < 0, = 0, > 0 exactly for ρ < ρ_N, = ρ_N, > ρ_N, and the same for ΔI and ρ_I in (0.1706, 0.1707).
Used in the paper: Lemma F.1 (the thresholds and condition (13)), hence Propositions 8, 10, 11 and 12.
Proof in Lean: `RootBox.thresholds_of_certs` with the certificates `CertInLean.dataExclusive`, `CertInLean.dataThresholds`, `CertInLean.dataRootbox` (the same term as `Unconditional.thresholds_inLean`).
-/
theorem C1 :
    (∀ ρ ∈ Set.Ioc (0 : ℝ) (1113 / 10000), D ρ 0 < 0) ∧
    (∀ ρ ∈ Set.Ici (1114 / 10000 : ℝ), 0 < D ρ 0) ∧
    (∀ ρ ∈ Set.Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
    (∀ ρ ∈ Set.Ici (1707 / 10000 : ℝ), ΔI ρ < 0) ∧
    (∃ ρN ∈ Set.Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∀ ρ : ℝ, 0 < ρ →
      (D ρ 0 < 0 ↔ ρ < ρN) ∧ (D ρ 0 = 0 ↔ ρ = ρN) ∧ (0 < D ρ 0 ↔ ρN < ρ)) ∧
    (∃ ρI ∈ Set.Ioo (1706 / 10000 : ℝ) (1707 / 10000), ∀ ρ : ℝ, 0 < ρ →
      (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) := by
  obtain ⟨⟨ρN, hN, hΔN⟩, ⟨ρI, hI, hΔI⟩⟩ := thresholds
  refine ⟨fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_, ⟨ρN, hN, hΔN⟩,
    ⟨ρI, hI, hΔI⟩⟩
  · exact (hΔN ρ hρ.1).1.mpr (lt_of_le_of_lt hρ.2 hN.1)
  · have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hρ)
    exact (hΔN ρ h0).2.2.mpr (lt_of_lt_of_le hN.2 hρ)
  · exact (hΔI ρ hρ.1).1.mpr (lt_of_le_of_lt hρ.2 hI.1)
  · have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hρ)
    exact (hΔI ρ h0).2.2.mpr (lt_of_lt_of_le hI.2 hρ)

/-- **Step (C2)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: The gain D from revealing. For 0 < ρ ≤ 0.1707: D < 0 on [p*_BA, p*_S], and at every zero p < p*_BA of D, D'(p) < 0 and V1B(p) > V1S(p) + (1 - p) V1S'(p). For ρ in [0.1113, 0.1707]: D < 0 on [1/8, p*_S].
In Lean: Exactly the step, with D'(p) written as `slopeS ρ p - slopeA ρ p` and V1S'(p) as `-slopeS ρ p` (the derivatives on the lower branch, expressed through the right-hand sides of the differential equations; `MainTheorem.D_hasDeriv` shows they are the derivatives).
Used in the paper: Lemma F.1 (with (C1), by the continuity of D and the intermediate value theorem); Lemma F.3 (ii) (p̄_M < 1/8, and two of the three inequalities at p̄_M).
Proof in Lean: `F234.f234` with the certificates `CertInLean.dataExclusive`, `CertInLean.dataThresholds`, `CertInLean.dataF234` (its parts `F234.HN2`, `F234.HN7J2`, `N7a.N2PCert`).
-/
theorem C2 :
    (∀ ρ ∈ Set.Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Set.Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Set.Ico 0 (pStarA ρ), D ρ p = 0 →
        slopeS ρ p - slopeA ρ p < 0 ∧ V1S ρ p + (1 - p) * (-slopeS ρ p) < V1B ρ p) ∧
    (∀ ρ ∈ Set.Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Set.Icc (1 / 8 : ℝ) (pStarS ρ),
      D ρ p < 0) := by
  obtain ⟨hN2, hJ2, hN2P, -⟩ := f234_all
  refine ⟨fun ρ hρ => ⟨(hN2 ρ hρ).1, fun p hp hD => ⟨(hN2 ρ hρ).2 p hp hD, ?_⟩⟩, hN2P⟩
  have := hJ2 ρ hρ p hp hD
  simp only [V1S, V1B]
  linarith

/-- **Step (C3)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: Strategic substitutes. For ρ in [0.1113, 0.1707] and p in [0, 1/8]: V1B(p) - V̄(p) > 0.
In Lean: Exactly the step (V̄ = `VBar`).
Used in the paper: Lemma F.3 (ii) (V1B - V̄ > 0 on [0, p̄_M], the inequalities at p̄_M, the barrier argument) and (iii); through them the hazard formula of Proposition 12.
Proof in Lean: `F234.f234` with the certificates `CertInLean.dataExclusive`, `CertInLean.dataThresholds`, `CertInLean.dataF234` (its part `F234.HN4w`).
-/
theorem C3 :
    ∀ ρ ∈ Set.Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Set.Icc (0 : ℝ) (1 / 8),
      VBar ρ p < V1B ρ p := by
  obtain ⟨-, -, -, -, -, -, -, hN4⟩ := f234_all
  intro ρ hρ p hp
  have := hN4 ρ hρ p hp
  simp only [VBar, V1A, V1B]
  linarith

/-- **Step (C4)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: No rest point. For 0 < ρ < ρ_I: Φ > 0 on (0, 19/20], an interval that contains (0, p†] because e1A* > 20/39.
In Lean: Two parts. The first is the step with "ρ < ρ_I" written as ΔI(ρ) > 0, which is the same by (C1). The second is e1A* > 20/39 for every ρ > 0 (`critA ρ` is the critical point of Section 6, its first entry e1A*), which is proved without computation.
Used in the paper: Lemma F.3 (i) (no rest point with positive limit hazard for ρ < ρ_I), (ii) and (iii) (the barrier argument and the decline of G_M).
Proof in Lean: `F234.f234` with the certificates `CertInLean.dataExclusive`, `CertInLean.dataThresholds`, `CertInLean.dataF234` (its parts `F234.HN5`, `F234.HN5low`, `F234.HN5hi`), `Paper.C1`, `D4ii.critA_e1A_gt`.
-/
theorem C4 :
    (∀ ρ : ℝ, 0 < ρ → 0 < ΔI ρ → ∀ p ∈ Set.Ioc (0 : ℝ) (19 / 20), 0 < PhiA ρ p) ∧
    ∀ ρ : ℝ, 0 < ρ → 20 / 39 < (critA ρ).1 := by
  obtain ⟨-, -, -, -, h5, h5lo, h5hi, -⟩ := f234_all
  obtain ⟨-, -, -, h4, -, -⟩ := C1
  refine ⟨fun ρ hρ hI p hp => ?_, fun ρ hρ => D4ii.critA_e1A_gt hρ⟩
  have hρ1 : ρ < 1707 / 10000 := by
    by_contra h
    exact absurd (h4 ρ (Set.mem_Ici.mpr (not_lt.mp h))) (not_lt.mpr hI.le)
  rcases lt_or_ge p (pStarS ρ) with hpS | hpS
  · rcases lt_or_ge ρ (1113 / 10000) with hlo | hlo
    · exact h5lo ρ ⟨hρ, hlo⟩ p ⟨hp.1, hpS⟩
    · exact h5 ρ ⟨hlo, hρ1.le⟩ hI p ⟨hp.1, hpS⟩
  · exact h5hi ρ ⟨hρ, hρ1.le⟩ p ⟨hpS, hp.2⟩

/-- **Step (C5)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: The path before T. For ρ in [0.1113, 0.1707] and p in [0, 1/8]: one inequality under which the solution of Lemma F.3 (ii) cannot reach the curve G_M = 0, and further inequalities under which it starts and stays on the side of an explicit curve where G_M decreases along it.
In Lean: The paper describes the inequalities in words; Lean states them as follows, all for ρ in [0.1113, 0.1707]. (1) The one inequality: `N7a.etaP ρ q > 0` for q in [0, 1/8]. `etaP` is the slope of V0M, from the differential equation (36), minus the slope of the curve on which G_M = 0, evaluated on that curve; it is positive, so going backward in the belief the solution cannot reach the curve. (2) The further inequalities "stays on the side": `N6.hzI ρ 3 p > 0` and `N6.hzII ρ 3 p > 0` for p in [0, 1/8] (conditions (i) and (ii) for the curve φ_3 = v0 on the curve G_M = 0 plus 3 Φ/(dv0-slope), with Φ cancelled), under which the region between the two curves is invariant and G_M decreases along the solution there. (3) "Starts": at a zero p̄ in [0, 1/8] of D at which `N7b.Zq ρ p̄ > 0` holds (the form of (C3) at p̄: V1B - V̄ > 0 there), 3 Φ(p̄) < E0M - p E1A - G_M at the value V0S(p̄), that is, the solution starts on the right side of φ_3. Parts (2) and (3) come from certificates on enclosing boxes through `N6.hazPiece` and `N6.j3Piece`.
Used in the paper: Lemma F.3 (ii) (the barrier argument, with (C3) and (C4)) and (iii) (the decline of G_M, with (C3) and (C4)); through them Proposition 12 (ii).
Proof in Lean: `F234.f234` (its part `N7a.EtaCert`), `N6.n6Cert_of_data` with `N6.Data_n6.toN6Data CertInLean.dataN6`, `N6.hazPiece`, `N6.j3Piece`.
-/
theorem C5 :
    (∀ ρ ∈ Set.Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ q ∈ Set.Icc (0 : ℝ) (1 / 8),
      0 < N7a.etaP ρ q) ∧
    (∀ ρ ∈ Set.Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Set.Icc (0 : ℝ) (1 / 8),
      0 < N6.hzI ρ 3 p ∧ 0 < N6.hzII ρ 3 p) ∧
    (∀ ρ ∈ Set.Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Set.Icc (0 : ℝ) (1 / 8),
      D ρ pb = 0 → 0 < N7b.Zq ρ pb → 3 * PhiA ρ pb < slackM ρ pb (V0S ρ pb)) := by
  obtain ⟨-, -, -, hEta, -⟩ := f234_all
  have hC : N6.N6Cert 3 := N6.n6Cert_of_data CertInLean.dataExclusive CertInLean.dataThresholds
    CertInLean.dataF234 (N6.Data_n6.toN6Data CertInLean.dataN6)
  refine ⟨hEta, fun ρ hρ p hp => ?_, fun ρ hρ pb hpb hD hZ => ?_⟩
  · obtain ⟨K, TA, hρK, hK⟩ := hC.haz ρ hρ
    exact N6.hazPiece K TA 3 hK ρ hρK (lt_of_lt_of_le (by norm_num) hρ.1)
      (le_trans hρ.2 (by norm_num)) p hp
  · obtain ⟨K, TS, TA, Plo, hρK, hK⟩ := hC.j3 ρ hρ
    exact N6.j3Piece K TS TA Plo 3 hK ρ hρK (lt_of_lt_of_le (by norm_num) hρ.1)
      (le_trans hρ.2 (by norm_num)) pb hpb hD hZ

open Filter Topology in
/-- The rest points with positive limit hazard are excluded for ρ ≥ 0.1706 (the source property,
first clause of (C6)), in the form used by the stop and no-randomization theorems. -/
private theorem steady_of_source {ρ : ℝ} (hρ : 0 < ρ) (hsrc : N7bT.SourceAt ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False := by
  have hSM := oneDimStableManifoldStatement
  intro P g hg hP0 hPX hΦ hGc hpP hG hs
  by_cases hPA : P = pStarA ρ
  · subst hPA
    exact N7b.no_steady_cross hSM hρ hP hg hpP hG hs hΦ hGc
      (hsrc _ ⟨hP0, hPX⟩ hΦ (hGc ▸ hg))
  · exact N7b.no_steady hSM hρ hP hg hP0 (by linarith) hPA hΦ
      (N7b.sourceCert_of_G (hsrc P ⟨hP0, hPX⟩ hΦ (hGc ▸ hg) _ _ _
        (Or.inl ⟨hPA, rfl, rfl, rfl⟩))) hpP hG hs

/-- **Step (C6)** (Supplementary Appendix SF). Computer-assisted step; the paper relies on this Lean proof.

Statement: No randomization for ρ ≥ ρ_I. For ρ ≥ 0.1706: every rest point as in Lemma F.3 (i) with g∞ > 0 is a source; a rest point with g∞ = 0 needs D(p*_S) = 0, which happens only for ρ in (1.44, 1.455), and there it is a source too. For ρ ≥ 1.455: D > 0 on [0, p*_S]. For ρ_I ≤ ρ ≤ 1.5, on overlapping intervals that cover [0.1706, 1.5]: inequalities that make explicit curves in the plane of the belief and the value v0 barriers for the mixing dynamics, so that no path of the mixing phase ends at a zero of D below p*_S; where D(p*_S) = 0, the source property excludes p*_S.
In Lean: Eight clauses, in the paper's order; the paper describes the barrier inequalities in words, Lean states the certified objects and what they give. (1) Source, g∞ > 0: for ρ ≥ 0.1706, `N7bT.SourceAt ρ`: at every P in (0, 19/20] with Φ(P) = 0 and positive limit hazard (`NumericalReductions.Gcrit > 0`), and for the true slopes there, `N7b.SourceCertG` holds (V1B - V̄ > 0, and trace and determinant of the Jacobian positive). (2) A rest point with g∞ = 0 needs D(p*_S) = 0: Lean states the consequence for paths. For ρ ≥ 0.1706 with D(p*_S) ≠ 0, every equilibrium path other than instant revelation stops revealing (g_t = 0 from some date T0 ≥ 0): it can converge neither to a rest point with g∞ > 0 (by (1)) nor, without stopping, to one with g∞ = 0. (3) For ρ ≥ 0.1706, D(p*_S) = 0 implies 1.44 < ρ < 1.455. (4) There it is a source too: for ρ in [1.4, 1.5] with D(p*_S) = 0, `N7b.SourceCert ρ p*_S`: at p*_S, V1B - V̄ > 0 and the trace (`N7b.trJ`) and the determinant (`N7b.detJ`) of the Jacobian of the mixing dynamics at the critical point are positive. (5) For ρ ≥ 1.455, D > 0 on [0, p*_S]. (6) to (8) Barriers on three overlapping ranges, each with its consequence `N7bT.NoRandStop ρ` (no equilibrium path other than instant revelation randomizes and then stops revealing): the cone certificate `N7b.ConeCert ρ` on [0.1706, 0.1827], which gives `NoRandStop` when (13) holds (ΔI ≤ 0, that is ρ ≥ ρ_I); the v0-barrier certificate `N7bT.VConeCert ρ` on [0.1815, 1.44], which includes D(p*_S) ≠ 0 and gives `NoRandStop`; and `N7b.RhoXCert ρ` on [1.4, 1.5], which gives `NoRandStop` when D(p*_S) ≠ 0 and, where D(p*_S) = 0, excludes every randomizing equilibrium path (with (1) and the facts of (4)). Differences from the paper's wording: Lean's conclusions exclude every randomizing path that stops, and in the case D(p*_S) = 0 every randomizing path, which is what part (iv) needs; (2) is stated for paths rather than for rest points; (4) is stated on [1.4, 1.5], which contains (1.44, 1.455).
Used in the paper: Lemma F.3 (i) (for ρ ≥ ρ_I, rest points are sources) and (iv).
Proof in Lean: `N7bT.cert2_facts` with `N7bT.tubeCert2_of_data CertInLean.dataSrcncFull CertInLean.dataOrbitFull CertInLean.dataStage2Full` and the piece theorems `N7bT.conePiece`, `N7bT.vconePiece`, `N7bT.vconePiece1`, `N7bT.noCandPiece`, `N7bT.sourcePiece`, `N7bT.sourcePiece1`; `N7b.no_rand_of_cone`, `N7bT.noRandVCone`, `N7b.RhoXData.no_rand`, `N7b.RhoXData.no_rand_x0`, `N7b.stops_of_noSteady`, `N7b.no_steady`, `N7b.no_steady_cross`, `N7b.regPt_pS`, `N7bT.Data_rhox.rhoXRange CertInLean.dataRhox CertInLean.dataSrcncFull`, `oneDimStableManifoldStatement`; clause (3) from (5) and the first conjuncts of `ConeCert` (D < 0 on [p*_BA, p*_S]) and `VConeCert` (D(p*_S) ≠ 0).
-/
theorem C6 :
    (∀ ρ ∈ Set.Ici (853 / 5000 : ℝ), N7bT.SourceAt ρ) ∧
    (∀ ρ ∈ Set.Ici (853 / 5000 : ℝ), D ρ (pStarS ρ) ≠ 0 →
      ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) ∧
    (∀ ρ ∈ Set.Ici (853 / 5000 : ℝ), D ρ (pStarS ρ) = 0 → 36 / 25 < ρ ∧ ρ < 291 / 200) ∧
    (∀ ρ ∈ Set.Icc (7 / 5 : ℝ) (3 / 2), D ρ (pStarS ρ) = 0 →
      N7b.SourceCert ρ (pStarS ρ)) ∧
    (∀ ρ ∈ Set.Ici (291 / 200 : ℝ), ∀ p ∈ Set.Icc 0 (pStarS ρ), 0 < D ρ p) ∧
    (∀ ρ ∈ Set.Icc (853 / 5000 : ℝ) (1827 / 10000),
      N7b.ConeCert ρ ∧ (ΔI ρ ≤ 0 → N7bT.NoRandStop ρ)) ∧
    (∀ ρ ∈ Set.Icc (363 / 2000 : ℝ) (36 / 25), N7bT.VConeCert ρ ∧ N7bT.NoRandStop ρ) ∧
    (∀ ρ ∈ Set.Icc (7 / 5 : ℝ) (3 / 2),
      N7b.RhoXCert ρ ∧ (D ρ (pStarS ρ) ≠ 0 → N7bT.NoRandStop ρ) ∧
      (D ρ (pStarS ρ) = 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ¬ Randomizes p G)) := by
  obtain ⟨hcone, hvc, hnc, hsrc⟩ := N7bT.cert2_facts N7bT.conePiece N7bT.vconePiece
    N7bT.vconePiece1 N7bT.noCandPiece N7bT.sourcePiece N7bT.sourcePiece1
    (N7bT.tubeCert2_of_data CertInLean.dataSrcncFull CertInLean.dataOrbitFull
      CertInLean.dataStage2Full)
  have hX := N7bT.Data_rhox.rhoXRange CertInLean.dataRhox CertInLean.dataSrcncFull
  have hSM := oneDimStableManifoldStatement
  have hpos : ∀ ρ : ℝ, 853 / 5000 ≤ ρ → 0 < ρ := fun ρ hρ => lt_of_lt_of_le (by norm_num) hρ
  refine ⟨fun ρ hρ => hsrc ρ hρ (hpos ρ hρ), ?_, ?_, ?_,
    fun ρ hρ => hnc ρ hρ (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hρ)),
    fun ρ hρ => ?_, fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · -- a path with D(p*_S) ≠ 0 stops revealing (no rest point with zero limit hazard)
    intro ρ hρ hDS p E0 E1 G v0 v1 hP
    have h0 := hpos ρ hρ
    exact N7b.stops_of_noSteady hSM h0 hDS hP (steady_of_source h0 (hsrc ρ hρ h0) hP)
  · -- D(p*_S) = 0 only for ρ in (1.44, 1.455)
    intro ρ hρ hδ
    have h0 := hpos ρ hρ
    have hρ' : 853 / 5000 ≤ ρ := hρ
    have hlo : 36 / 25 < ρ := by
      by_contra hle
      push Not at hle
      rcases le_or_gt ρ (1827 / 10000) with h1 | h1
      · exact ((hcone ρ ⟨hρ', h1⟩ h0).1 _ ⟨(pStarA_lt_pStarS h0).le, le_rfl⟩).ne hδ
      · exact (hvc ρ ⟨by linarith, hle⟩ h0).1 hδ
    refine ⟨hlo, lt_of_not_ge fun hhi => ?_⟩
    exact (hnc ρ hhi h0 _ ⟨(pStarS_pos h0).le, le_rfl⟩).ne' hδ
  · -- the facts at p*_S from the certificate on [1.4, 1.5]
    intro ρ hρ _
    have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ.1
    obtain ⟨u0, u, pK, XL, Xtl, XR, h, ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl,
      dh, σl, σh, Ql, Qh, hd⟩ := hX ρ hρ
    set pS := pStarS ρ with hpSdef
    have hpSK : pS ∈ Set.Icc pK pS := ⟨hd.pK_le.trans hd.u_lt.le, le_rfl⟩
    have hPhiD : 0 < N7b.PhiD ρ pS := hd.fl_pos.trans_le (hd.f_bd pS hpSK).1
    have htr : 0 < N7b.trJ ρ pS := by
      have hdl : dl < 0 := ((hd.dD_bd u ⟨le_rfl, hd.u_lt⟩).1.trans
        (hd.dD_bd u ⟨le_rfl, hd.u_lt⟩).2).trans_lt hd.dh_neg
      have hS0 : (0 : ℝ) ∈ Set.Icc 0 ((pS - u) * (-dl) * h) :=
        ⟨le_rfl, mul_nonneg (mul_nonneg (by linarith [hd.u_lt]) (by linarith)) hd.h_pos.le⟩
      have hl2 := hd.left2 pS hpSK _ (hd.H_bd pS hpSK 0 hS0)
      rw [N7b.Hc_zero] at hl2
      have : 0 < ℓ * (1 - pS) := mul_pos hd.ℓ_pos (by linarith [pStarS_lt_one h0])
      linarith
    have hZ : 0 < N7b.Zq ρ pS := hd.N4 pS hpSK
    have hba : 0 < E1B ρ pS - E1A ρ pS := (N7b.regPt_pS hSM h0).2
    refine ⟨?_, htr, ?_⟩
    · have : VBar ρ pS - V1B ρ pS = -N7b.Zq ρ pS := by
        simp only [VBar, V1A, V1B, N7b.Zq]; ring
      linarith
    · exact mul_pos (mul_pos (by linarith [pStarS_lt_one h0]) (div_pos hba hZ)) hPhiD
  · have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ.1
    have hc := hcone ρ hρ h0
    exact ⟨hc, fun hI p E0 E1 G v0 v1 hP hR hstop =>
      N7b.no_rand_of_cone hSM h0 hI hc hP hR hstop⟩
  · have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ.1
    have hc := hvc ρ hρ h0
    exact ⟨hc, N7bT.noRandVCone ρ h0 hc⟩
  · have h0 : (0 : ℝ) < ρ := lt_of_lt_of_le (by norm_num) hρ.1
    have hρ' : 853 / 5000 ≤ ρ := by linarith [hρ.1]
    have hc := hX ρ hρ
    refine ⟨hc, fun hδ p E0 E1 G v0 v1 hP hR hstop => ?_, fun hδ p E0 E1 G v0 v1 hP hR => ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd⟩ := hc
      exact N7b.RhoXData.no_rand hSM h0 hd hδ hP hR hstop
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hd⟩ := hc
      exact N7b.RhoXData.no_rand_x0 hSM h0 hd hδ hP
        (steady_of_source h0 (hsrc ρ hρ' h0) hP) hR

/-- **Lemma F.3** (Appendix F.4). Computer-assisted; parts (ii) to (iv) are derived from the steps only in Lean.

Label: `nlem:mixing`.
Statement: (i) In any symmetric equilibrium other than instant revelation there is T0 > 0 with g_t = 0 for all t ≥ T0. (ii) If ρ_N < ρ < ρ_I, the hypotheses of Lemma F.2 (ii) hold with p̄_M in place of p_T. (iii) If ρ_N < ρ < ρ_I, the hazard rate g_t of an equilibrium that involves randomization is strictly decreasing on [0, T). (iv) If ρ ≥ ρ_I, no symmetric equilibrium involves randomization.
In Lean: At a = v = 1, r = ρ > 0, for equilibrium paths (`IsEqPath`), with the thresholds ρ_N, ρ_I of (C1) (characterized by the sign changes of D(0) and ΔI). (i) as stated. (ii): at the unique zero p̄ of D in (0, p*_S) there is a function V0M with `MixSol ρ p̄ V0M`: V0M(p̄) = V0S(p̄), V0M solves the differential equation (36) on [0, p̄], and G_M > 0, E0M - p E1A - G_M > 0 and V̄ < V1B on [0, p̄] (these are the hypotheses of Lemma F.2 (ii); Lean gives a solution with these properties, the paper speaks of the solution, which is unique because the equation is locally Lipschitz where the slack is positive). (iii): for ρ_N < ρ < ρ_I every equilibrium path randomizes, T = `revEnd` of its hazard is positive, and the hazard is strictly decreasing on [0, T). (iv) is stronger: for ρ ≥ ρ_I there is no equilibrium path other than instant revelation at all, so none randomizes. Part (i) is derived in the paper from (C4) and (C6); parts (ii) to (iv) are derived from (C1) to (C6) only in Lean.
Proof in the paper: Supplementary Appendix SF (from the steps (C1) to (C6) above).
Proof in Lean: `Unconditional.prop_alleq_poly` and `Unconditional.prop11ii_cert` with the kernel-checked certificates `CertInLean.data*` (the terms of `Unconditional.prop_alleq_inLean`, `Unconditional.prop11ii_inLean`), `F234.f234`, `N7a.pointFacts_N4z`, `N7a.N4z_of_N4u`, `F234.HN4u_of_HN4w`, `N6.mixSol_of_pointFacts`.
-/
theorem lemma_F_3 :
    ∃ ρN ∈ Set.Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Set.Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ : ℝ, 0 < ρ → (D ρ 0 < 0 ↔ ρ < ρN) ∧ (D ρ 0 = 0 ↔ ρ = ρN) ∧ (0 < D ρ 0 ↔ ρN < ρ)) ∧
      (∀ ρ : ℝ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ : ℝ, 0 < ρ →
        -- (i)
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ t : ℝ, T₀ ≤ t → G (p t) = 0) ∧
        -- (ii)
        (ρN < ρ → ρ < ρI → ∀ pb ∈ Set.Ioo 0 (pStarS ρ), D ρ pb = 0 →
          ∃ V0M : ℝ → ℝ, MixSol ρ pb V0M) ∧
        -- (iii)
        (ρN < ρ → ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          Randomizes p G ∧ 0 < Revelation.revEnd (fun t => G (p t)) ∧
          StrictAntiOn (fun t => G (p t)) (Set.Ico 0 (Revelation.revEnd fun t => G (p t)))) ∧
        -- (iv)
        (ρI ≤ ρ → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → False) := by
  obtain ⟨ρN, hN, ρI, hI, hΔN, hΔI, hall⟩ := Unconditional.prop_alleq_poly CertInLean.dataExclusive
    CertInLean.dataThresholds CertInLean.dataF234 CertInLean.dataOrbitFull CertInLean.dataSrcncFull
    CertInLean.dataStage2Full CertInLean.dataRhox CertInLean.dataRootbox
  obtain ⟨ρN', -, ρI', -, hΔN', hΔI', hmix⟩ := Unconditional.prop11ii_cert CertInLean.dataExclusive
    CertInLean.dataThresholds CertInLean.dataF234 thresholds CertInLean.dataN6
  have hρN : 0 < ρN := lt_trans (by norm_num) hN.1
  have hρI : 0 < ρI := lt_trans (by norm_num) hI.1
  have eN : ρN' = ρN := ((hΔN' ρN hρN).2.1.mp ((hΔN ρN hρN).2.1.mpr rfl)).symm
  have eI : ρI' = ρI := ((hΔI' ρI hρI).2.1.mp ((hΔI ρI hρI).2.1.mpr rfl)).symm
  subst eN eI
  obtain ⟨hN2, hJ2, hN2P, hEta, hN5, -, -, hN4w⟩ := f234_all
  refine ⟨ρN', hN, ρI', hI, hΔN, hΔI, fun ρ hρ => ⟨?_, ?_, ?_, ?_⟩⟩
  · intro p E0 E1 G v0 v1 hP
    obtain ⟨-, -, -, hpath, -⟩ := hall ρ hρ
    obtain ⟨hlow, hmid, hhigh⟩ := hpath p E0 E1 G v0 v1 hP
    rcases le_or_gt ρ ρN' with h1 | h1
    · exact ⟨1, one_pos, fun t ht => (hlow h1 t (le_trans zero_le_one ht)).1⟩
    rcases lt_or_ge ρ ρI' with h2 | h2
    · obtain ⟨-, hT0, -, -, hzero, -⟩ := hmid h1 h2
      exact ⟨_, hT0, hzero⟩
    · exact (hhigh h2).elim
  · intro h1 h2 pb hpb hD
    have hρ' : ρ ∈ Set.Ioo (1113 / 10000 : ℝ) (1707 / 10000) :=
      ⟨lt_trans hN.1 h1, lt_trans h2 hI.2⟩
    have hIpos : 0 < ΔI ρ := (hΔI ρ hρ).1.mpr h2
    have hpbA : pb < pStarA ρ := by
      by_contra h
      have := (hN2 ρ ⟨hρ, hρ'.2.le⟩).1 pb ⟨not_lt.mp h, hpb.2.le⟩
      linarith
    have hPF := N7a.pointFacts_N4z (fun ρ hρ => (hN2 ρ hρ).2)
      (N7a.N4z_of_N4u (F234.HN4u_of_HN4w hN4w) hN2P) hN5 hJ2 hN2P hEta ρ pb hρ' hIpos
      ⟨hpb.1, hpbA⟩ hD
    obtain ⟨V0M, hM, -⟩ := N6.mixSol_of_pointFacts hPF
    exact ⟨V0M, hM⟩
  · intro h1 h2 p E0 E1 G v0 v1 hP
    obtain ⟨hR, hT, -, hanti, -⟩ := hmix ρ ⟨h1, h2⟩ p E0 E1 G v0 v1 hP
    exact ⟨hR, hT, hanti⟩
  · intro h2 p E0 E1 G v0 v1 hP
    obtain ⟨-, -, -, hpath, -⟩ := hall ρ hρ
    exact (hpath p E0 E1 G v0 v1 hP).2.2 h2

end Paper
