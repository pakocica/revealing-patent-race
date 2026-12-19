import RevealingRR.N6Hazard
import RevealingRR.MainTheoremN7a
import RevealingRR.RootBoxPair

/-!
# N6 along every equilibrium path of the mixed region (Proposition 12 `prop:charmix` (ii))

Paper: Proposition 12 `prop:charmix` (ii) ("the hazard rate `g_t` is positive, decreases over
time") and Lemma F.3 `nlem:mixing` (iii).

`N6Hazard.gdec_time_of_cert` needs, besides the N6 certificate, the backward mixing solution at the
junction as a `MainTheorem.MixSol` and the junction data of the path (`p_T = p̄`, `v¹_T`, `v⁰_T`).
The `MixSol` of `MainTheorem.prop_alleq_N4z` is built inside its proof and not exported. Here:

* §1 the junction, exported: `junction_J` ((J1), (J2), `0 < V⁰_S(p̄) < V^{1,A}_A(p̄)` from N2(b),
  N4 and (J2) of N7 at `p̄`; the block of `prop_alleq_N4z`), `mixSol_mk` (the regularity fields of
  `MixSol` from `oneDimStableManifoldStatement`), `mixSol_junction` (the `MixSol` of
  `prop_alleq_N4z`, from its hypotheses `hN2`, `hN4`, `hN7_J2`, `hN7a`), and
  `mixSol_of_pointFacts` (a `MixSol` from `N7a.PointFacts` alone, through `N7a.barrier`: no `hN7a`);
* §2 `mixed_path_junction`: an equilibrium path at `ρ` with `Δ_N > 0`, `Δ_I > 0` randomizes and ends
  its mixing phase at `T = revEnd g > 0` at a zero `p_T ∈ (0, p*_{BA})` of `D`, with
  `v¹_T = V^{1,A}_A(p_T)` and `v⁰_T = V⁰_S(p_T)`;
* §3 Proposition 12 `prop:charmix` (ii) in the mixed region: `gdec_mixed` (from the certified statements and
  `N6Cert θ`), `gdec_mixed_data` (from the three box certificates and `N6Data Plo`),
  `gdec_mixed_thr` (`ρ ∈ (ρ_N, ρ_I)` for any thresholds `ρ_N`, `ρ_I`), `prop11ii_mixed` (with the
  thresholds of `RootBox.ThresholdsAt`, the form of the headlines' `F234.Prop12Conclusion`).
-/

namespace RevealingRR.N6

open Set RevealingRR.MainTheorem RevealingRR.N7b RevealingRR.N7a RevealingRR.F234 RevealingRR.Tube
  RevealingRR.Revelation

/-! ## 1. The junction and the backward mixing solution -/

/-- **The junction `J = (p̄, V⁰_S(p̄))` lies in the open band** ((J1), (J2) of N7; the block of
`MainTheorem.prop_alleq_N4z` and of `N7a.pointFacts_N4z`): at a zero `p̄ ∈ (0, p*_{BA})` of `D`,
N2(b) (`D′ < 0`) gives `G_M(J) > 0` (`N7_J1_pos_iff`), N4 and (J2) give slack `> 0`
(`N7_J2_strict`), and Problem 1 (`prob:ODEsyme`) gives `0 < V⁰_S(p̄) < V^{1,A}_A(p̄)`.
Part of the wiring of N6 (Proposition 12 `prop:charmix` (ii), Lemma F.3 `nlem:mixing` (iii)). -/
theorem junction_J {ρ pb : ℝ} (hρ : 0 < ρ) (hpb : pb ∈ Ioo 0 (pStarA ρ)) (hDpb : D ρ pb = 0)
    (hN2ii : slopeS ρ pb - slopeA ρ pb < 0)
    (hN4 : E1B ρ pb - E1A ρ pb < (1 - pb) * slopeA ρ pb)
    (hN7J2 : E1B ρ pb - E1S ρ pb < (1 - pb) * slopeS ρ pb) :
    0 < GM ρ pb (V0S ρ pb) ∧ 0 < slackM ρ pb (V0S ρ pb) ∧ 0 < V0S ρ pb ∧
      V0S ρ pb < V1A ρ pb := by
  have hSM := oneDimStableManifoldStatement
  have hpbS : pb ∈ Ioo 0 (pStarS ρ) := ⟨hpb.1, hpb.2.trans (pStarA_lt_pStarS hρ)⟩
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
  have hN4pb : (1 - e) - (1 - pb) * slopeA ρ pb < 1 - E1B ρ pb := by
    rw [hEA] at hN4; linarith
  have hGeq : GM ρ pb (V0S ρ pb) = thetaMix 1 ρ pb e0 e (1 - e)
      ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
    simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
  have hsig' : 0 < e0 - pb * e := by
    have : 0 < (1 - pb) * (e0 - pb * e) := hσ
    exact pos_of_mul_pos_right this (by linarith [hpb.2, pStarA_lt_one hρ])
  have hJ1 : 0 < GM ρ pb (V0S ρ pb) := by
    rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
    exact hN2ii
  have hJ2 : 0 < slackM ρ pb (V0S ρ pb) := by
    have h := (N7_J2_strict hS hN4pb (by linarith [hpb.2, pStarA_lt_one hρ]) hsig').2
      (by linarith)
    rw [← hGeq] at h
    have he0M : e0M ρ pb (V0S ρ pb) = e0 := by
      simp only [e0M, V1A, V0S, hEA]; ring
    simp only [slackM, he0M, hEA]; linarith
  refine ⟨hJ1, hJ2, ?_, ?_⟩ <;> simp only [V0S, V1A, hEA] <;> linarith

/-- **A `MixSol` from its non-regularity fields** (`MainTheorem.MixSol`): the fields `dA`, `cB`,
`c0B`, `cS` follow from `oneDimStableManifoldStatement` (`Regularity.hRegA_of_SM`,
`hRegB_of_SM`) on `[0, p̄] ⊆ [0, p*_{BA})`, and `N4` (`V̄ < V^{1,B}_A`) is N4 on `[0, p̄]`.
Part of the wiring of N6 (Proposition 12 `prop:charmix` (ii), Lemma F.3 `nlem:mixing` (iii)). -/
theorem mixSol_mk {ρ pb : ℝ} {V0M : ℝ → ℝ} (hρ : 0 < ρ) (hpb : pb ∈ Ioo 0 (pStarA ρ))
    (hterm : V0M pb = V0S ρ pb)
    (hder : ∀ q ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc 0 pb) q)
    (hGM : ∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q)) (hsl : ∀ q ∈ Icc 0 pb, 0 < slackM ρ q (V0M q))
    (hN4 : ∀ q ∈ Icc 0 pb, E1B ρ q - E1A ρ q < (1 - q) * slopeA ρ q) : MixSol ρ pb V0M := by
  have hSM := oneDimStableManifoldStatement
  have hpbA : Icc 0 pb ⊆ Ico 0 (pStarA ρ) := Icc_subset_Ico_right hpb.2
  have hB := Regularity.hRegB_of_SM hSM ρ hρ
  exact
    { pb_pos := hpb.1
      pb_lt := hpb.2.trans (pStarA_lt_one hρ)
      term := hterm
      deriv := hder
      GM_pos := hGM
      slack_pos := hsl
      N4 := fun q hq => by have := hN4 q hq; simp only [VBar, V1A, V1B]; linarith
      dA := fun q hq => Regularity.hRegA_of_SM hSM ρ hρ q (hpbA hq)
      cB := hB.1.mono hpbA
      c0B := hB.2.1.mono hpbA
      cS := hB.2.2.mono hpbA }

/-- **The junction `MixSol` of `MainTheorem.prop_alleq_N4z`, exported** (Lemmas F.2
`lem:postponeRcor` (ii), F.3 `nlem:mixing` (ii), Proposition 12 `prop:charmix`): from the hypotheses `hN2`,
`hN4`, `hN7_J2`, `hN7a`
of `prop_alleq_N4z` (verbatim), for `ρ ∈ (0.1113, 0.1707)` with `Δ_N > 0`, `Δ_I > 0` and a zero
`p̄ ∈ (0, p*_{BA})` of `D`, the solution `V⁰_M` of `hN7a` is a `MixSol` on `[0, p̄]`, with the
facts `hintI` and `h0` that `prop_alleq_N4z` uses (`G_M > 0`, slack `> 0`, `0 < V⁰_M < V^{1,A}_A`
on `[0, p̄]`, `G_M < e⁰_M` at `p = 0`). The proof is that of `prop_alleq_N4z`,
with `junction_J` and `mixSol_mk`. -/
theorem mixSol_junction
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    {ρ pb : ℝ} (hρ4 : ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000)) (hΔN : 0 < ΔN ρ)
    (hΔI : 0 < ΔI ρ) (hpb : pb ∈ Ioo 0 (pStarA ρ)) (hDpb : D ρ pb = 0) :
    ∃ V0M : ℝ → ℝ, MixSol ρ pb V0M ∧
      (∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q) ∧ 0 < slackM ρ q (V0M q) ∧ 0 < V0M q ∧
        V0M q < V1A ρ q) ∧
      GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0) := by
  have hρ : 0 < ρ := by linarith [hρ4.1]
  have hsmall : ρ ∈ Ioc (0 : ℝ) (1707 / 10000) := ⟨hρ, hρ4.2.le⟩
  obtain ⟨V0M, hterm, hder, hint, h0⟩ := hN7a ρ hρ hΔN hΔI pb hpb hDpb
  have hN4pb := hN4 ρ hρ4 pb hpb hDpb
  obtain ⟨hJ1, hJ2, hV0, hV1⟩ := junction_J hρ hpb hDpb
    ((hN2 ρ hsmall).2 pb ⟨hpb.1.le, hpb.2⟩ hDpb) (hN4pb pb ⟨hpb.1.le, le_rfl⟩)
    (hN7_J2 ρ hsmall pb ⟨hpb.1.le, hpb.2⟩ hDpb)
  have hintI : ∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q) ∧ 0 < slackM ρ q (V0M q) ∧ 0 < V0M q ∧
      V0M q < V1A ρ q := by
    intro q hq
    rcases hq.2.lt_or_eq with h | h
    · exact hint q ⟨hq.1, h⟩
    · subst h; rw [hterm]; exact ⟨hJ1, hJ2, hV0, hV1⟩
  exact ⟨V0M, mixSol_mk hρ hpb hterm hder (fun q hq => (hintI q hq).1)
    (fun q hq => (hintI q hq).2.1) hN4pb, hintI, h0⟩

/-- **A junction `MixSol` from the pointwise facts of N7(a)** (`N7a.PointFacts`; Lemma F.3
`nlem:mixing` (ii), Proposition 12 `prop:charmix`): the barrier solution of N7(a) (`N7a.bandData`,
`N7a.barrier` with `N7a.bandODE`, all proved) is a `MixSol` on `[0, p̄]` (N4 is `PointFacts.reg`).
No `hN7a` is needed. -/
theorem mixSol_of_pointFacts {ρ pb : ℝ} (hPF : PointFacts ρ pb) :
    ∃ V0M : ℝ → ℝ, MixSol ρ pb V0M ∧ ∀ q ∈ Icc 0 pb, 0 < V0M q ∧ V0M q < V1A ρ q := by
  obtain ⟨ε, hBD⟩ := N7a.bandData ρ pb hPF
  obtain ⟨V, hVb, hVd, hVp⟩ := N7a.barrier N7a.bandODE ρ pb ε hPF hBD
  refine ⟨V, mixSol_mk hPF.rho_pos ⟨hPF.pb_pos, hPF.pb_lt⟩ hVb hVd (fun q hq => (hVp q hq).1)
    (fun q hq => (hVp q hq).2.1) (fun q hq => ?_), fun q hq => (hVp q hq).2.2⟩
  have := (hPF.reg q hq).2
  simp only [Zq] at this
  linarith

/-! ## 2. The junction of an equilibrium path in the mixed region -/

/-- **An equilibrium path of the mixed region reaches the junction** (Proposition 12 `prop:charmix`
(i), (iii); Lemma F.3 `nlem:mixing` (i); as `hmixpath` in `MainTheorem.prop_alleq_N4z`):
at `ρ` with `Δ_N > 0` and `Δ_I > 0`, every equilibrium path randomizes (otherwise it is the
no-revelation equilibrium, `isNoRevEq_iff`, which needs `Δ_N ≤ 0`, `isNoRevEq_iff_ΔN`); revelation
stops (`D4ii.D4ii_of_N5`, from N2(a) `D(p*_S) < 0` and `Φ > 0` on `(0, 19/20]`), so
`T = revEnd g > 0`, `g = 0` on `[T, ∞)`, `v¹_T = V^{1,A}_A(p_T)`, `D(p_T) = 0` (`charmix_main`);
`p_T < p*_{BA}` by N2(a); `v⁰_T = V⁰_S(p_T)` (`IsEqPath.v0_eq_at`). -/
theorem mixed_path_junction {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < ΔN ρ)
    (hN2a : ∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0)
    (hΦ : ∀ q ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ q)
    (hΦhi : ∀ q ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ q)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
      p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧ D ρ (p (revEnd fun t => G (p t))) = 0 ∧
      v1 (revEnd fun t => G (p t)) = V1A ρ (p (revEnd fun t => G (p t))) ∧
      v0 (revEnd fun t => G (p t)) = V0S ρ (p (revEnd fun t => G (p t))) := by
  have hSM := oneDimStableManifoldStatement
  have hrand : Randomizes p G := by
    by_contra hnr
    have hNR : IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) := (isNoRevEq_iff hSM hρ).2
      ⟨p, E0, E1, G, v0, v1, hP, fun t ht =>
        le_antisymm (not_lt.1 fun h => hnr ⟨t, ht, h⟩) (hP.path.G_nonneg t ht)⟩
    exact absurd ((isNoRevEq_iff_ΔN hSM hρ fun h => absurd h (not_le.2 hN)).1 hNR) (not_le.2 hN)
  have hDS : D ρ (pStarS ρ) < 0 := hN2a _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩
  have hV1Ac : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ)) :=
    continuousOn_const.sub (Regularity.hRegC_of_SM hSM ρ hρ)
  obtain ⟨hTpos, hzero, -, hv1T, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
    (D4ii.D4ii_of_N5 hSM hρ hDS hΦ hΦhi hP) hV1Ac hDS
  have hpTA : p (revEnd fun t => G (p t)) < pStarA ρ := by
    by_contra h
    push Not at h
    linarith [hN2a _ ⟨h, hpT.le⟩]
  exact ⟨hrand, hTpos, hzero, ⟨hpT0, hpTA⟩, hDT, hv1T, hP.v0_eq_at hSM hρ hTpos.le hzero hpT⟩

/-! ## 3. Proposition 12 `prop:charmix` (ii): the hazard is positive and strictly decreasing on `[0, T)` -/

/-- **Proposition 12 `prop:charmix` (ii) and Lemma F.3 `nlem:mixing` (iii) in the mixed region, from
the certified statements**: for `ρ` with `Δ_N(ρ) > 0` and `Δ_I(ρ) > 0` (the mixed region
`ρ_N < ρ < ρ_I` of Proposition 8 `nprop:alleq`), every equilibrium path randomizes; with
`T = revEnd g > 0` the end of its mixing phase, the hazard `g_t = G(p_t)` is positive on `[0, T)`,
strictly decreasing on `[0, T)`, and `0` on `[T, ∞)`.

Inputs: `N6Cert θ` (the N6 certificate, `N6Hazard.n6Cert_of_data`); the signs `Δ_N < 0` on
`(0, 0.1113]`, `Δ_I < 0` on `[0.1707, ∞)` (to place `ρ` in `(0.1113, 0.1707)`, `N7a.rhoRange`);
`hN2`, `hN4` (N4 below the zeros of `D`), `hN5`, `hN7_J2` verbatim from
`MainTheorem.prop_alleq_N4z`; `hN5_hi` (Lemma F.3 `nlem:mixing` (i), as `prop_alleq_SM_N4z`);
`N2PCert`,
`EtaCert` (for `N7a.PointFacts`, `N7a.pointFacts_N4z`).
Proof: `mixed_path_junction`, `pointFacts_N4z` at `p̄ = p_T`, `mixSol_of_pointFacts`,
`gdec_time_of_cert`; positivity from the strict decrease and `g ≥ 0`. -/
theorem gdec_mixed {θ : ℝ} (hC : N6Cert θ)
    (hN1neg : ∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0)
    (hN3neg : ∀ ρ : ℝ, 1707 / 10000 ≤ ρ → ΔI ρ < 0)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N2PCert) (hEta : EtaCert)
    {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < ΔN ρ) (hI : 0 < ΔI ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) := by
  have hρr := rhoRange hN1neg (fun ρ hρ => hN3neg ρ hρ.1) (fun ρ hρ => hN3neg ρ (by linarith))
    ρ hρ hN hI
  have hsmall : ρ ∈ Ioc (0 : ℝ) (1707 / 10000) := ⟨hρ, hρr.2.le⟩
  have hρIcc : ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000) := ⟨hρr.1.le, hρr.2.le⟩
  obtain ⟨hrand, hTpos, hzero, hpT, hDT, hv1T, hv0T⟩ := mixed_path_junction hρ hN
    (hN2 ρ hsmall).1 (hN5 ρ hρIcc hI) (hN5_hi ρ hsmall) hP
  have hPF := pointFacts_N4z (fun ρ hρ => (hN2 ρ hρ).2) hN4 hN5 hN7_J2 hN2P hEta ρ _ hρr hI hpT
    hDT
  obtain ⟨V0M, hM, -⟩ := mixSol_of_pointFacts hPF
  have hanti := gdec_time_of_cert hC hρIcc hPF hDT hM hP hTpos rfl hv1T hv0T
  refine ⟨hrand, hTpos, fun t ht => ?_, hanti, hzero⟩
  set T := revEnd fun t => G (p t)
  have hs : (t + T) / 2 ∈ Ico 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
  have hlt : G (p ((t + T) / 2)) < G (p t) := hanti ht hs (by linarith [ht.2])
  linarith [hP.path.G_nonneg ((t + T) / 2) hs.1]

/-- **Proposition 12 `prop:charmix` (ii) and Lemma F.3 `nlem:mixing` (iii) in the mixed region, from
the certificates**: `gdec_mixed` with every certified input from the three box certificates of the
current headlines (`hex`, `hth`, `hf234`: `F234.f234`, `F234.dataToCert`, `N7a.N4z_of_N4u`, the
sign lemmas `Data_thresholds.Certificate.deltaN_neg`, `deltaI_neg`) and the N6 certificate from
`N6Data Plo` (`n6Cert_of_data`, `θ = 3`). No root box, no N7(b) input: only `Δ_N(ρ) > 0`,
`Δ_I(ρ) > 0` at the given `ρ`. -/
theorem gdec_mixed_data (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : Data_F234.Certificate) {Plo : ℝ → ℝ} (hN6 : N6Data Plo)
    {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < ΔN ρ) (hI : 0 < ΔI ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) := by
  obtain ⟨hN2, hN7_J2, hN2P, hEta, hN5, -, hN5_hi, hN4w⟩ :=
    F234.f234 (F234.dataToCert _ _ _ _ _ hex hth hf234) (hth.hN3_signs hex).1
  exact gdec_mixed (n6Cert_of_data hex hth hf234 hN6) (hth.deltaN_neg hex) (hth.deltaI_neg hex)
    hN2 (N7a.N4z_of_N4u (F234.HN4u_of_HN4w hN4w) hN2P) hN5 hN5_hi hN7_J2 hN2P hEta hρ hN hI hP

/-- **Proposition 12 `prop:charmix` (ii) / Lemma F.3 `nlem:mixing` (iii) for `ρ ∈ (ρ_N, ρ_I)`**: for
any `ρ_N ≥ 0`, `ρ_I` that are the thresholds in the sense of Proposition 8 `nprop:alleq`
(`0 < Δ_N(ρ) ↔ ρ_N < ρ`, `0 < Δ_I(ρ) ↔ ρ < ρ_I` for `ρ > 0`; e.g. those of
`F234.Prop12Conclusion` or `RootBox.ThresholdsAt`), `gdec_mixed_data` holds along every
equilibrium path at every `ρ ∈ (ρ_N, ρ_I)`. -/
theorem gdec_mixed_thr (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : Data_F234.Certificate) {Plo : ℝ → ℝ} (hN6 : N6Data Plo) {ρN ρI : ℝ} (hρN : 0 ≤ ρN)
    (hNt : ∀ ρ, 0 < ρ → (0 < ΔN ρ ↔ ρN < ρ)) (hIt : ∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI))
    {ρ : ℝ} (hρ : ρ ∈ Ioo ρN ρI) {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) := by
  have h0 : 0 < ρ := lt_of_le_of_lt hρN hρ.1
  exact gdec_mixed_data hex hth hf234 hN6 h0 ((hNt ρ h0).2 hρ.1) ((hIt ρ h0).2 hρ.2) hP

/-- **Proposition 12 `prop:charmix` (ii) / Lemma F.3 `nlem:mixing` (iii), headline form**: with the
thresholds of `RootBox.ThresholdsAt` (which the headlines take as `RootBox.thresholds_of_certs hex
hth hN1_pair hN3_pair`), there are `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)` with the
characterizations of `F234.Prop12Conclusion` (verbatim its first four conjuncts, so these are its
thresholds) such that for every `ρ ∈ (ρ_N, ρ_I)` every equilibrium path randomizes and its hazard
is positive and strictly decreasing on the mixing phase `[0, T)`, `T = revEnd g > 0`, and `0`
after `T`. Inputs: `hex`, `hth`, `hf234` (as the headlines), `hthr`, and `N6Data Plo`. -/
theorem prop11ii_mixed (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : Data_F234.Certificate) (hthr : RootBox.ThresholdsAt) {Plo : ℝ → ℝ}
    (hN6 : N6Data Plo) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ ∈ Ioo ρN ρI, ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
          (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
          StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
          (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) := by
  obtain ⟨⟨ρN, hρN, hN⟩, ⟨ρI, hρI, hI⟩⟩ := hthr
  refine ⟨ρN, hρN, ρI, hρI, hN, hI, fun ρ hρ p E0 E1 G v0 v1 hP => ?_⟩
  exact gdec_mixed_thr hex hth hf234 hN6 (by linarith [hρN.1]) (fun ρ h => (hN ρ h).2.2)
    (fun ρ h => (hI ρ h).1) hρ hP

end RevealingRR.N6
