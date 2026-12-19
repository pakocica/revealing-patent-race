import RevealingRR.N7aInterface
import RevealingRR.SMProof

/-!
# N7(a): the range of `ρ` and the pointwise facts on `[0, p̄]`

The results prove exactly the statements of
`N7aInterface.lean`:

* `rhoRange : RhoRangeStatement` — the `ρ` of `hN7a` (`Δ_N > 0`, `Δ_I > 0`, i.e. the mixed region
  of Proposition 8 `nprop:alleq`) lie in `(0.1113, 0.1707)` (N1 `nlem:singleCrossing`, N3 `prop:IR`);
* `pointFacts_N4z : PointFactsStatementN4z` (and `pointFacts : PointFactsStatement`, its
  specialisation to N4 on `(0, 3]`) — at a zero `p̄ ∈ (0, p*_{BA})` of `D` (`nlem:crossingPoint`)
  the branch data on `[0, p̄]` that the barrier argument uses (`PointFacts`): `p̄ < 1/8` (N2P),
  N4, the bounds of Proposition 6 (`prop:e1Ae1B`) and of Problem S1 (`prob:ODE1pe`), `F^p > 0`,
  `Φ > 0` (N5 on `(0, p̄]`, Lemma N5.2 at `p = 0`), `η > 0` (H_g), the derivatives of the slack-zero
  curve `v⁰_s` and of the hazard-zero curve `m`, and the junction conditions (J1), (J2) of N7
  (proof of Proposition 8 `nprop:alleq`).

The stable-manifold hypothesis of the branch lemmas is discharged by
`oneDimStableManifoldStatement` (`SMProof.lean`).
-/

namespace RevealingRR.N7a

open Set RevealingRR.MainTheorem RevealingRR.N7b RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

/-- **Range part** (`RhoRangeStatement`). If `Δ_N(ρ) > 0` and `Δ_I(ρ) > 0` (the mixed
region `ρ_N < ρ < ρ_I` of Proposition 8 `nprop:alleq`), then `ρ ∈ (0.1113, 0.1707)`: below by the
certified `Δ_N < 0` on `(0, 0.1113]` (N1, `nlem:singleCrossing`), above by `Δ_I < 0` on
`[0.1707, 10]` and on `[6, ∞)` (N3, `prop:IR`). -/
theorem rhoRange : RhoRangeStatement := by
  intro hN1 hN3 hN3_tail ρ hρ hΔN hΔI
  refine ⟨?_, ?_⟩
  · by_contra h
    exact absurd (hN1 ρ ⟨hρ, not_lt.1 h⟩) (not_lt.2 hΔN.le)
  · by_contra h
    rcases le_or_gt ρ 10 with h10 | h10
    · linarith [hN3 ρ ⟨not_lt.1 h, h10⟩]
    · linarith [hN3_tail ρ (by linarith)]

/-- **Lemma N5.2 at `p = 0`, positive side** (mirror of `N7b.PhiA_zero_nonpos`): with
`σ^{1,A}(0) = a(0)²/2 − ρ (1 − a(0)) > 0`, `Δ_I > 0` (`prop:IR`) gives `Φ(0) > 0`
(`NumericalReductions.N5_sign_at_zero`). -/
theorem PhiA_zero_pos {ρ : ℝ} (hρ : 0 < ρ) (hI : 0 < ΔI ρ)
    (hσ : 0 < E1A ρ 0 ^ 2 / 2 - ρ * (1 - E1A ρ 0)) : 0 < PhiA ρ 0 := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hV1A0, -, -, -, -⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  have hAB := (xA_bounds hSM hρ le_rfl zero_lt_one).1
  have hA1 : E1A ρ 0 < 1 := by simp only [V1A] at hV1A0; linarith
  have hF : 0 < Asymmetric.F1A ρ (E1A ρ 0) (E1B ρ 0) 0 0 := by
    unfold Asymmetric.F1A; linarith
  have h := NumericalReductions.N5_sign_at_zero (C := E0B ρ 0) hρ hA1 hAB hF he0I hqI
  exact h.1.2 hI

/-- **Main part** (`PointFactsStatement`): the pointwise inputs of the barrier argument on
`[0, p̄]`, for `ρ ∈ (0.1113, 0.1707)`
with `Δ_I > 0` and a zero `p̄ ∈ (0, p*_{BA})` of `D` (`nlem:crossingPoint`):
* `p̄ < 1/8` from `N2PCert` (`D < 0` on `[1/8, p*_S]`, `p*_{BA} < p*_S` by Proposition 7 `prop:compSS`);
* `RegPt` and N4 (`Z > 0`) on `[0, p̄]` from `hN4` (N4 below the zeros of `D`, the form of
  `MainTheorem.prop_alleq_N4z`);
* `0 < a < b < 1` (Proposition 6 `prop:e1Ae1B`) and `V^{0,B}_A > 0` (constraints of Problem S1,
  `prob:ODE1pe`); `F^p > 0` on the lower branch (Proposition 4 `prop:uniqeq1p`);
* `Φ > 0`: `hN5` on `(0, p̄]`, and at `p = 0` by Lemma N5.2 (`PhiA_zero_pos`), whose
  `σ^{1,A}(0) > 0` is `F^{1,A} = (E^{1,A}_A)′ F^p` with `(E^{1,A}_A)′(0) > b − a > 0` (N4);
* `η > 0` (H_g) from `EtaCert`, since `p̄ < 1/8`;
* the derivatives of `v⁰_s` and of `m` along the branch (`N7b.hasDeriv_v0s`, `hasDeriv_dsdv`);
* the junction `J = (p̄, V⁰_S(p̄))`: (J1) `G_M > 0` from N2(b) (`N7_J1_pos_iff`), (J2) slack `> 0`
  from `hN7_J2` (`N7_J2_strict`), and `V⁰_S(p̄) > 0` (Problem 1 `prob:ODEsyme`), as in the proof
  of Proposition 8 (`nprop:alleq`), Lemma F.3 (ii) (`nlem:mixing`).

This is `PointFactsStatementN4z`; `pointFacts` (`PointFactsStatement`, N4 on `(0, 3]`) follows. -/
theorem pointFacts_N4z : PointFactsStatementN4z := by
  intro hN2ii hN4 hN5 hN7_J2 hN2P hEta ρ pb hρI hΔI hpb hDpb
  have hSM := oneDimStableManifoldStatement
  have hρ : 0 < ρ := by linarith [hρI.1]
  have hsmall : ρ ≤ 1707 / 10000 := hρI.2.le
  have hρIcc : ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000) := ⟨hρI.1.le, hρI.2.le⟩
  have hAS := pStarA_lt_pStarS hρ
  -- `p̄ < 1/8` (N2P)
  have hpb8 : pb < 1 / 8 := by
    by_contra h
    exact (hN2P ρ hρIcc pb ⟨not_lt.1 h, (hpb.2.trans hAS).le⟩).ne hDpb
  have hlow : ∀ q ∈ Icc 0 pb, q ∈ Ico 0 (pStarA ρ) := fun q hq => ⟨hq.1, hq.2.trans_lt hpb.2⟩
  have hreg : ∀ q ∈ Icc 0 pb, RegPt ρ q := fun q hq => RegPt.of_lower hρ (hlow q hq)
  -- N4
  have hZ : ∀ q ∈ Icc 0 pb, 0 < Zq ρ q := fun q hq => by
    have := hN4 ρ hρI pb hpb hDpb q hq
    simp only [Zq]; linarith
  -- branch bounds
  have hbnd : ∀ q ∈ Icc 0 pb,
      0 < E1A ρ q ∧ E1A ρ q < E1B ρ q ∧ E1B ρ q < 1 ∧ 0 < V0B ρ q := by
    intro q hq
    have hne : q ≠ pStarA ρ := (hlow q hq).2.ne
    have h1 : q < 1 := (hlow q hq).2.trans (pStarA_lt_one hρ)
    have hadm := (solA_spec hSM hρ hq.1 h1 hne).adm 0 le_rfl
    have hxb := xA_bounds hSM hρ hq.1 h1
    have hxq : xA ρ q = solA ρ q 0 := by simp [xA, hne]
    refine ⟨?_, hxb.1, hxb.2.2.1, ?_⟩
    · simp only [E1A, hxq]; exact hadm.e1A_pos
    · simp only [V0B, E1B, E0B, hxq]; linarith [hadm.e0B_lt]
  have hFp : ∀ q ∈ Icc 0 pb, 0 < Fpq ρ q := fun q hq => lower_Fp_pos hSM hρ q (hlow q hq)
  have hba : ∀ q ∈ Icc 0 pb, E1B ρ q - E1A ρ q ≠ 0 := fun q hq =>
    (sub_pos.2 (hbnd q hq).2.1).ne'
  have hdsdv : ∀ q ∈ Icc 0 pb, 0 < dsdv ρ q := fun q hq =>
    div_pos (sub_pos.2 (hbnd q hq).2.1) (hZ q hq)
  -- `Φ(0) > 0`: `σ^{1,A}(0) = (E^{1,A}_A)′(0) · F^p(0) > 0`
  have h0 : (0 : ℝ) ∈ Icc 0 pb := ⟨le_rfl, hpb.1.le⟩
  have hΦ0 : 0 < PhiA ρ 0 := by
    have hsl : 0 < slopeA ρ 0 := by
      have := hZ 0 h0
      simp only [Zq, sub_zero, one_mul] at this
      linarith [(hbnd 0 h0).2.1]
    have hF : slopeA ρ 0 * Fpq ρ 0 = F1Aq ρ 0 := by
      change F1Aq ρ 0 / Fpq ρ 0 * Fpq ρ 0 = F1Aq ρ 0
      exact div_mul_cancel₀ _ (hFp 0 h0).ne'
    have hpos : 0 < F1Aq ρ 0 := hF ▸ mul_pos hsl (hFp 0 h0)
    refine PhiA_zero_pos hρ hΔI ?_
    simp only [F1Aq, Asymmetric.F1A, zero_mul, add_zero] at hpos
    linarith
  -- the junction (J1), (J2) and `V⁰_S(p̄) > 0` (as in the proof of `prop_alleq`)
  have hpbS : pb ∈ Ioo 0 (pStarS ρ) := ⟨hpb.1, hpb.2.trans hAS⟩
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
    have := hN4 ρ hρI pb hpb hDpb pb ⟨hpb.1.le, le_rfl⟩; rw [hEA] at this; linarith
  have hGeq : GM ρ pb (V0S ρ pb) = thetaMix 1 ρ pb e0 e (1 - e)
      ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
    simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
  have hsig' : 0 < e0 - pb * e := by
    have : 0 < (1 - pb) * (e0 - pb * e) := hσ
    exact pos_of_mul_pos_right this (by linarith [hpb.2, pStarA_lt_one hρ])
  have hJ1 : 0 < GM ρ pb (V0S ρ pb) := by
    rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
    exact hN2ii ρ ⟨hρ, hsmall⟩ pb ⟨hpb.1.le, hpb.2⟩ hDpb
  have hJ2 : 0 < slackM ρ pb (V0S ρ pb) := by
    have h := (N7_J2_strict hS hN4pb (by linarith [hpb.2, pStarA_lt_one hρ]) hsig').2
      (by have := hN7_J2 ρ ⟨hρ, hsmall⟩ pb ⟨hpb.1.le, hpb.2⟩ hDpb; linarith)
    rw [← hGeq] at h
    have he0M : e0M ρ pb (V0S ρ pb) = e0 := by
      simp only [e0M, V1A, V0S, hEA]; ring
    simp only [slackM, he0M, hEA]; linarith
  have hV0S : 0 < V0S ρ pb := by simp only [V0S]; linarith
  refine
    { rho_pos := hρ
      pb_pos := hpb.1
      pb_lt := hpb.2
      pb_lt_eighth := hpb8
      reg := fun q hq => ⟨hreg q hq, hZ q hq⟩
      bounds := hbnd
      Fp_pos := hFp
      Phi_pos := fun q hq => ?_
      eta_pos := fun q hq => hEta ρ hρIcc q ⟨hq.1, by linarith [hq.2]⟩
      dv0s := fun q hq => hasDeriv_v0s hSM hρ (hreg q hq) (hba q hq)
      dmG := fun q hq => ?_
      J1 := hJ1
      J2 := hJ2
      V0S_pos := hV0S }
  · -- `Φ > 0`: N5 on `(0, p̄]`, Lemma N5.2 at `0`
    rcases hq.1.lt_or_eq with hq0 | hq0
    · exact hN5 ρ hρIcc hΔI q ⟨hq0, hq.2.trans_lt hpbS.2⟩
    · rw [← hq0]; exact hΦ0
  · -- the hazard-zero curve `m` (quotient rule; `dsdv + 1 > 0`)
    have hq' := hreg q hq
    have hd : dsdv ρ q + 1 ≠ 0 := by linarith [hdsdv q hq]
    have hv := hasDeriv_v0s hSM hρ hq' (hba q hq)
    have ha := hasDeriv_E1A hSM hρ hq'
    have hs := hasDeriv_dsdv hSM hρ hq' (hZ q hq).ne'
    have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := hasDerivWithinAt_id q _
    have hnum := (((hasDerivWithinAt_const q (Ici 0) (1 : ℝ)).sub ha).sub hv).sub (hid.mul ha)
    have := hv.add (hnum.div (hs.add_const 1) hd)
    unfold mG
    refine this.congr_deriv ?_
    simp only [mGD, Pi.sub_apply, Pi.mul_apply]
    ring

/-- **Main part** (`PointFactsStatement`, with N4 on its certified range `(0, 3]` × lower
branch): `pointFacts_N4z` with N4 restricted by `MainTheorem.N4z_of_N4` (Proposition 12 `prop:charmix`,
Proposition 8 `nprop:alleq`). -/
theorem pointFacts : PointFactsStatement := fun hN2ii hN4 =>
  pointFacts_N4z hN2ii (N4z_of_N4 hN4)

end RevealingRR.N7a
