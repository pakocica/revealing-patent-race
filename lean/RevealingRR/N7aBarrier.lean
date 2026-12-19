import RevealingRR.N7aInterface
import RevealingRR.MixedPhase

/-!
# N7(a), piece D: the barrier argument

Paper labels: Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`, Lemma F.3 `nlem:mixing` (ii).

* `barrier : BarrierStatement`: the clamped band ODE of piece A, started at the junction
  `V⁰_S(p̄)`, never touches the band's edges `v⁰_s + ε`, `m` nor the line `v⁰ = 0` on `[0, p̄]`
  (downward real induction `MixedPhase.backward_induction`; at a first touching point the right
  derivative of the gap would be `≥ 0`, against the slack barrier of `BandData`, the hazard barrier
  `etaP > 0`, and the sign of `mixRHS` on the line `v⁰ = 0`). So the clamp is the identity along it and it solves `mixRHS`.
* `n7a_of_statements_N4z`: N7(a) (`N7aStatement`, the type of `hN7a`) from the statements of
  pieces A, B, C and the certified hypotheses of `MainTheorem.prop_alleq_SM''`, with N4 only where
  it is used, and the two new ones `N2PCert`, `EtaCert`; `n7a_of_statements`, the same with N4 on
  `(0, 3]`.
-/

namespace RevealingRR.N7a

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.N7b

/-- A function continuous within `[a, b]` at `t ∈ [a, b)` and positive on `(t, b]` is `≥ 0` at
`t`. -/
theorem nonneg_of_pos_Ioc {f : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hc : ContinuousWithinAt f (Icc a b) t) (hpos : ∀ x ∈ Ioc t b, 0 < f x) : 0 ≤ f t := by
  have h : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
    hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT_of_mem ht)
  exact ge_of_tendsto h (by
    filter_upwards [Ioc_mem_nhdsGT ht.2] with x hx using (hpos x hx).le)

/-- First touching point: if `φ t = 0`, `φ > 0` on `(t, b]` and `φ` has right derivative `d` at
`t`, then `0 ≤ d`. -/
theorem rderiv_nonneg_of_zero {φ : ℝ → ℝ} {d t b : ℝ} (htb : t < b)
    (hd : HasDerivWithinAt φ d (Ici t) t) (h0 : φ t = 0) (hpos : ∀ x ∈ Ioc t b, 0 < φ x) :
    0 ≤ d :=
  rderiv_nonneg hd (by
    filter_upwards [Ioc_mem_nhdsGT htb] with x hx
    rw [h0]; exact (hpos x hx).le)

/-- **Piece D: the barrier argument** (N7(a) of Proposition 12 `prop:charmix` / Proposition 8 `nprop:alleq`). The solution of the clamped
band ODE (piece A) through the junction `(p̄, V⁰_S(p̄))` stays strictly inside the band
`v⁰_s + ε < V < m` and strictly above `0` on `[0, p̄]`, hence solves `mixRHS` there with
`G_M > 0`, slack `> 0` and `0 < V < V^{1,A}_A`. -/
theorem barrier : BarrierStatement := by
  intro hA ρ pb ε hC hB
  obtain ⟨σ, hσ, hσle⟩ := hB.sigma
  obtain ⟨V, hVb, hV⟩ := hA 0 pb σ (V0S ρ pb) (n0M ρ) (n1M ρ) (n2M ρ) (fun q => 1 - q)
    (s0M ρ) (s1M ρ) (fun q => v0s ρ q + ε) (mG ρ) hC.pb_pos hσ hB.c_n0 hB.c_n1 hB.c_n2
    (continuousOn_const.sub continuousOn_id) hB.c_s0 hB.c_s1 (hB.c_lo.add continuousOn_const)
    hB.c_hi (fun q hq => (hB.lo_lt_hi q hq).le) hσle
  have hVc : ∀ q ∈ Icc 0 pb, ContinuousWithinAt V (Icc 0 pb) q :=
    fun q hq => (hV q hq).continuousWithinAt
  -- on the band the clamp is the identity and the clamped field is `mixRHS`
  have hfield : ∀ q ∈ Icc 0 pb, v0s ρ q + ε ≤ V q → V q ≤ mG ρ q →
      HasDerivWithinAt V (mixRHS ρ q (V q)) (Icc 0 pb) q := by
    intro q hq h1 h2
    have h := hV q hq
    rwa [bandClamp_of_mem (lo := fun q => v0s ρ q + ε) (hi := mG ρ) h1 h2,
      ← hB.ql q hq (V q)] at h
  have hP : ∀ t ∈ Icc 0 pb, v0s ρ t + ε < V t ∧ V t < mG ρ t ∧ 0 < V t := by
    refine MixedPhase.backward_induction (P := fun t => v0s ρ t + ε < V t ∧ V t < mG ρ t ∧
      0 < V t) hC.pb_pos.le ?_ ?_ ?_
    · -- the junction is strictly inside
      simp only [hVb]; exact ⟨hB.junction.1, hB.junction.2, hC.V0S_pos⟩
    · -- closure from the right: a first touching point is excluded by the three barriers
      intro t ht hright
      have htI : t ∈ Icc 0 pb := Ico_subset_Icc_self ht
      have hct := hVc t htI
      have h1 : v0s ρ t + ε ≤ V t := by
        have := nonneg_of_pos_Ioc ht (hct.sub ((hB.c_lo t htI).add continuousWithinAt_const))
          (fun x hx => sub_pos.2 (hright x hx).1)
        simpa using this
      have h2 : V t ≤ mG ρ t := by
        have := nonneg_of_pos_Ioc ht ((hB.c_hi t htI).sub hct)
          (fun x hx => sub_pos.2 (hright x hx).2.1)
        simpa using this
      have h3 : 0 ≤ V t := nonneg_of_pos_Ioc ht hct (fun x hx => (hright x hx).2.2)
      have hIci : Icc 0 pb ∈ 𝓝[Ici t] t :=
        mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)
      have hd : HasDerivWithinAt V (mixRHS ρ t (V t)) (Ici t) t :=
        (hfield t htI h1 h2).mono_of_mem_nhdsWithin hIci
      have hsub : Ici t ⊆ Ici 0 := Ici_subset_Ici.2 ht.1
      refine ⟨lt_of_le_of_ne h1 fun heq => ?_, lt_of_le_of_ne h2 fun heq => ?_,
        lt_of_le_of_ne h3 fun heq => ?_⟩
      · -- (i) slack barrier: `φ = V − (v⁰_s + ε)`, `φ′ = mixRHS(t, v⁰_s + ε) − v0sD < 0`
        have hφ := hd.sub (((hC.dv0s t htI).mono hsub).add_const ε)
        have := rderiv_nonneg_of_zero ht.2 hφ (by simp [heq])
          (fun x hx => sub_pos.2 (hright x hx).1)
        rw [← heq] at this
        linarith [hB.slack_barrier t htI]
      · -- (ii) hazard barrier H_g: `φ = m − V`, `φ′ = mGD − mixRHS(t, m) = −etaP < 0`
        have hφ := ((hC.dmG t htI).mono hsub).sub hd
        have := rderiv_nonneg_of_zero ht.2 hφ (by simp [heq])
          (fun x hx => sub_pos.2 (hright x hx).2.1)
        rw [heq] at this
        have he := hC.eta_pos t htI
        unfold etaP at he
        linarith
      · -- (iii) the line `v⁰ = 0`: `φ = V`, `φ′ = mixRHS(t, 0) < 0`
        have := rderiv_nonneg_of_zero ht.2 hd heq.symm (fun x hx => (hright x hx).2.2)
        rw [← heq] at this
        obtain ⟨ha, hab, hb1, hV0B⟩ := hC.bounds t htI
        have hGM : 0 ≤ GM ρ t 0 := hB.GM_nonneg t htI 0 (heq ▸ h2)
        have hsl : 0 < slackM ρ t 0 :=
          hB.slack_pos t htI 0 (by linarith [hB.eps_pos, heq ▸ h1])
        have h1t : 0 < 1 - t := by linarith [hC.pb_lt_eighth, ht.2]
        have he0 : 0 < e0M ρ t 0 := by simp only [e0M, V1A]; linarith
        have hnum : 0 < e0M ρ t 0 ^ 2 / 2 + GM ρ t 0 * V0B ρ t -
            (ρ + GM ρ t 0 + t * E1A ρ t) * 0 := by
          have := mul_nonneg hGM hV0B.le
          nlinarith [sq_pos_of_pos he0]
        have hneg : mixRHS ρ t 0 < 0 := by
          unfold mixRHS
          exact div_neg_of_neg_of_pos (neg_neg_of_pos hnum) (mul_pos h1t hsl)
        linarith
    · -- left step: strict inequalities persist to the left (continuity within `[0, p̄]`)
      intro t ht hPt
      have htI : t ∈ Icc 0 pb := Ioc_subset_Icc_self ht
      have hct := hVc t htI
      have e1 : ∀ᶠ x in 𝓝[Icc 0 pb] t, v0s ρ x + ε < V x :=
        ((hB.c_lo t htI).add continuousWithinAt_const).eventually_lt hct hPt.1
      have e2 : ∀ᶠ x in 𝓝[Icc 0 pb] t, V x < mG ρ x :=
        hct.eventually_lt (hB.c_hi t htI) hPt.2.1
      have e3 : ∀ᶠ x in 𝓝[Icc 0 pb] t, 0 < V x :=
        continuousWithinAt_const.eventually_lt hct hPt.2.2
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (e1.and (e2.and e3))
      refine ⟨min (δ / 2) t, lt_min (half_pos hδ) ht.1, fun x hx => hsub ⟨?_, ?_⟩⟩
      · have := min_le_left (δ / 2) t
        rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
        constructor <;> linarith [hx.1, hx.2]
      · have := min_le_right (δ / 2) t
        exact ⟨by linarith [hx.1], hx.2.trans ht.2⟩
  refine ⟨V, hVb, fun p hp => hfield p hp (hP p hp).1.le (hP p hp).2.1.le, fun p hp => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hP p hp
  have hGM := hB.GM_pos p hp (V p) h2
  have hsl := hB.slack_pos p hp (V p) (by linarith [hB.eps_pos])
  refine ⟨hGM, hsl, h3, ?_⟩
  have ha := (hC.bounds p hp).1
  have : slackM ρ p (V p) = V1A ρ p - V p - p * E1A ρ p - GM ρ p (V p) := by
    simp only [slackM, e0M]
  nlinarith [mul_nonneg hp.1 ha.le]

/-- **N7(a) from the pieces** (Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`; the hypothesis
`hN7a` of `MainTheorem.prop_alleq_SM''`). From the statements of pieces A (`BandODEStatement`),
B (`BandDataStatement`), C (`PointFactsStatement`, `RhoRangeStatement`), the certified hypotheses
`hN1`, `hN2`, `hN3`, `hN3_tail`, `hN4`, `hN5`, `hN7_J2` of `prop_alleq_SM''` (verbatim) and the
new certified inputs `hN2P : N2PCert`, `hEta : EtaCert`. The solution is the barrier solution of
`barrier`; `G_M(0) < e⁰_M(0)` is `slack(0) > 0`.

Here `hC` is `PointFactsStatementN4z` and `hN4` is N4 only where it is used (N4 on `[0, p̄]` below
the zeros `p̄ ∈ (0, p*_{BA})` of `D`, `MainTheorem.prop_alleq_N4z`). -/
theorem n7a_of_statements_N4z (hA : BandODEStatement) (hB : BandDataStatement)
    (hC : PointFactsStatementN4z) (hR : RhoRangeStatement)
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N2PCert) (hEta : EtaCert) : N7aStatement := by
  intro ρ hρ hN hI pb hpb hD
  have hρr := hR hN1.1 hN3.2.1 hN3_tail ρ hρ hN hI
  have hPF := hC (fun ρ hρ => (hN2 ρ hρ).2) hN4 hN5 hN7_J2 hN2P hEta ρ pb hρr hI hpb hD
  obtain ⟨ε, hBD⟩ := hB ρ pb hPF
  obtain ⟨V, hVb, hVd, hVp⟩ := barrier hA ρ pb ε hPF hBD
  refine ⟨V, hVb, hVd, fun p hp => hVp p (Ico_subset_Icc_self hp), ?_⟩
  obtain ⟨-, hsl, -, -⟩ := hVp 0 ⟨le_rfl, hPF.pb_pos.le⟩
  simp only [slackM, zero_mul, sub_zero] at hsl
  linarith

/-- **N7(a) from the pieces** (Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`; the hypothesis
`hN7a` of `MainTheorem.prop_alleq_SM''`), with piece C as `PointFactsStatement` and `hN4` on its
certified range (`(0, 3]` × lower branch): `n7a_of_statements_N4z`, N4 restricted by
`MainTheorem.N4z_of_N4`. -/
theorem n7a_of_statements (hA : BandODEStatement) (hB : BandDataStatement)
    (hC : PointFactsStatement) (hR : RhoRangeStatement)
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    (hN2P : N2PCert) (hEta : EtaCert) : N7aStatement :=
  n7a_of_statements_N4z hA hB (fun hN2ii _ => hC hN2ii hN4) hR hN1 hN2 hN3 hN3_tail (N4z_of_N4 hN4)
    hN5 hN7_J2 hN2P hEta

end RevealingRR.N7a
