import RevealingRR.D4ii

/-!
# N7(b), analytic part I: the junction (Proposition 12 (i)) for every `ρ`, and no permanent mixing

`MainTheorem.prop_alleq` takes N7(b) as the single hypothesis `hN7b` ("for `ρ ≥ ρ_I` every
randomizing path has `G(0) ≥ E⁰(0)`"), which bundles the numerical fact with the analytic step from
it to non-existence. This file and `N7bStrip.lean` prove that step; `MainTheoremN7b.lean` restates
Proposition 8 `nprop:alleq` with `hN7b` replaced by the numerical hypotheses in the form the
certificates check.

* `junction`: **Proposition 12 (i) `prop:charmix` for every `ρ > 0`** (`charmix_main` without N2(a)).
  An equilibrium path that randomizes and stops revealing has `T = revEnd g > 0`, `g = 0` after
  `T`, `v¹_T = V^{1,A}_A(p_T)`, `D(p_T) = 0`, `p_T ∈ (0, p*_S]`; if `D(p*_S) ≠ 0`, then
  `p_T < p*_S` and `v⁰_T = V⁰_S(p_T)` (`junction_lt`).
* `no_rand_of_nocand`: if `D > 0` on `[0, p*_S]` (no junction candidate), no equilibrium path
  randomizes and stops.
* `stops_of_noSteady`: **Lemma F.3 (i) `nlem:mixing` for `ρ ≥ ρ_I`, up to its residual.** The
  phase-plane argument of `D4ii.D4ii_of_N5`, without N5: a path that reveals at arbitrarily late times
  converges, `p_t → P`, `G(p_t) → g`. If `g = 0`, the limit is the symmetric critical point and
  `D(p*_S) = 0` (Lemma N5.3), excluded by `D(p*_S) ≠ 0`. If `g > 0`, the limit is a critical point
  of the planar mixing system: `Φ(P) = 0`, `P ∈ (0, 19/20]`, `G_crit(P) = g`, slack `→ 0`. For
  `ρ > ρ_I` such a point exists (`Φ(0) < 0`); `hsteady` is the remaining step, discharged in
  `N7bSource.lean` when that point is a source (trace and determinant of the Jacobian `> 0`).
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- **Proposition `prop:charmix` (i) for every `ρ > 0`** (the junction). An equilibrium path that
randomizes and stops revealing ends its revelation phase at `T = revEnd g > 0`, with `g = 0` on
`[T, ∞)`, `g > 0` arbitrarily close to `T` from the left, indifference `v¹_T = V^{1,A}_A(p_T)`,
and the junction belief `p_T ∈ (0, p*_S]` a zero of `D`. As `charmix_main`, but without N2(a)
(`V^{1,A}_A` continuous on `[0, p*_S]` is `hRegC_of_SM`). -/
theorem junction (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) :
    0 < revEnd (fun t => G (p t)) ∧ (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
      (∀ ε, 0 < ε → ε ≤ revEnd (fun t => G (p t)) →
        ∃ s, revEnd (fun t => G (p t)) - ε < s ∧ s < revEnd (fun t => G (p t)) ∧ 0 < G (p s)) ∧
      v1 (revEnd fun t => G (p t)) = V1A ρ (p (revEnd fun t => G (p t))) ∧
      D ρ (p (revEnd fun t => G (p t))) = 0 ∧ 0 < p (revEnd fun t => G (p t)) ∧
      p (revEnd fun t => G (p t)) ≤ pStarS ρ := by
  set T := revEnd fun t => G (p t)
  have hcont : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ)) :=
    continuousOn_const.sub (hRegC_of_SM hSM ρ hρ)
  have hM := hP.path
  have hB := hM.belief
  obtain ⟨hTpos, hzero, hnear⟩ := revEnd_spec (g := fun t => G (p t)) hM.G_nonneg hM.G_rcont
    hstop hrand
  have hmaps : ∀ s, 0 ≤ s → p s ∈ Icc 0 (pStarS ρ) := fun s hs =>
    ⟨hB.nonneg s (mem_Ici.2 hs), hP.le_pStarS hρ hTpos.le hzero hs⟩
  have hv1T : v1 T = V1A ρ (p T) := by
    have hTn : Ici (0 : ℝ) ∈ 𝓝 T := Ici_mem_nhds hTpos
    have hc1 : ContinuousAt v1 T := hM.v1_cont.continuousAt hTn
    have hc2 : ContinuousAt (fun s => V1A ρ (p s)) T := by
      have hcw : ContinuousWithinAt (fun s => V1A ρ (p s)) (Ici 0) T :=
        ContinuousWithinAt.comp (g := V1A ρ) (hcont (p T) (hmaps T hTpos.le))
          (hB.cont T (mem_Ici.2 hTpos.le)) (fun s hs => hmaps s hs)
      exact hcw.continuousAt hTn
    by_contra hne
    have hev : ∀ᶠ s in 𝓝 T, v1 s - V1A ρ (p s) ≠ 0 :=
      (hc1.sub hc2).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨s, hs1, hs2, hs3⟩ := hnear (min δ T) (lt_min hδ hTpos) (min_le_right _ _)
    have hs0 : 0 ≤ s := by have := min_le_right δ T; linarith
    have hds : dist s T < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      have := min_le_left δ T; linarith
    exact hball hds (sub_eq_zero.2 (hM.indiff s hs0 hs3))
  have hDT : D ρ (p T) = 0 := by
    have := hP.v1_eq hSM hρ hTpos.le hzero le_rfl
    simp only [D]; linarith
  exact ⟨hTpos, hzero, hnear, hv1T, hDT, hB.pos_of_G_lt hP.notIR hTpos, (hmaps T hTpos.le).2⟩

/-- **The junction is a zero of `D` in `(0, p*_S)`** when `D(p*_S) ≠ 0` (true for `ρ < ρ_I` by
N2(a), and in both N7(b) certificates), and then `v⁰_T = V⁰_S(p_T)`
(Proposition 2 `prop:uniqeq`). -/
theorem junction_lt (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) (hDS : D ρ (pStarS ρ) ≠ 0) :
    p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarS ρ) ∧
      v0 (revEnd fun t => G (p t)) = V0S ρ (p (revEnd fun t => G (p t))) := by
  obtain ⟨hT, hz, -, -, hDT, hp0, hpS⟩ := junction hSM hρ hP hrand hstop
  have hlt : p (revEnd fun t => G (p t)) < pStarS ρ :=
    lt_of_le_of_ne hpS fun h => hDS (h ▸ hDT)
  exact ⟨⟨hp0, hlt⟩, hP.v0_eq_at hSM hρ hT.le hz hlt⟩

/-- **No junction candidate, no randomizing path**: if `D > 0` on `[0, p*_S]`, no equilibrium
path randomizes and stops revealing (Proposition 12 (i) `prop:charmix`). -/
theorem no_rand_of_nocand (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hnc : ∀ q ∈ Icc 0 (pStarS ρ), 0 < D ρ q) (hP : IsEqPath ρ p E0 E1 G v0 v1)
    (hrand : Randomizes p G) (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  obtain ⟨-, -, -, -, hDT, hp0, hpS⟩ := junction hSM hρ hP hrand hstop
  exact absurd hDT (hnc _ ⟨hp0.le, hpS⟩).ne'

/-- **No zero of `D`, no randomizing path**: if `D ≠ 0` on `[0, p*_S]`, no equilibrium path
randomizes and stops revealing (Proposition 12 (i) `prop:charmix`). -/
theorem no_rand_of_noZero (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hnz : ∀ q ∈ Icc 0 (pStarS ρ), D ρ q ≠ 0) (hP : IsEqPath ρ p E0 E1 G v0 v1)
    (hrand : Randomizes p G) (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  obtain ⟨-, -, -, -, hDT, hp0, hpS⟩ := junction hSM hρ hP hrand hstop
  exact hnz _ ⟨hp0.le, hpS⟩ hDT

/-- **Lemma F.3 (i) `nlem:mixing` up to its residual, for every `ρ`** (the argument of
`D4ii.D4ii_of_N5` without N5). If `D(p*_S) ≠ 0` and the path does not converge, with positive
limiting hazard, to a critical point of the planar mixing system (`hsteady`: `p_t → P`,
`G(p_t) → g > 0`, `E⁰ − pE¹ − G → 0`, with `Φ(P) = 0`, `G_crit(P) = g`, `P ∈ (0, 19/20]`), then it
stops revealing in finite time. -/
theorem stops_of_noSteady (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hDS : D ρ (pStarS ρ) ≠ 0) (hP : IsEqPath ρ p E0 E1 G v0 v1)
    (hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False) :
    ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
  by_contra hno
  have hM := hP.path
  have hB := hM.belief
  have hlate : RevealsLate p G := by
    intro T₀ hT₀
    by_contra h
    push Not at h
    exact hno ⟨T₀, hT₀, fun t ht => le_antisymm (h t ht) (hM.G_nonneg t (hT₀.trans ht))⟩
  have hfreq : ∃ᶠ t in atTop, 0 < G (p t) := by
    rw [frequently_atTop]
    intro T
    obtain ⟨t, ht, hg⟩ := hlate (max T 0) (le_max_right _ _)
    exact ⟨t, (le_max_left _ _).trans ht, hg⟩
  -- 1. the belief is monotone and bounded, so it converges
  obtain ⟨P, hpP, hle⟩ : ∃ P, Tendsto p atTop (𝓝 P) ∧ ∀ t, 0 ≤ t → p t ≤ P := by
    have hqm : Monotone (fun t => p (max t 0)) := fun s t hst =>
      hB.monotoneOn (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
        (max_le_max hst le_rfl)
    have hqb : BddAbove (range fun t => p (max t 0)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (hB.lt_one _ (mem_Ici.2 (le_max_right _ _))).le⟩
    refine ⟨_, (tendsto_atTop_ciSup hqm hqb).congr' ?_, fun t ht => ?_⟩
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [max_eq_left ht]
    · have := le_ciSup hqb t
      simp only [max_eq_left ht] at this
      exact this
  have hPpos : 0 < P :=
    lt_of_lt_of_le (hB.pos_of_G_lt hP.notIR one_pos) (hle 1 zero_le_one)
  have hP1 : P ≤ 1 :=
    le_of_tendsto hpP (eventually_atTop.2 ⟨0, fun t ht => (hB.lt_one t (mem_Ici.2 ht)).le⟩)
  -- revealing times have belief `< 19/20` (`reveal_lt_19_20`), so `P ≤ 19/20`
  have hPX : P ≤ 19 / 20 := by
    by_contra h
    push Not at h
    obtain ⟨t, ⟨hgt, ht⟩, hpt⟩ := ((hfreq.and_eventually (eventually_ge_atTop 0)).and_eventually
      (hpP.eventually (lt_mem_nhds h))).exists
    exact absurd (reveal_lt_19_20 hSM hρ hP ht hgt) (not_lt.2 hpt.le)
  have hX1 : (19 / 20 : ℝ) < 1 := by norm_num
  -- 2. the hazard converges (piecewise continuity of `G`)
  obtain ⟨g, hg⟩ : ∃ g, Tendsto (fun t => G (p t)) atTop (𝓝 g) := by
    by_cases hreach : ∃ t₀, 0 ≤ t₀ ∧ p t₀ = P
    · obtain ⟨t₀, ht₀, hpt₀⟩ := hreach
      refine ⟨G P, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hpt : p t = P := le_antisymm (hle t (ht₀.trans ht))
        (hpt₀ ▸ hB.monotoneOn (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans ht)) ht)
      rw [hpt]
    · push Not at hreach
      obtain ⟨l, hl⟩ := hP.G_pw.2.1 P ⟨hPpos, hP1⟩
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨hpP, ?_⟩)⟩
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact lt_of_le_of_ne (hle t ht) (hreach t ht)
  have hg0 : 0 ≤ g := ge_of_tendsto hg (eventually_atTop.2 ⟨0, fun t ht => hM.G_nonneg t ht⟩)
  -- 3. the stationary equations at the limit
  have hfoc1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by
    have := hM.foc1 t ht; linarith
  have hfoc0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by
    have := hM.foc0 t ht; linarith
  have hVB : ∀ t, 0 ≤ t → |V1B ρ (p t)| ≤ 2 ∧ |V0B ρ (p t)| ≤ 2 := fun t ht => by
    obtain ⟨-, h1, h2, h3, h4⟩ :=
      xA_bounds hSM hρ (hB.nonneg t (mem_Ici.2 ht)) (hB.lt_one t (mem_Ici.2 ht))
    simp only [V1B, V0B]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hprod : ∀ V : ℝ → ℝ, (∀ t, 0 ≤ t → |V (p t)| ≤ 2) →
      (g = 0 ∨ Tendsto (fun t => V (p t)) atTop (𝓝 (V P))) →
      Tendsto (fun t => G (p t) * V (p t)) atTop (𝓝 (g * V P)) := by
    intro V hV hcase
    rcases hcase with h0 | hc
    · subst h0
      rw [zero_mul]
      have h2 : Tendsto (fun t => |G (p t)| * 2) atTop (𝓝 0) := by
        simpa using hg.abs.mul_const 2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg _)
    · exact hg.mul hc
  -- the products `G · V^{1,B}_A`, `G · V^{0,B}_A` converge (bounded if `g = 0`; continuity of the
  -- branch on `[0, p*_S]` if `g > 0`)
  have hcontV : 0 < g → Tendsto (fun t => V1B ρ (p t)) atTop (𝓝 (V1B ρ P)) ∧
      Tendsto (fun t => V0B ρ (p t)) atTop (𝓝 (V0B ρ P)) := by
    intro hgpos
    have hw : Tendsto p atTop (𝓝[Icc 0 (19 / 20)] P) := tendsto_nhdsWithin_iff.2 ⟨hpP,
      eventually_atTop.2 ⟨0, fun t ht => ⟨hB.nonneg t (mem_Ici.2 ht), (hle t ht).trans hPX⟩⟩⟩
    have hcx : ∀ i, Tendsto (fun t => xA ρ (p t) i) atTop (𝓝 (xA ρ P i)) := fun i =>
      ((xA_coord_contOn hSM hρ i hX1) P ⟨hPpos.le, hPX⟩).tendsto.comp hw
    exact ⟨(hcx 1).const_sub 1, ((hcx 1).const_sub 1).sub (hcx 2)⟩
  have h1 : Tendsto (fun t => G (p t) * V1B ρ (p t)) atTop (𝓝 (g * V1B ρ P)) :=
    hprod (V1B ρ) (fun t ht => (hVB t ht).1) (hg0.eq_or_lt.imp Eq.symm fun h => (hcontV h).1)
  have h0 : Tendsto (fun t => G (p t) * V0B ρ (p t)) atTop (𝓝 (g * V0B ρ P)) :=
    hprod (V0B ρ) (fun t ht => (hVB t ht).2) (hg0.eq_or_lt.imp Eq.symm fun h => (hcontV h).2)
  -- 3. the values converge (`tendsto_of_bounded_quadODE`)
  have hv1b : ∀ t, 0 ≤ t → |v1 t| ≤ 1 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hP.cons t ht; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hv0b : ∀ t, 0 ≤ t → |v0 t| ≤ 1 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hP.cons t ht; exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨a, ha⟩ := tendsto_of_bounded_quadODE (u := v1) (c2 := fun t => -(1 / 2 + p t))
    (c1 := fun t => 1 + ρ + G (p t) + p t) (c0 := fun t => -1 / 2 - G (p t) * V1B ρ (p t))
    (C2 := -(1 / 2 + P)) (C1 := 1 + ρ + g + P) (C0 := -1 / 2 - g * V1B ρ P) (by linarith)
    hM.v1_cont (fun t ht => hM.v1_deriv t ht) (fun t ht => by rw [hfoc1 t ht]; ring)
    (tendsto_const_nhds.add hpP).neg ((tendsto_const_nhds.add hg).add hpP)
    (tendsto_const_nhds.sub h1) hv1b
  obtain ⟨b, hb⟩ := tendsto_of_bounded_quadODE (u := v0) (c2 := fun _ => -1 / 2)
    (c1 := fun t => v1 t + ρ + G (p t) + p t * (1 - v1 t))
    (c0 := fun t => -1 / 2 * v1 t ^ 2 - G (p t) * V0B ρ (p t))
    (C2 := -1 / 2) (C1 := a + ρ + g + P * (1 - a)) (C0 := -1 / 2 * a ^ 2 - g * V0B ρ P)
    (by norm_num) hP.v0_cont (fun t ht => hM.v0_deriv t ht)
    (fun t ht => by rw [hfoc1 t ht, hfoc0 t ht]; ring)
    tendsto_const_nhds (((ha.add tendsto_const_nhds).add hg).add (hpP.mul (ha.const_sub 1)))
    (((ha.pow 2).const_mul (-1 / 2)).sub h0) hv0b
  have ha1 : a ≤ 1 :=
    le_of_tendsto ha (eventually_atTop.2 ⟨0, fun t ht => (hP.cons t ht).2.2.le⟩)
  have hk : Tendsto (fun t => ρ + G (p t) + p t * (1 - v1 t)) atTop
      (𝓝 (ρ + g + P * (1 - a))) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => ρ) atTop (𝓝 ρ)).add hg).add
      (hpP.mul (ha.const_sub 1))
  have hL : ∀ L1 L0 : ℝ, Tendsto (fun t => G (p t) * V1B ρ (p t)) atTop (𝓝 L1) →
      Tendsto (fun t => G (p t) * V0B ρ (p t)) atTop (𝓝 L0) →
      1 / 2 * (1 - a) ^ 2 + L1 - (ρ + g + P * (1 - a)) * a = 0 ∧
      1 / 2 * (a - b) ^ 2 + L0 - (ρ + g + P * (1 - a)) * b = 0 := by
    intro L1 L0 h1 h0
    constructor
    · have hT : Tendsto (fun t => -(1 / 2 * E1 (p t) ^ 2 + G (p t) * V1B ρ (p t)
          - (ρ + G (p t) + p t * E1 (p t)) * v1 t)) atTop
          (𝓝 (-(1 / 2 * (1 - a) ^ 2 + L1 - (ρ + g + P * (1 - a)) * a))) := by
        refine (((((ha.const_sub 1).pow 2).const_mul (1 / 2)).add h1).sub (hk.mul ha)).neg.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp only [hfoc1 t ht]
      have := deriv_tendsto_zero (a := 0) hM.v1_cont (fun t ht => hM.v1_deriv t ht) ha hT
      linarith
    · have hT : Tendsto (fun t => -(1 / 2 * E0 (p t) ^ 2 + G (p t) * V0B ρ (p t)
          - (ρ + G (p t) + p t * E1 (p t)) * v0 t)) atTop
          (𝓝 (-(1 / 2 * (a - b) ^ 2 + L0 - (ρ + g + P * (1 - a)) * b))) := by
        refine (((((ha.sub hb).pow 2).const_mul (1 / 2)).add h0).sub (hk.mul hb)).neg.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp only [hfoc1 t ht, hfoc0 t ht]
      have := deriv_tendsto_zero (a := 0) hP.v0_cont (fun t ht => hM.v0_deriv t ht) hb hT
      linarith
  have hdiff : Tendsto (fun t => (v1 t - v0 t) - p t * (1 - v1 t) - G (p t)) atTop
      (𝓝 ((a - b) - P * (1 - a) - g)) := ((ha.sub hb).sub (hpP.mul (ha.const_sub 1))).sub hg
  -- `ṗ ≥ 0` in the limit (Lemma 1 `lem:instantORnever`)
  have hIneq : 0 ≤ (a - b) - P * (1 - a) - g := by
    refine ge_of_tendsto hdiff (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    have := hB.G_le ht
    rw [hfoc0 t ht, hfoc1 t ht] at this
    linarith
  -- `ṗ → 0` if `P < 1`
  have hLp : P < 1 → (a - b) - P * (1 - a) - g = 0 := by
    intro hP1'
    have hT : Tendsto (fun t => drift E0 E1 G (p t)) atTop
        (𝓝 ((1 - P) * ((a - b) - P * (1 - a) - g))) := by
      refine (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        hpP).mul hdiff).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [drift, hfoc0 t ht, hfoc1 t ht]
    have := deriv_tendsto_zero (a := 0) hB.cont (fun t ht => hB.deriv t (mem_Ici.2 ht)) hpP hT
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  -- indifference along the revealing times: `v¹_∞ = V^{1,A}_A(P)`
  have hind : E1A ρ P = 1 - a := by
    have hw : Tendsto p atTop (𝓝[Icc 0 (19 / 20)] P) := tendsto_nhdsWithin_iff.2 ⟨hpP,
      eventually_atTop.2 ⟨0, fun t ht => ⟨hB.nonneg t (mem_Ici.2 ht), (hle t ht).trans hPX⟩⟩⟩
    have hcA : Tendsto (fun t => E1A ρ (p t)) atTop (𝓝 (E1A ρ P)) :=
      ((xA_coord_contOn hSM hρ 0 hX1) P ⟨hPpos.le, hPX⟩).tendsto.comp hw
    have h := eq_zero_of_tendsto_frequently (ha.sub (hcA.const_sub 1))
      ((hfreq.and_eventually (eventually_ge_atTop 0)).mono fun t ⟨hgt, ht⟩ => by
        have := hM.indiff t ht hgt
        simp only [V1A] at this
        rw [this, sub_self])
    linarith
  -- 4. the critical point
  rcases hg0.eq_or_lt with hg0' | hgpos
  · -- limiting hazard `0`: a critical point of the symmetric system (Lemma N5.3)
    subst hg0'
    obtain ⟨hL1, hL0⟩ := hL _ _ h1 h0
    have he1 : 0 < 1 - a := by
      by_contra h
      have h1 : a = 1 := by linarith
      rw [h1] at hL1
      nlinarith
    have hP1' : P < 1 := by
      refine lt_of_le_of_ne hP1 fun h1 => ?_
      rw [h1] at hL1 hL0 hIneq
      have hy : 0 < a - b := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a - b) - (1 - a))
        (by linarith : (0 : ℝ) ≤ (a - b) + (1 - a)), mul_pos (by linarith : 0 < ρ + (1 - a)) hy]
    have hLp' := hLp hP1'
    have hc : Symmetric.IsCritical ρ (1 - a) (a - b) P := by
      refine ⟨?_, ?_, ?_⟩
      · unfold Symmetric.F1; linear_combination hL1
      · unfold Symmetric.F0; linear_combination hL0 - hL1
      · unfold Symmetric.Fp; linear_combination (1 - P) * hLp'
    obtain ⟨hcS, he1S, -, -, -, hpS0, hpS1⟩ := critS_spec hρ
    have hPS : P = pStarS ρ :=
      (Symmetric.critical_unique hρ hc he1 hPpos.le hP1' hcS he1S hpS0.le hpS1).2.2
    exact hDS (lemma_N53 hρ hc he1 hPpos.le hP1' hind).2
  · -- limiting hazard `g > 0`: a critical point of the mixing system, `Φ(P) = 0` (Lemma N5.1)
    have hPlt1 : P < 1 := by linarith
    obtain ⟨hL1, hL0⟩ := hL _ _ h1 h0
    have hLp' := hLp hPlt1
    have hAB := (xA_bounds hSM hρ hPpos.le hPlt1).1
    have ha' : a = 1 - E1A ρ P := by linarith [hind]
    subst ha'
    have hV1P : V1B ρ P = 1 - E1B ρ P := rfl
    have hV0P : V0B ρ P = 1 - E1B ρ P - E0B ρ P := rfl
    rw [hV1P] at hL1
    rw [hV0P] at hL0
    have hBA : E1B ρ P - E1A ρ P ≠ 0 := sub_ne_zero.2 hAB.ne'
    have hσ : Asymmetric.F1A ρ (E1A ρ P) (E1B ρ P) 0 P =
        (g - P * (1 - E1A ρ P)) * (E1B ρ P - E1A ρ P) := by
      unfold Asymmetric.F1A; linear_combination hL1
    have hG : NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g := by
      unfold NumericalReductions.Gcrit
      rw [hσ, mul_div_assoc, div_self hBA, mul_one]; ring
    have he : NumericalReductions.e0crit ρ (E1A ρ P) (E1B ρ P) P = (1 - E1A ρ P) - b := by
      unfold NumericalReductions.e0crit
      rw [hσ, mul_div_assoc, div_self hBA, mul_one]; linear_combination -hLp'
    have hΦ0 : PhiA ρ P = 0 := by
      unfold PhiA NumericalReductions.PhiN5
      rw [hG, he]
      linear_combination hL0
    have hs0 : Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) := by
      rw [← hLp']
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hfoc0 t ht, hfoc1 t ht]
    exact hsteady P g hgpos hPpos hPX hΦ0 hG hpP hg hs0

end

end RevealingRR.N7b
