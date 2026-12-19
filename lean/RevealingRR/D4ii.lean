import RevealingRR.Regularity
import RevealingRR.RegularityReductions

/-!
# Lemma F.3 (i): no permanent mixing (`nlem:mixing` (i), the hypothesis `hD4ii`)

The phase-plane argument of Lemma F.3 (i) `nlem:mixing` (N5): along an equilibrium
path (`IsEqPath`) that reveals at arbitrarily late times,
1. the belief is monotone and bounded, so it converges to some `P ∈ (0, 1]` (`MarkovBeliefPath`);
2. the hazard `G(p_t)` converges (piecewise continuity of `G`: left limit at `P`, or `p` reaches
   `P` in finite time and everything is constant from then on);
3. the values converge: `v¹`, `v⁰` are bounded solutions of scalar equations with quadratic drift
   and convergent coefficients (`tendsto_of_bounded_quadODE`); the limit satisfies the stationary
   equations of `eq:revODE1`, `eq:revODE0`, `eq:revODEp` (`deriv_tendsto_zero`), with `ṗ ≥ 0`
   (Lemma 1 `lem:instantORnever`) in the limit;
4. limiting hazard `0`: the limit is a critical point of the symmetric system with `P < 1`, hence
   `P*_S` (Lemma D.1 `lem:uniqueSSpp`), and indifference along the revealing times gives
   `D(p*_S) = 0` (`lemma_N53_false`), excluded by N2(a); limiting hazard `g > 0`: the limit is a
   critical point of the planar mixing system, so `Φ(P) = 0` (Lemma N5.1, as in `N5_crit_iff`),
   excluded by N5 when `P ∈ (0, p*_S)`.

Beliefs near `1` (no numerics): at a revealing time `(1 + p) E^{1,A}_A(p) < 1` (`reveal_bound`),
while on `[19/20, 1)` (in H0) `E^{1,A}_A ≥ e^{1,A}_* > 20/39` (`critA_le_E1A`, `critA_e1A_gt`), so
the belief stays `< 19/20` at revealing times and `P ≤ 19/20` (`reveal_lt_19_20`). The remaining
range `[p*_S, 19/20]` is the certified `Φ_A > 0` (`hN5_hi`);
`hD4ii_of_N5hi` gives `hD4ii` in the form of `prop_alleq`.
-/

namespace RevealingRR.D4ii

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity

noncomputable section

variable {ρ : ℝ}

/-! ## Facts about the asymmetric branch `xA` (under `hSM`) -/

theorem xA_crit (ρ : ℝ) :
    xA ρ (pStarA ρ) = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] := by
  simp [xA]

/-- Bounds on the branch values and Proposition 6 `prop:e1Ae1B` (`E^{1,A}_A < E^{1,B}_A`) at every
`q ∈ [0, 1)`. -/
theorem xA_bounds (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) :
    E1A ρ q < E1B ρ q ∧ 0 < E1B ρ q ∧ E1B ρ q < 1 ∧ 0 < E0B ρ q ∧ E0B ρ q < 1 := by
  by_cases h : q = pStarA ρ
  · have hc := critA_spec hρ
    have hab := (Asymmetric.prop_e1Ae1B_crit hρ hc).1
    simp only [E1A, E1B, E0B, h, xA_crit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact ⟨hab, hc.e1B_pos, hc.e1B_lt, hc.e0B_pos, hc.e0B_lt.trans hc.e1B_lt⟩
  · have hx := solA_spec hSM hρ hq0 hq1 h
    have hadm := hx.adm 0 le_rfl
    have hab := ((Asymmetric.prop_e1Ae1B_sol hρ hx).1 0 le_rfl).1
    simp only [E1A, E1B, E0B, xA, h, ↓reduceIte]
    exact ⟨hab, hadm.e1B_pos, hadm.e1B_lt, hadm.e0B_pos, by linarith [hadm.e0B_lt, hadm.e1B_pos]⟩

/-- Every coordinate of the branch `xA` is continuous on `[0, X]` for every `X < 1` (as
`hRegC_of_SM` for `E^{1,A}_A`: lower branch, the critical point `p*_{BA}`, upper branch of H0). -/
theorem xA_coord_contOn (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (i : Fin 4) {X : ℝ}
    (hX1 : X < 1) : ContinuousOn (fun q => xA ρ q i) (Icc 0 X) := by
  have hAS := pStarA_lt_pStarS hρ
  have hS1 := pStarS_lt_one hρ
  have hval : xA ρ (pStarA ρ) i =
      ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] i := by rw [xA_crit]
  have hleft : Tendsto (fun q => xA ρ q i) (𝓝[<] pStarA ρ) (𝓝 (xA ρ (pStarA ρ) i)) := by
    obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
    have hlim := (Asymmetric.lem_convSS1p hρ (critA_spec hρ) hx).1
    rw [hval]
    refine hP.tendsto_left_of_comp ((tendsto_pi_nhds.1 hlim) i) fun t ht => ?_
    simp only [xA_path hSM hρ hx ht (hP.lt_lim ht).ne]
  set ph' := (max X (pStarS ρ) + 1) / 2 with hph'_def
  have hmX := le_max_left X (pStarS ρ)
  have hmS := le_max_right X (pStarS ρ)
  have hm1 : max X (pStarS ρ) < 1 := max_lt hX1 hS1
  have hph' : pStarS ρ < ph' := by rw [hph'_def]; linarith
  have hphX : X < ph' := by rw [hph'_def]; linarith
  have hph'1 : ph' < 1 := by rw [hph'_def]; linarith
  have hy := solA_spec hSM hρ (by linarith [pStarA_pos hρ]) hph'1 (by linarith : ph' ≠ pStarA ρ)
  set y := solA ρ ph'
  obtain ⟨hlimy, -, hdec⟩ := Asymmetric.lem_convSS1p hρ (critA_spec hρ) hy
  have hdec' : StrictAntiOn (fun t => y t 3) (Ici 0) := hdec (by linarith : pStarA ρ < ph')
  have hPy : Symmetric.IncPath (fun t => -(y t 3)) (-ph') (-pStarA ρ) := by
    refine ⟨(hy.sol.coord_cont 3).neg, fun a ha b hb hab => neg_lt_neg (hdec' ha hb hab),
      ?_, ?_⟩
    · show -(y 0 3) = -ph'
      rw [hy.init]
    · simpa [pStarA] using ((tendsto_pi_nhds.1 hlimy) 3).neg
  have hEy : ∀ t, 0 ≤ t → (fun z => xA ρ (-z) i) (-(y t 3)) = y t i := by
    intro t ht
    have hgt : pStarA ρ < y t 3 := by have := hPy.lt_lim ht; linarith
    simp only [neg_neg, xA_path hSM hρ hy ht hgt.ne']
  have hright : ∀ q ∈ Ioo (pStarA ρ) ph', ContinuousAt (fun q => xA ρ q i) q := by
    intro q hq
    have h := hPy.continuousAt_of_comp (F := fun z => xA ρ (-z) i) (hy.sol.coord_cont i) hEy
      (q := -q) ⟨neg_lt_neg hq.2, neg_lt_neg hq.1⟩
    have h2 := h.comp (f := fun z : ℝ => -z) continuous_neg.continuousAt
    simpa [Function.comp_def] using h2
  have hrlim : Tendsto (fun q => xA ρ q i) (𝓝[>] pStarA ρ) (𝓝 (xA ρ (pStarA ρ) i)) := by
    have h := hPy.tendsto_left_of_comp (F := fun z => xA ρ (-z) i) (f := fun t => y t i)
      ((tendsto_pi_nhds.1 hlimy) i) hEy
    have hneg : Tendsto (fun z : ℝ => -z) (𝓝[>] pStarA ρ) (𝓝[<] (-pStarA ρ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds,
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using mem_Iio.2 (neg_lt_neg (mem_Ioi.1 hz))
    rw [hval]
    simpa [Function.comp_def] using h.comp hneg
  intro q hq
  rcases lt_trichotomy q (pStarA ρ) with h | h | h
  · refine ((lower_coord_contOn hSM hρ i) q ⟨hq.1, h⟩).mono_of_mem_nhdsWithin ?_
    exact mem_nhdsWithin.2 ⟨Iio (pStarA ρ), isOpen_Iio, h, fun x hx => ⟨hx.2.1, hx.1⟩⟩
  · rw [h]
    exact (continuousAt_iff_continuous_left'_right'.2 ⟨hleft, hrlim⟩).continuousWithinAt
  · exact (hright q ⟨h, hq.2.trans_lt hphX⟩).continuousWithinAt

/-! ## Revealing keeps the belief below `0.95` (no numerics) -/

/-- `p*_S < 1/√3`, in the weak form `p*_S < 19/20`: at `P*_S`, `e⁰ = p e¹` and `F⁰_S = 0` give
`e¹ (3 p² − 1) = −2 ρ p < 0`. -/
theorem pStarS_lt_19_20 (hρ : 0 < ρ) : pStarS ρ < 19 / 20 := by
  obtain ⟨⟨-, h0, hp⟩, he1, -, -, -, hp0, hp1⟩ := critS_spec hρ
  unfold Symmetric.F0 at h0
  unfold Symmetric.Fp at hp
  set e1 := (critS ρ).1
  set e0 := (critS ρ).2.1
  have hP : pStarS ρ = (critS ρ).2.2 := rfl
  rw [hP]
  set q := (critS ρ).2.2
  have he0 : e0 = q * e1 := by
    have : 1 - q ≠ 0 := by linarith
    have := (mul_eq_zero.1 hp).resolve_left this
    linarith
  rw [he0] at h0
  have hk' : e1 * (e1 * (3 * q ^ 2 - 1) + 2 * ρ * q) = 0 := by linear_combination 2 * h0
  have hk : e1 * (3 * q ^ 2 - 1) = -2 * ρ * q := by
    have := (mul_eq_zero.1 hk').resolve_left he1.ne'
    linarith
  have hneg : 3 * q ^ 2 - 1 < 0 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg he1.le h, mul_pos hρ hp0]
  nlinarith

/-- **`e^{1,A}_*` exceeds `20/39`** (pure algebra on the critical point `IsCrit`): if
`a ≤ 20/39`, then with `m = r + c` (`a² = 2m(1 − a)`, so `m ≤ (10/19) a`) the equations for `b`
give `b² ≤ m (m + 2a)` and `2a(1 − b) ≤ b²`, hence `b ≥ 0.65` and `b ≤ 0.6`. -/
theorem critA_e1A_gt (hρ : 0 < ρ) : 20 / 39 < (critA ρ).1 := by
  have hc := critA_spec hρ
  have h1 := hc.f1A
  have h2 := hc.f1B
  have h3 := hc.f0B
  have h4 := hc.fp
  have ha0 := hc.e1A_pos
  have ha1 := hc.e1A_lt
  have hb0 := hc.e1B_pos
  have hb1 := hc.e1B_lt
  have hc0 := hc.e0B_pos
  have hp1 := hc.p_lt
  unfold Asymmetric.F1A at h1
  unfold Asymmetric.F1B at h2
  unfold Asymmetric.F0B at h3
  unfold Asymmetric.Fp at h4
  set a := (critA ρ).1
  set b := (critA ρ).2.1
  set c := (critA ρ).2.2.1
  set q := (critA ρ).2.2.2
  have hcq : q * b = c := by
    have : 1 - q ≠ 0 := by linarith
    have := (mul_eq_zero.1 h4).resolve_left this
    linarith
  rw [hcq] at h1
  by_contra hle
  push Not at hle
  have hm : a ^ 2 = 2 * (ρ + c) * (1 - a) := by linarith
  have hm1 : ρ + c ≤ 10 / 19 * a := by nlinarith
  have hb2 : b ^ 2 ≤ (ρ + c) * (ρ + c + 2 * a) := by nlinarith
  have hb3 : 2 * a * (1 - b) ≤ b ^ 2 := by nlinarith
  have hb4 : b ^ 2 ≤ 480 / 361 * a ^ 2 := by nlinarith
  have hb5 : 2 * (1 - b) ≤ 480 / 361 * a := by nlinarith
  nlinarith

/-- On the upper branch H0 (and at `p*_{BA}`), `E^{1,A}_A(q) ≥ e^{1,A}_*`: along an H0 trajectory
`e^{1,A}` decreases (`H0_upper_of_SM`) to its value at the critical point (`lem_convSS1p`). -/
theorem critA_le_E1A (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) {q : ℝ}
    (hq : pStarA ρ ≤ q) (hq1 : q < 1) : (critA ρ).1 ≤ E1A ρ q := by
  rcases hq.eq_or_lt with h | h
  · rw [← h]; simp [E1A, xA_crit]
  · have hx := solA_spec hSM hρ (by linarith [pStarA_pos hρ]) hq1 h.ne'
    have hdec := (Asymmetric.H0_upper_of_SM hSM hρ (critA_spec hρ) h hq1).2.2 _ hx
    have hlim := (tendsto_pi_nhds.1 (Asymmetric.lem_convSS1p hρ (critA_spec hρ) hx).1) 0
    have hle : ∀ t, 0 ≤ t → solA ρ q t 0 ≤ solA ρ q 0 0 := fun t ht => by
      have := le_of_rderiv_le (f := fun s => solA ρ q s 0) (c := 0) ht
        ((hx.sol.coord_cont 0).mono Icc_subset_Ici_self)
        (fun s hs => hx.sol.coord 0 hs.1) (fun s hs => (hdec s hs.1).1.le)
      linarith
    have := le_of_tendsto hlim (eventually_atTop.2 ⟨0, hle⟩)
    simpa [E1A, xA, h.ne'] using this

/-- **At a revealing time, `(1 + p) E^{1,A}_A(p) < 1`**: indifference gives `e¹ = E^{1,A}_A(p)`,
and `0 < G ≤ e⁰ − p e¹ = 1 − e¹ − v⁰ − p e¹` (Lemma 1 `lem:instantORnever`) with `v⁰ > 0`. -/
theorem reveal_bound {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ}
    (ht : 0 ≤ t) (hg : 0 < G (p t)) : (1 + p t) * E1A ρ (p t) < 1 := by
  have hM := hP.path
  have hi := hM.indiff t ht hg
  have h1 := hM.foc1 t ht
  have h0 := hM.foc0 t ht
  have hGle := hM.belief.G_le ht
  have hc := hP.cons t ht
  simp only [V1A] at hi
  have hE1 : E1 (p t) = E1A ρ (p t) := by linarith
  rw [hE1] at hGle
  nlinarith

/-- **A revealing time has belief `< 19/20`**: on `[19/20, 1)`, which lies in H0,
`(1 + p) E^{1,A}_A(p) ≥ (39/20) e^{1,A}_* > 1` (`critA_le_E1A`, `critA_e1A_gt`). -/
theorem reveal_lt_19_20 (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t)
    (hg : 0 < G (p t)) : p t < 19 / 20 := by
  by_contra h
  push Not at h
  have hA : pStarA ρ ≤ p t :=
    ((pStarA_lt_pStarS hρ).trans (pStarS_lt_19_20 hρ)).le.trans h
  have h1 := critA_le_E1A hSM hρ hA (hP.path.belief.lt_one t ht)
  have h2 := critA_e1A_gt hρ (ρ := ρ)
  have h3 := reveal_bound hP ht hg
  nlinarith

/-! ## A bounded solution of a scalar equation with quadratic drift converges -/

/-- Once at or above a level `x` where the drift is positive, a path stays there. -/
theorem stay_above {u u' : ℝ → ℝ} {T x t₁ : ℝ} (hc : ContinuousOn u (Ici T))
    (hd : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hpos : ∀ t, T ≤ t → u t = x → 0 < u' t) (ht₁ : T ≤ t₁) (hx : x ≤ u t₁) :
    ∀ t, t₁ ≤ t → x ≤ u t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτ, hτx, hbel⟩ := last_downcrossing ht
    (hc.mono fun y hy => mem_Ici.2 (ht₁.trans hy.1)) hx hlt
  have hev := eventually_lt_of_rderiv_pos (hd τ (ht₁.trans hτ.1)) (hpos τ (ht₁.trans hτ.1) hτx)
  obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioc_mem_nhdsGT hτ.2)).exists
  have := hbel y hy2
  linarith

/-- Mirror of `stay_above`. -/
theorem stay_below {u u' : ℝ → ℝ} {T x t₁ : ℝ} (hc : ContinuousOn u (Ici T))
    (hd : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hneg : ∀ t, T ≤ t → u t = x → u' t < 0) (ht₁ : T ≤ t₁) (hx : u t₁ ≤ x) :
    ∀ t, t₁ ≤ t → u t ≤ x := by
  have := stay_above (u := fun t => -u t) (u' := fun t => -u' t) (x := -x) hc.neg
    (fun t ht => (hd t ht).neg) (fun t ht h => neg_pos.2 (hneg t ht (neg_inj.1 h))) ht₁
    (neg_le_neg hx)
  intro t ht
  have := this t ht
  linarith

/-- At a level `x` where the drift has a fixed sign from time `T` on, a path ends up on one side. -/
theorem eventually_ge_or_le {u u' : ℝ → ℝ} {T x : ℝ} (hc : ContinuousOn u (Ici T))
    (hd : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hsign : (∀ t, T ≤ t → u t = x → 0 < u' t) ∨ (∀ t, T ≤ t → u t = x → u' t < 0)) :
    (∀ᶠ t in atTop, x ≤ u t) ∨ (∀ᶠ t in atTop, u t ≤ x) := by
  rcases hsign with hpos | hneg
  · by_cases h : ∃ t₁, T ≤ t₁ ∧ x ≤ u t₁
    · obtain ⟨t₁, ht₁, hx⟩ := h
      exact Or.inl (eventually_atTop.2 ⟨t₁, stay_above hc hd hpos ht₁ hx⟩)
    · push Not at h
      exact Or.inr (eventually_atTop.2 ⟨T, fun t ht => (h t ht).le⟩)
  · by_cases h : ∃ t₁, T ≤ t₁ ∧ u t₁ ≤ x
    · obtain ⟨t₁, ht₁, hx⟩ := h
      exact Or.inr (eventually_atTop.2 ⟨t₁, stay_below hc hd hneg ht₁ hx⟩)
    · push Not at h
      exact Or.inl (eventually_atTop.2 ⟨T, fun t ht => (h t ht).le⟩)

/-- **A bounded solution of `u̇ = c₂ u² + c₁ u + c₀` with convergent coefficients and
`lim c₂ ≠ 0` converges.** At every level `x` that is not a root of the limiting quadratic the
drift eventually has a fixed sign there, so `u` ends up on one side of `x`; such levels are dense
(at most two roots), which forces convergence to `sup {x | x ≤ u eventually}`. -/
theorem tendsto_of_bounded_quadODE {u u' c2 c1 c0 : ℝ → ℝ} {C2 C1 C0 M : ℝ} (hC2 : C2 ≠ 0)
    (hc : ContinuousOn u (Ici 0)) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hode : ∀ t, 0 ≤ t → u' t = c2 t * u t ^ 2 + c1 t * u t + c0 t)
    (h2 : Tendsto c2 atTop (𝓝 C2)) (h1 : Tendsto c1 atTop (𝓝 C1))
    (h0 : Tendsto c0 atTop (𝓝 C0)) (hM : ∀ t, 0 ≤ t → |u t| ≤ M) :
    ∃ c, Tendsto u atTop (𝓝 c) := by
  have hdich : ∀ x, C2 * x ^ 2 + C1 * x + C0 ≠ 0 →
      (∀ᶠ t in atTop, x ≤ u t) ∨ (∀ᶠ t in atTop, u t ≤ x) := by
    intro x hx
    have hT : Tendsto (fun t => c2 t * x ^ 2 + c1 t * x + c0 t) atTop
        (𝓝 (C2 * x ^ 2 + C1 * x + C0)) := ((h2.mul_const _).add (h1.mul_const _)).add h0
    have hT0 : ∀ T : ℝ, 0 ≤ max T 0 := fun T => le_max_right _ _
    rcases hx.lt_or_gt with hneg | hpos
    · obtain ⟨T, hT'⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds hneg))
      refine eventually_ge_or_le (T := max T 0) (hc.mono (Ici_subset_Ici.2 (hT0 T)))
        (fun t ht => hd t ((hT0 T).trans ht)) (Or.inr fun t ht hux => ?_)
      rw [hode t ((hT0 T).trans ht), hux]
      exact hT' t ((le_max_left _ _).trans ht)
    · obtain ⟨T, hT'⟩ := eventually_atTop.1 (hT.eventually (lt_mem_nhds hpos))
      refine eventually_ge_or_le (T := max T 0) (hc.mono (Ici_subset_Ici.2 (hT0 T)))
        (fun t ht => hd t ((hT0 T).trans ht)) (Or.inl fun t ht hux => ?_)
      rw [hode t ((hT0 T).trans ht), hux]
      exact hT' t ((le_max_left _ _).trans ht)
  set S := {x | ∀ᶠ t in atTop, x ≤ u t} with hS
  have hSne : S.Nonempty := ⟨-M, eventually_atTop.2 ⟨0, fun t ht => (abs_le.1 (hM t ht)).1⟩⟩
  have hSbdd : BddAbove S := ⟨M, fun x hx => by
    obtain ⟨t, h1, h2⟩ := ((show ∀ᶠ t in atTop, x ≤ u t from hx).and
      (eventually_ge_atTop 0)).exists
    exact h1.trans (abs_le.1 (hM t h2)).2⟩
  refine ⟨sSup S, tendsto_order.2 ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩⟩
  · obtain ⟨s, hs, has⟩ := exists_lt_of_lt_csSup hSne ha'
    exact (show ∀ᶠ t in atTop, s ≤ u t from hs).mono fun t ht => has.trans_le ht
  · set c := sSup S
    obtain ⟨x, hxc, hxb, hx⟩ : ∃ x, c < x ∧ x < b' ∧ C2 * x ^ 2 + C1 * x + C0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hdc : 0 < b' - c := by linarith
      have e1 := hcon (c + (b' - c) / 2) (by linarith) (by linarith)
      have e2 := hcon (c + (b' - c) / 3) (by linarith) (by linarith)
      have e3 := hcon (c + (b' - c) / 4) (by linarith) (by linarith)
      have key : C2 * ((b' - c) ^ 3 / 288) = 0 := by
        linear_combination ((b' - c) / 12) * e1 - ((b' - c) / 4) * e2 + ((b' - c) / 6) * e3
      rcases mul_eq_zero.1 key with h | h
      · exact hC2 h
      · have : 0 < (b' - c) ^ 3 / 288 := by positivity
        linarith
    rcases hdich x hx with h | h
    · exact absurd (le_csSup hSbdd h) (not_le.2 hxc)
    · exact h.mono fun t ht => ht.trans_lt hxb

/-! ## The phase-plane argument -/

/-- The path reveals at arbitrarily late times (the negation of the conclusion of Lemma F.3 (i)
`nlem:mixing`). -/
def RevealsLate (p G : ℝ → ℝ) : Prop := ∀ T₀, 0 ≤ T₀ → ∃ t, T₀ ≤ t ∧ 0 < G (p t)

theorem eq_zero_of_tendsto_frequently {f : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hfr : ∃ᶠ t in atTop, f t = 0) : L = 0 := by
  by_contra hL
  obtain ⟨t, h1, h2⟩ := ((hf.eventually (eventually_ne_nhds hL)).and_frequently hfr).exists
  exact h1 h2

/-- **Lemma F.3 (i)** (`nlem:mixing` (i)) from N2(a) (`D(p*_S) < 0`), N5 (`Φ > 0` on
`(0, p*_S)`) and `Φ > 0` on `[p*_S, 19/20]`: every equilibrium path stops revealing in finite
time. Limits `P > 19/20` are excluded analytically (`reveal_lt_19_20`). -/
theorem D4ii_of_N5 (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hN2a : D ρ (pStarS ρ) < 0) (hΦ : ∀ q ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ q)
    (hΦhi : ∀ q ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ q)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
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
    exact lemma_N53_false hρ hN2a hc he1 hPpos.le hP1' hind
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
    rcases lt_or_ge P (pStarS ρ) with hPS | hPS
    · exact absurd hΦ0 (hΦ P ⟨hPpos, hPS⟩).ne'
    · exact absurd hΦ0 (hΦhi P ⟨hPS, hPX⟩).ne'

/-- **`hD4ii` in the form of `prop_alleq`**, from `hSM`, N3 (only to place `ρ < ρ_I` in
`(0, 0.1707]`) and `Φ_A > 0` on `[p*_S, 0.95]` (`hN5_hi`). -/
theorem hD4ii_of_N5hi (hSM : OneDimStableManifoldStatement)
    (hN3 : ∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    ∀ ρ, 0 < ρ → 0 < ΔI ρ → D ρ (pStarS ρ) < 0 →
      (∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
      ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
  intro ρ hρ hI hN2a hΦ p E0 E1 G v0 v1 hP
  have hρI : ρ ≤ 1707 / 10000 := by
    by_contra h
    push Not at h
    rcases le_or_gt ρ 10 with h10 | h10
    · exact absurd hI (not_lt.2 (hN3 ρ ⟨h.le, h10⟩).le)
    · exact absurd hI (not_lt.2 (hN3_tail ρ (by linarith)).le)
  exact D4ii_of_N5 hSM hρ hN2a hΦ (hN5_hi ρ ⟨hρ, hρI⟩) hP

end

end RevealingRR.D4ii
