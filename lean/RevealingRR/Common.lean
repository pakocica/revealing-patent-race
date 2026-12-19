import Mathlib

/-!
# Shared analytic lemmas (right derivatives, comparison, barriers, "Markov ⇒ monotone")

Generic file: nothing here refers to the paper. These lemmas were first written in parallel in
`Revelation.lean`, `Symmetric*.lean`, `Asymmetric*.lean` and `RevelationNRS.lean`; this module
holds the single copy that all of them use.

* One-sided extrema: `rderiv_nonneg`, `rderiv_nonpos`, `eventually_lt_of_rderiv_pos` (at any
  point), `rderiv_zero_nonneg`, `rderiv_zero_nonpos`, `rval_ge`, `rval_le`, `nonneg_at_zero`
  (at `t = 0`, from information on `t > 0`); `last_upcrossing`, `last_downcrossing`.
* The comparison ("last zero") principle: `exists_last_nonpos`, `pos_of_eventually_pos`. It is the
  paper's argument "let `τ` be the last time the inequality fails" (proofs of Lemmas D.5
  `lem:e over time`, SD.7 `lem:e0e1slope`, SE.4 `lem:e1ABinc` and Proposition 6 `prop:e1Ae1B`).
* Barriers for scalar right-differentiable functions: `barrier_down`, `barrier_up`,
  `le_of_rderiv_le`, `ge_of_rderiv_ge`; "`ṗ → 0`" at a limit (`deriv_tendsto_zero`); linear
  equations `u̇ = k u − f`: `pos_of_linODE` (positivity) and `tendsto_of_bounded_linODE` (a bounded
  solution converges to the stationary value `f_∞/k_∞`).
* "Markov ⇒ monotone": `no_interior_max`,
  `monotoneOn_or_antitoneOn_of_autonomous` (a continuous path whose right derivative is `Φ(p_t)`,
  for an *arbitrary* `Φ`, is monotone or antitone) and its one-sided corollary
  `monotoneOn_of_autonomous`.
-/

open Set Filter Topology

noncomputable section

namespace RevealingRR

/-! ## Right derivatives and one-sided extrema -/

/-- If `f` has right derivative `d` at `x` and `f x ≤ f y` for `y` slightly to the right of `x`,
then `0 ≤ d`. -/
theorem rderiv_nonneg {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivWithinAt f d (Ici x) x)
    (h : ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : 0 ≤ d := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Ici_sdiff_left] at hs
  apply ge_of_tendsto hs
  filter_upwards [h, self_mem_nhdsWithin] with y hy hy'
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 (le_of_lt hy'))

/-- If `f` has right derivative `d` at `x` and `f y ≤ f x` for `y` slightly to the right of `x`,
then `d ≤ 0`. -/
theorem rderiv_nonpos {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivWithinAt f d (Ici x) x)
    (h : ∀ᶠ y in 𝓝[>] x, f y ≤ f x) : d ≤ 0 := by
  have := rderiv_nonneg hd.neg (by filter_upwards [h] with y hy; simpa using hy)
  linarith

/-- If `f` has a positive right derivative at `x`, then `f x < f y` for `y` slightly to the right
of `x`. -/
theorem eventually_lt_of_rderiv_pos {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivWithinAt f d (Ici x) x)
    (hpos : 0 < d) : ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd
  rw [Ici_sdiff_left] at hs
  filter_upwards [hs (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with y hy hy'
  simp only [mem_preimage, mem_Ioi] at hy
  rw [slope_def_field] at hy
  have : 0 < y - x := sub_pos.2 hy'
  have := (div_pos_iff_of_pos_right this).1 hy
  linarith

/-- A right derivative at `0` of a function that does not drop below its value at `0` on
`t > 0` is nonnegative. -/
theorem rderiv_zero_nonneg {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (h : ∀ t, 0 < t → f 0 ≤ f t) : 0 ≤ f' :=
  rderiv_nonneg hf (eventually_nhdsWithin_of_forall h)

/-- A right derivative at `0` of a function that does not rise above its value at `0` on
`t > 0` is nonpositive. -/
theorem rderiv_zero_nonpos {f : ℝ → ℝ} {f' : ℝ} (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (h : ∀ t, 0 < t → f t ≤ f 0) : f' ≤ 0 :=
  rderiv_nonpos hf (eventually_nhdsWithin_of_forall h)

/-- Closedness: a bound valid for `t > 0` holds at `t = 0` for a right-continuous function. -/
theorem rval_ge {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Ici 0) 0) {c : ℝ}
    (h : ∀ t, 0 < t → c ≤ f t) : c ≤ f 0 :=
  ge_of_tendsto (hf.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall h)

theorem rval_le {f : ℝ → ℝ} (hf : ContinuousWithinAt f (Ici 0) 0) {c : ℝ}
    (h : ∀ t, 0 < t → f t ≤ c) : f 0 ≤ c :=
  le_of_tendsto (hf.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self))
    (eventually_nhdsWithin_of_forall h)

/-- If `D > 0` on `(0, ∞)` and `D` has right derivative `d` at `0`, then `D(0) ≥ 0`, and `d ≥ 0`
when `D(0) = 0`. -/
theorem nonneg_at_zero {D : ℝ → ℝ} {d : ℝ} (hpos : ∀ t, 0 < t → 0 < D t)
    (hD : HasDerivWithinAt D d (Ici 0) 0) : 0 ≤ D 0 ∧ (D 0 = 0 → 0 ≤ d) :=
  ⟨rval_ge hD.continuousWithinAt fun t ht => (hpos t ht).le,
    fun h0 => rderiv_zero_nonneg hD fun t ht => by rw [h0]; exact (hpos t ht).le⟩

/-- **Last up-crossing.** If `p` is continuous on `[a, b]`, `p a ≤ c < p b`, then there is
`τ ∈ [a, b)` with `p τ = c` and `p > c` on `(τ, b]`. -/
theorem last_upcrossing {p : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ContinuousOn p (Icc a b))
    (ha : p a ≤ c) (hb : c < p b) : ∃ τ ∈ Ico a b, p τ = c ∧ ∀ y ∈ Ioc τ b, c < p y := by
  set S := Icc a b ∩ p ⁻¹' Iic c with hS
  have hSc : IsClosed S := hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hne : S.Nonempty := ⟨a, ⟨left_mem_Icc.2 hab, ha⟩⟩
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  set τ := sSup S
  have hτS : τ ∈ S := hSc.csSup_mem hne hbdd
  have hτb : τ < b := by
    rcases eq_or_lt_of_le hτS.1.2 with h | h
    · exfalso; have := hτS.2; simp only [mem_preimage, mem_Iic] at this; rw [h] at this; linarith
    · exact h
  have hgt : ∀ y ∈ Ioc τ b, c < p y := by
    intro y hy
    by_contra hle
    have hyS : y ∈ S := ⟨⟨hτS.1.1.trans hy.1.le, hy.2⟩, not_lt.1 hle⟩
    exact absurd (le_csSup hbdd hyS) (not_le.2 hy.1)
  refine ⟨τ, ⟨hτS.1.1, hτb⟩, le_antisymm hτS.2 ?_, hgt⟩
  have hcw : ContinuousWithinAt p (Ioi τ) τ :=
    (hc τ hτS.1).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioc_mem_nhdsGT hτb) (fun y hy => ⟨hτS.1.1.trans hy.1.le, hy.2⟩))
  exact ge_of_tendsto hcw (by
    filter_upwards [Ioc_mem_nhdsGT hτb] with y hy using (hgt y hy).le)

/-- **Last down-crossing.** If `p` is continuous on `[a, b]`, `p b < c ≤ p a`, then there is
`τ ∈ [a, b)` with `p τ = c` and `p < c` on `(τ, b]`. -/
theorem last_downcrossing {p : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hc : ContinuousOn p (Icc a b))
    (ha : c ≤ p a) (hb : p b < c) : ∃ τ ∈ Ico a b, p τ = c ∧ ∀ y ∈ Ioc τ b, p y < c := by
  obtain ⟨τ, hτ, h1, h2⟩ := last_upcrossing (p := fun x => -p x) (c := -c) hab hc.neg
    (by simpa using ha) (by simpa using hb)
  exact ⟨τ, hτ, by linarith, fun y hy => by have := h2 y hy; linarith⟩

/-! ## The comparison principle -/

/-- **Last bad time.** If `D` is continuous on `[t₀, ∞)`, eventually positive, and `D t₁ ≤ 0` for
some `t₁ ≥ t₀`, there is a last time `τ ≥ t₀` with `D τ ≤ 0`: `D > 0` on `(τ, ∞)`. -/
theorem exists_last_nonpos {D : ℝ → ℝ} {t₀ : ℝ} (hc : ContinuousOn D (Ici t₀))
    (hev : ∀ᶠ t in atTop, 0 < D t) {t₁ : ℝ} (ht₁ : t₀ ≤ t₁) (hD₁ : D t₁ ≤ 0) :
    ∃ τ, t₀ ≤ τ ∧ D τ ≤ 0 ∧ ∀ t, τ < t → 0 < D t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  have ht₁T : t₁ < T := by
    by_contra h; push Not at h; exact absurd (hT t₁ h) (not_lt.2 hD₁)
  set S := Icc t₀ T ∩ D ⁻¹' Iic 0
  have hne : S.Nonempty := ⟨t₁, ⟨ht₁, ht₁T.le⟩, hD₁⟩
  have hbdd : BddAbove S := ⟨T, fun t ht => ht.1.2⟩
  have hclosed : IsClosed S :=
    (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hτS : sSup S ∈ S := hclosed.csSup_mem hne hbdd
  refine ⟨sSup S, hτS.1.1, hτS.2, fun t ht => ?_⟩
  by_contra hc'
  push Not at hc'
  rcases le_or_gt t T with htT | htT
  · exact absurd (le_csSup hbdd ⟨⟨hτS.1.1.trans ht.le, htT⟩, hc'⟩) (not_le.2 ht)
  · exact absurd (hT t htT.le) (not_lt.2 hc')

/-- **Comparison principle** ("the last time the inequality fails"). If `g` is continuous on
`[0, ∞)`, eventually positive, and at every zero `t` after which it stays positive its right
derivative is negative, then `g > 0` on `[0, ∞)`. (The paper's arguments in the proofs of C.6,
D.7 and `prop:e1Ae1B`.) -/
theorem pos_of_eventually_pos {g g' : ℝ → ℝ} (hc : ContinuousOn g (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt g (g' t) (Ici t) t) (hev : ∀ᶠ t in atTop, 0 < g t)
    (hzero : ∀ t, 0 ≤ t → g t = 0 → (∀ s, t < s → 0 < g s) → g' t < 0) :
    ∀ t, 0 ≤ t → 0 < g t := by
  intro t0 ht0
  by_contra hle
  push Not at hle
  obtain ⟨t1, ht10, hle1, hpos⟩ := exists_last_nonpos hc hev ht0 hle
  have hg0 : g t1 = 0 := by
    refine le_antisymm hle1 ?_
    have hcw : ContinuousWithinAt g (Ioi t1) t1 :=
      (hc t1 ht10).mono (fun s hs => mem_Ici.2 (le_trans ht10 (le_of_lt hs)))
    exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs => (hpos s hs).le)
  have h1 := hzero t1 ht10 hg0 hpos
  have h2 := rderiv_nonneg (hd t1 ht10) (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hg0]; exact (hpos s hs).le)
  linarith

/-! ## Barriers and linear equations -/

/-- A right-derivative bound gives a linear upper bound (barrier form). If `z' t < -c` at every
`t ≥ t₀` with `z t ≤ K`, and `z t₀ ≤ K`, then `z t ≤ z t₀ − c (t − t₀)` for `t ≥ t₀`. -/
theorem barrier_down {z z' : ℝ → ℝ} {t₀ K c : ℝ} (hzc : ContinuousOn z (Ici t₀))
    (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt z (z' t) (Ici t) t)
    (hK : ∀ t, t₀ ≤ t → z t ≤ K → z' t < -c) (h0 : z t₀ ≤ K) (hc : 0 ≤ c) :
    ∀ t, t₀ ≤ t → z t ≤ z t₀ - c * (t - t₀) := by
  intro t ht
  have hB : ∀ s, HasDerivWithinAt (fun s => z t₀ - c * (s - t₀)) (-c) (Ici s) s := by
    intro s
    have := (((hasDerivAt_id s).sub_const t₀).const_mul c).const_sub (z t₀)
    simpa using this.hasDerivWithinAt
  refine image_le_of_deriv_right_lt_deriv_boundary' (hzc.mono Icc_subset_Ici_self)
    (fun s hs => hd s hs.1) (by simp) (by fun_prop) (fun s _ => hB s) (fun s hs hzs => ?_)
    ⟨ht, le_rfl⟩
  refine hK s hs.1 ?_
  rw [hzs]
  have : 0 ≤ c * (s - t₀) := mul_nonneg hc (by linarith [hs.1])
  linarith

/-- Mirror of `barrier_down`: if `c < z' t` whenever `z t ≥ K`, and `z t₀ ≥ K`, then
`z t ≥ z t₀ + c (t − t₀)`. -/
theorem barrier_up {z z' : ℝ → ℝ} {t₀ K c : ℝ} (hzc : ContinuousOn z (Ici t₀))
    (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt z (z' t) (Ici t) t)
    (hK : ∀ t, t₀ ≤ t → K ≤ z t → c < z' t) (h0 : K ≤ z t₀) (hc : 0 ≤ c) :
    ∀ t, t₀ ≤ t → z t₀ + c * (t - t₀) ≤ z t := by
  have := barrier_down (z := fun t => -z t) (z' := fun t => -z' t) (K := -K) (c := c) hzc.neg
    (fun t ht => (hd t ht).neg) (fun t ht h => by have := hK t ht (by linarith); linarith)
    (by linarith) hc
  intro t ht
  have := this t ht
  linarith

/-- If `f` has right derivative `≤ c` on `[a, b)`, then `f b ≤ f a + c (b − a)`. -/
theorem le_of_rderiv_le {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hle : ∀ t ∈ Ico a b, f' t ≤ c) : f b ≤ f a + c * (b - a) := by
  have hB : ∀ s, HasDerivWithinAt (fun s => f a + c * (s - a)) c (Ici s) s := by
    intro s
    have := (((hasDerivAt_id s).sub_const a).const_mul c).const_add (f a)
    simpa using this.hasDerivWithinAt
  exact image_le_of_deriv_right_le_deriv_boundary hfc hd (by simp) (by fun_prop)
    (fun s _ => hB s) hle ⟨hab, le_rfl⟩

/-- If `f` has right derivative `≥ c` on `[a, b)`, then `f a + c (b − a) ≤ f b`. -/
theorem ge_of_rderiv_ge {f f' : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ContinuousOn f (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt f (f' t) (Ici t) t)
    (hge : ∀ t ∈ Ico a b, c ≤ f' t) : f a + c * (b - a) ≤ f b := by
  have := le_of_rderiv_le (f := fun t => -f t) (f' := fun t => -f' t) (c := -c) hab hfc.neg
    (fun t ht => (hd t ht).neg) (fun t ht => by have := hge t ht; linarith)
  linarith

/-- **`ṗ → 0` at a limit**. If `f` converges as `t → ∞` and its right
derivative converges to `L`, then `L = 0`. -/
theorem deriv_tendsto_zero {f f' : ℝ → ℝ} {a l L : ℝ} (hfc : ContinuousOn f (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t)
    (hf : Tendsto f atTop (𝓝 l)) (hf' : Tendsto f' atTop (𝓝 L)) : L = 0 := by
  by_contra hL
  -- `f` is Cauchy at infinity: eventually `|f t − l| < 1/2 · …`
  rcases lt_or_gt_of_ne hL with hL | hL
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (hf'.eventually (gt_mem_nhds (by linarith : L < L / 2)))
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (hf.eventually (Metric.ball_mem_nhds l
      (by linarith : (0 : ℝ) < 1)))
    set s := max (max T T') a
    have hs : a ≤ s := le_max_right _ _
    set t := s + 4 / (-L)
    have h4 : 0 < 4 / (-L) := div_pos (by norm_num) (by linarith)
    have hst : s ≤ t := by simp only [t]; linarith
    have key := le_of_rderiv_le (f := f) (f' := f') (c := L / 2) hst
      (hfc.mono fun u hu => hs.trans hu.1) (fun u hu => hd u (hs.trans hu.1))
      (fun u hu => (hT u ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hu.1)).le)
    have h1 := hT' s ((le_max_right _ _ |>.trans (le_max_left _ _)))
    have h2 := hT' t ((le_max_right _ _ |>.trans (le_max_left _ _)).trans hst)
    rw [Real.dist_eq] at h1 h2
    have : L / 2 * (t - s) = -2 := by simp only [t]; field_simp; ring
    rw [this] at key
    have := abs_lt.1 h1; have := abs_lt.1 h2
    linarith
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (hf'.eventually (lt_mem_nhds (by linarith : L / 2 < L)))
    obtain ⟨T', hT'⟩ := eventually_atTop.1 (hf.eventually (Metric.ball_mem_nhds l
      (by linarith : (0 : ℝ) < 1)))
    set s := max (max T T') a
    have hs : a ≤ s := le_max_right _ _
    set t := s + 4 / L
    have h4 : 0 < 4 / L := div_pos (by norm_num) hL
    have hst : s ≤ t := by simp only [t]; linarith
    have key := ge_of_rderiv_ge (f := f) (f' := f') (c := L / 2) hst
      (hfc.mono fun u hu => hs.trans hu.1) (fun u hu => hd u (hs.trans hu.1))
      (fun u hu => (hT u ((le_max_left _ _ |>.trans (le_max_left _ _)).trans hu.1)).le)
    have h1 := hT' s ((le_max_right _ _ |>.trans (le_max_left _ _)))
    have h2 := hT' t ((le_max_right _ _ |>.trans (le_max_left _ _)).trans hst)
    rw [Real.dist_eq] at h1 h2
    have : L / 2 * (t - s) = 2 := by simp only [t]; field_simp; ring
    rw [this] at key
    have := abs_lt.1 h1; have := abs_lt.1 h2
    linarith

/-- A function bounded above cannot stay in a region where its right derivative is at least
`c > 0`: if `c ≤ z'` wherever `z ≥ K` (on `[t₀, ∞)`) and `z ≤ B` there, then `z < K` on
`[t₀, ∞)`. -/
theorem lt_of_barrier_up {z z' : ℝ → ℝ} {t₀ K c B : ℝ} (hc : 0 < c)
    (hzc : ContinuousOn z (Ici t₀)) (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt z (z' t) (Ici t) t)
    (hK : ∀ t, t₀ ≤ t → K ≤ z t → c < z' t) (hB : ∀ t, t₀ ≤ t → z t ≤ B) :
    ∀ t, t₀ ≤ t → z t < K := by
  intro t₁ ht₁
  by_contra hge
  push Not at hge
  have hbar := barrier_up (hzc.mono (Ici_subset_Ici.2 ht₁)) (fun t ht => hd t (ht₁.trans ht))
    (fun t ht => hK t (ht₁.trans ht)) hge hc.le
  set T := t₁ + (B - z t₁ + 1) / c
  have hz1 := hB t₁ ht₁
  have hT : t₁ ≤ T := by
    have : 0 ≤ (B - z t₁ + 1) / c := div_nonneg (by linarith) hc.le
    simp only [T]; linarith
  have hlin : c * (T - t₁) = B - z t₁ + 1 := by simp only [T]; field_simp; ring
  have h1 := hbar T hT
  have h2 := hB T (ht₁.trans hT)
  linarith

/-- **Comparison for a linear equation.** If `u` is continuous on `[0, ∞)`, bounded below, with
right derivative `u̇ = k u − f`, `k ≥ c > 0` and `f > 0`, then `u > 0` on `[0, ∞)`. (If `u t₀ ≤ 0`,
then `u` becomes negative right after `t₀` and, below its value `K < 0` there, `u̇ < c K < 0`, so
`u → −∞` linearly.) -/
theorem pos_of_linODE {u u' k f : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hu : ContinuousOn u (Ici 0)) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hode : ∀ t, 0 ≤ t → u' t = k t * u t - f t) (hk : ∀ t, 0 ≤ t → c ≤ k t)
    (hf : ∀ t, 0 ≤ t → 0 < f t) (hB : ∀ t, 0 ≤ t → B ≤ u t) : ∀ t, 0 ≤ t → 0 < u t := by
  intro t₀ ht₀
  by_contra hneg
  push Not at hneg
  have hd0 : u' t₀ < 0 := by
    rw [hode t₀ ht₀]
    have := hk t₀ ht₀; have := hf t₀ ht₀
    nlinarith [mul_nonneg (sub_nonneg.2 (hk t₀ ht₀)) (by linarith : (0 : ℝ) ≤ -u t₀)]
  -- a later time with `u < 0`
  obtain ⟨t₁, ht₁, ht₁0⟩ : ∃ t₁, u t₁ < 0 ∧ t₀ ≤ t₁ := by
    have := eventually_lt_of_rderiv_pos (hd t₀ ht₀).neg (by linarith)
    obtain ⟨y, hy, hy'⟩ := (this.and self_mem_nhdsWithin).exists
    have hy2 : -u t₀ < -u y := hy
    exact ⟨y, by linarith, le_of_lt hy'⟩
  have h1 : 0 ≤ t₁ := ht₀.trans ht₁0
  set K := u t₁ with hK
  have hc' : 0 < -(c * K) := by nlinarith
  -- `−u` is bounded above and grows at rate `≥ −cK` while `−u ≥ −K`
  have := lt_of_barrier_up (z := fun t => -u t) (z' := fun t => -u' t) (t₀ := t₁) (K := -K)
    (c := -(c * K) / 2) (B := -B) (by linarith) (hu.neg.mono (Ici_subset_Ici.2 h1))
    (fun t ht => (hd t (h1.trans ht)).neg)
    (fun t ht hzt => by
      have h0t : 0 ≤ t := h1.trans ht
      rw [hode t h0t]
      have := hk t h0t; have := hf t h0t
      nlinarith [mul_nonneg (sub_nonneg.2 (hk t h0t)) (by linarith : (0 : ℝ) ≤ -u t)])
    (fun t ht => by have := hB t (h1.trans ht); linarith) t₁ le_rfl
  simp only [hK] at this
  exact lt_irrefl _ this

/-- **A bounded solution of a linear equation converges to the stationary value.** If `u` is
continuous on `[0, ∞)` and bounded, with right derivative `u̇ = k u − f`, where `k → k∞ > 0` and
`f → f∞`, then `u → f∞ / k∞`. (If `u ≥ f∞/k∞ + ε` at a late time, then `u̇` is bounded below by a
positive constant from then on and `u` is unbounded; symmetrically below.) -/
theorem tendsto_of_bounded_linODE {u u' k f : ℝ → ℝ} {kinf finf M : ℝ} (hkinf : 0 < kinf)
    (hu : ContinuousOn u (Ici 0)) (hd : ∀ t, 0 ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hode : ∀ t, 0 ≤ t → u' t = k t * u t - f t)
    (hk : Tendsto k atTop (𝓝 kinf)) (hf : Tendsto f atTop (𝓝 finf))
    (hM : ∀ t, 0 ≤ t → |u t| ≤ M) : Tendsto u atTop (𝓝 (finf / kinf)) := by
  set L := finf / kinf with hL
  have hkL : kinf * L = finf := by rw [hL]; field_simp
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- eventually `k ≥ 0` and the field at the levels `L ± ε/2` has a definite sign
  have hup : Tendsto (fun t => k t * (L + ε / 2) - f t) atTop (𝓝 (kinf * (L + ε / 2) - finf)) :=
    (hk.mul_const _).sub hf
  have hdn : Tendsto (fun t => k t * (L - ε / 2) - f t) atTop (𝓝 (kinf * (L - ε / 2) - finf)) :=
    (hk.mul_const _).sub hf
  have hc : 0 < kinf * ε / 4 := by positivity
  have e1 : kinf * ε / 4 < kinf * (L + ε / 2) - finf := by rw [← hkL]; nlinarith
  have e2 : kinf * (L - ε / 2) - finf < -(kinf * ε / 4) := by rw [← hkL]; nlinarith
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hk.eventually (lt_mem_nhds hkinf)).and
    ((hup.eventually (lt_mem_nhds e1)).and (hdn.eventually (gt_mem_nhds e2))))
  set T' := max T 0
  have hT0 : 0 ≤ T' := le_max_right _ _
  have hTT : T ≤ T' := le_max_left _ _
  -- below the upper level
  have hbelow : ∀ t, T' ≤ t → u t < L + ε / 2 := by
    refine lt_of_barrier_up (z' := u') (c := kinf * ε / 4) (B := M) hc
      (hu.mono (Ici_subset_Ici.2 hT0)) (fun t ht => hd t (hT0.trans ht)) (fun t ht hzt => ?_)
      (fun t ht => (abs_le.1 (hM t (hT0.trans ht))).2)
    obtain ⟨h1, h2, -⟩ := hT t (hTT.trans ht)
    rw [hode t (hT0.trans ht)]
    nlinarith [mul_le_mul_of_nonneg_left hzt h1.le]
  -- above the lower level
  have habove : ∀ t, T' ≤ t → L - ε / 2 < u t := by
    have := lt_of_barrier_up (z := fun t => -u t) (z' := fun t => -u' t)
      (K := -(L - ε / 2)) (c := kinf * ε / 4) (B := M) hc
      (hu.neg.mono (Ici_subset_Ici.2 hT0)) (fun t ht => (hd t (hT0.trans ht)).neg)
      (fun t ht hzt => by
        obtain ⟨h1, -, h3⟩ := hT t (hTT.trans ht)
        rw [hode t (hT0.trans ht)]
        have hzt' : u t ≤ L - ε / 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hzt' h1.le])
      (fun t ht => by have := (abs_le.1 (hM t (hT0.trans ht))).1; linarith)
    intro t ht
    have := this t ht
    linarith
  refine ⟨T', fun t ht => ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hbelow t ht, habove t ht]

/-! ## "Markov ⇒ monotone" -/

/-- A path with right derivative `Φ(p_t)` (for an arbitrary `Φ`) cannot have a strict interior
maximum. -/
theorem no_interior_max {p Φ : ℝ → ℝ} {x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hc : ContinuousOn p (Icc x z))
    (hd : ∀ t ∈ Ico x z, HasDerivWithinAt p (Φ (p t)) (Ici t) t)
    (hmax : max (p x) (p z) < p y) : False := by
  have hxz : x ≤ z := by linarith
  obtain ⟨ts, hts, hmaxts⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hxz) hc
  set M := p ts
  set m := max (p x) (p z)
  have hyM : p y ≤ M := hmaxts ⟨hxy.le, hyz.le⟩
  have hmM : m < M := lt_of_lt_of_le hmax hyM
  have hpx : p x ≤ m := le_max_left _ _
  have hpz : p z ≤ m := le_max_right _ _
  have htsz : ts < z := by
    rcases eq_or_lt_of_le hts.2 with h | h
    · exfalso
      have hMz : M = p z := by simp only [M, h]
      rw [hMz] at hmM; exact absurd hmM (not_lt.2 hpz)
    · exact h
  -- Step 1: `Φ c = 0` for `c ∈ (m, M)`: the level `c` is crossed upwards and downwards
  have hΦ0 : ∀ c, m < c → c < M → Φ c = 0 := by
    intro c hmc hcM
    obtain ⟨τ1, hτ1, hpτ1, hgt1⟩ := last_upcrossing hts.1
      (hc.mono (Icc_subset_Icc le_rfl hts.2)) (by linarith) hcM
    obtain ⟨τ3, hτ3, hpτ3, hlt3⟩ := last_downcrossing htsz.le
      (hc.mono (Icc_subset_Icc hts.1 le_rfl)) hcM.le (by linarith)
    have h1 : 0 ≤ Φ c := by
      have := hd τ1 ⟨hτ1.1, lt_of_lt_of_le hτ1.2 hts.2⟩
      rw [hpτ1] at this
      refine rderiv_nonneg this ?_
      filter_upwards [Ioc_mem_nhdsGT hτ1.2] with u hu
      rw [hpτ1]; exact (hgt1 u hu).le
    have h2 : Φ c ≤ 0 := by
      have := hd τ3 ⟨hts.1.trans hτ3.1, hτ3.2⟩
      rw [hpτ3] at this
      refine rderiv_nonpos this ?_
      filter_upwards [Ioc_mem_nhdsGT hτ3.2] with u hu
      rw [hpτ3]; exact (hlt3 u hu).le
    linarith
  -- Step 2: from the last up-crossing of the middle level, `p` cannot climb back to `M`
  set c0 := (m + M) / 2
  obtain ⟨τ1, hτ1, hpτ1, hgt1⟩ := last_upcrossing hts.1
    (hc.mono (Icc_subset_Icc le_rfl hts.2)) (show p x ≤ c0 by simp only [c0]; linarith)
    (show c0 < M by simp only [c0]; linarith)
  have hbound : ∀ u ∈ Ico τ1 ts, Φ (p u) ≤ 0 := by
    intro u hu
    have huK : u ∈ Icc x z := ⟨hτ1.1.trans hu.1, hu.2.le.trans hts.2⟩
    have hpu_ge : c0 ≤ p u := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hpτ1]
      · exact (hgt1 u ⟨h, hu.2.le⟩).le
    have hmu : p u ≤ M := hmaxts huK
    rcases lt_or_eq_of_le hmu with hlt | heq
    · exact (hΦ0 _ (by simp only [c0] at hpu_ge; linarith) hlt).le
    · have huz : u < z := lt_trans hu.2 htsz
      have := hd u ⟨huK.1, huz⟩
      refine rderiv_nonpos this ?_
      filter_upwards [Ioc_mem_nhdsGT huz] with v hv
      rw [heq]; exact (hmaxts ⟨huK.1.trans hv.1.le, hv.2⟩ : p v ≤ M)
  have hle := image_le_of_deriv_right_le_deriv_boundary (a := τ1) (b := ts)
    (f' := fun u => Φ (p u)) (B := fun _ => c0) (B' := fun _ => 0)
    (hc.mono (Icc_subset_Icc hτ1.1 hts.2))
    (fun u hu => hd u ⟨hτ1.1.trans hu.1, lt_of_lt_of_le hu.2 htsz.le⟩) (le_of_eq hpτ1)
    continuousOn_const (fun _ _ => hasDerivWithinAt_const _ _ _) hbound
    (right_mem_Icc.2 hτ1.2.le)
  simp only [c0] at hle
  linarith

/-- **"Markov ⇒ monotone"**. A path `p`, continuous on `[a, ∞)`, whose
right derivative at every `t ≥ a` is `Φ(p_t)` for an *arbitrary* function `Φ` (no continuity or
Lipschitz assumption), is monotone or antitone on `[a, ∞)`. Under Markov strategies the right
derivative of the belief is a function of the belief alone; this is the rigorous form of the
steps "the belief is monotone" in the proofs of Lemmas D.3 `lem:SalltoSS`, SE.2 `lem:convSS1p`
and 1 `lem:instantORnever`. -/
theorem monotoneOn_or_antitoneOn_of_autonomous {p Φ : ℝ → ℝ} {a : ℝ}
    (hc : ContinuousOn p (Ici a)) (hd : ∀ t ∈ Ici a, HasDerivWithinAt p (Φ (p t)) (Ici t) t) :
    MonotoneOn p (Ici a) ∨ AntitoneOn p (Ici a) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hcase⟩ :=
    not_monotoneOn_not_antitoneOn_iff_exists_lt_lt.1 hcon
  have hcK : ContinuousOn p (Icc x z) := hc.mono (fun u hu => mem_Ici.2 (le_trans hx hu.1))
  have hdK : ∀ t ∈ Ico x z, HasDerivWithinAt p (Φ (p t)) (Ici t) t :=
    fun t ht => hd t (mem_Ici.2 (le_trans hx ht.1))
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact no_interior_max hxy hyz hcK hdK (max_lt h1 h2)
  · refine no_interior_max (p := fun u => -p u) (Φ := fun v => -Φ (-v)) hxy hyz hcK.neg
      (fun t ht => by convert (hdK t ht).neg using 2; simp) ?_
    simp only [max_lt_iff, neg_lt_neg_iff]
    exact ⟨h1, h2⟩

/-- **A solution of a scalar autonomous equation cannot turn back** (one-sided form). If, in
addition, `p a ≤ p t` for all `t ≥ a`, then `p` is non-decreasing on `[a, ∞)`. -/
theorem monotoneOn_of_autonomous {p Φ : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn p (Ici a))
    (hd : ∀ t ∈ Ici a, HasDerivWithinAt p (Φ (p t)) (Ici t) t)
    (hmin : ∀ t ∈ Ici a, p a ≤ p t) : MonotoneOn p (Ici a) := by
  rcases monotoneOn_or_antitoneOn_of_autonomous hc hd with h | h
  · exact h
  · intro s hs t ht _
    have hs' : p s = p a := le_antisymm (h (mem_Ici.2 le_rfl) hs (mem_Ici.1 hs)) (hmin s hs)
    have ht' : p t = p a := le_antisymm (h (mem_Ici.2 le_rfl) ht (mem_Ici.1 ht)) (hmin t ht)
    rw [hs', ht']

end RevealingRR
