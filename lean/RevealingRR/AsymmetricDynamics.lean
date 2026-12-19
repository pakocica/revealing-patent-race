import RevealingRR.AsymmetricPhi
import RevealingRR.AsymmetricCompare
import RevealingRR.Revelation

/-!
# One firm known to have a breakthrough: trajectories (Lemmas SE.2, SE.3, SE.4, SE.10, SD.3)

Supplementary Appendix SE `SA:I` (see `Asymmetric.lean` for the setting). This file is the
trajectory layer of the asymmetric game: everything here is about solutions of
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq4`, and nothing is assumed beyond the solution itself. The stable-manifold input enters only in
`AsymmetricDynamicsProp4.lean` (Props. 4 and 5).

## Solutions
A *solution on `[a, ∞)`* (`IsSolFrom r x a`) is a continuous `x : ℝ → ℝ⁴` with right derivative
`field r (x t)` at every `t ≥ a` (the form used by Mathlib's
`ODE_solution_unique_of_mem_Icc_right`).
It is automatically two-sided differentiable on `(a, ∞)` (`IsSolFrom.hasDerivAt`), so solutions are
unique forwards *and* backwards (`IsSolFrom.eqOn`, from Mathlib's Gronwall-based uniqueness and the
local Lipschitz property of the polynomial field). Problem S1 `prob:ODE1pe` is `IsProblemSol`.

## Results
* Lemma SD.3 `lem:bothConv`: `lem_bothConv` (with the sign conditions on `ω^∞` that the paper's
  "unique root with positive derivative" gives; `lem_bothConv_of_root` is the paper's form).
* "Markov ⇒ monotone": `RevealingRR.monotoneOn_or_antitoneOn_of_autonomous`
  (`Common.lean`): a path whose right derivative is any function of its current value is
  monotone.
* "`ṗ → 0`": `deriv_tendsto_zero`.
* Lemma SE.3 `lem:EAB` (i), (ii) along trajectories: `lem_EAB_i`, `lem_EAB_ii` (the
  infimum/supremum argument of the paper), and continuity of `φ^{1,B}`, `φ^{1,A}`
  (`continuousOn_phiB`, `continuousOn_phiA`), which the paper states without proof.
* Lemma SE.10 `lem:alltoSS1p`: `lem_alltoSS1p`, with the exclusion of `p_∞ = 1` repaired.
* Lemma SE.2 `lem:convSS1p`: `lem_convSS1p`; with it, Proposition 6 `prop:e1Ae1B` along every
  solution of Problem S1 (`prop_e1Ae1B_sol`).
* Lemma SE.4 `lem:e1ABinc`: `lem_e1ABinc`, for either direction of motion of the belief (the
  sign-reversed version is the one the upper branch needs, H0).
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

/-! ### Generic facts about right derivatives -/

/-- A function non-decreasing on `[a, ∞)` stays below its limit. -/
theorem MonotoneOn.le_of_tendsto' {f : ℝ → ℝ} {a l : ℝ} (hf : MonotoneOn f (Ici a))
    (hl : Tendsto f atTop (𝓝 l)) {t : ℝ} (ht : a ≤ t) : f t ≤ l :=
  ge_of_tendsto hl (eventually_atTop.2 ⟨t, fun _ hs => hf ht (ht.trans hs) hs⟩)

/-- A function non-increasing on `[a, ∞)` stays above its limit. -/
theorem AntitoneOn.ge_of_tendsto' {f : ℝ → ℝ} {a l : ℝ} (hf : AntitoneOn f (Ici a))
    (hl : Tendsto f atTop (𝓝 l)) {t : ℝ} (ht : a ≤ t) : l ≤ f t :=
  le_of_tendsto hl (eventually_atTop.2 ⟨t, fun _ hs => hf ht (ht.trans hs) hs⟩)

/-- **Right derivatives and continuity give a two-sided derivative.** If `f` is continuous on
`[a, ∞)` with right derivative `g s` at every `s ≥ a`, and `g` is continuous on `[a, ∞)`, then
`f` has derivative `g t` at every `t > a`. (Proof: `f` agrees with `f c + ∫_c^· g` near `t`.) -/
theorem hasDerivAt_of_rderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f g : ℝ → E} {a t : ℝ} (hat : a < t) (hf : ContinuousOn f (Ici a))
    (hg : ContinuousOn g (Ici a)) (hd : ∀ s, a ≤ s → HasDerivWithinAt f (g s) (Ici s) s) :
    HasDerivAt f (g t) t := by
  set c := (a + t) / 2 with hc_def
  have hac : a < c := by rw [hc_def]; linarith
  have hct : c < t := by rw [hc_def]; linarith
  set F : ℝ → E := fun s => f c + ∫ u in c..s, g u with hF_def
  have hgo : ContinuousOn g (Ioi a) := hg.mono Ioi_subset_Ici_self
  have hF : ∀ s, a < s → HasDerivAt F (g s) s := by
    intro s hs
    have hsub : uIcc c s ⊆ Ici a := fun u hu => by
      rcases mem_uIcc.1 hu with h | h
      · exact mem_Ici.2 (hac.le.trans h.1)
      · exact mem_Ici.2 (hs.le.trans h.1)
    have hint : IntervalIntegrable g MeasureTheory.volume c s :=
      (hg.mono hsub).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hgo.stronglyMeasurableAtFilter isOpen_Ioi s hs)
      (hgo.continuousAt (Ioi_mem_nhds hs))).const_add (f c)
  have hconst : ∀ s ∈ Icc c (t + 1), f s - F s = f c - F c := by
    apply constant_of_has_deriv_right_zero (f := fun u => f u - F u)
    · refine (hf.mono fun u (hu : u ∈ Icc c (t + 1)) => mem_Ici.2 (hac.le.trans hu.1)).sub ?_
      exact fun u (hu : u ∈ Icc c (t + 1)) =>
        (hF u (hac.trans_le hu.1)).continuousAt.continuousWithinAt
    · intro s hs
      have := (hd s (hac.le.trans hs.1)).sub (hF s (hac.trans_le hs.1)).hasDerivWithinAt
      rw [sub_self] at this
      exact this
  have hFc : F c = f c := by simp [hF_def]
  have heq : f =ᶠ[𝓝 t] F := by
    filter_upwards [Ioo_mem_nhds hct (by linarith : t < t + 1)] with s hs
    have := hconst s ⟨hs.1.le, hs.2.le⟩
    rw [hFc, sub_self] at this
    exact sub_eq_zero.1 this
  exact (hF t (hac.trans hct)).congr_of_eventuallyEq heq

/-- Right derivative of a time shift. -/
theorem hasDerivWithinAt_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {t c : ℝ} (h : HasDerivWithinAt f f' (Ici (t + c)) (t + c)) :
    HasDerivWithinAt (fun s => f (s + c)) f' (Ici t) t := by
  have h2 : HasDerivWithinAt (fun s : ℝ => s + c) 1 (Ici t) t :=
    ((hasDerivAt_id t).add_const c).hasDerivWithinAt
  have := h.scomp t h2 (fun s hs => by simp only [mem_Ici] at hs ⊢; linarith)
  rw [one_smul] at this
  exact this

/-! ### "Markov ⇒ monotone" for arbitrary paths

Proved once in `Common.lean` (`RevealingRR.monotoneOn_or_antitoneOn_of_autonomous`). -/

@[deprecated RevealingRR.monotoneOn_or_antitoneOn_of_autonomous (since := "2026-10-29")]
alias monotoneOn_or_antitoneOn_of_autonomous :=
  RevealingRR.monotoneOn_or_antitoneOn_of_autonomous

/-! ### Lemma SD.3 `lem:bothConv` -/

/-- A continuous function that is negative on `[a, b]` is bounded away from `0` there. -/
theorem exists_neg_bound {f : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hneg : ∀ y ∈ Icc a b, f y < 0) : ∃ L, 0 < L ∧ ∀ y ∈ Icc a b, f y ≤ -L := by
  rcases le_or_gt a b with hab | hab
  · obtain ⟨y0, hy0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) hc
    refine ⟨-f y0, by linarith [hneg y0 hy0], fun y hy => ?_⟩
    have : f y ≤ f y0 := hmax hy
    linarith
  · exact ⟨1, one_pos, fun y hy => absurd (hy.1.trans hy.2) (not_le.2 hab)⟩

/-- **Lemma SD.3 `lem:bothConv`.** Let `ω^t → ω^∞` uniformly on `[0, 1]` as `t → ∞`, with
`ω^∞` continuous, negative on `[0, z_∞)` and positive on `(z_∞, 1]`. If `z_t ∈ [0, 1]` and
`ż_t = ω^t(z_t)` for all `t ≥ a` (right derivatives, `z` continuous), then `z_t → z_∞`. (The paper
has `a = 0`.)

The sign conditions are what the paper's hypotheses ("`ω^∞` has a unique root `z_∞` and
`(ω^∞)'(z_∞) > 0`") give, see `lem_bothConv_of_root`; continuous differentiability of `ω^t` is not
needed. -/
theorem lem_bothConv {ω : ℝ → ℝ → ℝ} {ωi : ℝ → ℝ} {z : ℝ → ℝ} {zi a : ℝ}
    (hunif : TendstoUniformlyOn ω ωi atTop (Icc 0 1)) (hcont : ContinuousOn ωi (Icc 0 1))
    (hneg : ∀ y ∈ Icc (0 : ℝ) 1, y < zi → ωi y < 0) (hpos : ∀ y ∈ Icc (0 : ℝ) 1, zi < y → 0 < ωi y)
    (hz : ∀ t, a ≤ t → z t ∈ Icc (0 : ℝ) 1) (hzc : ContinuousOn z (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt z (ω t (z t)) (Ici t) t) :
    Tendsto z atTop (𝓝 zi) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- bounds on `ω^∞` away from the root
  obtain ⟨L1, hL1, hb1⟩ := exists_neg_bound (a := 0) (b := min (zi - ε) 1)
    (hcont.mono (fun y hy => ⟨hy.1, hy.2.trans (min_le_right _ _)⟩))
    (fun y hy => hneg y ⟨hy.1, hy.2.trans (min_le_right _ _)⟩
      (by linarith [hy.2.trans (min_le_left _ _)]))
  obtain ⟨L2, hL2, hb2⟩ := exists_neg_bound (f := fun y => -ωi y) (a := max (zi + ε) 0) (b := 1)
    (hcont.mono (fun y (hy : y ∈ Icc (max (zi + ε) 0) 1) =>
      ⟨(le_max_right _ _).trans hy.1, hy.2⟩)).neg
    (fun y hy => neg_neg_of_pos (hpos y ⟨(le_max_right _ _).trans hy.1, hy.2⟩
      (by linarith [(le_max_left _ _).trans hy.1])))
  set L := min L1 L2 with hL_def
  have hL : 0 < L := lt_min hL1 hL2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif (L / 2)
    (by linarith))
  refine ⟨max N a, fun t0 ht0 => ?_⟩
  have ht0N : N ≤ t0 := (le_max_left _ _).trans ht0
  have ht00 : a ≤ t0 := (le_max_right _ _).trans ht0
  have hzc' : ContinuousOn z (Ici t0) := hzc.mono (Ici_subset_Ici.2 ht00)
  have hd' : ∀ t, t0 ≤ t → HasDerivWithinAt z (ω t (z t)) (Ici t) t :=
    fun t ht => hd t (ht00.trans ht)
  have hclose : ∀ t, t0 ≤ t → ∀ y ∈ Icc (0 : ℝ) 1, |ωi y - ω t y| < L / 2 := by
    intro t ht y hy
    have := hN t (ht0N.trans ht) y hy
    rwa [Real.dist_eq] at this
  have h4 : 0 < 4 / L := div_pos (by norm_num) hL
  rw [Real.dist_eq, abs_lt]
  constructor
  · by_contra hc
    push Not at hc
    have hb := barrier_down hzc' hd' (K := zi - ε) (c := L / 2) (fun t ht hzt => by
      have hzt01 := hz t (ht00.trans ht)
      have h1 := hb1 (z t) ⟨hzt01.1, le_min hzt hzt01.2⟩
      have h2 := (abs_lt.1 (hclose t ht (z t) hzt01)).1
      have : L ≤ L1 := min_le_left _ _
      linarith) (by linarith) (by linarith) (t0 + 4 / L) (by linarith)
    have : L / 2 * (t0 + 4 / L - t0) = 2 := by field_simp; ring
    rw [this] at hb
    have := (hz t0 ht00).2
    have := (hz (t0 + 4 / L) (by linarith)).1
    linarith
  · by_contra hc
    push Not at hc
    have hb := barrier_up hzc' hd' (K := zi + ε) (c := L / 2) (fun t ht hzt => by
      have hzt01 := hz t (ht00.trans ht)
      have h1 := hb2 (z t) ⟨max_le hzt hzt01.1, hzt01.2⟩
      have h2 := (abs_lt.1 (hclose t ht (z t) hzt01)).2
      have : L ≤ L2 := min_le_right _ _
      linarith) (by linarith) (by linarith) (t0 + 4 / L) (by linarith)
    have : L / 2 * (t0 + 4 / L - t0) = 2 := by field_simp; ring
    rw [this] at hb
    have := (hz t0 ht00).1
    have := (hz (t0 + 4 / L) (by linarith)).2
    linarith

/-- Sign pattern from a unique root with positive derivative (the hypotheses of the paper's
`lem:bothConv`): `ω` is negative on `[0, z)` and positive on `(z, 1]`. -/
theorem signs_of_unique_root {ω : ℝ → ℝ} {z d : ℝ} (hc : ContinuousOn ω (Icc 0 1))
    (hz : z ∈ Icc (0 : ℝ) 1) (huniq : ∀ y ∈ Icc (0 : ℝ) 1, ω y = 0 → y = z) (hroot : ω z = 0)
    (hder : HasDerivWithinAt ω d (Icc 0 1) z) (hd : 0 < d) :
    (∀ y ∈ Icc (0 : ℝ) 1, y < z → ω y < 0) ∧ (∀ y ∈ Icc (0 : ℝ) 1, z < y → 0 < ω y) := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.1 hder).eventually (lt_mem_nhds hd)
  constructor
  · intro y hy hyz
    by_contra hc'
    push Not at hc'
    have hsub : Ioo y z ⊆ Icc 0 1 \ {z} := fun u hu =>
      ⟨⟨hy.1.trans hu.1.le, hu.2.le.trans hz.2⟩, hu.2.ne⟩
    have hev : ∀ᶠ u in 𝓝[<] z, 0 < slope ω z u ∧ u ∈ Ioo y z := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT hyz]
      exact (hslope.filter_mono (nhdsWithin_mono _ hsub)).and self_mem_nhdsWithin
    obtain ⟨u, hu1, hu2⟩ := hev.exists
    rw [slope_def_field, hroot, sub_zero] at hu1
    have hωu : ω u < 0 := by
      have : u - z < 0 := by linarith [hu2.2]
      have := (div_pos_iff.1 hu1)
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · linarith
      · linarith
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hu2.1.le
      (hc.mono (Icc_subset_Icc hy.1 (hu2.2.le.trans hz.2))) ⟨hωu.le, hc'⟩
    have := huniq w ⟨hy.1.trans hw.1, hw.2.trans (hu2.2.le.trans hz.2)⟩ hw0
    linarith [hw.2, hu2.2]
  · intro y hy hzy
    by_contra hc'
    push Not at hc'
    have hsub : Ioo z y ⊆ Icc 0 1 \ {z} := fun u hu =>
      ⟨⟨hz.1.trans hu.1.le, hu.2.le.trans hy.2⟩, hu.1.ne'⟩
    have hev : ∀ᶠ u in 𝓝[>] z, 0 < slope ω z u ∧ u ∈ Ioo z y := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hzy]
      exact (hslope.filter_mono (nhdsWithin_mono _ hsub)).and self_mem_nhdsWithin
    obtain ⟨u, hu1, hu2⟩ := hev.exists
    rw [slope_def_field, hroot, sub_zero] at hu1
    have hωu : 0 < ω u := by
      have : 0 < u - z := by linarith [hu2.1]
      exact (div_pos_iff_of_pos_right this).1 hu1
    obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hu2.2.le
      (hc.mono (Icc_subset_Icc (hz.1.trans hu2.1.le) hy.2)) ⟨hc', hωu.le⟩
    have := huniq w ⟨hz.1.trans (hu2.1.le.trans hw.1), hw.2.trans hy.2⟩ hw0
    linarith [hw.1, hu2.1]

/-- **Lemma SD.3 `lem:bothConv`, as stated in the paper.** `ω^t → ω^∞` uniformly on `[0, 1]`,
`ω^∞` continuous with a unique root `z_∞ ∈ [0, 1]` and `(ω^∞)'(z_∞) > 0` (derivative within
`[0, 1]`); if `z_t ∈ [0, 1]` and `ż_t = ω^t(z_t)` for `t ≥ 0`, then `z_t → z_∞`. -/
theorem lem_bothConv_of_root {ω : ℝ → ℝ → ℝ} {ωi : ℝ → ℝ} {z : ℝ → ℝ} {zi d : ℝ}
    (hunif : TendstoUniformlyOn ω ωi atTop (Icc 0 1)) (hcont : ContinuousOn ωi (Icc 0 1))
    (hzi : zi ∈ Icc (0 : ℝ) 1) (huniq : ∀ y ∈ Icc (0 : ℝ) 1, ωi y = 0 → y = zi)
    (hroot : ωi zi = 0) (hder : HasDerivWithinAt ωi d (Icc 0 1) zi) (hd : 0 < d)
    (hz : ∀ t, 0 ≤ t → z t ∈ Icc (0 : ℝ) 1) (hzc : ContinuousOn z (Ici 0))
    (hdz : ∀ t, 0 ≤ t → HasDerivWithinAt z (ω t (z t)) (Ici t) t) :
    Tendsto z atTop (𝓝 zi) := by
  obtain ⟨hneg, hpos⟩ := signs_of_unique_root hcont hzi huniq hroot hder hd
  exact lem_bothConv hunif hcont hneg hpos hz hzc hdz

/-! ### Solutions of the system and Problem S1 `prob:ODE1pe` -/

@[simp] theorem field_zero (r : ℝ) (y : Fin 4 → ℝ) :
    field r y 0 = F1A r (y 0) (y 1) (y 2) (y 3) := rfl
@[simp] theorem field_one (r : ℝ) (y : Fin 4 → ℝ) :
    field r y 1 = F1B r (y 0) (y 1) (y 2) (y 3) := rfl
@[simp] theorem field_two (r : ℝ) (y : Fin 4 → ℝ) :
    field r y 2 = F0B r (y 0) (y 1) (y 2) (y 3) := rfl
@[simp] theorem field_three (r : ℝ) (y : Fin 4 → ℝ) :
    field r y 3 = Fp r (y 0) (y 1) (y 2) (y 3) := rfl

/-- The vector field is smooth (it is polynomial). -/
theorem contDiff_field (r : ℝ) : ContDiff ℝ 1 (field r) := by
  apply contDiff_pi.2; intro i
  fin_cases i
  · change ContDiff ℝ 1 (fun y : Fin 4 → ℝ => F1A r (y 0) (y 1) (y 2) (y 3)); unfold F1A; fun_prop
  · change ContDiff ℝ 1 (fun y : Fin 4 → ℝ => F1B r (y 0) (y 1) (y 2) (y 3)); unfold F1B; fun_prop
  · change ContDiff ℝ 1 (fun y : Fin 4 → ℝ => F0B r (y 0) (y 1) (y 2) (y 3)); unfold F0B; fun_prop
  · change ContDiff ℝ 1 (fun y : Fin 4 → ℝ => Fp r (y 0) (y 1) (y 2) (y 3)); unfold Fp; fun_prop

theorem continuous_field (r : ℝ) : Continuous (field r) := (contDiff_field r).continuous

/-- The vector field is Lipschitz on every closed ball. -/
theorem exists_lipschitzOnWith_field (r R : ℝ) :
    ∃ K, LipschitzOnWith K (field r) (Metric.closedBall 0 R) :=
  ((contDiff_field r).locallyLipschitz.locallyLipschitzOn).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 R)

/-- The constraints of Problem S1 `prob:ODE1pe` at a state `y = (e^{1,A}, e^{1,B}, e^{0,B}, p^B)`:
`e^{1,A}, e^{1,B} ∈ (0,1)`, `e^{0,B} ∈ (0, 1 − e^{1,B})`, `p^B ∈ [0,1)`. -/
structure Admissible (y : Fin 4 → ℝ) : Prop where
  e1A_pos : 0 < y 0
  e1A_lt : y 0 < 1
  e1B_pos : 0 < y 1
  e1B_lt : y 1 < 1
  e0B_pos : 0 < y 2
  e0B_lt : y 2 < 1 - y 1
  p_nonneg : 0 ≤ y 3
  p_lt : y 3 < 1

/-- An admissible state lies in the closed unit ball (sup norm). -/
theorem Admissible.mem_closedBall {y : Fin 4 → ℝ} (h : Admissible y) :
    y ∈ Metric.closedBall (0 : Fin 4 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have := h.e1A_pos; have := h.e1A_lt; have := h.e1B_pos; have := h.e1B_lt
  have := h.e0B_pos; have := h.e0B_lt; have := h.p_nonneg; have := h.p_lt
  fin_cases i <;> simp <;> constructor <;> linarith

/-- An admissible critical point is the critical point of Lemma E.1 `lem:uniqueSS1p`. -/
theorem Admissible.isCrit {r : ℝ} {y : Fin 4 → ℝ} (h : Admissible y) (hf : field r y = 0) :
    IsCrit r (y 0) (y 1) (y 2) (y 3) := by
  have f0 := congrFun hf 0; have f1 := congrFun hf 1
  have f2 := congrFun hf 2; have f3 := congrFun hf 3
  simp only [field_zero, field_one, field_two, field_three, Pi.zero_apply] at f0 f1 f2 f3
  have he : y 2 = y 3 * y 1 := by
    unfold Fp at f3
    have : 1 - y 3 ≠ 0 := by linarith [h.p_lt]
    have := (mul_eq_zero.1 f3).resolve_left this
    linarith
  have hB := h.e1B_pos; have hC := h.e0B_pos; have hp1 := h.p_lt
  refine ⟨f0, f1, f2, f3, h.e1A_pos, h.e1A_lt, hB, h.e1B_lt, hC, ?_, ?_, hp1⟩
  · rw [he]; nlinarith
  · by_contra hc; push Not at hc
    have : y 3 * y 1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hB.le
    linarith

/-- `x` solves `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` on `[a, ∞)`: `x` is continuous on `[a, ∞)` and has
right derivative `field r (x t)` at every `t ≥ a`. -/
structure IsSolFrom (r : ℝ) (x : ℝ → Fin 4 → ℝ) (a : ℝ) : Prop where
  cont : ContinuousOn x (Ici a)
  deriv : ∀ t, a ≤ t → HasDerivWithinAt x (field r (x t)) (Ici t) t

namespace IsSolFrom

variable {r a : ℝ} {x : ℝ → Fin 4 → ℝ}

/-- Coordinates of a solution have the corresponding right derivatives. -/
theorem coord (h : IsSolFrom r x a) (i : Fin 4) {t : ℝ} (ht : a ≤ t) :
    HasDerivWithinAt (fun s => x s i) (field r (x t) i) (Ici t) t :=
  hasDerivWithinAt_pi.1 (h.deriv t ht) i

theorem coord_cont (h : IsSolFrom r x a) (i : Fin 4) : ContinuousOn (fun s => x s i) (Ici a) :=
  (continuous_apply i).comp_continuousOn h.cont

/-- A solution on `[a, ∞)` is one on `[b, ∞)` for every `b ≥ a`. -/
theorem mono (h : IsSolFrom r x a) {b : ℝ} (hab : a ≤ b) : IsSolFrom r x b :=
  ⟨h.cont.mono (Ici_subset_Ici.2 hab), fun t ht => h.deriv t (hab.trans ht)⟩

/-- Time shift: `t ↦ x (t + c)` solves the system on `[a − c, ∞)`. -/
theorem shift (h : IsSolFrom r x a) (c : ℝ) : IsSolFrom r (fun t => x (t + c)) (a - c) := by
  refine ⟨?_, fun t ht => hasDerivWithinAt_shift (h.deriv (t + c) (by linarith))⟩
  exact h.cont.comp (continuous_id.add continuous_const).continuousOn (fun t ht => by
    simp only [mem_Ici] at ht ⊢; linarith)

/-- Solutions are two-sided differentiable after the initial time. -/
theorem hasDerivAt (h : IsSolFrom r x a) {t : ℝ} (ht : a < t) :
    HasDerivAt x (field r (x t)) t :=
  hasDerivAt_of_rderiv ht h.cont ((continuous_field r).comp_continuousOn h.cont) h.deriv

/-- Two solutions on `[a, ∞)` that agree at one time `t₀ ≥ a` agree on `[a, ∞)` (uniqueness
forwards and backwards; Mathlib's `ODE_solution_unique_of_mem_Icc_right`/`_left` with the
Lipschitz bound of the polynomial field on a ball containing both). -/
theorem eqOn {y : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x a) (hy : IsSolFrom r y a) {t₀ : ℝ}
    (ht₀ : a ≤ t₀) (heq : x t₀ = y t₀) : EqOn x y (Ici a) := by
  intro t ht
  -- a ball containing both trajectories on `[a, max t t₀]`
  set b := max t t₀
  obtain ⟨C1, hC1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hx.cont.mono (Icc_subset_Ici_self : Icc a b ⊆ Ici a))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy.cont.mono (Icc_subset_Ici_self : Icc a b ⊆ Ici a))
  set R := max C1 C2
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field r R
  have hxs : ∀ s ∈ Icc a b, x s ∈ Metric.closedBall (0 : Fin 4 → ℝ) R := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC1 s hs).trans (le_max_left _ _))
  have hys : ∀ s ∈ Icc a b, y s ∈ Metric.closedBall (0 : Fin 4 → ℝ) R := fun s hs =>
    mem_closedBall_zero_iff.2 ((hC2 s hs).trans (le_max_right _ _))
  have hb : t ≤ b := le_max_left _ _
  have hb0 : t₀ ≤ b := le_max_right _ _
  rcases le_total t₀ t with h | h
  · -- forwards on `[t₀, t]`
    have := ODE_solution_unique_of_mem_Icc_right (v := fun _ => field r)
      (s := fun _ => Metric.closedBall 0 R) (fun _ _ => hK)
      (hx.cont.mono (Icc_subset_Ici_iff h |>.2 ht₀))
      (fun s hs => hx.deriv s (ht₀.trans hs.1))
      (fun s hs => hxs s ⟨ht₀.trans hs.1, hs.2.le.trans hb⟩)
      (hy.cont.mono (Icc_subset_Ici_iff h |>.2 ht₀))
      (fun s hs => hy.deriv s (ht₀.trans hs.1))
      (fun s hs => hys s ⟨ht₀.trans hs.1, hs.2.le.trans hb⟩) heq
    exact this ⟨h, le_rfl⟩
  · -- backwards on `[t, t₀]`
    have := ODE_solution_unique_of_mem_Icc_left (v := fun _ => field r)
      (s := fun _ => Metric.closedBall 0 R) (fun _ _ => hK)
      (hx.cont.mono (Icc_subset_Ici_iff h |>.2 ht))
      (fun s hs => (hx.hasDerivAt (lt_of_le_of_lt ht hs.1)).hasDerivWithinAt)
      (fun s hs => hxs s ⟨ht.trans hs.1.le, hs.2.trans hb0⟩)
      (hy.cont.mono (Icc_subset_Ici_iff h |>.2 ht))
      (fun s hs => (hy.hasDerivAt (lt_of_le_of_lt ht hs.1)).hasDerivWithinAt)
      (fun s hs => hys s ⟨ht.trans hs.1.le, hs.2.trans hb0⟩) heq
    exact this ⟨le_rfl, h⟩

/-- A function equal to a solution on `[a, ∞)` is a solution there. -/
theorem congr {y : ℝ → Fin 4 → ℝ} (hy : IsSolFrom r y a) (hxy : EqOn x y (Ici a)) :
    IsSolFrom r x a :=
  ⟨hy.cont.congr hxy, fun t ht => by
    rw [hxy (mem_Ici.2 ht)]
    exact (hy.deriv t ht).congr_of_mem (fun u hu => hxy (mem_Ici.2 (ht.trans hu)))
      (mem_Ici.2 le_rfl)⟩

/-- Solutions on `[a, ∞)` and `[b, ∞)` that agree at one time `t₀ ≥ max a b` agree on
`[max a b, ∞)`. -/
theorem eqOn_max {y : ℝ → Fin 4 → ℝ} {b : ℝ} (hx : IsSolFrom r x a) (hy : IsSolFrom r y b)
    {t₀ : ℝ} (ht₀ : max a b ≤ t₀) (heq : x t₀ = y t₀) : EqOn x y (Ici (max a b)) :=
  (hx.mono (le_max_left _ _)).eqOn (hy.mono (le_max_right _ _)) ht₀ heq

end IsSolFrom

/-- A critical point is a (constant) solution. -/
theorem isSolFrom_const {r : ℝ} {y : Fin 4 → ℝ} (hf : field r y = 0) (a : ℝ) :
    IsSolFrom r (fun _ => y) a :=
  ⟨continuousOn_const, fun t _ => by rw [hf]; exact hasDerivWithinAt_const _ _ _⟩

/-- **Problem S1 `prob:ODE1pe`** with initial belief `ph` (`p̂`): a solution `x` of
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` on `[0, ∞)` with `p^B_0 = p̂`, the constraints (`Admissible`) for
all `t ≥ 0`, and Markov strategies: the efforts are functions of the current belief. -/
structure IsProblemSol (r ph : ℝ) (x : ℝ → Fin 4 → ℝ) : Prop where
  sol : IsSolFrom r x 0
  init : x 0 3 = ph
  adm : ∀ t, 0 ≤ t → Admissible (x t)
  markov : ∃ E1A E1B E0B : ℝ → ℝ, ∀ t, 0 ≤ t →
    x t 0 = E1A (x t 3) ∧ x t 1 = E1B (x t 3) ∧ x t 2 = E0B (x t 3)

/-! ### Lemma SE.3 `lem:EAB` (i), (ii) along trajectories -/

/-- `χ(z₁, z₂) = ½ z₁² − (r + z₂)(1 − z₁)` (proof of `lem:EAB`), so that
`F^{1,A} = χ(e^{1,A}, p e^{1,B})` and `F^{1,B} = χ(e^{1,B}, e^{1,A})`. -/
def chi (r z1 z2 : ℝ) : ℝ := 1 / 2 * z1 ^ 2 - (r + z2) * (1 - z1)

theorem F1A_eq_chi (r a b c q : ℝ) : F1A r a b c q = chi r a (q * b) := rfl
theorem F1B_eq_chi (r a b c q : ℝ) : F1B r a b c q = chi r b a := rfl

/-- `χ(z₁, z₂) = (1 − z₁)(ψ(z₁) − z₂)`; so `χ ≥ 0 ↔ z₂ ≤ ψ(z₁)` (for `z₁ < 1`). -/
theorem chi_eq_psi {r z1 z2 : ℝ} (h : z1 < 1) : chi r z1 z2 = (1 - z1) * (psi r z1 - z2) := by
  have := psi_mul (r := r) h
  unfold chi; linear_combination (-1 / 2) * this

theorem chi_anti_snd {r z1 z2 z2' : ℝ} (h1 : z1 ≤ 1) (h2 : z2 ≤ z2') :
    chi r z1 z2' ≤ chi r z1 z2 := by
  unfold chi; nlinarith [mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h1)]

theorem chi_mono_fst {r z1 z1' z2 : ℝ} (h0 : 0 ≤ z1) (h1 : z1 ≤ z1') (h2 : 0 ≤ r + z2) :
    chi r z1 z2 ≤ chi r z1' z2 := by
  unfold chi; nlinarith [mul_nonneg (sub_nonneg.2 h1) h2, mul_nonneg (sub_nonneg.2 h1) h0]

theorem continuous_chi (r c : ℝ) : Continuous (fun z => chi r z c) := by unfold chi; fun_prop

/-- **The infimum step of `lem:EAB` (i)** (first claim of `eq:e1Be1A`). If `ġ = χ(g, w)` with
`g ∈ [0, 1]` and `w ≥ c ≥ 0` on `[t₀, ∞)`, then `χ(inf g, c) ≥ 0`: otherwise `g` would decrease at a
rate bounded away from zero for ever. -/
theorem chi_inf_nonneg {r : ℝ} (hr : 0 < r) {g w : ℝ → ℝ} {t₀ c : ℝ} (hc : 0 ≤ c)
    (hgc : ContinuousOn g (Ici t₀))
    (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt g (chi r (g t) (w t)) (Ici t) t)
    (hg0 : ∀ t, t₀ ≤ t → 0 ≤ g t) (hg1 : ∀ t, t₀ ≤ t → g t ≤ 1)
    (hw : ∀ t, t₀ ≤ t → c ≤ w t) : 0 ≤ chi r (sInf (g '' Ici t₀)) c := by
  set a := sInf (g '' Ici t₀)
  have hne : (g '' Ici t₀).Nonempty := ⟨g t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  by_contra hneg
  push Not at hneg
  set δ := -chi r a c / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hev : ∀ᶠ z in 𝓝 a, chi r z c < -δ :=
    (continuous_chi r c).continuousAt.eventually (gt_mem_nhds (by rw [hδ_def]; linarith))
  obtain ⟨K, haK, hK⟩ := hev.exists_gt
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne haK
  have ht₁' : t₀ ≤ t₁ := ht₁
  have hb := barrier_down (hgc.mono (Ici_subset_Ici.2 ht₁')) (fun t ht => hd t (ht₁'.trans ht))
    (K := K) (c := δ) (fun t ht hgt => by
      have h1 := chi_anti_snd (r := r) (hg1 t (ht₁'.trans ht)) (hw t (ht₁'.trans ht))
      have h2 := chi_mono_fst (r := r) (z2 := c) (hg0 t (ht₁'.trans ht)) hgt (by linarith)
      linarith) hlt.le hδ.le (t₁ + 2 / δ) (by have : 0 < 2 / δ := by positivity
                                              linarith)
  have : δ * (t₁ + 2 / δ - t₁) = 2 := by field_simp; ring
  rw [this] at hb
  have := hg1 t₁ ht₁'
  have := hg0 (t₁ + 2 / δ) (by have : 0 < 2 / δ := by positivity
                               linarith)
  linarith

/-- **The supremum step of `lem:EAB` (ii).** If `ġ = χ(g, w)` with `g ∈ [0, 1]` and `w ≤ c`,
`c ≥ 0`, on `[t₀, ∞)`, then `χ(sup g, c) ≤ 0`. -/
theorem chi_sup_nonpos {r : ℝ} (hr : 0 < r) {g w : ℝ → ℝ} {t₀ c : ℝ} (hc : 0 ≤ c)
    (hgc : ContinuousOn g (Ici t₀))
    (hd : ∀ t, t₀ ≤ t → HasDerivWithinAt g (chi r (g t) (w t)) (Ici t) t)
    (hg0 : ∀ t, t₀ ≤ t → 0 ≤ g t) (hg1 : ∀ t, t₀ ≤ t → g t ≤ 1)
    (hw : ∀ t, t₀ ≤ t → w t ≤ c) : chi r (sSup (g '' Ici t₀)) c ≤ 0 := by
  set A := sSup (g '' Ici t₀)
  have hne : (g '' Ici t₀).Nonempty := ⟨g t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  have hbdd : BddAbove (g '' Ici t₀) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact hg1 t ht⟩
  have hA0 : 0 ≤ A := (hg0 t₀ le_rfl).trans (le_csSup hbdd ⟨t₀, (mem_Ici.2 le_rfl), rfl⟩)
  by_contra hpos
  push Not at hpos
  have hApos : 0 < A := by
    rcases hA0.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hpos; unfold chi at hpos; nlinarith
  set δ := chi r A c / 2 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hev : ∀ᶠ z in 𝓝 A, δ < chi r z c ∧ 0 < z :=
    ((continuous_chi r c).continuousAt.eventually (lt_mem_nhds (by rw [hδ_def]; linarith))).and
      (lt_mem_nhds hApos)
  obtain ⟨K, hKA, hK, hK0⟩ := hev.exists_lt
  obtain ⟨_, ⟨t₁, ht₁, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne hKA
  have ht₁' : t₀ ≤ t₁ := ht₁
  have hb := barrier_up (hgc.mono (Ici_subset_Ici.2 ht₁')) (fun t ht => hd t (ht₁'.trans ht))
    (K := K) (c := δ) (fun t ht hgt => by
      have h1 := chi_anti_snd (r := r) (hg1 t (ht₁'.trans ht)) (hw t (ht₁'.trans ht))
      have h2 := chi_mono_fst (r := r) (z2 := c) hK0.le hgt (by linarith)
      linarith) hlt.le hδ.le (t₁ + 2 / δ) (by have : 0 < 2 / δ := by positivity
                                              linarith)
  have : δ * (t₁ + 2 / δ - t₁) = 2 := by field_simp; ring
  rw [this] at hb
  have := hg0 t₁ ht₁'
  have := hg1 (t₁ + 2 / δ) (by have : 0 < 2 / δ := by positivity
                               linarith)
  linarith

/-- **Lemma SE.3 `lem:EAB` (i), along a trajectory.** Let `e^{1,A}, e^{1,B}` solve
`eq:ODE1pe-eq1`, `eq:ODE1pe-eq2` on `[t₀, ∞)` (right derivatives; `p` is any belief path) with
`e^{1,A}, e^{1,B} ∈ [0, 1)`. If `p_t ≥ p̲ ∈ [0, 1]` for all `t ≥ t₀`, then
`e^{1,A}_t ≥ φ^{1,A}(p̲)` and `e^{1,B}_t ≥ φ^{1,B}(p̲)` for all `t ≥ t₀`. No other input. -/
theorem lem_EAB_i {r : ℝ} (hr : 0 < r) {e1A e1B p : ℝ → ℝ} {t₀ plo : ℝ}
    (hplo0 : 0 ≤ plo) (hplo1 : plo ≤ 1)
    (hcA : ContinuousOn e1A (Ici t₀)) (hcB : ContinuousOn e1B (Ici t₀))
    (hdA : ∀ t, t₀ ≤ t → HasDerivWithinAt e1A (chi r (e1A t) (p t * e1B t)) (Ici t) t)
    (hdB : ∀ t, t₀ ≤ t → HasDerivWithinAt e1B (chi r (e1B t) (e1A t)) (Ici t) t)
    (hA : ∀ t, t₀ ≤ t → 0 ≤ e1A t ∧ e1A t < 1) (hB : ∀ t, t₀ ≤ t → 0 ≤ e1B t ∧ e1B t < 1)
    (hp : ∀ t, t₀ ≤ t → plo ≤ p t) :
    ∀ t, t₀ ≤ t → phiA r plo ≤ e1A t ∧ phiB r plo ≤ e1B t := by
  set a := sInf (e1A '' Ici t₀)
  set b := sInf (e1B '' Ici t₀)
  have hneA : (e1A '' Ici t₀).Nonempty := ⟨e1A t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  have hneB : (e1B '' Ici t₀).Nonempty := ⟨e1B t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  have hbddA : BddBelow (e1A '' Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hA t ht).1⟩
  have hbddB : BddBelow (e1B '' Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hB t ht).1⟩
  have haA : ∀ t, t₀ ≤ t → a ≤ e1A t := fun t ht => csInf_le hbddA ⟨t, ht, rfl⟩
  have hbB : ∀ t, t₀ ≤ t → b ≤ e1B t := fun t ht => csInf_le hbddB ⟨t, ht, rfl⟩
  have ha0 : 0 ≤ a := le_csInf hneA (by rintro _ ⟨t, ht, rfl⟩; exact (hA t ht).1)
  have hb0 : 0 ≤ b := le_csInf hneB (by rintro _ ⟨t, ht, rfl⟩; exact (hB t ht).1)
  have ha1 : a < 1 := (haA t₀ le_rfl).trans_lt (hA t₀ le_rfl).2
  have hb1 : b < 1 := (hbB t₀ le_rfl).trans_lt (hB t₀ le_rfl).2
  have c1 : 0 ≤ chi r a (plo * b) := chi_inf_nonneg hr (w := fun t => p t * e1B t)
    (mul_nonneg hplo0 hb0) hcA hdA
    (fun t ht => (hA t ht).1) (fun t ht => (hA t ht).2.le)
    (fun t ht => mul_le_mul (hp t ht) (hbB t ht) hb0 (hplo0.trans (hp t ht)))
  have c2 : 0 ≤ chi r b a := chi_inf_nonneg hr (w := e1A) ha0 hcB hdB (fun t ht => (hB t ht).1)
    (fun t ht => (hB t ht).2.le) haA
  rw [chi_eq_psi ha1] at c1
  rw [chi_eq_psi hb1] at c2
  have h1 : plo * b ≤ psi r a := by
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - a) * (psi r a - plo * b))
      (by linarith : (0 : ℝ) < 1 - a)
    nlinarith [(mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - a)).1 c1]
  have h2 : a ≤ psi r b := by
    nlinarith [(mul_nonneg_iff_of_pos_left (by linarith : (0 : ℝ) < 1 - b)).1 c2]
  have hapos : 0 < a := by
    rcases ha0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at h1
      have : psi r 0 = -r := by simp [psi]
      rw [this] at h1
      nlinarith [mul_nonneg hplo0 hb0]
  obtain ⟨hB', hA'⟩ := lem_EAB_i_core hr hplo0 hplo1 hapos hb0 h1 h2
  exact fun t ht => ⟨hA'.trans (haA t ht), hB'.trans (hbB t ht)⟩

/-- **Lemma SE.3 `lem:EAB` (ii), along a trajectory.** As `lem_EAB_i`, with
`0 ≤ p_t ≤ p̄ ∈ [0, 1]` for all `t ≥ t₀`: then `e^{1,A}_t ≤ φ^{1,A}(p̄)` and
`e^{1,B}_t ≤ φ^{1,B}(p̄)` for all `t ≥ t₀`. -/
theorem lem_EAB_ii {r : ℝ} (hr : 0 < r) {e1A e1B p : ℝ → ℝ} {t₀ phi : ℝ}
    (hphi0 : 0 ≤ phi) (hphi1 : phi ≤ 1)
    (hcA : ContinuousOn e1A (Ici t₀)) (hcB : ContinuousOn e1B (Ici t₀))
    (hdA : ∀ t, t₀ ≤ t → HasDerivWithinAt e1A (chi r (e1A t) (p t * e1B t)) (Ici t) t)
    (hdB : ∀ t, t₀ ≤ t → HasDerivWithinAt e1B (chi r (e1B t) (e1A t)) (Ici t) t)
    (hA : ∀ t, t₀ ≤ t → 0 ≤ e1A t ∧ e1A t < 1) (hB : ∀ t, t₀ ≤ t → 0 ≤ e1B t ∧ e1B t < 1)
    (hp : ∀ t, t₀ ≤ t → 0 ≤ p t ∧ p t ≤ phi) :
    ∀ t, t₀ ≤ t → e1A t ≤ phiA r phi ∧ e1B t ≤ phiB r phi := by
  set A := sSup (e1A '' Ici t₀)
  set B := sSup (e1B '' Ici t₀)
  have hbddA : BddAbove (e1A '' Ici t₀) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hA t ht).2.le⟩
  have hbddB : BddAbove (e1B '' Ici t₀) := ⟨1, by rintro _ ⟨t, ht, rfl⟩; exact (hB t ht).2.le⟩
  have hneA : (e1A '' Ici t₀).Nonempty := ⟨e1A t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  have hneB : (e1B '' Ici t₀).Nonempty := ⟨e1B t₀, t₀, (mem_Ici.2 le_rfl), rfl⟩
  have hAA : ∀ t, t₀ ≤ t → e1A t ≤ A := fun t ht => le_csSup hbddA ⟨t, ht, rfl⟩
  have hBB : ∀ t, t₀ ≤ t → e1B t ≤ B := fun t ht => le_csSup hbddB ⟨t, ht, rfl⟩
  have hA0 : 0 ≤ A := (hA t₀ le_rfl).1.trans (hAA t₀ le_rfl)
  have hB0 : 0 ≤ B := (hB t₀ le_rfl).1.trans (hBB t₀ le_rfl)
  have hA1 : A ≤ 1 := csSup_le hneA (by rintro _ ⟨t, ht, rfl⟩; exact (hA t ht).2.le)
  have hB1 : B ≤ 1 := csSup_le hneB (by rintro _ ⟨t, ht, rfl⟩; exact (hB t ht).2.le)
  have c1 : chi r A (phi * B) ≤ 0 := chi_sup_nonpos hr (w := fun t => p t * e1B t)
    (mul_nonneg hphi0 hB0) hcA hdA
    (fun t ht => (hA t ht).1) (fun t ht => (hA t ht).2.le)
    (fun t ht => mul_le_mul (hp t ht).2 (hBB t ht) (hB t ht).1 hphi0)
  have c2 : chi r B A ≤ 0 := chi_sup_nonpos hr (w := e1A) hA0 hcB hdB (fun t ht => (hB t ht).1)
    (fun t ht => (hB t ht).2.le) hAA
  have hA1' : A < 1 := by
    rcases hA1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at c1; unfold chi at c1; nlinarith
  have hB1' : B < 1 := by
    rcases hB1.lt_or_eq with h | h
    · exact h
    · exfalso; rw [h] at c2; unfold chi at c2; nlinarith
  rw [chi_eq_psi hA1'] at c1
  rw [chi_eq_psi hB1'] at c2
  have h1 : psi r A ≤ phi * B := by
    by_contra hc; push Not at hc
    have := mul_pos (by linarith : (0 : ℝ) < 1 - A) (by linarith : 0 < psi r A - phi * B)
    linarith
  have h2 : psi r B ≤ A := by
    by_contra hc; push Not at hc
    have := mul_pos (by linarith : (0 : ℝ) < 1 - B) (by linarith : 0 < psi r B - A)
    linarith
  obtain ⟨hB', hA'⟩ := lem_EAB_ii_core hr hphi0 hphi1 hA1' hB1' h1 h2
  exact fun t ht => ⟨(hAA t ht).trans hA', (hBB t ht).trans hB'⟩

/-! ### Continuity of `φ^{1,B}` and `φ^{1,A}` (stated in the proof of `lem:EAB`) -/

/-- A strictly monotone function on `[a, b]` whose image contains `[f a, f b]` is continuous on
`[a, b]`. -/
theorem continuousOn_of_strictMonoOn_of_surj {f : ℝ → ℝ} {a b : ℝ}
    (hf : StrictMonoOn f (Icc a b)) (hs : ∀ z ∈ Icc (f a) (f b), ∃ q ∈ Icc a b, f q = z) :
    ContinuousOn f (Icc a b) := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hab : a ≤ b := hx.1.trans hx.2
  have hmono : ∀ y ∈ Icc a b, ∀ y' ∈ Icc a b, y ≤ y' → f y ≤ f y' :=
    fun y hy y' hy' h => (hf.le_iff_le hy hy').2 h
  -- upper side
  obtain ⟨δ1, hδ1, h1⟩ : ∃ δ1 > 0, ∀ y ∈ Icc a b, y < x + δ1 → f y < f x + ε := by
    by_cases hc : f b < f x + ε
    · exact ⟨1, one_pos, fun y hy _ => (hmono y hy b ⟨hab, le_rfl⟩ hy.2).trans_lt hc⟩
    · push Not at hc
      obtain ⟨q, hq, hfq⟩ := hs (f x + ε)
        ⟨(hmono a ⟨le_rfl, hab⟩ x hx hx.1).trans (by linarith), hc⟩
      have hxq : x < q := (hf.lt_iff_lt hx hq).1 (by rw [hfq]; linarith)
      refine ⟨q - x, by linarith, fun y hy hyq => ?_⟩
      rw [← hfq]; exact hf hy hq (by linarith)
  -- lower side
  obtain ⟨δ2, hδ2, h2⟩ : ∃ δ2 > 0, ∀ y ∈ Icc a b, x - δ2 < y → f x - ε < f y := by
    by_cases hc : f x - ε < f a
    · exact ⟨1, one_pos, fun y hy _ => hc.trans_le (hmono a ⟨le_rfl, hab⟩ y hy hy.1)⟩
    · push Not at hc
      obtain ⟨q, hq, hfq⟩ := hs (f x - ε)
        ⟨hc, (by linarith : f x - ε ≤ f x).trans (hmono x hx b ⟨hab, le_rfl⟩ hx.2)⟩
      have hqx : q < x := (hf.lt_iff_lt hq hx).1 (by rw [hfq]; linarith)
      refine ⟨x - q, by linarith, fun y hy hyq => ?_⟩
      rw [← hfq]; exact hf hq hy (by linarith)
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun {y} hy hyx => ?_⟩
  rw [Real.dist_eq, abs_lt] at hyx ⊢
  have := h1 y hy (by linarith [min_le_left δ1 δ2])
  have := h2 y hy (by linarith [min_le_right δ1 δ2])
  constructor <;> linarith

/-- `φ^{1,B}` maps `[0, 1]` onto `[φ^{1,B}(0), φ^{1,B}(1)]`: `z` is `φ^{1,B}(ψ(ψ(z))/z)`. -/
theorem phiB_surj {r : ℝ} (hr : 0 < r) :
    ∀ z ∈ Icc (phiB r 0) (phiB r 1), ∃ q ∈ Icc (0 : ℝ) 1, phiB r q = z := by
  intro z hz
  obtain ⟨h0, -⟩ := phiB_spec hr le_rfl zero_le_one
  obtain ⟨h1, -⟩ := phiB_spec hr zero_le_one le_rfl
  obtain ⟨hz0pos, hy0pos⟩ := h0.pos hr le_rfl
  obtain ⟨hz1pos, -⟩ := h1.pos hr zero_le_one
  have hzpos : 0 < z := hz0pos.trans_le hz.1
  have hz1 : z < 1 := hz.2.trans_lt h1.2.1
  have hy0 : psi r (phiB r 0) ≤ psi r z := psi_le_psi h0.1 hz.1 hz1
  have hy1 : psi r z ≤ psi r (phiB r 1) := psi_le_psi hzpos.le hz.2 h1.2.1
  have hypos : 0 < psi r z := hy0pos.trans_le hy0
  have hylt : psi r z < 1 := hy1.trans_lt h1.2.2.2.1
  have hyy0 : 0 ≤ psi r (psi r z) := by
    have := psi_le_psi (r := r) h0.2.2.1 hy0 hylt
    rw [h0.2.2.2.2, zero_mul] at this; exact this
  have hyy1 : psi r (psi r z) ≤ z := by
    rcases hz.2.lt_or_eq with h | h
    · have := psipsi_mul_lt hr hzpos h h1.2.1 hypos h1.2.2.2.1
      rw [h1.2.2.2.2, one_mul] at this
      nlinarith
    · rw [h, h1.2.2.2.2, one_mul]
  set q := psi r (psi r z) / z
  have hq0 : 0 ≤ q := div_nonneg hyy0 hzpos.le
  have hq1 : q ≤ 1 := (div_le_one hzpos).2 hyy1
  refine ⟨q, ⟨hq0, hq1⟩, phiB_eq hr hq0 hq1 ⟨hzpos.le, hz1, hypos.le, hylt, ?_⟩⟩
  simp only [q]; field_simp

/-- **Continuity of `φ^{1,B}`** on `[0, 1]` (asserted in the proof of `lem:EAB`). -/
theorem continuousOn_phiB {r : ℝ} (hr : 0 < r) : ContinuousOn (phiB r) (Icc 0 1) :=
  continuousOn_of_strictMonoOn_of_surj (lem_EAB_strictMono hr).1 (phiB_surj hr)

/-- **Continuity of `φ^{1,A} = ψ ∘ φ^{1,B}`** on `[0, 1]`. -/
theorem continuousOn_phiA {r : ℝ} (hr : 0 < r) : ContinuousOn (phiA r) (Icc 0 1) :=
  (continuousOn_psi r).comp (continuousOn_phiB hr)
    (fun _ hq => (phiB_spec hr hq.1 hq.2).1.2.1)

/-! ### Lemma SE.10 `lem:alltoSS1p` -/

/-- The positive root `z = √((r + a)² + b²) − (r + a)` of `κ(z) = ½z² − ½b² + (r + a) z`
(proof of `lem:alltoSS1p`). -/
def zroot (r a b : ℝ) : ℝ := Real.sqrt ((r + a) ^ 2 + b ^ 2) - (r + a)

/-- Factorization `κ(z) = ½ (z − z_∞)(z + z_∞ + 2(r + a))`. -/
theorem kappa_factor (r a b z : ℝ) :
    1 / 2 * z ^ 2 - 1 / 2 * b ^ 2 + (r + a) * z =
      1 / 2 * (z - zroot r a b) * (z + zroot r a b + 2 * (r + a)) := by
  have h := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (r + a) ^ 2 + b ^ 2)
  unfold zroot; linear_combination (1 / 2) * h

theorem zroot_pos {r a b : ℝ} (hra : 0 < r + a) (hb : 0 < b) : 0 < zroot r a b := by
  unfold zroot
  have : r + a < Real.sqrt ((r + a) ^ 2 + b ^ 2) := (Real.lt_sqrt hra.le).2 (by nlinarith)
  linarith

theorem zroot_lt {r a b : ℝ} (hra : 0 < r + a) (hb : 0 < b) : zroot r a b < b := by
  unfold zroot
  have : Real.sqrt ((r + a) ^ 2 + b ^ 2) < (r + a) + b :=
    (Real.sqrt_lt' (by linarith)).2 (by nlinarith)
  linarith

/-- The effort coordinates of an admissible solution solve `eq:ODE1pe-eq1`, `eq:ODE1pe-eq2` in the
`χ` form of `lem:EAB`. -/
theorem IsSolFrom.chi_A {r a : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x a) {t : ℝ}
    (ht : a ≤ t) : HasDerivWithinAt (fun s => x s 0) (chi r (x t 0) (x t 3 * x t 1)) (Ici t) t :=
  hx.coord 0 ht

theorem IsSolFrom.chi_B {r a : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x a) {t : ℝ}
    (ht : a ≤ t) : HasDerivWithinAt (fun s => x s 1) (chi r (x t 1) (x t 0)) (Ici t) t :=
  hx.coord 1 ht

/-- **First step of `lem:alltoSS1p`.** Along an admissible solution whose belief converges to
`p_∞`, the efforts converge: `e^{1,A}_t → φ^{1,A}(p_∞)`, `e^{1,B}_t → φ^{1,B}(p_∞)` (by Lemma
`lem:EAB` (i), (ii) and the continuity of `φ^{1,A}`, `φ^{1,B}`). -/
theorem tendsto_phi_of_tendsto_p {r : ℝ} (hr : 0 < r) {x : ℝ → Fin 4 → ℝ} {a : ℝ}
    (hx : IsSolFrom r x a) (hadm : ∀ t, a ≤ t → Admissible (x t)) {pinf : ℝ}
    (hp : Tendsto (fun t => x t 3) atTop (𝓝 pinf)) :
    Tendsto (fun t => x t 0) atTop (𝓝 (phiA r pinf)) ∧
      Tendsto (fun t => x t 1) atTop (𝓝 (phiB r pinf)) := by
  have hp0 : 0 ≤ pinf := ge_of_tendsto hp (eventually_atTop.2 ⟨a, fun t ht => (hadm t ht).p_nonneg⟩)
  have hp1 : pinf ≤ 1 := le_of_tendsto hp (eventually_atTop.2 ⟨a, fun t ht => (hadm t ht).p_lt.le⟩)
  have key : ∀ ε > 0, ∃ T, ∀ t, T ≤ t → |x t 0 - phiA r pinf| < ε ∧ |x t 1 - phiB r pinf| < ε := by
    intro ε hε
    obtain ⟨δA, hδA, hA⟩ := Metric.continuousWithinAt_iff.1
      (continuousOn_phiA hr pinf ⟨hp0, hp1⟩) ε hε
    obtain ⟨δB, hδB, hB⟩ := Metric.continuousWithinAt_iff.1
      (continuousOn_phiB hr pinf ⟨hp0, hp1⟩) ε hε
    set η := min δA δB
    have hη : 0 < η := lt_min hδA hδB
    obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_atTop.1 hp (η / 2) (by linarith) |>
      fun ⟨N, hN⟩ => eventually_atTop.2 ⟨N, hN⟩)
    set lo := max (pinf - η / 2) 0
    set hi := min (pinf + η / 2) 1
    have hlo0 : 0 ≤ lo := le_max_right _ _
    have hlo1 : lo ≤ 1 := max_le (by linarith) zero_le_one
    have hhi0 : 0 ≤ hi := le_min (by linarith) zero_le_one
    have hhi1 : hi ≤ 1 := min_le_right _ _
    have hlo : |lo - pinf| < η := by
      have h1 : pinf - η / 2 ≤ lo := le_max_left _ _
      have h2 : lo ≤ pinf := max_le (by linarith) hp0
      rw [abs_lt]; constructor <;> linarith
    have hhi : |hi - pinf| < η := by
      rw [abs_lt]; constructor
      · have : pinf ≤ hi := le_min (by linarith) hp1
        linarith
      · linarith [min_le_left (pinf + η / 2) 1]
    set t₀ := max T a
    have hlo_p : ∀ t, t₀ ≤ t → lo ≤ x t 3 := fun t ht => by
      have h := hT t ((le_max_left _ _).trans ht)
      rw [Real.dist_eq, abs_lt] at h
      exact max_le (by linarith) (hadm t ((le_max_right _ _).trans ht)).p_nonneg
    have hhi_p : ∀ t, t₀ ≤ t → 0 ≤ x t 3 ∧ x t 3 ≤ hi := fun t ht => by
      have h := hT t ((le_max_left _ _).trans ht)
      rw [Real.dist_eq, abs_lt] at h
      exact ⟨(hadm t ((le_max_right _ _).trans ht)).p_nonneg,
        le_min (by linarith) (hadm t ((le_max_right _ _).trans ht)).p_lt.le⟩
    have hxa : ∀ t, t₀ ≤ t → a ≤ t := fun t ht => (le_max_right _ _).trans ht
    have hcA := (hx.coord_cont 0).mono (Ici_subset_Ici.2 (le_max_right T a))
    have hcB := (hx.coord_cont 1).mono (Ici_subset_Ici.2 (le_max_right T a))
    have hAbox : ∀ t, t₀ ≤ t → 0 ≤ x t 0 ∧ x t 0 < 1 := fun t ht =>
      ⟨(hadm t (hxa t ht)).e1A_pos.le, (hadm t (hxa t ht)).e1A_lt⟩
    have hBbox : ∀ t, t₀ ≤ t → 0 ≤ x t 1 ∧ x t 1 < 1 := fun t ht =>
      ⟨(hadm t (hxa t ht)).e1B_pos.le, (hadm t (hxa t ht)).e1B_lt⟩
    have Hi := lem_EAB_i hr hlo0 hlo1 hcA hcB (fun t ht => hx.chi_A (hxa t ht))
      (fun t ht => hx.chi_B (hxa t ht)) hAbox hBbox hlo_p
    have Hii := lem_EAB_ii hr hhi0 hhi1 hcA hcB (fun t ht => hx.chi_A (hxa t ht))
      (fun t ht => hx.chi_B (hxa t ht)) hAbox hBbox hhi_p
    have cA1 := hA ⟨hlo0, hlo1⟩ (by rw [Real.dist_eq]; exact hlo.trans_le (min_le_left _ _))
    have cA2 := hA ⟨hhi0, hhi1⟩ (by rw [Real.dist_eq]; exact hhi.trans_le (min_le_left _ _))
    have cB1 := hB ⟨hlo0, hlo1⟩ (by rw [Real.dist_eq]; exact hlo.trans_le (min_le_right _ _))
    have cB2 := hB ⟨hhi0, hhi1⟩ (by rw [Real.dist_eq]; exact hhi.trans_le (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at cA1 cA2 cB1 cB2
    refine ⟨t₀, fun t ht => ⟨?_, ?_⟩⟩
    · have := Hi t ht; have := Hii t ht
      rw [abs_lt]; constructor <;> linarith
    · have := Hi t ht; have := Hii t ht
      rw [abs_lt]; constructor <;> linarith
  constructor
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := key ε hε
    exact ⟨T, fun t ht => by rw [Real.dist_eq]; exact (hT t ht).1⟩
  · rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := key ε hε
    exact ⟨T, fun t ht => by rw [Real.dist_eq]; exact (hT t ht).2⟩

/-- **Lemma SE.10 `lem:alltoSS1p`.** Let `x` be a solution of
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` on `[t₀, ∞)` satisfying the constraints of Problem `prob:ODE1pe`
(in particular `p^B_t < 1`), and suppose the belief converges, `p^B_t → p_∞`. Then `x` converges to
the critical point of `lem:uniqueSS1p`.

Proof as in the paper (efforts by `lem:EAB` and continuity of `φ`, then `e^{0,B}` by
`lem:bothConv`), with two repairs: `ṗ → 0` is proved (`deriv_tendsto_zero`), and `p_∞ = 1`
is excluded by the correct argument: if `p_∞ = 1` then `e^{0,B} − p e^{1,B} → e^{0,B}_∞ −
e^{1,B}_∞ < 0`, so the belief eventually decreases and cannot converge to `1`. -/
theorem lem_alltoSS1p {r : ℝ} (hr : 0 < r) {a b c q : ℝ} (hcrit : IsCrit r a b c q)
    {x : ℝ → Fin 4 → ℝ} {t₀ : ℝ} (hx : IsSolFrom r x t₀) (hadm : ∀ t, t₀ ≤ t → Admissible (x t))
    {pinf : ℝ} (hp : Tendsto (fun t => x t 3) atTop (𝓝 pinf)) :
    Tendsto x atTop (𝓝 ![a, b, c, q]) := by
  obtain ⟨hA, hB⟩ := tendsto_phi_of_tendsto_p hr hx hadm hp
  have hp0 : 0 ≤ pinf :=
    ge_of_tendsto hp (eventually_atTop.2 ⟨t₀, fun t ht => (hadm t ht).p_nonneg⟩)
  have hp1 : pinf ≤ 1 :=
    le_of_tendsto hp (eventually_atTop.2 ⟨t₀, fun t ht => (hadm t ht).p_lt.le⟩)
  set aI := phiA r pinf with haI
  set bI := phiB r pinf with hbI
  obtain ⟨hφ, -⟩ := phiB_spec hr hp0 hp1
  obtain ⟨hbpos, hapos⟩ := hφ.pos hr hp0
  have hb1 : bI < 1 := hφ.2.1
  have ha1 : aI < 1 := hφ.2.2.2.1
  have hra : 0 < r + aI := by rw [haI, phiA]; linarith
  set zI := zroot r aI bI with hzI
  have hz0 := zroot_pos hra hbpos
  have hzb := zroot_lt hra hbpos
  -- `e^{0,B} → z_∞` by `lem:bothConv`
  have hC : Tendsto (fun t => x t 2) atTop (𝓝 zI) := by
    refine lem_bothConv (ω := fun t y => 1 / 2 * y ^ 2 - 1 / 2 * x t 1 ^ 2 + (r + x t 0) * y)
      (ωi := fun y => 1 / 2 * y ^ 2 - 1 / 2 * bI ^ 2 + (r + aI) * y) (a := t₀) ?_
      (by fun_prop) ?_ ?_ (fun t ht => ⟨(hadm t ht).e0B_pos.le, by
        have := (hadm t ht).e0B_lt; have := (hadm t ht).e1B_pos; linarith⟩)
      (hx.coord_cont 2) (fun t ht => hx.coord 2 ht)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have e1 := (Metric.tendsto_atTop.1 hA) (ε / 2) (by linarith)
      have e2 := (Metric.tendsto_atTop.1 hB) (ε / 2) (by linarith)
      obtain ⟨N1, hN1⟩ := e1
      obtain ⟨N2, hN2⟩ := e2
      refine eventually_atTop.2 ⟨max (max N1 N2) t₀, fun t ht y hy => ?_⟩
      have h1 := hN1 t ((le_max_left _ _).trans ((le_max_left _ _).trans ht))
      have h2 := hN2 t ((le_max_right _ _).trans ((le_max_left _ _).trans ht))
      have hadm' := hadm t ((le_max_right _ _).trans ht)
      rw [Real.dist_eq] at h1 h2 ⊢
      have hx1 := hadm'.e1B_pos; have hx1' := hadm'.e1B_lt
      have e : (1 / 2 * y ^ 2 - 1 / 2 * bI ^ 2 + (r + aI) * y) -
          (1 / 2 * y ^ 2 - 1 / 2 * x t 1 ^ 2 + (r + x t 0) * y) =
          1 / 2 * (x t 1 - bI) * (x t 1 + bI) + (aI - x t 0) * y := by ring
      rw [e]
      calc |1 / 2 * (x t 1 - bI) * (x t 1 + bI) + (aI - x t 0) * y|
          ≤ |1 / 2 * (x t 1 - bI) * (x t 1 + bI)| + |(aI - x t 0) * y| := abs_add_le _ _
        _ = 1 / 2 * |x t 1 - bI| * |x t 1 + bI| + |x t 0 - aI| * |y| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_mul,
              abs_sub_comm aI]
        _ ≤ 1 / 2 * |x t 1 - bI| * 2 + |x t 0 - aI| * 1 := by
            gcongr
            · rw [abs_le]; constructor <;> linarith
            · rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        _ < ε := by linarith
    · intro y hy hyz
      rw [kappa_factor]
      have : 0 < y + zI + 2 * (r + aI) := by linarith [hy.1]
      nlinarith
    · intro y hy hyz
      rw [kappa_factor]
      have : 0 < y + zI + 2 * (r + aI) := by linarith [hy.1]
      nlinarith
  -- `p_∞ < 1`
  have hpI1 : pinf < 1 := by
    rcases hp1.lt_or_eq with h | h
    · exact h
    exfalso
    have hD : Tendsto (fun t => x t 2 - x t 3 * x t 1) atTop (𝓝 (zI - pinf * bI)) :=
      hC.sub (hp.mul hB)
    rw [h, one_mul] at hD
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (by linarith : zI - bI < 0)))
    set T' := max T t₀
    have hpT : x T' 3 < 1 := (hadm T' (le_max_right _ _)).p_lt
    obtain ⟨t, ht⟩ := eventually_atTop.1 (hp.eventually (lt_mem_nhds (by rw [h]; exact hpT)))
    set s := max t T'
    have key := le_of_rderiv_le (f := fun u => x u 3) (f' := fun u => field r (x u) 3) (c := 0)
      (le_max_right t T' : T' ≤ s)
      ((hx.coord_cont 3).mono fun u hu => (le_max_right _ _).trans hu.1)
      (fun u hu => hx.coord 3 ((le_max_right _ _).trans hu.1)) (fun u hu => by
        simp only [field_three, Fp]
        have h1 := hT u ((le_max_left _ _).trans hu.1)
        have h2 := (hadm u ((le_max_right _ _).trans hu.1)).p_lt
        nlinarith)
    have := ht s (le_max_left _ _)
    simp only [zero_mul, add_zero] at key
    linarith
  -- `ṗ → 0`, hence `e^{0,B}_∞ = p_∞ e^{1,B}_∞`
  have hpd : Tendsto (fun t => field r (x t) 3) atTop (𝓝 ((1 - pinf) * (zI - pinf * bI))) := by
    simp only [field_three, Fp]
    exact (tendsto_const_nhds.sub hp).mul (hC.sub (hp.mul hB))
  have hL := deriv_tendsto_zero (hx.coord_cont 3) (fun t ht => hx.coord 3 ht) hp hpd
  have hzeq : zI = pinf * bI := by
    have := (mul_eq_zero.1 hL).resolve_left (by linarith)
    linarith
  -- the limit is the critical point
  have hst := phi_stationary hr hp0 hp1 zI
  have hI : IsCrit r aI bI zI pinf := by
    refine ⟨hst.1, hst.2, ?_, ?_, ?_, ha1, hbpos, hb1, hz0, hzb, ?_, hpI1⟩
    · simp only [F0B]; rw [kappa_factor, sub_self, mul_zero, zero_mul]
    · simp only [Fp, ← hzeq, sub_self, mul_zero]
    · rw [haI, phiA]; exact hapos
    · by_contra hc; push Not at hc
      have : pinf * bI ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hbpos.le
      linarith
  obtain ⟨e1, e2, e3, e4⟩ := IsCrit.unique hr hI hcrit
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [← e1] using hA
  · simpa [← e2] using hB
  · simpa [← e3] using hC
  · simpa [← e4] using hp

/-! ### Lemma SE.2 `lem:convSS1p` -/

/-- A function monotone on `[a, ∞)` and bounded above there converges. -/
theorem exists_tendsto_of_monotoneOn {f : ℝ → ℝ} {a M : ℝ} (hf : MonotoneOn f (Ici a))
    (hM : ∀ t, a ≤ t → f t ≤ M) : ∃ l, Tendsto f atTop (𝓝 l) := by
  set g : ℝ → ℝ := fun t => f (max t a)
  have hg : Monotone g := fun s t hst =>
    hf (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hst le_rfl)
  have hbdd : BddAbove (range g) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hM _ (le_max_right _ _)⟩
  refine ⟨_, (tendsto_atTop_ciSup hg hbdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop a] with t ht
  simp only [g, max_eq_left ht]

/-- A function antitone on `[a, ∞)` and bounded below there converges. -/
theorem exists_tendsto_of_antitoneOn {f : ℝ → ℝ} {a M : ℝ} (hf : AntitoneOn f (Ici a))
    (hM : ∀ t, a ≤ t → M ≤ f t) : ∃ l, Tendsto f atTop (𝓝 l) := by
  obtain ⟨l, hl⟩ := exists_tendsto_of_monotoneOn (f := fun t => -f t) (M := -M)
    (fun s hs t ht hst => neg_le_neg (hf hs ht hst)) (fun t ht => neg_le_neg (hM t ht))
  exact ⟨-l, by simpa using hl.neg⟩

namespace IsProblemSol

variable {r ph : ℝ} {x : ℝ → Fin 4 → ℝ}

/-- Under Markov strategies the right derivative of the belief is a function of the belief. -/
theorem autonomous (hx : IsProblemSol r ph x) : ∃ Φ : ℝ → ℝ,
    ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => x s 3) (Φ (x t 3)) (Ici t) t := by
  obtain ⟨E1A, E1B, E0B, hE⟩ := hx.markov
  refine ⟨fun y => Fp r (E1A y) (E1B y) (E0B y) y, fun t ht => ?_⟩
  have := hx.sol.coord 3 ht
  obtain ⟨h0, h1, h2⟩ := hE t ht
  simp only [field_three] at this
  rw [h0, h1, h2] at this
  exact this

/-- Under Markov strategies, a solution on which the belief is constant on a nondegenerate
interval sits at the critical point for all times. -/
theorem eq_crit_of_plateau (hr : 0 < r) (hx : IsProblemSol r ph x) {a b c q : ℝ}
    (hcrit : IsCrit r a b c q) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hpl : ∀ u ∈ Icc s t, x u 3 = x s 3) : ∀ u, 0 ≤ u → x u = ![a, b, c, q] := by
  obtain ⟨E1A, E1B, E0B, hE⟩ := hx.markov
  have hconst : ∀ u ∈ Icc s t, x u = x s := by
    intro u hu
    obtain ⟨a0, a1, a2⟩ := hE u (hs.trans hu.1)
    obtain ⟨b0, b1, b2⟩ := hE s hs
    have hp := hpl u hu
    funext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; rw [a0, b0, hp]
    · simp only [Fin.mk_one, Fin.isValue]; rw [a1, b1, hp]
    · change x u 2 = x s 2; rw [a2, b2, hp]
    · change x u 3 = x s 3; exact hp
  -- the right derivative at `s` vanishes
  have hd0 : HasDerivWithinAt x 0 (Ici s) s := by
    refine (hasDerivWithinAt_const s (Ici s) (x s)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [Icc_mem_nhdsGE hst] with u hu using hconst u hu
  have hf0 : field r (x s) = 0 := (uniqueDiffWithinAt_Ici s).eq_deriv _ (hx.sol.deriv s hs) hd0
  have hc := (hx.adm s hs).isCrit hf0
  obtain ⟨e0, e1, e2, e3⟩ := IsCrit.unique hr hc hcrit
  have hxs : x s = ![a, b, c, q] := by
    funext i; fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  have hf : field r ![a, b, c, q] = 0 := by rw [← hxs]; exact hf0
  have := hx.sol.eqOn (isSolFrom_const hf 0) hs (by rw [hxs])
  exact fun u hu => this hu

end IsProblemSol

/-- **Lemma SE.2 `lem:convSS1p`.** Every solution of Problem S1 `prob:ODE1pe` converges to
the critical point `(e^{1,A}_*, e^{1,B}_*, e^{0,B}_*, p^B_*)` as `t → ∞`. Moreover, if
`p̂ < p^B_*` the belief is strictly increasing, and if `p̂ > p^B_*` it is strictly decreasing.

The footnote's "Markov ⇒ monotone" is `monotoneOn_or_antitoneOn_of_autonomous`; a bounded
monotone belief converges, and `lem_alltoSS1p` finishes. Strictness: a plateau of the belief
would, by the Markov property, freeze the whole state at a critical point, which by uniqueness of
solutions would then be the initial state. -/
theorem lem_convSS1p {r : ℝ} (hr : 0 < r) {a b c q ph : ℝ} (hcrit : IsCrit r a b c q)
    {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) :
    Tendsto x atTop (𝓝 ![a, b, c, q]) ∧
      (ph < q → StrictMonoOn (fun t => x t 3) (Ici 0)) ∧
      (q < ph → StrictAntiOn (fun t => x t 3) (Ici 0)) := by
  obtain ⟨Φ, hΦ⟩ := hx.autonomous
  have hmono := RevealingRR.monotoneOn_or_antitoneOn_of_autonomous (hx.sol.coord_cont 3) hΦ
  have hconv : ∃ l, Tendsto (fun t => x t 3) atTop (𝓝 l) := by
    rcases hmono with h | h
    · exact exists_tendsto_of_monotoneOn h (M := 1) (fun t ht => (hx.adm t ht).p_lt.le)
    · exact exists_tendsto_of_antitoneOn h (M := 0) (fun t ht => (hx.adm t ht).p_nonneg)
  obtain ⟨l, hl⟩ := hconv
  have hlim := lem_alltoSS1p hr hcrit hx.sol hx.adm hl
  have hp : Tendsto (fun t => x t 3) atTop (𝓝 q) := by
    have := (tendsto_pi_nhds.1 hlim) 3
    simpa using this
  have hplat : ∀ s t, 0 ≤ s → s < t → x s 3 = x t 3 →
      (MonotoneOn (fun t => x t 3) (Ici 0) ∨ AntitoneOn (fun t => x t 3) (Ici 0)) → ph = q := by
    intro s t hs hst heq hm
    have hpl : ∀ u ∈ Icc s t, x u 3 = x s 3 := by
      intro u hu
      have hu0 : 0 ≤ u := hs.trans hu.1
      rcases hm with h | h
      · exact le_antisymm (heq ▸ h (mem_Ici.2 hu0) (mem_Ici.2 (hs.trans hst.le)) hu.2)
          (h (mem_Ici.2 hs) (mem_Ici.2 hu0) hu.1)
      · exact le_antisymm (h (mem_Ici.2 hs) (mem_Ici.2 hu0) hu.1)
          (heq ▸ h (mem_Ici.2 hu0) (mem_Ici.2 (hs.trans hst.le)) hu.2)
    have := hx.eq_crit_of_plateau hr hcrit hs hst hpl 0 le_rfl
    rw [← hx.init, this]; rfl
  refine ⟨hlim, fun hlt => ?_, fun hlt => ?_⟩
  · have hm : MonotoneOn (fun t => x t 3) (Ici 0) := by
      rcases hmono with h | h
      · exact h
      · exfalso
        have := AntitoneOn.ge_of_tendsto' h hp (le_refl (0 : ℝ))
        simp only [hx.init] at this
        linarith
    intro s hs t ht hst
    rcases (hm hs ht hst.le).lt_or_eq with h | h
    · exact h
    · exact absurd (hplat s t hs hst h (Or.inl hm)) hlt.ne
  · have hm : AntitoneOn (fun t => x t 3) (Ici 0) := by
      rcases hmono with h | h
      · exfalso
        have := MonotoneOn.le_of_tendsto' h hp (le_refl (0 : ℝ))
        simp only [hx.init] at this
        linarith
      · exact h
    intro s hs t ht hst
    rcases (hm hs ht hst.le).lt_or_eq with h | h
    · exact h
    · exact absurd (hplat s t hs hst h.symm (Or.inr hm)) hlt.ne'

/-! ### Proposition 6 `prop:e1Ae1B` for solutions of Problem S1 -/

/-- **Proposition 6 `prop:e1Ae1B` along any solution of Problem S1 `prob:ODE1pe`**, for
any initial belief `p̂` (no stable-manifold input: convergence to the critical point is
Lemma SE.2 `lem:convSS1p`, `lem_convSS1p`). For all `t ≥ 0`: `e^{1,A}_t < e^{1,B}_t` and
`v^{1,A}_t > v^{1,B}_t`; and for every bounded solution `v^{1,A/B}` of the informed-perspective
equation along `x`, `−v̇^{1,A/B} = χ(e^{1,A}) − (r + e^{1,A} + e^{1,B}) v^{1,A/B}` with
`χ(z) = z − z²/2`, `v^{1,A/B}_t < v^{1,B}_t = 1 − e^{1,B}_t` (from an informed perspective `B` is
better off). -/
theorem prop_e1Ae1B_sol {r ph : ℝ} (hr : 0 < r) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) :
    (∀ t, 0 ≤ t → x t 0 < x t 1 ∧ 1 - x t 1 < 1 - x t 0) ∧
      ∀ vAB : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt vAB
        (-(x t 0 - 1 / 2 * x t 0 ^ 2 - (r + x t 0 + x t 1) * vAB t)) (Ici 0) t) →
      (∃ M, ∀ t, 0 ≤ t → |vAB t| ≤ M) → ∀ t, 0 ≤ t → vAB t < 1 - x t 1 := by
  obtain ⟨⟨a, b, c, q⟩, hcrit, -⟩ := lem_uniqueSS1p hr
  have hlim := (lem_convSS1p hr hcrit hx).1
  have hd : ∀ i : Fin 4, ∀ t, 0 ≤ t →
      HasDerivWithinAt (fun s => x s i) (field r (x t) i) (Ici 0) t := by
    intro i t ht
    rcases ht.lt_or_eq with h | h
    · exact (hasDerivAt_pi.1 (hx.sol.hasDerivAt h) i).hasDerivWithinAt
    · subst h; exact hx.sol.coord i le_rfl
  have hbox : ∀ t, 0 ≤ t → 0 < x t 0 ∧ x t 0 < 1 ∧ x t 1 < 1 ∧ x t 3 < 1 := fun t ht =>
    ⟨(hx.adm t ht).e1A_pos, (hx.adm t ht).e1A_lt, (hx.adm t ht).e1B_lt, (hx.adm t ht).p_lt⟩
  have hA : Tendsto (fun t => x t 0) atTop (𝓝 a) := by simpa using tendsto_pi_nhds.1 hlim 0
  have hB : Tendsto (fun t => x t 1) atTop (𝓝 b) := by simpa using tendsto_pi_nhds.1 hlim 1
  refine ⟨prop_e1Ae1B_efforts hr hcrit (e0B := fun s => x s 2) (p := fun s => x s 3)
    (hd 0) (hd 1) hbox hA hB, fun vAB hV hVbdd t ht => ?_⟩
  exact (prop_e1Ae1B_of_bounded hr hcrit (e0B := fun s => x s 2) (p := fun s => x s 3)
    (hd 0) (hd 1) hV hbox hA hB hVbdd t ht).2.2

/-! ### Lemma SE.4 `lem:e1ABinc` -/

/-- A function right-continuous at `τ` and positive on `(τ, ∞)` is `≥ 0` at `τ`. -/
theorem nonneg_of_pos_right {f : ℝ → ℝ} {τ : ℝ} (hc : ContinuousWithinAt f (Ici τ) τ)
    (hpos : ∀ t, τ < t → 0 < f t) : 0 ≤ f τ := by
  have h : Tendsto f (𝓝[>] τ) (𝓝 (f τ)) :=
    (hc.mono Ioi_subset_Ici_self).tendsto
  exact ge_of_tendsto h (eventually_nhdsWithin_of_forall fun t ht => (hpos t ht).le)

/-- Right derivative of `σ F^{1,A}` along a solution (second derivative of `e^{1,A}`). -/
theorem IsSolFrom.hasDerivWithinAt_F1A {r t₀ σ : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s => σ * field r (x s) 0)
      (σ * (x t 0 * field r (x t) 0 - ((field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1) *
        (1 - x t 0) - (r + x t 3 * x t 1) * field r (x t) 0))) (Ici t) t := by
  have hA := hx.coord 0 ht; have hB := hx.coord 1 ht; have hp := hx.coord 3 ht
  have H := (((hA.pow 2).const_mul (1 / 2)).sub
    (((hp.mul hB).const_add r).mul (hA.const_sub 1))).const_mul σ
  convert H using 1
  · funext s; simp only [field_zero, F1A, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · simp only [Pi.mul_apply]; push_cast; ring

/-- Right derivative of `σ F^{1,B}` along a solution (second derivative of `e^{1,B}`). -/
theorem IsSolFrom.hasDerivWithinAt_F1B {r t₀ σ : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s => σ * field r (x s) 1)
      (σ * (x t 1 * field r (x t) 1 - (field r (x t) 0 * (1 - x t 1) -
        (r + x t 0) * field r (x t) 1))) (Ici t) t := by
  have hA := hx.coord 0 ht; have hB := hx.coord 1 ht
  have H := (((hB.pow 2).const_mul (1 / 2)).sub ((hA.const_add r).mul (hB.const_sub 1))).const_mul σ
  convert H using 1
  · funext s; simp only [field_one, F1B, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · push_cast; ring

/-- **Lemma SE.4 `lem:e1ABinc`, along a trajectory, for either direction of motion.**
Let `x` solve the system on `[t₀, ∞)` with `e^{1,A} < 1`, `e^{1,B} ∈ (0, 1)`, `p ≥ 0`, and let
`σ ∈ ℝ` be such that `σ ṗ > 0` on `[t₀, ∞)`. If `σ ė^{1,A} > 0` and `σ ė^{1,B} > 0` for all large
`t`, then they hold for all `t ≥ t₀`.

With `σ = 1` this is the paper's lemma (`ṗ > 0`, `(E^{1,A}_A)' = ė^{1,A}/ṗ > 0` and likewise for
`E^{1,B}_A`, on `[p_L, p^B_*)`); the "large `t`" hypothesis is where the paper uses that the
solution
approaches the critical point along the stable eigenvector (`eventually_pos_of_tangent`). With
`σ = −1` it is the version for the upper branch (`ṗ < 0`), H0.

Proof as in the paper, at the last time `τ` where one inequality fails, with the case split
corrected: if `ė^{1,A}(τ) = 0` then `σ ë^{1,A}(τ) = −(σṗ e^{1,B} + p σ ė^{1,B})
(1 − e^{1,A}) < 0`; otherwise `ė^{1,B}(τ) = 0` and `σ ë^{1,B}(τ) = −σ ė^{1,A} (1 − e^{1,B}) < 0`.
Either contradicts positivity just after `τ`. -/
theorem lem_e1ABinc {r σ t₀ : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsSolFrom r x t₀)
    (hbox : ∀ t, t₀ ≤ t → x t 0 < 1 ∧ 0 < x t 1 ∧ x t 1 < 1 ∧ 0 ≤ x t 3)
    (hp : ∀ t, t₀ ≤ t → 0 < σ * field r (x t) 3)
    (hev : ∀ᶠ t in atTop, 0 < σ * field r (x t) 0 ∧ 0 < σ * field r (x t) 1) :
    ∀ t, t₀ ≤ t → 0 < σ * field r (x t) 0 ∧ 0 < σ * field r (x t) 1 := by
  have hcF : ∀ i : Fin 4, ContinuousOn (fun s => σ * field r (x s) i) (Ici t₀) := fun i =>
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn
      ((continuous_field r).comp_continuousOn hx.cont))
  set D := fun s => min (σ * field r (x s) 0) (σ * field r (x s) 1)
  have hDc : ContinuousOn D (Ici t₀) := ContinuousOn.inf (hcF 0) (hcF 1)
  by_contra hcon
  push Not at hcon
  obtain ⟨t₁, ht₁, hbad⟩ := hcon
  have hD₁ : D t₁ ≤ 0 := by
    by_cases h : 0 < σ * field r (x t₁) 0
    · exact (min_le_right _ _).trans (hbad h)
    · exact (min_le_left _ _).trans (not_lt.1 h)
  obtain ⟨τ, hτ, hDτ, hafter⟩ := exists_last_nonpos hDc
    (hev.mono fun t ht => lt_min ht.1 ht.2) ht₁ hD₁
  have hA0 : 0 ≤ σ * field r (x τ) 0 := nonneg_of_pos_right
    (f := fun s => σ * field r (x s) 0) ((hcF 0) τ (mem_Ici.2 hτ) |>.mono
    (Ici_subset_Ici.2 hτ)) (fun t ht => (lt_min_iff.1 (hafter t ht)).1)
  have hB0 : 0 ≤ σ * field r (x τ) 1 := nonneg_of_pos_right
    (f := fun s => σ * field r (x s) 1) ((hcF 1) τ (mem_Ici.2 hτ) |>.mono
    (Ici_subset_Ici.2 hτ)) (fun t ht => (lt_min_iff.1 (hafter t ht)).2)
  obtain ⟨hA1, hBpos, hB1, hp0⟩ := hbox τ hτ
  have hpτ := hp τ hτ
  rcases hA0.lt_or_eq with hApos | hAeq
  · -- `ė^{1,B}(τ) = 0`, `σ ė^{1,A}(τ) > 0`
    have hBeq : σ * field r (x τ) 1 = 0 := le_antisymm (by
      have := min_le_iff.1 hDτ; rcases this with h | h
      · linarith
      · exact h) hB0
    have hd := (hx.hasDerivWithinAt_F1B (σ := σ) hτ)
    have hneg : σ * (x τ 1 * field r (x τ) 1 - (field r (x τ) 0 * (1 - x τ 1) -
        (r + x τ 0) * field r (x τ) 1)) < 0 := by
      have e : σ * (x τ 1 * field r (x τ) 1 - (field r (x τ) 0 * (1 - x τ 1) -
          (r + x τ 0) * field r (x τ) 1)) = (x τ 1 + r + x τ 0) * (σ * field r (x τ) 1)
            - (σ * field r (x τ) 0) * (1 - x τ 1) := by ring
      rw [e, hBeq]
      have := mul_pos hApos (by linarith : (0 : ℝ) < 1 - x τ 1)
      linarith
    have := rderiv_nonneg hd (eventually_nhdsWithin_of_forall fun t ht => by
      rw [hBeq]; exact (lt_min_iff.1 (hafter t ht)).2.le)
    linarith
  · -- `ė^{1,A}(τ) = 0`
    have hd := (hx.hasDerivWithinAt_F1A (σ := σ) hτ)
    have hneg : σ * (x τ 0 * field r (x τ) 0 - ((field r (x τ) 3 * x τ 1 +
        x τ 3 * field r (x τ) 1) * (1 - x τ 0) - (r + x τ 3 * x τ 1) * field r (x τ) 0)) < 0 := by
      have e : σ * (x τ 0 * field r (x τ) 0 - ((field r (x τ) 3 * x τ 1 +
          x τ 3 * field r (x τ) 1) * (1 - x τ 0) - (r + x τ 3 * x τ 1) * field r (x τ) 0)) =
          (x τ 0 + r + x τ 3 * x τ 1) * (σ * field r (x τ) 0)
            - ((σ * field r (x τ) 3) * x τ 1 + x τ 3 * (σ * field r (x τ) 1)) * (1 - x τ 0) := by
        ring
      rw [e, ← hAeq]
      have h1 := mul_pos hpτ hBpos
      have h2 := mul_nonneg hp0 hB0
      have := mul_pos
        (by linarith : 0 < σ * field r (x τ) 3 * x τ 1 + x τ 3 * (σ * field r (x τ) 1))
        (by linarith : (0 : ℝ) < 1 - x τ 0)
      linarith
    have := rderiv_nonneg hd (eventually_nhdsWithin_of_forall fun t ht => by
      rw [← hAeq]; exact (lt_min_iff.1 (hafter t ht)).1.le)
    linarith

/-- **Tangency gives eventual monotonicity of the efforts.** If, along `x`, the ratios
`ė^{1,A}/ṗ` and `ė^{1,B}/ṗ` (i.e. `(E^{1,A})'(p)`, `(E^{1,B})'(p)`) tend to positive limits — as
they do when `x` approaches the critical point along the stable eigenvector `μ`, with limits
`μ^{1,A}/μ^{p,B}`, `μ^{1,B}/μ^{p,B} > 0` (Lemma `lem:nunu1p`) — and `σ ṗ > 0` eventually, then
`σ ė^{1,A} > 0` and `σ ė^{1,B} > 0` eventually. -/
theorem eventually_pos_of_tangent {r σ ρA ρB : ℝ} {x : ℝ → Fin 4 → ℝ} (hρA : 0 < ρA)
    (hρB : 0 < ρB)
    (hA : Tendsto (fun t => field r (x t) 0 / field r (x t) 3) atTop (𝓝 ρA))
    (hB : Tendsto (fun t => field r (x t) 1 / field r (x t) 3) atTop (𝓝 ρB))
    (hp : ∀ᶠ t in atTop, 0 < σ * field r (x t) 3) :
    ∀ᶠ t in atTop, 0 < σ * field r (x t) 0 ∧ 0 < σ * field r (x t) 1 := by
  filter_upwards [hA.eventually (lt_mem_nhds hρA), hB.eventually (lt_mem_nhds hρB), hp]
    with t h1 h2 h3
  have hne : field r (x t) 3 ≠ 0 := by rintro h; rw [h, mul_zero] at h3; exact lt_irrefl _ h3
  have e1 : σ * field r (x t) 0 = (field r (x t) 0 / field r (x t) 3) * (σ * field r (x t) 3) := by
    field_simp
  have e2 : σ * field r (x t) 1 = (field r (x t) 1 / field r (x t) 3) * (σ * field r (x t) 3) := by
    field_simp
  exact ⟨by rw [e1]; exact mul_pos h1 h3, by rw [e2]; exact mul_pos h2 h3⟩

end

end RevealingRR.Asymmetric
