import RevealingRR.SymmetricDynamicsLocal

/-!
# Propositions 2 and 3 (with the stable-manifold theorem as a hypothesis)

Main text Proposition 2 `prop:uniqeq` and Proposition 3 `prop:eincdec`, Appendix D; also Lemma D.6
`lem:constraints` (`lem_constraints_of_SM`) and versions of Lemma D.5 `lem:e over time` and Lemma
SD.7 `lem:e0e1slope` that take the stable-manifold statement itself as hypothesis. Normalization
`v = a = 1`, discount rate `r = ρ`. Equilibria are the solutions of Problem 1 `prob:ODEsyme`
(`Prob1Sol`); the link to the game is `problem1_of_sym`, `constraints_iff`, `lem_norm`
(`Symmetric.lean`).

* `prob1_exists`, `prob1_unique`: existence (with `ṗ > 0`) and uniqueness for every prior
  `p̂ ∈ [0, p_*)`, given `SymSM`;
* `prop_uniqeq` (every `p̂ ∈ [0, p_*)`), `prop_uniqeq_zero` (the game, `p̂ = 0`), `prop_eincdec`;
* `lem_constraints_of_SM`, `lem_e_over_time_of_SM`, `lem_e0e1slope_of_SM`.

## Hypotheses

* `hSM : OneDimStableManifoldStatement` (`StableManifold.lean`), the only input. It is proved
  (`oneDimStableManifoldStatement`, `SMProof.lean`), and `Unconditional.lean` states the results
  of this file without it.
* Nothing else: uniqueness of solutions of the (polynomial) ODE is Mathlib's
  (`ode_unique_left/right`), and the backward continuation uses a global solution of a modified
  field that agrees with (32)–(34) on the unit ball (`exists_global_flow`, from Mathlib's
  Picard–Lindelöf), so no continuation theorem is assumed.

## The existence argument

The existence proof follows the backward trajectory through a point of the stable branch with
`p < p_*`. Let `G` be the set of times `s ≤ 0` such that from `s` on the trajectory satisfies the
constraints and `ṗ > 0`. If the belief never drops to `p̂` on `G`:
* if `inf G` is finite, Lemma D.5 `lem:e over time` (on every later start) and Lemma D.6
  `lem:constraints` (`lem_constraints`) give the constraints and `ṗ > 0` at `inf G`, and by
  continuity a little before it — contradiction;
* if `G` is unbounded below, the monotone coordinates converge as `t → −∞` to a point where the
  field vanishes (`eq_zero_of_tendsto_atBot`); it has `e¹ > 0` (the field's first component is
  `−r` at `e¹ = 0`) and `p ∈ [p̂, p_*)`, contradicting Lemma D.1 `lem:uniqueSSpp`.
So the belief reaches `p̂` at a finite time, and the trajectory from that time solves Problem 1
`prob:ODEsyme`.

Uniqueness: two solutions converge to `c*` (Lemma D.3 `lem:SalltoSS`), lie on the stable curve
for large `t`, on the same side of `c*` (both have `p < p_*`), so by the intermediate value theorem
in the curve parameter one passes through a point of the other; backward uniqueness and `p₀ = p̂`
(strict monotonicity of `p`) then force the time shift to be `0`.
-/

open Set Filter Topology Metric

noncomputable section

namespace RevealingRR.Symmetric

variable {r e1s e0s ps : ℝ}

/-! ## Uniqueness -/

section Unique

variable {ph : ℝ} {e1 e0 p e1' e0' p' : ℝ → ℝ}

/-- Two solutions of Problem 1 `prob:ODEsyme` with the same prior that pass through a common state
(at times `σ ≥ σ' ≥ 0`) coincide, provided the belief of the first is injective. -/
theorem Prob1Sol.eq_of_meet (h : Prob1Sol r ph e1 e0 p) (h' : Prob1Sol r ph e1' e0' p')
    (hinj : InjOn p (Ici 0)) {σ σ' : ℝ} (hσ' : 0 ≤ σ') (hσσ' : σ' ≤ σ)
    (heq : Prob1Sol.X e1 e0 p σ = Prob1Sol.X e1' e0' p' σ') :
    ∀ t, 0 ≤ t → Prob1Sol.X e1 e0 p t = Prob1Sol.X e1' e0' p' t := by
  set d := σ - σ'
  have hd : 0 ≤ d := by simp only [d]; linarith
  have hs := h.shift hd
  -- backward uniqueness on `[0, σ']` for the shifted first solution and the second one
  have hb := ode_unique_left (vf_contDiff r) (a := 0) (b := σ')
    (x := Prob1Sol.X (fun t => e1 (t + d)) (fun t => e0 (t + d)) (fun t => p (t + d)))
    (y := Prob1Sol.X e1' e0' p') (hs.vec_cont.mono Icc_subset_Ici_self)
    (fun t ht => (hs.vec_hasDerivAt ht.1).hasDerivWithinAt)
    (h'.vec_cont.mono Icc_subset_Ici_self)
    (fun t ht => (h'.vec_hasDerivAt ht.1).hasDerivWithinAt)
    (by simp only [Prob1Sol.X, d]; rw [show σ' + (σ - σ') = σ by ring]; exact heq)
  have h0 := hb (left_mem_Icc.2 hσ')
  simp only [Prob1Sol.X, zero_add] at h0
  obtain ⟨-, -, hp0⟩ := vec3_inj h0
  rw [h'.init, ← h.init] at hp0
  have hd0 : d = 0 := hinj (mem_Ici.2 hd) (mem_Ici.2 le_rfl) hp0
  have hX0 : Prob1Sol.X e1 e0 p 0 = Prob1Sol.X e1' e0' p' 0 := by
    simp only [Prob1Sol.X]; rw [hd0] at h0; simpa using h0
  intro t ht
  exact ode_unique_right (vf_contDiff r) (a := 0) (b := t)
    (h.vec_cont.mono Icc_subset_Ici_self)
    (fun u hu => (h.vec_deriv hu.1).mono (Ici_subset_Ici.2 hu.1))
    (h'.vec_cont.mono Icc_subset_Ici_self)
    (fun u hu => (h'.vec_deriv hu.1).mono (Ici_subset_Ici.2 hu.1)) hX0 (right_mem_Icc.2 ht)

/-- `(p − p_*)/a → μ_p` along the curve parameter `a = ℓ(Y − c*)`. -/
theorem SymSM.tendsto_p_div_param (C : SymSM r e1s e0s ps) {Y : ℝ → Fin 3 → ℝ}
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (vf r (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 (vec3 e1s e0s ps)))
    (hne : ∀ᶠ t in atTop, Y t ≠ vec3 e1s e0s ps) :
    Tendsto (fun t => (Y t 2 - ps) / C.ℓ (Y t - vec3 e1s e0s ps)) atTop (𝓝 (C.μ 2)) := by
  have := (tendsto_div_of_hasDerivAt (C.hasDerivAt_coord_comp 2) (hasDerivAt_id 0)
    (C.coord_comp_zero 2) rfl one_ne_zero).comp (C.tendsto_param hY hlim hne)
  rw [div_one] at this
  refine this.congr' ?_
  filter_upwards [C.eventually_onCurve hY hlim] with t ht
  simp only [Function.comp_apply, id]
  rw [← ht.2]
  rfl

/-- Along a solution converging to `c*` from below in `p`, the curve parameter eventually has the
sign of `−μ_p`. -/
theorem SymSM.eventually_param_sign (C : SymSM r e1s e0s ps) {Y : ℝ → Fin 3 → ℝ}
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (vf r (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 (vec3 e1s e0s ps))) (hbelow : ∀ᶠ t in atTop, Y t 2 < ps) :
    ∀ᶠ t in atTop, C.ℓ (Y t - vec3 e1s e0s ps) * C.μ 2 < 0 := by
  have hne : ∀ᶠ t in atTop, Y t ≠ vec3 e1s e0s ps := by
    filter_upwards [hbelow] with t ht heq
    rw [heq] at ht; exact lt_irrefl _ ht
  have hpos : 0 < C.μ 2 * C.μ 2 := mul_self_pos.2 C.hμp
  have hlim' := (C.tendsto_p_div_param hY hlim hne).mul_const (C.μ 2)
  filter_upwards [hlim'.eventually (lt_mem_nhds hpos), hbelow,
    (C.tendsto_param hY hlim hne).eventually self_mem_nhdsWithin] with t h1 h2 h3
  set a := C.ℓ (Y t - vec3 e1s e0s ps)
  have ha : a ≠ 0 := h3
  -- `(p − p_*)/a · μ_p > 0` and `p − p_* < 0`
  have hq : 0 < (Y t 2 - ps) * C.μ 2 / a := by rw [div_mul_eq_mul_div] at h1; exact h1
  rcases lt_or_gt_of_ne ha with hneg | hpos'
  · have := (div_pos_iff.1 hq).resolve_left (fun h => by linarith [h.2])
    nlinarith [this.1]
  · have := (div_pos_iff.1 hq).resolve_right (fun h => by linarith [h.2])
    nlinarith [this.1]

/-- **Uniqueness part of Proposition 2 `prop:uniqeq`.** Two solutions of Problem 1 `prob:ODEsyme`
with the same prior `p̂ < p_*` coincide on `[0, ∞)`. -/
theorem prob1_unique (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (hph : ph < ps)
    (h : Prob1Sol r ph e1 e0 p) (h' : Prob1Sol r ph e1' e0' p') :
    ∀ t, 0 ≤ t → e1 t = e1' t ∧ e0 t = e0' t ∧ p t = p' t := by
  obtain ⟨-, -, hpl, hmono⟩ := lem_SalltoSS hr h hcrit he1s hps0 hps1
  obtain ⟨-, -, hpl', hmono'⟩ := lem_SalltoSS hr h' hcrit he1s hps0 hps1
  have hsm := hmono hph
  have hsm' := hmono' hph
  have hlim := h.tendsto_vec hr hcrit he1s hps0 hps1
  have hlim' := h'.tendsto_vec hr hcrit he1s hps0 hps1
  have hY := fun t (ht : 0 ≤ t) => h.vec_deriv (r := r) ht
  have hY' := fun t (ht : 0 ≤ t) => h'.vec_deriv (r := r) ht
  -- beliefs stay below `p_*`
  have hbelow : ∀ t, 0 ≤ t → p t < ps := fun t ht =>
    lt_of_lt_of_le (hsm (mem_Ici.2 ht) (mem_Ici.2 (by linarith)) (lt_add_one t))
      (ge_of_tendsto hpl (eventually_atTop.2 ⟨t + 1, fun u hu =>
        hsm.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hu⟩))
  have hbelow' : ∀ t, 0 ≤ t → p' t < ps := fun t ht =>
    lt_of_lt_of_le (hsm' (mem_Ici.2 ht) (mem_Ici.2 (by linarith)) (lt_add_one t))
      (ge_of_tendsto hpl' (eventually_atTop.2 ⟨t + 1, fun u hu =>
        hsm'.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hu⟩))
  have hb : ∀ᶠ t in atTop, Prob1Sol.X e1 e0 p t 2 < ps :=
    eventually_atTop.2 ⟨0, fun t ht => hbelow t ht⟩
  have hb' : ∀ᶠ t in atTop, Prob1Sol.X e1' e0' p' t 2 < ps :=
    eventually_atTop.2 ⟨0, fun t ht => hbelow' t ht⟩
  set a : ℝ → ℝ := fun t => C.ℓ (Prob1Sol.X e1 e0 p t - vec3 e1s e0s ps)
  set a' : ℝ → ℝ := fun t => C.ℓ (Prob1Sol.X e1' e0' p' t - vec3 e1s e0s ps)
  have hne : ∀ᶠ t in atTop, Prob1Sol.X e1 e0 p t ≠ vec3 e1s e0s ps := by
    filter_upwards [hb] with t ht heq; rw [heq] at ht; exact lt_irrefl _ ht
  have hne' : ∀ᶠ t in atTop, Prob1Sol.X e1' e0' p' t ≠ vec3 e1s e0s ps := by
    filter_upwards [hb'] with t ht heq; rw [heq] at ht; exact lt_irrefl _ ht
  have ha0 : Tendsto (fun t => a t * C.μ 2) atTop (𝓝 0) := by
    have := ((C.tendsto_param hY hlim hne).mono_right nhdsWithin_le_nhds).mul_const (C.μ 2)
    rwa [zero_mul] at this
  have ha0' : Tendsto (fun t => a' t * C.μ 2) atTop (𝓝 0) := by
    have := ((C.tendsto_param hY' hlim' hne').mono_right nhdsWithin_le_nhds).mul_const (C.μ 2)
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((C.eventually_onCurve hY hlim).and
    ((C.eventually_onCurve hY' hlim').and ((C.eventually_param_sign hY hlim hb).and
      (C.eventually_param_sign hY' hlim' hb'))))
  set T0 := max T 0
  have hT0 : T ≤ T0 := le_max_left _ _
  have hT00 : 0 ≤ T0 := le_max_right _ _
  have hca : ContinuousOn (fun t => a t * C.μ 2) (Ici 0) :=
    ((C.ℓ.continuous.comp_continuousOn (h.vec_cont.sub continuousOn_const)).mul
      continuousOn_const)
  have hca' : ContinuousOn (fun t => a' t * C.μ 2) (Ici 0) :=
    ((C.ℓ.continuous.comp_continuousOn (h'.vec_cont.sub continuousOn_const)).mul
      continuousOn_const)
  -- one solution passes through a state of the other
  have hmeet : ∀ (u v : ℝ → ℝ), ContinuousOn (fun t => v t * C.μ 2) (Ici 0) →
      Tendsto (fun t => v t * C.μ 2) atTop (𝓝 0) → u T0 * C.μ 2 < 0 →
      v T0 * C.μ 2 ≤ u T0 * C.μ 2 → ∃ τ, T0 ≤ τ ∧ v τ = u T0 := by
    intro u v hcv hv hu hle
    obtain ⟨T2, hT2⟩ := eventually_atTop.1 (hv.eventually (lt_mem_nhds hu))
    set T3 := max T2 T0
    obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc (le_max_right T2 T0)
      (hcv.mono (fun x hx => mem_Ici.2 (le_trans hT00 hx.1))) ⟨hle, (hT2 T3 (le_max_left _ _)).le⟩
    exact ⟨τ, hτ.1, mul_right_cancel₀ C.hμp hτeq⟩
  obtain ⟨⟨-, hXT⟩, ⟨-, hXT'⟩, hsT, hsT'⟩ := hT T0 hT0
  have key : ∃ σ σ', 0 ≤ σ ∧ 0 ≤ σ' ∧
      Prob1Sol.X e1 e0 p σ = Prob1Sol.X e1' e0' p' σ' := by
    rcases le_total (a' T0 * C.μ 2) (a T0 * C.μ 2) with hle | hle
    · obtain ⟨τ, hτ, hτeq⟩ := hmeet a a' hca' ha0' hsT hle
      obtain ⟨-, ⟨-, hXτ'⟩, -⟩ := hT τ (le_trans hT0 hτ)
      refine ⟨T0, τ, hT00, le_trans hT00 hτ, ?_⟩
      rw [hXT, hXτ']
      exact congrArg C.γ hτeq.symm
    · obtain ⟨τ, hτ, hτeq⟩ := hmeet a' a hca ha0 hsT' hle
      obtain ⟨⟨-, hXτ⟩, -⟩ := hT τ (le_trans hT0 hτ)
      refine ⟨τ, T0, le_trans hT00 hτ, hT00, ?_⟩
      rw [hXτ, hXT']
      exact congrArg C.γ hτeq
  obtain ⟨σ, σ', hσ, hσ', hXX⟩ := key
  have hall : ∀ t, 0 ≤ t → Prob1Sol.X e1 e0 p t = Prob1Sol.X e1' e0' p' t := by
    rcases le_total σ' σ with hle | hle
    · exact h.eq_of_meet h' hsm.injOn hσ' hle hXX
    · exact fun t ht => (h'.eq_of_meet h hsm'.injOn hσ hle hXX.symm t ht).symm
  intro t ht
  exact vec3_inj (hall t ht)

end Unique

/-! ## Existence -/

section Exists

/-- At the critical point, `v⁰_* = 1 − e¹_* − e⁰_* = (e⁰_*)² / (2(r + e⁰_*)) > 0`, so the
constraint `e⁰ < 1 − e¹` of Problem 1 `prob:ODEsyme` holds strictly there. (Lemma D.1
`lem:uniqueSSpp` states only `e⁰_* < e¹_*`, which the proof of Proposition 2 `prop:uniqeq` uses for
"the constraints hold for all large `t`"; that needs `e⁰_* < 1 − e¹_*`.) -/
theorem IsCritical.e0_lt_one_sub (hr : 0 < r) (h : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) : e0s < 1 - e1s := by
  obtain ⟨-, hA, hB⟩ := h.eqs hps1
  obtain ⟨-, he0, -, -⟩ := h.region hr he1s hps0 hps1
  have key : 2 * (r + e0s) * (1 - e1s - e0s) = e0s ^ 2 := by linear_combination -hA + hB
  nlinarith [sq_pos_of_pos he0]

/-- The constraint region of Problem 1 `prob:ODEsyme`, for a state vector. -/
def InRegion (y : Fin 3 → ℝ) : Prop :=
  0 < y 0 ∧ y 0 < 1 ∧ 0 < y 1 ∧ y 1 < 1 - y 0 ∧ 0 ≤ y 2 ∧ y 2 < 1

theorem InRegion.norm_le {y : Fin 3 → ℝ} (h : InRegion y) : ‖y‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

/-- A vector solution of (32)–(34) on `[s, ∞)` that stays in the constraint region with `ṗ > 0`
gives, from time `s` on, a solution of Problem 1 `prob:ODEsyme` with prior `p_s` and `ṗ > 0`. -/
theorem prob1Sol_of_vec {Z : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hZ : ∀ t, s ≤ t → HasDerivAt Z (vf r (Z t)) t) (hΩ : ∀ t, s ≤ t → InRegion (Z t))
    (hFp : ∀ t, s ≤ t → 0 < vf r (Z t) 2) :
    Prob1Sol r (Z s 2) (fun u => Z (s + u) 0) (fun u => Z (s + u) 1) (fun u => Z (s + u) 2) ∧
      ∀ u, 0 ≤ u → 0 < Fp r (Z (s + u) 0) (Z (s + u) 1) (Z (s + u) 2) := by
  have hd : ∀ u, 0 ≤ u → ∀ i, HasDerivAt (fun v => Z (s + v) i) (vf r (Z (s + u)) i) u := by
    intro u hu i
    have := (hZ (s + u) (by linarith)).scomp u ((hasDerivAt_id u).const_add s)
    simp only [one_smul] at this
    exact hasDerivAt_pi.1 this i
  have hmono : StrictMonoOn (fun u => Z (s + u) 2) (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun u hu => (hd u hu 2).continuousAt.continuousWithinAt)
      (f' := fun u => vf r (Z (s + u)) 2) (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Ici] at hu; exact (hd u (le_of_lt hu) 2).hasDerivWithinAt
    · rw [interior_Ici] at hu; exact hFp _ (by linarith [mem_Ioi.1 hu])
  refine ⟨⟨fun t ht => (hd t ht 0).hasDerivWithinAt, fun t ht => (hd t ht 1).hasDerivWithinAt,
    fun t ht => (hd t ht 2).hasDerivWithinAt, by simp, fun t ht => hΩ (s + t) (by linarith),
    markov_of_injOn hmono.injOn⟩, fun u hu => hFp (s + u) (by linarith)⟩

/-- **Existence part of Proposition 2 `prop:uniqeq`.** For every prior `p̂ ∈ [0, p_*)`, Problem 1
`prob:ODEsyme` has a solution, and along it `ṗ > 0`. (Conditional on `SymSM`, i.e. on the
stable-manifold theorem, which is proved: `symSM_of_statement` with `SMProof.lean`.) -/
theorem prob1_exists (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) {ph : ℝ} (hph0 : 0 ≤ ph)
    (hph : ph < ps) :
    ∃ e1 e0 p : ℝ → ℝ, Prob1Sol r ph e1 e0 p ∧ ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t) := by
  obtain ⟨hlt1, he0s, he01, hps⟩ := hcrit.region hr he1s hps0 hps1
  have hsum := hcrit.e0_lt_one_sub hr he1s hps0 hps1
  set c := vec3 e1s e0s ps
  -- Step 1: a point of the stable curve on the branch `p < p_*`
  set a0 : ℝ := if 0 < C.μ 2 then -(C.δ / 2) else C.δ / 2
  have ha0 : a0 ∈ Ioo (-C.δ) C.δ := by
    simp only [a0]; split_ifs <;> constructor <;> linarith [C.hδ]
  have ha0s : a0 * C.μ 2 < 0 := by
    simp only [a0]; split_ifs with hμ
    · nlinarith [C.hδ]
    · have : C.μ 2 < 0 := lt_of_le_of_ne (not_lt.1 hμ) C.hμp
      nlinarith [C.hδ]
  obtain ⟨x, hx0, hxd, hxinv, hxlim⟩ := C.fwd a0 ha0
  have hxcont : ContinuousOn x (Ici 0) := fun t ht => (hxd t ht).continuousWithinAt
  -- Step 2: the curve parameter along `x` never vanishes, so it keeps the sign of `a₀`
  set a : ℝ → ℝ := fun t => C.ℓ (x t - c)
  have hxa : ∀ t, 0 ≤ t → a t ∈ Ioo (-C.δ) C.δ ∧ x t = C.γ (a t) := by
    intro t ht
    obtain ⟨b, hb, hbx⟩ := hxinv t ht
    simp only [a]; rw [← hbx, C.hℓ b hb]; exact ⟨hb, rfl⟩
  have hxne : ∀ t, 0 ≤ t → x t ≠ c := by
    intro t ht heq
    have hu := ode_unique_left (vf_contDiff r) (a := 0) (b := t) (x := x) (y := fun _ => c)
      (hxcont.mono Icc_subset_Ici_self)
      (fun u hu => ((hxd u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)).hasDerivWithinAt)
      continuousOn_const (fun u _ => by rw [vf_crit hcrit]; exact hasDerivWithinAt_const _ _ _)
      heq
    have hx0c := hu (left_mem_Icc.2 ht)
    have := C.hℓ a0 ha0
    rw [← hx0, hx0c, sub_self, map_zero] at this
    rw [← this, zero_mul] at ha0s
    exact lt_irrefl _ ha0s
  have hacont : ContinuousOn (fun u => a u * C.μ 2) (Ici 0) :=
    (C.ℓ.continuous.comp_continuousOn (hxcont.sub continuousOn_const)).mul continuousOn_const
  have hasign : ∀ t, 0 ≤ t → a t * C.μ 2 < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    have ha00 : a 0 = a0 := by simp only [a]; rw [hx0, C.hℓ a0 ha0]
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht (hacont.mono Icc_subset_Ici_self)
      ⟨by rw [ha00]; exact ha0s.le, hge⟩
    have hau : a u = 0 := (mul_eq_zero.1 hu0).resolve_right C.hμp
    apply hxne u hu.1
    rw [(hxa u hu.1).2, hau, C.hγ0]
  -- Step 3: for large `t`, `x` is in the open region, below `p_*`, with `ṗ > 0`
  have hne : ∀ᶠ t in atTop, x t ≠ c := eventually_atTop.2 ⟨0, hxne⟩
  have hbelow : ∀ᶠ t in atTop, x t 2 < ps := by
    have hlim2 := (C.tendsto_p_div_param hxd hxlim hne).mul_const (C.μ 2)
    filter_upwards [hlim2.eventually (lt_mem_nhds (mul_self_pos.2 C.hμp)),
      eventually_ge_atTop 0] with t h1 ht
    have hs := hasign t ht
    have hat : a t ≠ 0 := fun h0 => by rw [h0, zero_mul] at hs; exact lt_irrefl _ hs
    set q := (x t 2 - ps) / a t
    have e : x t 2 - ps = q * a t := by simp only [q]; field_simp
    have hq : 0 < q * C.μ 2 := h1
    have : (x t 2 - ps) * (C.μ 2 * C.μ 2) < 0 := by
      rw [e]; nlinarith [mul_neg_of_pos_of_neg hq hs]
    have hμμ : 0 < C.μ 2 * C.μ 2 := mul_self_pos.2 C.hμp
    by_contra hge
    push Not at hge
    nlinarith
  have hFpev : ∀ᶠ t in atTop, 0 < vf r (x t) 2 := by
    filter_upwards [(C.tendsto_Fp_ratio hxd hxlim hne).eventually (gt_mem_nhds C.hlam),
      hbelow] with t h1 h2
    rcases div_neg_iff.1 h1 with h | h
    · exact h.1
    · linarith [h.2]
  have hcomp : ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (c i)) := fun i => tendsto_pi_nhds.1 hxlim i
  have hreg : ∀ᶠ t in atTop, 0 < x t 0 ∧ x t 0 < 1 ∧ 0 < x t 1 ∧ x t 1 < 1 - x t 0 ∧
      0 < x t 2 ∧ x t 2 < 1 := by
    have h4 : Tendsto (fun t => 1 - x t 0 - x t 1) atTop (𝓝 (1 - e1s - e0s)) :=
      (tendsto_const_nhds.sub (hcomp 0)).sub (hcomp 1)
    filter_upwards [(hcomp 0).eventually (lt_mem_nhds he1s),
      (hcomp 0).eventually (gt_mem_nhds hlt1), (hcomp 1).eventually (lt_mem_nhds he0s),
      h4.eventually (lt_mem_nhds (by linarith : (0 : ℝ) < 1 - e1s - e0s)),
      (hcomp 2).eventually (lt_mem_nhds hps), (hcomp 2).eventually (gt_mem_nhds hps1)]
      with t h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, by linarith, h5, h6⟩
  obtain ⟨T0', hT0'⟩ := eventually_atTop.1 (hreg.and (hbelow.and hFpev))
  set T0 := max T0' 0
  have hT0 : ∀ t, T0 ≤ t → InRegion (x t) ∧ x t 2 < ps ∧ 0 < vf r (x t) 2 := by
    intro t ht
    obtain ⟨⟨r1, r2, r3, r4, r5, r6⟩, hb, hF⟩ := hT0' t (le_trans (le_max_left _ _) ht)
    exact ⟨⟨r1, r2, r3, r4, r5.le, r6⟩, hb, hF⟩
  -- Step 4: a compactly supported field equal to (32)–(34) on the unit ball, and its global flow
  let φ : ContDiffBump (0 : Fin 3 → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  set ft : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => φ y • vf r y
  have hft : ContDiff ℝ 1 ft := φ.contDiff.smul (vf_contDiff r)
  have hftc : HasCompactSupport ft := φ.hasCompactSupport.smul_right
  have hfteq : ∀ y, ‖y‖ ≤ 1 → ft y = vf r y := fun y hy => by
    simp only [ft]
    rw [φ.one_of_mem_closedBall (by simpa using hy), one_smul]
  obtain ⟨Z, hZ0, hZd⟩ := exists_global_flow hft hftc (x T0)
  have hZvf : ∀ t, ‖Z t‖ ≤ 1 → HasDerivAt Z (vf r (Z t)) t := fun t ht => by
    rw [← hfteq _ ht]; exact hZd t
  have hZx : ∀ t, 0 ≤ t → Z t = x (T0 + t) := by
    intro t ht
    have hsd : ∀ u, 0 ≤ u →
        HasDerivWithinAt (fun v => x (T0 + v)) (ft (x (T0 + u))) (Ici u) u := by
      intro u hu
      have h1 := (hxd (T0 + u) (by linarith [le_max_right T0' 0])).scomp u
        ((hasDerivAt_id u).const_add T0).hasDerivWithinAt (s := Ici u)
        (fun v hv => mem_Ici.2 (by linarith [mem_Ici.1 hv, le_max_right T0' 0]))
      simp only [one_smul] at h1
      rw [hfteq _ (hT0 (T0 + u) (by linarith)).1.norm_le]
      exact h1
    have := ode_unique_right hft (a := 0) (b := t) (x := Z) (y := fun u => x (T0 + u))
      (fun u _ => (hZd u).continuousAt.continuousWithinAt) (fun u _ => (hZd u).hasDerivWithinAt)
      (hxcont.comp (continuous_const.add continuous_id).continuousOn
        (fun v (hv : v ∈ Icc 0 t) => mem_Ici.2 (by linarith [hv.1, le_max_right T0' 0])))
      (fun u hu => hsd u hu.1) (by simp [hZ0])
    exact this (right_mem_Icc.2 ht)
  have hZlim : Tendsto Z atTop (𝓝 c) :=
    (hxlim.comp (tendsto_atTop_add_const_left _ T0 tendsto_id)).congr'
      (eventually_atTop.2 ⟨0, fun t ht => (hZx t ht).symm⟩)
  -- Step 5: the set of good starting times and the backward continuation
  set good : ℝ → Prop := fun s => ∀ t, s ≤ t → InRegion (Z t) ∧ 0 < vf r (Z t) 2
  have hgood0 : good 0 := fun t ht => by
    rw [hZx t ht]; exact ⟨(hT0 _ (by linarith)).1, (hT0 _ (by linarith)).2.2⟩
  have hgood_sol : ∀ s, good s → Prob1Sol r (Z s 2) (fun u => Z (s + u) 0)
      (fun u => Z (s + u) 1) (fun u => Z (s + u) 2) ∧
      ∀ u, 0 ≤ u → 0 < Fp r (Z (s + u) 0) (Z (s + u) 1) (Z (s + u) 2) := fun s hs =>
    prob1Sol_of_vec (fun t ht => hZvf t (hs t ht).1.norm_le) (fun t ht => (hs t ht).1)
      (fun t ht => (hs t ht).2)
  have hgood_signs : ∀ s, good s → ∀ t, s ≤ t → 0 < vf r (Z t) 0 ∧ vf r (Z t) 1 < 0 := by
    intro s hs t ht
    obtain ⟨hsol, hpd⟩ := hgood_sol s hs
    obtain ⟨h1, h0⟩ := lem_e_over_time hr hcrit he1s hps0 hps1 C hsol hpd
    have k1 := h1 (t - s) (by linarith)
    have k0 := h0 (t - s) (by linarith)
    simp only [add_sub_cancel] at k1 k0
    exact ⟨k1, k0⟩
  have hreach : ∃ s, good s ∧ Z s 2 ≤ ph := by
    by_contra hnot
    push Not at hnot
    set G := {s : ℝ | s ≤ 0 ∧ good s}
    have hGne : G.Nonempty := ⟨0, le_rfl, hgood0⟩
    by_cases hbdd : BddBelow G
    · -- the infimum of the good times is a good time, and so is a slightly earlier time
      set ts := sInf G
      have hts0 : ts ≤ 0 := csInf_le hbdd ⟨le_rfl, hgood0⟩
      have hafter : ∀ t, ts < t → InRegion (Z t) ∧ 0 < vf r (Z t) 2 ∧ 0 < vf r (Z t) 0 ∧
          vf r (Z t) 1 < 0 := by
        intro t ht
        obtain ⟨s', hs'G, hs't⟩ := exists_lt_of_csInf_lt hGne ht
        exact ⟨(hs'G.2 t hs't.le).1, (hs'G.2 t hs't.le).2,
          (hgood_signs s' hs'G.2 t hs't.le).1, (hgood_signs s' hs'G.2 t hs't.le).2⟩
      have hnorm : ‖Z ts‖ ≤ 1 := by
        have hcw : ContinuousWithinAt Z (Ioi ts) ts := (hZd ts).continuousAt.continuousWithinAt
        exact le_of_tendsto ((continuous_norm.tendsto _).comp hcw)
          (eventually_nhdsWithin_of_forall fun t (ht : t ∈ Ioi ts) => (hafter t ht).1.norm_le)
      have hZd' : ∀ u, 0 ≤ u → ∀ i, HasDerivAt (fun v => Z (ts + v) i) (vf r (Z (ts + u)) i) u := by
        intro u hu i
        have hn : ‖Z (ts + u)‖ ≤ 1 := by
          rcases hu.lt_or_eq with h | h
          · exact (hafter (ts + u) (by linarith)).1.norm_le
          · rw [← h, add_zero]; exact hnorm
        have := (hZvf _ hn).scomp u ((hasDerivAt_id u).const_add ts)
        simp only [one_smul] at this
        exact hasDerivAt_pi.1 this i
      have hlimc : ∀ i, Tendsto (fun u => Z (ts + u) i) atTop (𝓝 (c i)) := fun i =>
        (tendsto_pi_nhds.1 hZlim i).comp (tendsto_atTop_add_const_left _ ts tendsto_id)
      obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, cFp⟩ := lem_constraints (e1 := fun u => Z (ts + u) 0)
        (e0 := fun u => Z (ts + u) 1) (p := fun u => Z (ts + u) 2) hr hcrit he1s hps1
        (fun t ht => (hZd' t ht 0).hasDerivWithinAt) (fun t ht => (hZd' t ht 1).hasDerivWithinAt)
        (fun t ht => (hZd' t ht 2).hasDerivWithinAt)
        (fun t ht => (hafter (ts + t) (by linarith)).1) (hlimc 0) (hlimc 1) (hlimc 2)
        (fun t ht => (hafter (ts + t) (by linarith)).2.2.1)
        (fun t ht => (hafter (ts + t) (by linarith)).2.2.2)
        (fun t ht => (hafter (ts + t) (by linarith)).2.1)
      simp only [add_zero] at c1 c2 c3 c4 c5 c6 cFp
      have hgts : good ts := by
        intro t ht
        rcases ht.lt_or_eq with h | h
        · exact ⟨(hafter t h).1, (hafter t h).2.1⟩
        · rw [← h]; exact ⟨⟨c1, c2, c3, c4, c5, c6⟩, cFp⟩
      have hph_ts : ph < Z ts 2 := hnot ts hgts
      -- by continuity, the strict conditions hold on a neighbourhood of `ts`
      have hcZ : ContinuousAt Z ts := (hZd ts).continuousAt
      have hci : ∀ i, ContinuousAt (fun t => Z t i) ts := fun i =>
        (continuous_apply i).continuousAt.comp hcZ
      have hcF : ContinuousAt (fun t => vf r (Z t) 2) ts :=
        ((continuous_apply 2).comp (vf_contDiff r).continuous).continuousAt.comp hcZ
      have hnear : ∀ᶠ t in 𝓝 ts, 0 < Z t 0 ∧ Z t 0 < 1 ∧ 0 < Z t 1 ∧ Z t 1 < 1 - Z t 0 ∧
          ph < Z t 2 ∧ Z t 2 < 1 ∧ 0 < vf r (Z t) 2 := by
        filter_upwards [continuousAt_const.eventually_lt (hci 0) c1,
          (hci 0).eventually_lt continuousAt_const c2,
          continuousAt_const.eventually_lt (hci 1) c3,
          (hci 1).eventually_lt (continuousAt_const.sub (hci 0)) c4,
          continuousAt_const.eventually_lt (hci 2) hph_ts,
          (hci 2).eventually_lt continuousAt_const c6,
          continuousAt_const.eventually_lt hcF cFp] with t h1 h2 h3 h4 h5 h6 h7
        exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnear
      have hgood1 : good (ts - ε / 2) := by
        intro t ht
        by_cases htt : t < ts + ε
        · have hd : dist t ts < ε := by
            rw [Real.dist_eq, abs_lt]; constructor <;> linarith
          obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hball hd
          exact ⟨⟨h1, h2, h3, h4, by linarith, h6⟩, h7⟩
        · push Not at htt
          exact ⟨(hafter t (by linarith)).1, (hafter t (by linarith)).2.1⟩
      have := csInf_le hbdd (⟨by linarith, hgood1⟩ : ts - ε / 2 ∈ G)
      linarith
    · -- no lower bound: the trajectory satisfies everything on all of `ℝ`
      have hall : ∀ t, InRegion (Z t) ∧ 0 < vf r (Z t) 2 ∧ 0 < vf r (Z t) 0 ∧
          vf r (Z t) 1 < 0 ∧ ph < Z t 2 := by
        intro t
        obtain ⟨s, hsG, hst⟩ := not_bddBelow_iff.1 hbdd t
        refine ⟨(hsG.2 t hst.le).1, (hsG.2 t hst.le).2, (hgood_signs s hsG.2 t hst.le).1,
          (hgood_signs s hsG.2 t hst.le).2, hnot t (fun u hu => hsG.2 u (by linarith))⟩
      have hd : ∀ t i, HasDerivAt (fun v => Z v i) (vf r (Z t) i) t := fun t i =>
        hasDerivAt_pi.1 (hZvf t (hall t).1.norm_le) i
      have hm0 : Monotone (fun t => Z t 0) :=
        (strictMono_of_hasDerivAt_pos (fun t => hd t 0) (fun t => (hall t).2.2.1)).monotone
      have hm1 : Antitone (fun t => Z t 1) :=
        (strictAnti_of_hasDerivAt_neg (fun t => hd t 1) (fun t => (hall t).2.2.2.1)).antitone
      have hm2 : Monotone (fun t => Z t 2) :=
        (strictMono_of_hasDerivAt_pos (fun t => hd t 2) (fun t => (hall t).2.1)).monotone
      have hb0 : BddBelow (range fun t => Z t 0) :=
        ⟨0, by rintro _ ⟨t, rfl⟩; exact (hall t).1.1.le⟩
      have hb1 : BddAbove (range fun t => Z t 1) :=
        ⟨1, by rintro _ ⟨t, rfl⟩; exact le_trans (hall t).1.2.2.2.1.le (by linarith [(hall t).1.1])⟩
      have hb2 : BddBelow (range fun t => Z t 2) :=
        ⟨ph, by rintro _ ⟨t, rfl⟩; exact (hall t).2.2.2.2.le⟩
      set L0 := ⨅ t, Z t 0
      set L1 := ⨆ t, Z t 1
      set L2 := ⨅ t, Z t 2
      have t0 : Tendsto (fun t => Z t 0) atBot (𝓝 L0) := tendsto_atBot_ciInf hm0 hb0
      have t1 : Tendsto (fun t => Z t 1) atBot (𝓝 L1) := tendsto_atBot_ciSup hm1 hb1
      have t2 : Tendsto (fun t => Z t 2) atBot (𝓝 L2) := tendsto_atBot_ciInf hm2 hb2
      have hZL : Tendsto Z atBot (𝓝 (vec3 L0 L1 L2)) := by
        refine tendsto_pi_nhds.2 fun i => ?_
        fin_cases i
        · exact t0
        · exact t1
        · exact t2
      have hvfL : ∀ i, vf r (vec3 L0 L1 L2) i = 0 := fun i =>
        eq_zero_of_tendsto_atBot (z := fun t => Z t i) (z' := fun t => vf r (Z t) i) (T := 0)
          (fun t _ => hd t i) (tendsto_pi_nhds.1 hZL i)
          (((continuous_apply i).comp (vf_contDiff r).continuous).continuousAt.tendsto.comp hZL)
      have hcL : IsCritical r L0 L1 L2 := ⟨hvfL 0, hvfL 1, hvfL 2⟩
      have hL0 : 0 ≤ L0 := le_ciInf fun t => (hall t).1.1.le
      have hL2 : ph ≤ L2 := le_ciInf fun t => (hall t).2.2.2.2.le
      have hL2' : L2 ≤ Z 0 2 := ciInf_le hb2 0
      have hZ02 : Z 0 2 < ps := by rw [hZx 0 le_rfl, add_zero]; exact (hT0 T0 le_rfl).2.1
      have hL0pos : 0 < L0 := by
        rcases hL0.lt_or_eq with h | h
        · exact h
        · exfalso
          have := hcL.1
          simp only [F1, ← h] at this
          linarith
      obtain ⟨-, -, hpe⟩ := critical_unique hr hcL hL0pos (by linarith) (by linarith) hcrit he1s
        hps0 hps1
      linarith
  -- Step 6: the belief reaches `p̂` at a good time
  obtain ⟨s, hs, hsph⟩ := hreach
  obtain ⟨T2, hT2⟩ := eventually_atTop.1 ((tendsto_pi_nhds.1 hZlim 2).eventually (lt_mem_nhds hph))
  set T3 := max T2 s
  have hcZ2 : ContinuousOn (fun t => Z t 2) (Icc s T3) := fun t _ =>
    ((continuous_apply 2).continuousAt.comp (hZd t).continuousAt).continuousWithinAt
  obtain ⟨s0, hs0, hs0eq⟩ := intermediate_value_Icc (le_max_right T2 s) hcZ2
    ⟨hsph, (hT2 T3 (le_max_left _ _)).le⟩
  have hgood_s0 : good s0 := fun t ht => hs t (le_trans hs0.1 ht)
  obtain ⟨hsol, hpd⟩ := hgood_sol s0 hgood_s0
  simp only at hs0eq
  rw [hs0eq] at hsol
  exact ⟨_, _, _, hsol, hpd⟩

end Exists

/-! ## Propositions 2 and 3 -/

/-- **Proposition 2 (`prop:uniqeq`), conditional on the stable-manifold theorem.** For every prior
`p̂ ∈ [0, p_*)`, where `(e¹_*, e⁰_*, p_*)` is the critical point of Lemma D.1 `lem:uniqueSSpp`,
Problem 1 `prob:ODEsyme` has a solution, and any two solutions coincide on `[0, ∞)`. The game
starts at `p̂ = 0` (`prop_uniqeq_zero`). The only input is `hSM`, proved in `SMProof.lean`. -/
theorem prop_uniqeq (hSM : OneDimStableManifoldStatement) (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < ps) :
    ∃ e1 e0 p : ℝ → ℝ, Prob1Sol r ph e1 e0 p ∧
      ∀ e1' e0' p' : ℝ → ℝ, Prob1Sol r ph e1' e0' p' →
        ∀ t, 0 ≤ t → e1' t = e1 t ∧ e0' t = e0 t ∧ p' t = p t := by
  obtain ⟨C⟩ := symSM_of_statement hSM hr hcrit he1s hps0 hps1
  obtain ⟨e1, e0, p, h, -⟩ := prob1_exists hr hcrit he1s hps0 hps1 C hph0 hph
  exact ⟨e1, e0, p, h, fun e1' e0' p' h' =>
    prob1_unique hr hcrit he1s hps0 hps1 C hph h' h⟩

/-- **Proposition 2 (`prop:uniqeq`) for the game** (prior `p̂ = 0`), conditional on the
stable-manifold theorem (proved; `Unconditional.prop_uniqeq_zero` drops it): Problem 1
`prob:ODEsyme` with `p₀ = 0` has a unique solution. -/
theorem prop_uniqeq_zero (hSM : OneDimStableManifoldStatement) (hr : 0 < r) :
    ∃ e1 e0 p : ℝ → ℝ, Prob1Sol r 0 e1 e0 p ∧
      ∀ e1' e0' p' : ℝ → ℝ, Prob1Sol r 0 e1' e0' p' →
        ∀ t, 0 ≤ t → e1' t = e1 t ∧ e0' t = e0 t ∧ p' t = p t := by
  obtain ⟨e1s, e0s, ps, hcrit, he1s, -, -, -, hps, hps1⟩ := critical_exists hr
  exact prop_uniqeq hSM hr hcrit he1s hps.le hps1 le_rfl hps

/-- **Proposition 3 (`prop:eincdec`), conditional on the stable-manifold theorem** (proved;
`Unconditional.prop_eincdec` drops it). Along the
solution of Problem 1 `prob:ODEsyme` with prior `p̂ ∈ [0, p_*)` (in the game, `p̂ = 0`): the belief
increases
strictly and converges to `p_* < 1`; `e⁰` decreases strictly; `e¹` increases strictly; and
`e⁰_t < e¹_t` (the effort jumps up at the first breakthrough). In derivative form, `ṗ > 0`,
`ė¹ > 0`, `ė⁰ < 0` for all `t ≥ 0`.

As in the paper, `ṗ > 0` comes from the construction in Proposition 2 `prop:uniqeq`
(`prob1_exists`) together with uniqueness, and Lemma D.5 `lem:e over time` then applies. -/
theorem prop_eincdec (hSM : OneDimStableManifoldStatement) (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < ps) {e1 e0 p : ℝ → ℝ} (h : Prob1Sol r ph e1 e0 p) :
    StrictMonoOn p (Ici 0) ∧ Tendsto p atTop (𝓝 ps) ∧ ps < 1 ∧
      StrictAntiOn e0 (Ici 0) ∧ StrictMonoOn e1 (Ici 0) ∧ (∀ t, 0 ≤ t → e0 t < e1 t) ∧
      ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t) ∧ 0 < F1 r (e1 t) (e0 t) (p t) ∧
        F0 r (e1 t) (e0 t) (p t) < 0 := by
  obtain ⟨C⟩ := symSM_of_statement hSM hr hcrit he1s hps0 hps1
  obtain ⟨f1, f0, q, hq, hqd⟩ := prob1_exists hr hcrit he1s hps0 hps1 C hph0 hph
  have heq := prob1_unique hr hcrit he1s hps0 hps1 C hph h hq
  have hpd : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t) := fun t ht => by
    obtain ⟨a, b, c⟩ := heq t ht; rw [a, b, c]; exact hqd t ht
  obtain ⟨hd1, hd0⟩ := lem_e_over_time hr hcrit he1s hps0 hps1 C h hpd
  obtain ⟨-, -, hplim, -⟩ := lem_SalltoSS hr h hcrit he1s hps0 hps1
  have hsmono : ∀ (f F : ℝ → ℝ), ContinuousOn f (Ici 0) → (∀ t, 0 < t → HasDerivAt f (F t) t) →
      (∀ t, 0 ≤ t → 0 < F t) → StrictMonoOn f (Ici 0) := fun f F hc hd hF =>
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hc
      (fun t ht => by rw [interior_Ici] at ht; exact (hd t ht).hasDerivWithinAt)
      (fun t ht => by rw [interior_Ici] at ht; exact hF t (le_of_lt ht))
  refine ⟨hsmono p _ h.cont_p (fun t ht => h.hasDerivAt_p ht) hpd, hplim, hps1, ?_,
    hsmono e1 _ h.cont_e1 (fun t ht => h.hasDerivAt_e1 ht) hd1, fun t ht => ?_,
    fun t ht => ⟨hpd t ht, hd1 t ht, hd0 t ht⟩⟩
  · exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) h.cont_e0
      (fun t ht => by rw [interior_Ici] at ht; exact (h.hasDerivAt_e0 ht).hasDerivWithinAt)
      (fun t ht => by rw [interior_Ici] at ht; exact hd0 t (le_of_lt ht))
  · -- `0 > ė⁰ = ½(e⁰)² − ½(e¹)² + (r + p e¹)e⁰ > ½(e⁰)² − ½(e¹)²`
    have h0 := hd0 t ht
    obtain ⟨c1, -, c0, -, cp, -⟩ := h.cons t ht
    simp only [F0] at h0
    nlinarith [mul_pos (by nlinarith : 0 < r + p t * e1 t) c0]

/-! ## Lemmas D.5, D.6 and SD.7 with the stable-manifold theorem as hypothesis -/

/-- **Lemma D.5 (`lem:e over time`)**, with `hSM` as hypothesis: along a solution of Problem 1
`prob:ODEsyme` with `ṗ > 0` for all `t ≥ 0`, `ė¹ > 0` and `ė⁰ < 0` for all `t ≥ 0`. -/
theorem lem_e_over_time_of_SM (hSM : OneDimStableManifoldStatement) (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    {ph : ℝ} {e1 e0 p : ℝ → ℝ} (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    (∀ t, 0 ≤ t → 0 < F1 r (e1 t) (e0 t) (p t)) ∧ (∀ t, 0 ≤ t → F0 r (e1 t) (e0 t) (p t) < 0) :=
  let ⟨C⟩ := symSM_of_statement hSM hr hcrit he1s hps0 hps1
  lem_e_over_time hr hcrit he1s hps0 hps1 C h hpdot

/-- **Lemma SD.7 (`lem:e0e1slope`)**, with `hSM` as hypothesis: along a solution of Problem 1
`prob:ODEsyme` with `ṗ > 0` for all `t ≥ 0`, (i) `ė⁰ < 0` for `t ≥ 0` and (ii) `ė¹ < e⁰_* ṗ` for
`t > 0`. -/
theorem lem_e0e1slope_of_SM (hSM : OneDimStableManifoldStatement) (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    {ph : ℝ} {e1 e0 p : ℝ → ℝ} (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    (∀ t, 0 ≤ t → F0 r (e1 t) (e0 t) (p t) < 0) ∧
      (∀ t, 0 < t → F1 r (e1 t) (e0 t) (p t) < e0s * Fp r (e1 t) (e0 t) (p t)) :=
  let ⟨C⟩ := symSM_of_statement hSM hr hcrit he1s hps0 hps1
  lem_e0e1slope hr hcrit he1s hps0 hps1 C h hpdot

/-- **Lemma D.6 (`lem:constraints`)**, with `hSM` as hypothesis and without the inputs that
`lem_constraints` takes. Let `(e¹, e⁰, p)` solve (32)–(34) on `[0, ∞)` and satisfy the constraints
and the Markov property for `t > 0`, with `p₀ < p_*`. Then the constraints and `ṗ₀ > 0` hold at
`t = 0`.

The hypothesis `p₀ < p_*` is needed: the constant path at the critical point solves Problem 1
`prob:ODEsyme` with prior `p_*` (its constraints hold by `IsCritical.e0_lt_one_sub`), but `ṗ₀ = 0`.
The paper's statement takes `ṗ > 0` for `t > 0` as a hypothesis; here it is derived from Proposition
2 `prop:uniqeq` (existence with `ṗ > 0`, and uniqueness) applied from every time `s > 0`. -/
theorem lem_constraints_of_SM (hSM : OneDimStableManifoldStatement) (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    {e1 e0 p : ℝ → ℝ}
    (hd1 : ∀ t, 0 ≤ t → HasDerivWithinAt e1 (F1 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hd0 : ∀ t, 0 ≤ t → HasDerivWithinAt e0 (F0 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hdp : ∀ t, 0 ≤ t → HasDerivWithinAt p (Fp r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hc : ∀ t, 0 < t → 0 < e1 t ∧ e1 t < 1 ∧ 0 < e0 t ∧ e0 t < 1 - e1 t ∧ 0 ≤ p t ∧ p t < 1)
    (hmk : ∃ E1 E0 : ℝ → ℝ, ∀ t, 0 < t → e1 t = E1 (p t) ∧ e0 t = E0 (p t))
    (hp0 : p 0 < ps) :
    (0 < e1 0 ∧ e1 0 < 1 ∧ 0 < e0 0 ∧ e0 0 < 1 - e1 0 ∧ 0 ≤ p 0 ∧ p 0 < 1) ∧
      0 < Fp r (e1 0) (e0 0) (p 0) := by
  obtain ⟨C⟩ := symSM_of_statement hSM hr hcrit he1s hps0 hps1
  obtain ⟨E1, E0, hE⟩ := hmk
  -- the trajectory from any `s > 0` solves Problem 1 `prob:ODEsyme`
  have key : ∀ (f : ℝ → ℝ) (F : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivWithinAt f (F t) (Ici 0) t) →
      ∀ s, 0 ≤ s → ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => f (u + s)) (F (t + s)) (Ici 0) t := by
    intro f F hf s hs t ht
    have h1 := hf (t + s) (by linarith)
    have hmap : MapsTo (fun u => u + s) (Ici 0) (Ici 0) := fun u hu => by
      simp only [mem_Ici] at hu ⊢; linarith
    have := h1.comp t ((hasDerivAt_id t).add_const s).hasDerivWithinAt hmap
    simpa [Function.comp_def] using this
  have hshift : ∀ s, 0 < s → Prob1Sol r (p s) (fun u => e1 (u + s)) (fun u => e0 (u + s))
      (fun u => p (u + s)) := fun s hs =>
    ⟨key e1 _ hd1 s hs.le, key e0 _ hd0 s hs.le, key p _ hdp s hs.le, by simp,
      fun t ht => hc _ (by linarith), ⟨E1, E0, fun t ht => hE _ (by linarith)⟩⟩
  -- from a time `s > 0` with `p_s < p_*` on: `ṗ > 0`, `ė¹ > 0`, `ė⁰ < 0`
  have hgood : ∀ s, 0 < s → p s < ps → ∀ t, s ≤ t → 0 < Fp r (e1 t) (e0 t) (p t) ∧
      0 < F1 r (e1 t) (e0 t) (p t) ∧ F0 r (e1 t) (e0 t) (p t) < 0 := by
    intro s hs hpss t ht
    have hsol := hshift s hs
    obtain ⟨f1, f0, q, hq, hqd⟩ :=
      prob1_exists hr hcrit he1s hps0 hps1 C (hc s hs).2.2.2.2.1 hpss
    have heq := prob1_unique hr hcrit he1s hps0 hps1 C hpss hsol hq
    have hpd : ∀ u, 0 ≤ u → 0 < Fp r (e1 (u + s)) (e0 (u + s)) (p (u + s)) := fun u hu => by
      obtain ⟨a, b, c⟩ := heq u hu
      rw [a, b, c]; exact hqd u hu
    obtain ⟨h1, h0⟩ := lem_e_over_time hr hcrit he1s hps0 hps1 C hsol hpd
    have k := hpd (t - s) (by linarith)
    have k1 := h1 (t - s) (by linarith)
    have k0 := h0 (t - s) (by linarith)
    simp only [sub_add_cancel] at k k1 k0
    exact ⟨k, k1, k0⟩
  have hsmall : ∀ t, 0 < t → ∃ s, 0 < s ∧ s ≤ t ∧ p s < ps := by
    intro t ht
    have hcw : ContinuousWithinAt p (Ioi 0) 0 :=
      (hdp 0 le_rfl).continuousWithinAt.mono Ioi_subset_Ici_self
    obtain ⟨s, hs1, hs2⟩ := ((hcw.eventually (gt_mem_nhds hp0)).and (Ioc_mem_nhdsGT ht)).exists
    exact ⟨s, hs2.1, hs2.2, hs1⟩
  obtain ⟨s1, hs1, -, hps1'⟩ := hsmall 1 one_pos
  obtain ⟨l1, l0, lp, -⟩ := lem_SalltoSS hr (hshift s1 hs1) hcrit he1s hps0 hps1
  have unshift : ∀ (f : ℝ → ℝ) (L : ℝ), Tendsto (fun u => f (u + s1)) atTop (𝓝 L) →
      Tendsto f atTop (𝓝 L) := fun f L hf => by
    have := hf.comp (tendsto_atTop_add_const_right atTop (-s1) tendsto_id)
    simpa [Function.comp_def] using this
  refine lem_constraints hr hcrit he1s hps1 hd1 hd0 hdp hc (unshift e1 _ l1) (unshift e0 _ l0)
    (unshift p _ lp) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · obtain ⟨s, hs, hst, hps'⟩ := hsmall t ht; exact (hgood s hs hps' t hst).2.1
  · obtain ⟨s, hs, hst, hps'⟩ := hsmall t ht; exact (hgood s hs hps' t hst).2.2
  · obtain ⟨s, hs, hst, hps'⟩ := hsmall t ht; exact (hgood s hs hps' t hst).1

end RevealingRR.Symmetric

end
