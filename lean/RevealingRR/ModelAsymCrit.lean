import RevealingRR.ModelInterface
import RevealingRR.SMProof

/-!
# Uniqueness of the asymmetric solution at the critical prior (P10.3)

Flag D‑POST. Statement `Model.AsymCritUniqueStatement` of `ModelInterface.lean`: every solution of
Problem S1 `prob:ODE1pe` (`Asymmetric.IsProblemSol`) with prior `p̂ = p*_{BA}` is the constant
critical solution `MainTheorem.xA ρ p*_{BA}` (the critical point of Lemma E.1 `lem:uniqueSS1p`).

## The argument (method of `MainTheorem.prob1_at_crit`; plateau step of Lemma SE.2 `lem:convSS1p`)

The fields of `IsProblemSol ρ p̂ x`: `sol` (`x` solves `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` on
`[0, ∞)` with right derivatives), `init` (`p_0 = p̂`), `adm` (the constraints at all `t ≥ 0`),
`markov` (the efforts are functions `E^{1,A}, E^{1,B}, E^{0,B}` of the current belief).

1. **The belief is monotone.** By `markov` the right derivative of `p` is `Φ(p_t)`, so `p` is
   monotone or antitone on `[0, ∞)` (`monotoneOn_or_antitoneOn_of_autonomous`).
2. **It converges to `p*_{BA}`.** Lemma SE.2 `lem:convSS1p` (`Asymmetric.lem_convSS1p`; through
   Lemma SE.10 `lem:alltoSS1p`, `lem_alltoSS1p`): every solution of Problem S1 `prob:ODE1pe`, for
   any prior, converges to the critical point. A monotone path starting at `p*_{BA}` and
   converging to `p*_{BA}` is constant.
3. **A belief plateau freezes the state.** With `p ≡ p*_{BA}`, `markov` makes all four coordinates
   constant, so the field vanishes at `x_0`; an admissible zero of the field is the critical point
   (`Admissible.isCrit`, uniqueness in Lemma E.1 `lem:uniqueSS1p`,
   `IsCrit.unique`): `IsProblemSol.eq_crit_of_plateau`.

So no eigen‑analysis of the frozen planar system `χ(e^{1,A}, p* e^{1,B})`, `χ(e^{1,B}, e^{1,A})`
is needed: the Markov requirement of Problem S1 `prob:ODE1pe` does the work, as in the plateau
step of Lemma SE.2 `lem:convSS1p`. The statement is proved **as written**, with no hypothesis
beyond `0 < ρ`.

**Premises.** `asymCritUnique` uses only `critA_spec` (Lemma E.1 `lem:uniqueSS1p`, no model input),
`lem_convSS1p` (Lemma SE.2 `lem:convSS1p`, via `lem_alltoSS1p` and Lemma SE.3 `lem:EAB`: no model
inputs, no stable‑manifold hypothesis) and `eq_crit_of_plateau`; `#print axioms`: `propext`,
`Classical.choice`, `Quot.sound`.

## What P10 can use

With the stable‑manifold theorem (`RevealingRR.oneDimStableManifoldStatement`, `SMProof.lean`) for
the priors `p̂ ≠ p*_{BA}` (Proposition 4 `prop:uniqeq1p`, H0: `solA_spec`, `solA_unique`):
* `solA_spec_all`, `solA_unique_all`, `xA_eq_solA`: `solA ρ p̂` solves Problem S1 and is its
  unique solution for **every** prior `p̂ ∈ [0, 1)`, critical prior included;
  `xA ρ p̂ = solA ρ p̂ 0`;
* `eq_xA_zero`: every solution `x` of Problem S1 with prior `p̂` has `x 0 = xA ρ p̂`;
* `eq_xA` (**Markov consistency**): every solution lies on the graph of `xA`:
  `x t = xA ρ (x t 3)` for all `t ≥ 0` (one strategy `τ = (E1A ρ, E1B ρ, E0B ρ)` for all priors);
* `asymMPBE_values`, `asymMPBE_values_zero` (given P6.1, `AsymNecessityStatement`): in every MPBE
  of the asymmetric game the values are `V1A ρ (p t)`, `V1B ρ (p t)`, `V0B ρ (p t)`; at `t = 0`
  they are `V1A ρ p̂`, `V1B ρ p̂`, `V0B ρ p̂` — the core of `PostValuesStatement` with no exception
  at `p̂ = p*_{BA}`.
-/

namespace RevealingRR.Model.AsymCrit

open Set Filter Topology
open RevealingRR.Asymmetric (IsProblemSol IsSolFrom IsCrit Admissible)
open RevealingRR.MainTheorem (critA critA_spec pStarA xA solA E1A E1B E0B V1A V1B V0B)

/-! ## The critical solution -/

/-- The critical state vector: `xA ρ p*_{BA}` is the critical point of Lemma E.1
`lem:uniqueSS1p`. -/
theorem xA_pStarA (ρ : ℝ) :
    xA ρ (pStarA ρ) = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] := by
  simp [xA]

/-- The critical point of Lemma E.1 `lem:uniqueSS1p` satisfies the constraints of Problem S1
`prob:ODE1pe` (`e^{0,B}_* < 1 − e^{1,B}_*` is the last claim of the proof of
Lemma E.1 `lem:uniqueSS1p`). -/
theorem admissible_crit {r a b c q : ℝ} (h : IsCrit r a b c q) : Admissible ![a, b, c, q] where
  e1A_pos := by simpa using h.e1A_pos
  e1A_lt := by simpa using h.e1A_lt
  e1B_pos := by simpa using h.e1B_pos
  e1B_lt := by simpa using h.e1B_lt
  e0B_pos := by simpa using h.e0B_pos
  e0B_lt := by simpa using h.e0B_lt_one_sub
  p_nonneg := by simpa using h.p_pos.le
  p_lt := by simpa using h.p_lt

/-- **Existence at the critical prior.** The constant critical path solves Problem S1
`prob:ODE1pe` with `p̂ = p*_{BA}` (Lemma E.1 `lem:uniqueSS1p`; constant Markov efforts). -/
theorem isProblemSol_crit {ρ : ℝ} (hρ : 0 < ρ) :
    IsProblemSol ρ (pStarA ρ) (fun _ => xA ρ (pStarA ρ)) := by
  have hc := critA_spec hρ
  rw [xA_pStarA]
  exact ⟨Asymmetric.isSolFrom_const (Asymmetric.field_crit hc) 0, by simp [pStarA],
    fun _ _ => admissible_crit hc,
    ⟨fun _ => (critA ρ).1, fun _ => (critA ρ).2.1, fun _ => (critA ρ).2.2.1,
      fun _ _ => by simp⟩⟩

/-! ## Uniqueness at the critical prior -/

/-- **The belief stays at `p*_{BA}`.** Along a solution of Problem S1 `prob:ODE1pe` from
`p̂ = p*_{BA}` the belief is monotone (Markov) and converges to `p*_{BA}` (Lemma SE.2
`lem:convSS1p`), hence constant. -/
theorem belief_const {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol ρ (pStarA ρ) x) : ∀ t, 0 ≤ t → x t 3 = pStarA ρ := by
  have hc := critA_spec hρ
  have hlim := (Asymmetric.lem_convSS1p hρ hc hx).1
  have hp : Tendsto (fun t => x t 3) atTop (𝓝 (pStarA ρ)) := by
    have := (tendsto_pi_nhds.1 hlim) 3
    simpa [pStarA] using this
  obtain ⟨Φ, hΦ⟩ := hx.autonomous
  have hmono := RevealingRR.monotoneOn_or_antitoneOn_of_autonomous (hx.sol.coord_cont 3) hΦ
  intro t ht
  rcases hmono with hm | hm
  · have h1 : pStarA ρ ≤ x t 3 := by
      rw [← hx.init]; exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 : x t 3 ≤ pStarA ρ := ge_of_tendsto hp (eventually_atTop.2 ⟨t, fun s hs =>
      hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)
    linarith
  · have h1 : x t 3 ≤ pStarA ρ := by
      rw [← hx.init]; exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    have h2 : pStarA ρ ≤ x t 3 := le_of_tendsto hp (eventually_atTop.2 ⟨t, fun s hs =>
      hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)
    linarith

/-- **Uniqueness at the critical prior** (P10.3). Every solution of Problem S1
`prob:ODE1pe` with `p̂ = p*_{BA}` is the constant critical solution: the belief is constant
(`belief_const`), and a belief plateau freezes the Markov state at the critical point of Lemma E.1
`lem:uniqueSS1p` (`IsProblemSol.eq_crit_of_plateau`). -/
theorem eq_crit {ρ : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol ρ (pStarA ρ) x) : ∀ t, 0 ≤ t → x t = xA ρ (pStarA ρ) := by
  have hb := belief_const hρ hx
  have hpl : ∀ u ∈ Icc (0 : ℝ) 1, x u 3 = x 0 3 := fun u hu =>
    (hb u hu.1).trans (hb 0 le_rfl).symm
  rw [xA_pStarA]
  exact hx.eq_crit_of_plateau hρ (critA_spec hρ) le_rfl zero_lt_one hpl

end RevealingRR.Model.AsymCrit

namespace RevealingRR.Model

/-- **P10.3 `AsymCritUniqueStatement`**: every solution of Problem S1 `prob:ODE1pe`
with prior `p̂ = p*_{BA}` is the constant critical solution `xA ρ p*_{BA}` (Lemmas
E.1 `lem:uniqueSS1p` and SE.2 `lem:convSS1p`; the analogue of `MainTheorem.prob1_at_crit`).
Proved as stated, without the stable‑manifold theorem. -/
theorem asymCritUnique : AsymCritUniqueStatement :=
  fun _ _ hρ hx => AsymCrit.eq_crit hρ hx

end RevealingRR.Model

namespace RevealingRR.Model.AsymCrit

open Set Filter Topology
open RevealingRR.Asymmetric (IsProblemSol IsSolFrom IsCrit Admissible)
open RevealingRR.MainTheorem (critA critA_spec pStarA xA solA E1A E1B E0B V1A V1B V0B)

/-! ## Problem S1 `prob:ODE1pe` for every prior (Proposition 4 `prop:uniqeq1p`, H0 and the critical prior) -/

/-- `solA ρ p*_{BA}` solves Problem S1 `prob:ODE1pe` (a solution exists: `isProblemSol_crit`). -/
theorem solA_spec_crit {ρ : ℝ} (hρ : 0 < ρ) :
    IsProblemSol ρ (pStarA ρ) (solA ρ (pStarA ρ)) :=
  Classical.epsilon_spec (p := fun x : ℝ → Fin 4 → ℝ => IsProblemSol ρ (pStarA ρ) x)
    ⟨_, isProblemSol_crit hρ⟩

/-- **Problem S1 `prob:ODE1pe` is solvable for every prior** `p̂ ∈ [0, 1)` by `solA ρ p̂`: Proposition 4
(`prop:uniqeq1p`) below `p*_{BA}`, H0 above (both via the stable‑manifold theorem
`oneDimStableManifoldStatement`), the critical solution at `p*_{BA}`. -/
theorem solA_spec_all {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    IsProblemSol ρ ph (solA ρ ph) := by
  by_cases hne : ph = pStarA ρ
  · subst hne; exact solA_spec_crit hρ
  · exact MainTheorem.solA_spec oneDimStableManifoldStatement hρ hph0 hph1 hne

/-- **Uniqueness for every prior** `p̂ ∈ [0, 1)`: every solution of Problem S1 `prob:ODE1pe` is
`solA ρ p̂` (Proposition 4 `prop:uniqeq1p` / H0 via `solA_unique`; at `p*_{BA}` by `eq_crit`). -/
theorem solA_unique_all {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1)
    {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol ρ ph x) : EqOn x (solA ρ ph) (Ici 0) := by
  by_cases hne : ph = pStarA ρ
  · subst hne
    intro t ht
    rw [eq_crit hρ hx t ht, eq_crit hρ (solA_spec_crit hρ) t ht]
  · exact MainTheorem.solA_unique oneDimStableManifoldStatement hρ hph0 hph1 hne hx

/-- `xA ρ p̂` is the initial state of `solA ρ p̂` for every prior `p̂ ∈ [0, 1)` (by definition off
`p*_{BA}`; at `p*_{BA}` by `eq_crit`). -/
theorem xA_eq_solA {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    xA ρ ph = solA ρ ph 0 := by
  by_cases hne : ph = pStarA ρ
  · subst hne; exact (eq_crit hρ (solA_spec_crit hρ) 0 le_rfl).symm
  · simp [xA, hne]

/-- **The initial state is pinned by the prior**: every solution `x` of Problem S1 `prob:ODE1pe`
with prior `p̂` has `x 0 = xA ρ p̂` (Proposition 4 `prop:uniqeq1p`, H0, and `eq_crit` at `p*_{BA}`). The range
`p̂ ∈ [0, 1)` comes from the constraints. -/
theorem eq_xA_zero {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol ρ ph x) :
    x 0 = xA ρ ph := by
  have ha := hx.adm 0 le_rfl
  have hph0 : 0 ≤ ph := hx.init ▸ ha.p_nonneg
  have hph1 : ph < 1 := hx.init ▸ ha.p_lt
  rw [xA_eq_solA hρ hph0 hph1]
  exact solA_unique_all hρ hph0 hph1 hx (mem_Ici.2 le_rfl)

/-- A solution of Problem S1 `prob:ODE1pe` restarted at date `t₀ ≥ 0` is a solution with prior
`p_{t₀}` (same Markov efforts). -/
theorem problemSol_restart {r ph : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) : IsProblemSol r (x t₀ 3) (fun s => x (s + t₀)) := by
  obtain ⟨E1A', E1B', E0B', hE⟩ := hx.markov
  refine ⟨(hx.sol.shift t₀).mono (by linarith), by simp, fun s hs => hx.adm _ (by linarith),
    ⟨E1A', E1B', E0B', fun s hs => hE _ (by linarith)⟩⟩

/-- **Markov consistency.** Every solution of Problem S1 `prob:ODE1pe` lies on the
graph of `xA ρ`: `x t = xA ρ (x t 3)` for all `t ≥ 0`. Hence the efforts along any solution are
`E1A ρ (p_t)`, `E1B ρ (p_t)`, `E0B ρ (p_t)`: one Markov strategy serves every prior (D‑POST). -/
theorem eq_xA {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol ρ ph x) :
    ∀ t, 0 ≤ t → x t = xA ρ (x t 3) := by
  intro t ht
  simpa using eq_xA_zero hρ (problemSol_restart hx ht)

/-- Markov consistency for `solA`: `solA ρ p̂ t = xA ρ (solA ρ p̂ t 3)`. -/
theorem solA_eq_xA {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    ∀ t, 0 ≤ t → solA ρ ph t = xA ρ (solA ρ ph t 3) :=
  eq_xA hρ (solA_spec_all hρ hph0 hph1)

/-! ## Values in every MPBE of the asymmetric game (core of `PostValuesStatement`) -/

/-- **Values along every MPBE of the asymmetric game** (Section `sec:ass`, `a = v = 1`, `r = ρ`),
given P6.1 (`AsymNecessityStatement`): `v^{1,A}_t = V^{1,A}_A(p_t)`, `v^{1,B}_t = V^{1,B}_A(p_t)`,
`v^{0,B}_t = V^{0,B}_A(p_t)`, and the strategy coincides with `(E1A ρ, E1B ρ, E0B ρ)` along the
path (`eq_xA`; no exception at `p*_{BA}`). -/
theorem asymMPBE_values (hNec : AsymNecessityStatement) {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph)
    (hph1 : ph < 1) {τ : AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (h : IsAsymMPBE 1 1 ρ ph τ p v1A v1B v0B) :
    p 0 = ph ∧ ∀ t, 0 ≤ t →
      τ.E1A (p t) = E1A ρ (p t) ∧ τ.E1B (p t) = E1B ρ (p t) ∧ τ.E0B (p t) = E0B ρ (p t) ∧
      v1A t = V1A ρ (p t) ∧ v1B t = V1B ρ (p t) ∧ v0B t = V0B ρ (p t) := by
  obtain ⟨hsol, hv⟩ := hNec ρ ph τ p v1A v1B v0B hρ hph0 hph1 h
  refine ⟨by simpa [asymState] using hsol.init, fun t ht => ?_⟩
  have hx := eq_xA hρ hsol t ht
  have h3 : asymState τ p t 3 = p t := by simp [asymState]
  rw [h3] at hx
  have e0 : τ.E1A (p t) = E1A ρ (p t) := by
    have := congrFun hx 0; simpa [asymState, E1A] using this
  have e1 : τ.E1B (p t) = E1B ρ (p t) := by
    have := congrFun hx 1; simpa [asymState, E1B] using this
  have e2 : τ.E0B (p t) = E0B ρ (p t) := by
    have := congrFun hx 2; simpa [asymState, E0B] using this
  obtain ⟨w0, w1, w2⟩ := hv t ht
  refine ⟨e0, e1, e2, ?_, ?_, ?_⟩
  · rw [w0, e0]; rfl
  · rw [w1, e1]; rfl
  · rw [w2, e1, e2]; rfl

/-- **Subgame values at date `0`** (core of P10.1 `PostValuesStatement`, given P6.1): in every MPBE
of the asymmetric game with prior `p̂ ∈ [0, 1)`, `v^{1,A}_0 = V1A ρ p̂`, `v^{1,B}_0 = V1B ρ p̂`,
`v^{0,B}_0 = V0B ρ p̂`, the critical prior `p*_{BA}` included (`asymCritUnique`). -/
theorem asymMPBE_values_zero (hNec : AsymNecessityStatement) {ρ ph : ℝ} (hρ : 0 < ρ)
    (hph0 : 0 ≤ ph) (hph1 : ph < 1) {τ : AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (h : IsAsymMPBE 1 1 ρ ph τ p v1A v1B v0B) :
    v1A 0 = V1A ρ ph ∧ v1B 0 = V1B ρ ph ∧ v0B 0 = V0B ρ ph := by
  obtain ⟨hp0, hv⟩ := asymMPBE_values hNec hρ hph0 hph1 h
  obtain ⟨-, -, -, a, b, c⟩ := hv 0 le_rfl
  rw [hp0] at a b c
  exact ⟨a, b, c⟩

end RevealingRR.Model.AsymCrit
