import RevealingRR.Common
import RevealingRR.Belief
import RevealingRR.InstantRevelation

/-!
# Optional revelation (Section 7 `sec:optional`, Appendix F `apdx:optional`, Supplementary Appendix SF `SA:J`)

The law of motion of beliefs with revelation (equation (15) `eq:dotpt:mixed`) and Lemma 1
`lem:instantORnever`; Propositions 9 `prop:NRS` (first part), 10 `prop:NR`, 11 `prop:IR` and 12
`prop:charmix`; the algebra of Appendix F.4 `apdx:mixed` ("Mixed-strategy equilibria: optimal
effort and value functions").

## What is modelled, and what is taken as given

* **Continuation values are inputs.** The values of the game with one firm known to be successful
  (`V^{1,A}_A`, `V^{1,B}_A`, `V^{0,B}_A`, Section `sec:ass`) and of the symmetric
  private-information game (`V^1_S`, belief path `p^S_t`, critical belief `p*_S`, Section
  `sec:priv:unknown`) come from ODE problems that are not solved here. They enter as arbitrary
  functions or numbers, with the properties used stated as hypotheses.
* **Equilibrium at the HJB level.** As in Appendix F.4, equilibrium conditions are HJB relations
  (`HJBRel`: `−ẇ = max_{e ≥ 0} {…}`, the maximum attained at the chosen effort), the option to
  reveal (`v¹ ≥ V^{1,A}_A`), and indifference while mixing (`eq:mix:indifference`). Not
  formalized: the passage from the recursion `eq:max` to these relations (`Δt → 0`), and the
  one-shot-deviation principle behind "compare revealing now with not revealing"
  (`prop:NR`, `prop:IR`, the latter using stationarity: "withhold forever" is the only
  alternative to revealing at once).
* **Beliefs.** For equation (15) `eq:dotpt:mixed`, the posterior is *defined* from hazard-rate
  formulas, as in `Belief.lean`. Firm `j` makes its first breakthrough at rate `e0`, reveals it on arrival with
  probability `ĝ` (the main text's footnote), reveals a breakthrough it holds at rate `λ`, and
  patents from state 1 at rate `e1`. All paths are continuous. The rival's revelation hazard is
  then `g = (1 − p) e0 ĝ + p λ` (`revHazard_eq`). For `lem:instantORnever` and `prop:charmix` the
  belief path is abstract, with the right derivative of equation (15) under Markov strategies.
  Right derivatives are used because strategies are only right-continuous.
* **Numerical facts** enter as named hypotheses `N1`, `N2`, … (with `D(p) :=
  V^{1,A}_A(p) − V^1_S(p)`); each is proved in later modules (`Paper/INDEX.md`).
  - `N1` (`prop_NR_threshold`): `D(0) ≤ 0 ⇔ ρ ≤ ρ_N` (Lemma F.1 `nlem:singleCrossing`).
  - `N2` (`prop_NR_threshold`): if `D(0) ≤ 0` then `D ≤ 0` on `[0, p*_S)`; a consequence of
    N2(a), (b) (every zero of `D` is a transversal down-crossing).
  - `N2a` (`prop_charmix`): `D(p*_S) < 0` (Lemma F.1 `nlem:vpCritical`).
  - `N3` (`prop_IR_threshold`): at `e⁰_I`, `eq:revinstant` holds iff `ρ ≥ ρ_I`.
  - `N4` (`postponeR_pos_iff`, `prop_charmix`): `V̄(p) := V^{1,A}_A(p) + (1 − p)(V^{1,A}_A)'(p) <
    V^{1,B}_A(p)`, only at the beliefs `p_t`, `t ∈ [0, T)`, of the mixing phase
    (N4 on `[0, p*_BA] ∋ p_t` suffices).
  - N5, N6 do **not** enter as hypotheses. `prop_charmix` instead assumes two of
    Proposition 12's own conclusions, which the paper derives from N5 and N6, and which are
    proved in later modules: `hstop` (revelation stops in finite time; Lemma F.3 `nlem:mixing`
    (i); `D4ii.lean`) and `hdecr` (the hazard decreases; Lemma F.3 `nlem:mixing` (iii);
    `N6Wiring.lean`). `prop_charmix_core` shows what
    follows without `hdecr`.
  - The thresholds `ρ`, `ρ_N`, `ρ_I` are free reals here, not linked to `r`, `a`, `v`: the
    threshold theorems are substitutions, and the threshold facts are carried entirely by the
    hypotheses `N1`, `N3` (with `a = v = 1`, `ρ = r`).

## Main results

* `prop_NRS_part1` (Proposition 9 `prop:NRS`, first part): `V^{1,B}_A > v^{11}_C` from Lemma SE.3
  `lem:EAB`.
* `prop_NR`, `prop_NR_threshold` (Proposition 10 `prop:NR`): no-revelation equilibrium ⇔
  `V^{1,A}_A ≤ V^1_S` on `[0, p*_S)` (via `belief_image_eq`: the private-information belief sweeps `[0, p*_S)`);
  ⇔ `ρ ≤ ρ_N` under N1, N2. The equilibrium test itself is the definition `IsNoRevEq`.
* `prop_IR`, `prop_IR_threshold` (Proposition 11 `prop:IR`): instant-revelation equilibrium ⇔
  `eq:revinstant` at the root `e⁰_I` of `eq:e0bullet` (`InstantRevelation.lean`); the deviation
  value exists and is unique (`tildev_existsUnique`); ⇔ `ρ ≥ ρ_I` under N3.
* `lem_mixed` (equation (15) `eq:dotpt:mixed`), with `survR_hasDerivAt` identifying `g` as the
  revelation hazard.
* `RevealingRR.monotoneOn_of_autonomous` (`Common.lean`): a continuous path whose right
  derivative is `Φ(p_t)`, for an *arbitrary* `Φ`, and with `p_a ≤ p_t` for all `t ≥ a`, is
  non-decreasing. This is the rigorous form of "Markov ⇒ the belief is monotone".
* `lem_instantORnever` (Lemma 1 `lem:instantORnever`, finite-hazard part): `p` non-decreasing,
  `G(p_t) ≤ E0(p_t) − p_t E1(p_t)`, and `G(p_t) < E0(p_t)` unless the firms reveal with certainty
  at `t = 0`. With `MarkovBeliefPath.eq_zero_of_lip`, revealing with certainty at belief 0 forces
  `p ≡ 0` under a Lipschitz-type condition.
* `atom_wait_gt_reveal_tie`, `atom_wait_gt_reveal_preempt` (Lemma 1 `lem:instantORnever`,
  infinite-hazard case; see the remarks below).
* Appendix F.4: `revODE1_iff`, `revODE0_iff` (`eq:revODE1`, `eq:revODE0` with the first-order
  conditions); `postpone_benefit` (equation (S21) `eq:R` as a right derivative); `postponeR_pos_iff`
  (strategic substitutes under N4); `g_eq_thetaMix` (`eq:revODEthetamix` from indifference);
  `changeOfVariables` (the main text's ODE for `V⁰_M(p)`).
* `prop_charmix_core`, `prop_charmix` (Proposition 12 `prop:charmix`, logical reduction): from
  `MixedEqPath`, the analytic inputs, N2a and N4, and the assumed conclusions `hstop` (and `hdecr`): `T > 0`, (i) by
  continuity (Lemma F.2 `lem:postponeRcor` (i)), (iii), and the formula `eq:revODEthetamix` on
  `[0, T)`.

## Remarks on the proofs

1. *Infinite hazard (`lem:instantORnever`).* `g_t = ∞` means an atom: the rival, if
   successful, reveals at `t` with probability `α > 0`. If it does not, the belief drops to
   `p⁺ = p(1 − α)/(1 − pα)` (`postAtom`). This change is of the same order as the probability of
   revelation. Two versions:
   - *Tie rule* (the paper's argument): simultaneous revelation leads to complete information.
     Then waiting beats revealing by `pα (V^{1,B}_A(p⁺) − v^{11}_C) > 0`, using only `prop:NRS`
     (first part).
   - *Preemption rule:* a firm that reveals first preempts the atom. Then the claim needs a chord
     inequality, which follows from N4 together with concavity of `V^{1,A}_A`, an extra
     hypothesis.
2. *`p_T ≤ p*_S` (Lemma F.2 (i) `lem:postponeRcor`).* The paper argues that otherwise `p` would
   be decreasing after `T`; the private-information game above `p*_S` is not analysed in the
   paper. Here: `p` is non-decreasing and tends to `p*_S`, so `p_T ≤ p*_S`.
-/

namespace RevealingRR.Revelation

open Real Set Filter Topology RevealingRR.Belief

/-! ## The HJB relation and its first-order condition -/

section HJB

/-- The objective inside the HJB equations of the optional-revelation game (`eq:max` after
`Δt → 0`; Appendix F.4): a firm choosing effort `e` gets the up-value `U` at rate `e` at cost
`a e²/2`; two exogenous events with hazards `h₁, h₂` move it to values `J₁, J₂`; `w` is the
current value. -/
noncomputable def hjbObj (a r U J₁ h₁ J₂ h₂ w e : ℝ) : ℝ :=
  U * e - a / 2 * e ^ 2 + J₁ * h₁ + J₂ * h₂ - (r + e + h₁ + h₂) * w

/-- The HJB relation `−wd = max_{e ≥ 0} hjbObj(e)`, the maximum being attained at `e₀`.
With `wd = 0` this is the stationary equation used in the proof of `prop:IR`. -/
def HJBRel (a r U J₁ h₁ J₂ h₂ w wd e₀ : ℝ) : Prop :=
  0 ≤ e₀ ∧ -wd = hjbObj a r U J₁ h₁ J₂ h₂ w e₀ ∧ ∀ e, 0 ≤ e → hjbObj a r U J₁ h₁ J₂ h₂ w e ≤ -wd

variable {a r U J₁ h₁ J₂ h₂ w wd e₀ : ℝ}

/-- First-order condition: if `w < U`, the HJB relation holds iff `a e₀ = U − w` and
`−wd = (a/2) e₀² + J₁ h₁ + J₂ h₂ − (r + h₁ + h₂) w`. -/
theorem HJBRel_iff (ha : 0 < a) (hwU : w < U) :
    HJBRel a r U J₁ h₁ J₂ h₂ w wd e₀ ↔
      a * e₀ = U - w ∧ -wd = a / 2 * e₀ ^ 2 + J₁ * h₁ + J₂ * h₂ - (r + h₁ + h₂) * w := by
  unfold HJBRel hjbObj
  constructor
  · rintro ⟨h0, heq, hmax⟩
    set E := (U - w) / a with hEdef
    have hU : U = a * E + w := by rw [hEdef]; field_simp; ring
    have hm := hmax E (div_nonneg (by linarith) ha.le)
    have key : (U * E - a / 2 * E ^ 2 + J₁ * h₁ + J₂ * h₂ - (r + E + h₁ + h₂) * w) -
        (U * e₀ - a / 2 * e₀ ^ 2 + J₁ * h₁ + J₂ * h₂ - (r + e₀ + h₁ + h₂) * w) =
        a / 2 * (E - e₀) ^ 2 := by rw [hU]; ring
    have h3 : a * (E - e₀) ^ 2 ≤ 0 := by linarith
    have h4 : (E - e₀) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h3 ha) (sq_nonneg _)
    have h5 : E = e₀ := by have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h4; linarith
    have hfoc : a * e₀ = U - w := by rw [← h5, hU]; ring
    exact ⟨hfoc, by rw [heq]; linear_combination (-e₀) * hfoc⟩
  · rintro ⟨hfoc, heq⟩
    have he : e₀ = (U - w) / a := by field_simp; linarith
    refine ⟨by rw [he]; exact div_nonneg (by linarith) ha.le, ?_, fun e _ => ?_⟩
    · rw [heq]; linear_combination e₀ * hfoc
    · rw [heq]
      have : a * (e - e₀) ^ 2 ≥ 0 := mul_nonneg ha.le (sq_nonneg _)
      nlinarith

/-- If `U ≤ w`, the maximizer is `e₀ = 0`. -/
theorem HJBRel.eq_zero_of_le (h : HJBRel a r U J₁ h₁ J₂ h₂ w wd e₀) (ha : 0 < a) (hUw : U ≤ w) :
    e₀ = 0 := by
  obtain ⟨h0, heq, hmax⟩ := h
  have := hmax 0 le_rfl
  unfold hjbObj at heq this
  have h1 : a * e₀ ^ 2 ≤ 0 := by nlinarith [mul_nonneg h0 (sub_nonneg.2 hUw)]
  have h2 : e₀ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 ha) (sq_nonneg _)
  exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2

end HJB

/-! ## Never reveal second, no revelation, instant revelation -/

/-! ### Proposition `prop:NRS`: never reveal second (first part) -/

/-- **Proposition `prop:NRS`, first part** (the paper's proof via Lemma `lem:EAB`). Inputs:
`φ1B = φ^{1,B}` is strictly increasing on `[0, 1]` with `φ^{1,B}(1) = e^{11}_C` (Lemma `lem:EAB`);
the informed firm's effort obeys `E^{1,B}_A(p) ≤ φ^{1,B}(p̄)` for some `p̄ < 1` bounding all future
beliefs (Lemma `lem:EAB` (ii)); efforts and values are linked by `a e = v − V`
(`eq:ODE1p:efforts`, `eq:effort`). Then `V^{1,B}_A(p) > v^{11}_C`: a firm that withholds after the
rival's revelation gets strictly more than by revealing (complete information `(1,1)`). The second
part of `prop:NRS` (no other revelation strategy can be part of an equilibrium) is
`prop_NRS_part2` (`RevelationNRS.lean`). -/
theorem prop_NRS_part1 {a v e11 v11 pBar : ℝ} {φ1B E1B V1B : ℝ → ℝ} {S : Set ℝ} (ha : 0 < a)
    (hv11 : a * e11 = v - v11) (hφ1 : φ1B 1 = e11) (hφ : StrictMonoOn φ1B (Icc 0 1))
    (hpBar : pBar ∈ Ico (0 : ℝ) 1) (hEAB : ∀ p ∈ S, E1B p ≤ φ1B pBar)
    (hfoc : ∀ p, a * E1B p = v - V1B p) : ∀ p ∈ S, v11 < V1B p := by
  intro p hp
  have h1 : φ1B pBar < φ1B 1 := hφ ⟨hpBar.1, hpBar.2.le⟩ ⟨zero_le_one, le_rfl⟩ hpBar.2
  have h2 : a * E1B p < a * e11 := mul_lt_mul_of_pos_left (by linarith [hEAB p hp]) ha
  linarith [hfoc p]

/-! ### Proposition `prop:NR`: no revelation -/

/-- The belief path of the symmetric private-information equilibrium sweeps `[0, p*_S)`: if it is
continuous, non-decreasing, starts at `0`, stays below `p*_S` and converges to `p*_S`
(Proposition `prop:eincdec`), then `{p_t : t ≥ 0} = [0, p*_S)`. -/
theorem belief_image_eq {pS : ℝ → ℝ} {pStar : ℝ} (hc : ContinuousOn pS (Ici 0))
    (hmono : MonotoneOn pS (Ici 0)) (h0 : pS 0 = 0) (hlt : ∀ t, 0 ≤ t → pS t < pStar)
    (hlim : Tendsto pS atTop (𝓝 pStar)) : pS '' Ici 0 = Ico 0 pStar := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨h0 ▸ hmono (mem_Ici.2 le_rfl) ht ht, hlt t ht⟩
  · rintro ⟨hx0, hx1⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hx1))
    set T := max N 0
    have hT : x < pS T := hN T (le_max_left _ _)
    have hsub := intermediate_value_Icc (le_max_right N 0) (hc.mono Icc_subset_Ici_self)
    obtain ⟨t, ht, hpt⟩ := hsub ⟨by rw [h0]; exact hx0, hT.le⟩
    exact ⟨t, ht.1, hpt⟩

/-- **No-revelation equilibrium** (`prop:NR`). Both firms never reveal, so efforts, values and
beliefs are those of the symmetric private-information equilibrium (belief path `pS`, value
`V1S = V^1_S` of a successful firm; Section `sec:priv:unknown`). It is an equilibrium iff at no
date a successful firm gains by revealing, whose value is `V1A (pS t) = V^{1,A}_A(p_t)` by
`prop:NRS`. This date-by-date comparison is the paper's equilibrium test (proof of `prop:NR`),
taken here as the **definition**: the one-shot-deviation principle and
"no revelation ⇒ private-information play" are modelling inputs, not proved here (the game-level
formulation, with strategies and payoffs, is in `ModelInterface.lean` and `ModelMain.lean`). -/
def IsNoRevEq (pS V1S V1A : ℝ → ℝ) : Prop := ∀ t, 0 ≤ t → V1A (pS t) ≤ V1S (pS t)

/-- **Proposition `prop:NR`.** Given the properties of the private-information belief path from
`prop:eincdec`, a no-revelation equilibrium exists iff `V^{1,A}_A(p) ≤ V^1_S(p)` for all
`p ∈ [0, p*_S)`. (Uniqueness: the candidate is the unique private-information equilibrium of
`prop:uniqeq`, which enters through `pS`, `V1S`.) Note that `V^{1,A}_A(p)` is needed on all of
`[0, p*_S) ⊋ [0, p*_{BA})`, beyond the range covered by `prop:uniqeq1p`. -/
theorem prop_NR {pS V1S V1A : ℝ → ℝ} {pStar : ℝ} (hc : ContinuousOn pS (Ici 0))
    (hmono : MonotoneOn pS (Ici 0)) (h0 : pS 0 = 0) (hlt : ∀ t, 0 ≤ t → pS t < pStar)
    (hlim : Tendsto pS atTop (𝓝 pStar)) :
    IsNoRevEq pS V1S V1A ↔ ∀ p ∈ Ico 0 pStar, V1A p ≤ V1S p := by
  rw [← belief_image_eq hc hmono h0 hlt hlim]
  constructor
  · rintro h _ ⟨t, ht, rfl⟩; exact h t ht
  · intro h t ht; exact h _ ⟨t, ht, rfl⟩

/-- `prop:NR` with the threshold `ρ_N` (Proposition 10 and Lemma F.1 `nlem:singleCrossing`).
Numerical hypotheses, with `D(p) = V^{1,A}_A(p) − V^1_S(p)`:
* `N1` (Lemma F.1 `nlem:singleCrossing`): `D(0) ≤ 0 ⇔ ρ ≤ ρ_N`;
* `N2` (from N2(a), (b); Lemma F.1 `nlem:singleCrossing`): `D(0) ≤ 0 ⇒ D ≤ 0` on `[0, p*_S)`.
Then a no-revelation equilibrium exists iff `ρ ≤ ρ_N`. The theorem is a substitution: `ρ`, `ρ_N`
are free reals (in the paper `ρ = a r / v`, `= r` for `a = v = 1`), and the threshold fact is
carried entirely by `N1`. Both hypotheses hold for all `ρ > 0`: they are Lemma F.1
`nlem:singleCrossing`, proved in Lean as `Paper.lemma_F_1` (`Paper/INDEX.md`); `N2` is
vacuous for `ρ > ρ_N`, where `D(0) > 0` by `N1`. -/
theorem prop_NR_threshold {pS V1S V1A : ℝ → ℝ} {pStar ρ ρN : ℝ} (hc : ContinuousOn pS (Ici 0))
    (hmono : MonotoneOn pS (Ici 0)) (h0 : pS 0 = 0) (hlt : ∀ t, 0 ≤ t → pS t < pStar)
    (hlim : Tendsto pS atTop (𝓝 pStar))
    (N1 : V1A 0 ≤ V1S 0 ↔ ρ ≤ ρN)
    (N2 : V1A 0 ≤ V1S 0 → ∀ p ∈ Ico 0 pStar, V1A p ≤ V1S p) : IsNoRevEq pS V1S V1A ↔ ρ ≤ ρN := by
  rw [prop_NR hc hmono h0 hlt hlim, ← N1]
  have hp0 : (0 : ℝ) < pStar := h0 ▸ hlt 0 le_rfl
  exact ⟨fun h => h 0 ⟨le_rfl, hp0⟩, N2⟩

/-! ### Proposition `prop:IR`: instant revelation -/

/-- The right-hand side of `eq:revinstant`:
`(1/(2a)) (v − V^{1,A}_A(0))² + e · V^{1,B}_A(0) − (r + e) V^{1,A}_A(0)`. -/
noncomputable def revInstant (a v r V1A V1B e : ℝ) : ℝ :=
  1 / (2 * a) * (v - V1A) ^ 2 + e * V1B - (r + e) * V1A

/-- **Instant-revelation equilibrium** (`prop:IR`), at the level of the HJB equations. The inputs
`V1A = V^{1,A}_A(0)`, `V1B = V^{1,B}_A(0)`, `V0B = V^{0,B}_A(0)` are the continuation values of
the game with one firm known to be successful (Section `sec:ass`) at belief `0`; by `prop:NRS` the
game continues as that game after the first revelation.

* `hjb0`: before any revelation, a firm in state 0 earns the up-value `V1A` at rate `e` (it
  reveals its breakthrough at once), and at rate `e0` the rival reveals (value `V0B`); `e0` is the
  common effort and `v0` the value: `0 = max_{e ≥ 0} {V1A e − a e²/2 + V0B e0 − (r + e + e0) v0}`.
* `noDev`: a successful firm that withholds (forever) patents at rate `e` (value `v`) and at rate
  `e0` the rival reveals (value `V1B`; the rival believes the firm is in state 0). Any solution
  `w` of this HJB equation must not exceed `V1A`. Since the environment is stationary until
  someone reveals, "withhold forever" is the only relevant alternative to revealing at once. -/
structure IsInstantRevEq (a v r V1A V1B V0B e0 v0 : ℝ) : Prop where
  hjb0 : HJBRel a r V1A V0B e0 0 0 v0 0 e0
  noDev : ∀ w e, HJBRel a r v V1B e0 0 0 w 0 e → w ≤ V1A

/-- The deviation equation `q(w) = 0` of the proof of Proposition 11 `prop:IR`, in value form:
`F(w) = (v − w)²/(2a) + e0 V1B − (r + e0) w`;
it is strictly decreasing on `(−∞, v]`. -/
theorem tildev_strictAnti {a v r V1B e0 x y : ℝ} (ha : 0 < a) (hr : 0 < r) (he0 : 0 ≤ e0)
    (hxy : x < y) (hy : y ≤ v) :
    1 / (2 * a) * (v - y) ^ 2 + e0 * V1B - (r + e0) * y <
      1 / (2 * a) * (v - x) ^ 2 + e0 * V1B - (r + e0) * x := by
  have h1 : (v - y) ^ 2 ≤ (v - x) ^ 2 := by nlinarith
  have h2 : 1 / (2 * a) * (v - y) ^ 2 ≤ 1 / (2 * a) * (v - x) ^ 2 :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith

/-- The deviation value (the value from never revealing, a root of `q` in the proof of Proposition
11 `prop:IR`) exists and is unique in `(0, v)`; here uniqueness is among all solutions of the HJB
equation. -/
theorem tildev_existsUnique {a v r V1B e0 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (he0 : 0 ≤ e0) (hV1B0 : 0 ≤ V1B) (hV1Bv : V1B < v) :
    ∃! w, w ∈ Ioo 0 v ∧ ∃ e, HJBRel a r v V1B e0 0 0 w 0 e := by
  set F : ℝ → ℝ := fun w => 1 / (2 * a) * (v - w) ^ 2 + e0 * V1B - (r + e0) * w
  have hF0 : 0 < F 0 := by
    simp only [F]; have : 0 < 1 / (2 * a) * (v - 0) ^ 2 := by positivity
    nlinarith [mul_nonneg he0 hV1B0]
  have hFv : F v < 0 := by
    simp only [F, sub_self]; nlinarith [mul_le_mul_of_nonneg_left hV1Bv.le he0]
  have hFc : ContinuousOn F (Icc 0 v) := by simp only [F]; fun_prop
  obtain ⟨w, ⟨hw0, hwv⟩, hFw⟩ := intermediate_value_Ioo' hv.le hFc ⟨hFv, hF0⟩
  have hsol : ∀ w, w < v → ∀ e, (HJBRel a r v V1B e0 0 0 w 0 e ↔ a * e = v - w ∧ F w = 0) := by
    intro w hw e
    rw [HJBRel_iff ha hw]
    simp only [F]
    constructor
    · rintro ⟨hfoc, heq⟩
      refine ⟨hfoc, ?_⟩
      have he : e = (v - w) / a := by field_simp; linarith
      rw [he] at heq; field_simp at heq ⊢; linarith
    · rintro ⟨hfoc, heq⟩
      refine ⟨hfoc, ?_⟩
      have he : e = (v - w) / a := by field_simp; linarith
      rw [he]; field_simp at heq ⊢; linarith
  refine ⟨w, ⟨⟨hw0, hwv⟩, (v - w) / a, (hsol w hwv _).2 ⟨by field_simp, hFw⟩⟩, ?_⟩
  rintro w' ⟨⟨hw'0, hw'v⟩, e', he'⟩
  have hFw' := ((hsol w' hw'v e').1 he').2
  rcases lt_trichotomy w' w with h | h | h
  · have := tildev_strictAnti (V1B := V1B) ha hr he0 h hwv.le
    simp only [F] at hFw hFw'; linarith
  · exact h
  · have := tildev_strictAnti (V1B := V1B) ha hr he0 h hw'v.le
    simp only [F] at hFw hFw'; linarith

/-- In an instant-revelation equilibrium the state-0 effort is a positive root of `eq:e0bullet`
and `v0 = V1A − a e0`. -/
theorem IsInstantRevEq.e0_root {a v r V1A V1B V0B e0 v0 : ℝ}
    (h : IsInstantRevEq a v r V1A V1B V0B e0 v0)
    (ha : 0 < a) (hr : 0 < r) (hV1A : 0 < V1A) :
    0 < e0 ∧ qIR a r V1A V0B e0 = 0 ∧ v0 = V1A - a * e0 := by
  have hlt : v0 < V1A := by
    by_contra hge
    have hge := not_lt.1 hge
    have he := h.hjb0.eq_zero_of_le ha hge
    have heq := h.hjb0.2.1
    unfold hjbObj at heq
    rw [he] at heq
    have : v0 = 0 := by nlinarith
    linarith
  obtain ⟨hfoc, heq⟩ := (HJBRel_iff ha hlt).1 h.hjb0
  have hv0 : v0 = V1A - a * e0 := by linarith
  have he0 : 0 < e0 := by
    have : 0 < a * e0 := by linarith
    exact pos_of_mul_pos_right this ha.le
  refine ⟨he0, ?_, hv0⟩
  unfold qIR
  rw [hv0] at heq
  linear_combination -heq

/-- **Proposition `prop:IR`.** Let `a, r > 0`, and let the continuation values of the game with
one firm known to be successful, at belief `0`, satisfy `0 < V^{1,A}_A(0) < v`,
`0 ≤ V^{1,B}_A(0) < v`, `V^{0,B}_A(0) ≥ 0` (the constraints of Section `sec:ass`). Then an
instant-revelation equilibrium exists iff `eq:revinstant` holds at the positive root `e⁰_I` of
`eq:e0bullet` (unique by `e0I_exists_unique`). -/
theorem prop_IR {a v r V1A V1B V0B : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hV1A : 0 < V1A) (hV1Av : V1A < v) (hV1B0 : 0 ≤ V1B) (hV1Bv : V1B < v) (hV0B : 0 ≤ V0B) :
    (∃ e0 v0, IsInstantRevEq a v r V1A V1B V0B e0 v0) ↔
      ∀ e, 0 < e → qIR a r V1A V0B e = 0 → revInstant a v r V1A V1B e ≤ 0 := by
  constructor
  · rintro ⟨e0, v0, hE⟩ e he hq
    obtain ⟨he0, hq0, -⟩ := hE.e0_root ha hr hV1A
    have hee : e = e0 := qIR_pos_root_unique ha hr hV1A he he0 hq hq0
    subst hee
    obtain ⟨w, ⟨⟨hw0, hwv⟩, ew, hw⟩, -⟩ := tildev_existsUnique ha hv hr he0.le hV1B0 hV1Bv
    have hwle := hE.noDev w ew hw
    obtain ⟨hfoc, heq⟩ := (HJBRel_iff ha hwv).1 hw
    have hFw : 1 / (2 * a) * (v - w) ^ 2 + e * V1B - (r + e) * w = 0 := by
      have hew : ew = (v - w) / a := by field_simp; linarith
      rw [hew] at heq; field_simp at heq ⊢; linarith
    unfold revInstant
    rcases eq_or_lt_of_le hwle with h | h
    · rw [← h]; linarith
    · have := tildev_strictAnti (V1B := V1B) ha hr he.le h hV1Av.le
      linarith
  · intro hcond
    obtain ⟨e0, ⟨he0, hq0, -⟩, -⟩ := e0I_exists_unique ha hr hV1A hV0B
    refine ⟨e0, V1A - a * e0, ⟨?_, ?_⟩⟩
    · rw [HJBRel_iff ha (by nlinarith)]
      refine ⟨by ring, ?_⟩
      unfold qIR at hq0
      linear_combination -hq0
    · intro w e hw
      have hrev := hcond e0 he0 hq0
      unfold revInstant at hrev
      have hwv : w < v := by
        by_contra hge
        have hge := not_lt.1 hge
        have he := hw.eq_zero_of_le ha hge
        have heq := hw.2.1
        unfold hjbObj at heq
        rw [he] at heq
        nlinarith [mul_le_mul_of_nonneg_left hV1Bv.le he0.le]
      obtain ⟨hfoc, heq⟩ := (HJBRel_iff ha hwv).1 hw
      have hFw : 1 / (2 * a) * (v - w) ^ 2 + e0 * V1B - (r + e0) * w = 0 := by
        have hew : e = (v - w) / a := by field_simp; linarith
        rw [hew] at heq; field_simp at heq ⊢; linarith
      by_contra hgt
      have hgt := not_le.1 hgt
      have := tildev_strictAnti (V1B := V1B) ha hr he0.le hgt hwv.le
      linarith

/-- `prop:IR` with the threshold `ρ_I` (Proposition 11 and Lemma F.1 `nlem:singleCrossing`).
Numerical hypothesis `N3`: at the root `e⁰_I` of `eq:e0bullet`, `eq:revinstant` holds iff
`ρ ≥ ρ_I ≈ 0.1706`. Then an instant-revelation equilibrium exists iff `ρ ≥ ρ_I`. As for
`prop_NR_threshold`, `ρ`, `ρ_I` are free reals and the threshold fact is carried by `N3`.
`N3` holds for all `ρ > 0`: it is the part of Lemma F.1 `nlem:singleCrossing` on condition (13),
proved in Lean as `Paper.lemma_F_1` (`Paper/INDEX.md`). -/
theorem prop_IR_threshold {a v r V1A V1B V0B ρ ρI : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hV1A : 0 < V1A) (hV1Av : V1A < v) (hV1B0 : 0 ≤ V1B) (hV1Bv : V1B < v) (hV0B : 0 ≤ V0B)
    (N3 : ∀ e, 0 < e → qIR a r V1A V0B e = 0 → (revInstant a v r V1A V1B e ≤ 0 ↔ ρI ≤ ρ)) :
    (∃ e0 v0, IsInstantRevEq a v r V1A V1B V0B e0 v0) ↔ ρI ≤ ρ := by
  rw [prop_IR ha hv hr hV1A hV1Av hV1B0 hV1Bv hV0B]
  obtain ⟨e0, ⟨he0, hq0, -⟩, -⟩ := e0I_exists_unique ha hr hV1A hV0B
  exact ⟨fun h => (N3 e0 he0 hq0).1 (h e0 he0 hq0), fun h e he hq => (N3 e he hq).2 h⟩

/-! ## Equation (15) `eq:dotpt:mixed`: the belief law of motion with a revelation hazard -/

section LemMixed

variable {e0 e1 ga lam : ℝ → ℝ} {p₀ : ℝ}

/-- Exit rate from "state 1, breakthrough not revealed": patenting (`e1`) or revealing a held
breakthrough (`lam`). -/
def exit1 (e1 lam : ℝ → ℝ) : ℝ → ℝ := fun s => e1 s + lam s

/-- `Pr[k_t = 1, no revelation by t]`: either in state 1 at time 0 and neither patenting nor
revealing by `t`, or a first breakthrough at `s ∈ (0, t]` that is not revealed on arrival
(density `e0 s (1 − ĝ s) exp(−∫₀ˢ e0)`) and neither patenting nor revealing in `(s, t]`. -/
noncomputable def prob1R (e0 e1 ga lam : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  p₀ * exp (-cumHaz (exit1 e1 lam) t) +
    (1 - p₀) * ∫ s in (0 : ℝ)..t, e0 s * (1 - ga s) * exp (-cumHaz e0 s) *
      exp (-∫ u in s..t, exit1 e1 lam u)

/-- `Pr[k_t < 2, no revelation by t]`, the event `N_t` on which the rival conditions. -/
noncomputable def survR (e0 e1 ga lam : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  prob0 e0 p₀ t + prob1R e0 e1 ga lam p₀ t

/-- The rival's posterior `p_t = Pr[k_t = 1 | k_t < 2, N_t]` (proof of equation (15)
`eq:dotpt:mixed`). -/
noncomputable def posteriorR (e0 e1 ga lam : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  prob1R e0 e1 ga lam p₀ t / survR e0 e1 ga lam p₀ t

/-- The revelation hazard `g_t` from the rival's perspective: the rate of revelation events
(`e0 ĝ` from state 0, `λ` from state 1) divided by `Pr[k_t < 2, N_t]`. -/
noncomputable def revHazard (e0 e1 ga lam : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  (e0 t * ga t * prob0 e0 p₀ t + lam t * prob1R e0 e1 ga lam p₀ t) / survR e0 e1 ga lam p₀ t

theorem continuous_exit1 (he1 : Continuous e1) (hlam : Continuous lam) :
    Continuous (exit1 e1 lam) := he1.add hlam

/-- Factoring `exp(−∫₀ᵗ (e1 + λ))` out of `prob1R`. -/
theorem prob1R_eq (he1 : Continuous e1) (hlam : Continuous lam) (t : ℝ) :
    prob1R e0 e1 ga lam p₀ t = exp (-cumHaz (exit1 e1 lam) t) *
      (p₀ + (1 - p₀) * ∫ s in (0 : ℝ)..t,
        e0 s * (1 - ga s) * exp (-cumHaz e0 s) * exp (cumHaz (exit1 e1 lam) s)) := by
  have hc := continuous_exit1 he1 hlam
  have key : ∀ s, e0 s * (1 - ga s) * exp (-cumHaz e0 s) * exp (-∫ u in s..t, exit1 e1 lam u) =
      exp (-cumHaz (exit1 e1 lam) t) *
        (e0 s * (1 - ga s) * exp (-cumHaz e0 s) * exp (cumHaz (exit1 e1 lam) s)) := by
    intro s
    have hsub : ∫ u in s..t, exit1 e1 lam u =
        cumHaz (exit1 e1 lam) t - cumHaz (exit1 e1 lam) s := by
      unfold cumHaz
      rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)]
    rw [hsub, show -(cumHaz (exit1 e1 lam) t - cumHaz (exit1 e1 lam) s) =
      -cumHaz (exit1 e1 lam) t + cumHaz (exit1 e1 lam) s by ring, exp_add]
    ring
  unfold prob1R
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Forward equation for "state 1, unrevealed":
`d/dt π₁ = e0 (1 − ĝ) π₀ − (e1 + λ) π₁`. -/
theorem prob1R_hasDerivAt (he0 : Continuous e0) (he1 : Continuous e1) (hga : Continuous ga)
    (hlam : Continuous lam) (t : ℝ) :
    HasDerivAt (prob1R e0 e1 ga lam p₀)
      (e0 t * (1 - ga t) * prob0 e0 p₀ t - (e1 t + lam t) * prob1R e0 e1 ga lam p₀ t) t := by
  have hc := continuous_exit1 he1 hlam
  have hg : Continuous fun s =>
      e0 s * (1 - ga s) * exp (-cumHaz e0 s) * exp (cumHaz (exit1 e1 lam) s) := by
    have := continuous_cumHaz he0
    have := continuous_cumHaz hc
    fun_prop
  have hI := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE := (hasDerivAt_cumHaz hc t).neg.exp
  have h := hE.mul ((hI.const_mul (1 - p₀)).const_add p₀)
  convert h using 1
  · funext s; simp only [Pi.mul_apply, Pi.neg_apply]; exact prob1R_eq he1 hlam s
  rw [prob1R_eq he1 hlam t]
  unfold prob0
  simp only [Pi.neg_apply, exit1]
  have : exp (-cumHaz (exit1 e1 lam) t) * exp (cumHaz (exit1 e1 lam) t) = 1 := by
    rw [← exp_add]; simp
  linear_combination (-(1 - p₀) * e0 t * (1 - ga t) * exp (-cumHaz e0 t)) * this

/-- **Bayes step with revelation.** If `π̇₀ = −a π₀` and `π̇₁ = b π₀ − c π₁` at `t`, with
`π₀ + π₁ ≠ 0`, then `p = π₁/(π₀ + π₁)` satisfies `ṗ = (1 − p)(a − p e − g)` for any `e`, where
`g = ((a − b) π₀ + (c − e) π₁)/(π₀ + π₁)`. -/
theorem belief_hasDerivAt_of_forwardR {π₀ π₁ : ℝ → ℝ} {a b c e t : ℝ}
    (h₀ : HasDerivAt π₀ (-a * π₀ t) t) (h₁ : HasDerivAt π₁ (b * π₀ t - c * π₁ t) t)
    (hS : π₀ t + π₁ t ≠ 0) :
    HasDerivAt (fun s => π₁ s / (π₀ s + π₁ s))
      ((1 - π₁ t / (π₀ t + π₁ t)) * (a - π₁ t / (π₀ t + π₁ t) * e -
        ((a - b) * π₀ t + (c - e) * π₁ t) / (π₀ t + π₁ t))) t := by
  have h := h₁.div (h₀.add h₁) hS
  convert h using 1
  simp only [Pi.add_apply]
  field_simp
  ring

/-- `Pr[k_t < 2, N_t] > 0` for `t ≥ 0`. -/
theorem survR_pos (he0nn : ∀ s, 0 ≤ e0 s) (hga1 : ∀ s, ga s ≤ 1) (hp₀ : p₀ ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < survR e0 e1 ga lam p₀ t := by
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, e0 s * (1 - ga s) * exp (-cumHaz e0 s) *
      exp (-∫ u in s..t, exit1 e1 lam u) :=
    intervalIntegral.integral_nonneg ht fun s _ => by
      have := he0nn s; have := sub_nonneg.2 (hga1 s); positivity
  obtain ⟨h0, h1⟩ := hp₀
  unfold survR prob0 prob1R
  have a := exp_pos (-cumHaz e0 t)
  have b := exp_pos (-cumHaz (exit1 e1 lam) t)
  rcases eq_or_lt_of_le h1 with h1 | h1
  · subst h1; simp only [sub_self, zero_mul, add_zero, one_mul, zero_add]; exact b
  · have : 0 < (1 - p₀) * exp (-cumHaz e0 t) := mul_pos (by linarith) a
    nlinarith [mul_nonneg h0 b.le, mul_nonneg (sub_nonneg.2 h1.le) hI]

/-- The revelation hazard is `g = (1 − p) e0 ĝ + p λ`; with `λ = 0` this is the main text's
footnote `g = (1 − p) e⁰ ĝ`. -/
theorem revHazard_eq {t : ℝ} (hS : survR e0 e1 ga lam p₀ t ≠ 0) :
    revHazard e0 e1 ga lam p₀ t = (1 - posteriorR e0 e1 ga lam p₀ t) * e0 t * ga t +
      posteriorR e0 e1 ga lam p₀ t * lam t := by
  unfold revHazard posteriorR
  unfold survR at *
  field_simp
  ring

/-- **The law of motion (15) `eq:dotpt:mixed`.** For continuous paths with `e0 ≥ 0`, `ĝ ≤ 1`
and a prior `p₀ ∈ [0, 1]`, the posterior `p_t = Pr[k_t = 1 | k_t < 2, N_t]` is differentiable at every
`t ≥ 0` with `ṗ_t = (1 − p_t)(e0_t − p_t e1_t − g_t)`, where `g_t` is the revelation hazard
`revHazard` (finite, since all paths are continuous). -/
theorem lem_mixed (he0 : Continuous e0) (he1 : Continuous e1) (hga : Continuous ga)
    (hlam : Continuous lam) (he0nn : ∀ s, 0 ≤ e0 s) (hga1 : ∀ s, ga s ≤ 1)
    (hp₀ : p₀ ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (posteriorR e0 e1 ga lam p₀)
      ((1 - posteriorR e0 e1 ga lam p₀ t) *
        (e0 t - posteriorR e0 e1 ga lam p₀ t * e1 t - revHazard e0 e1 ga lam p₀ t)) t := by
  have hS := (survR_pos (e1 := e1) (lam := lam) he0nn hga1 hp₀ ht).ne'
  have h := belief_hasDerivAt_of_forwardR (e := e1 t) (prob0_hasDerivAt (p₀ := p₀) he0 t)
    (prob1R_hasDerivAt (p₀ := p₀) he0 he1 hga hlam t) hS
  have hfun : posteriorR e0 e1 ga lam p₀ =
      fun s => prob1R e0 e1 ga lam p₀ s / (prob0 e0 p₀ s + prob1R e0 e1 ga lam p₀ s) := rfl
  rw [hfun]
  convert h using 1
  unfold revHazard survR
  ring

/-- The conditioning event `{k_t < 2} ∩ N_t` ends at the conditional rate `p e1 + g`
(patenting or revelation): `Ṡ = −(p e1 + g) S`. This identifies `g` as the hazard of revelation
from the rival's perspective. -/
theorem survR_hasDerivAt {t : ℝ} (he0 : Continuous e0) (he1 : Continuous e1) (hga : Continuous ga)
    (hlam : Continuous lam) (hS : survR e0 e1 ga lam p₀ t ≠ 0) :
    HasDerivAt (survR e0 e1 ga lam p₀)
      (-(posteriorR e0 e1 ga lam p₀ t * e1 t + revHazard e0 e1 ga lam p₀ t) *
        survR e0 e1 ga lam p₀ t) t := by
  have h := (prob0_hasDerivAt (p₀ := p₀) he0 t).add
    (prob1R_hasDerivAt (p₀ := p₀) he0 he1 hga hlam t)
  have hfun : survR e0 e1 ga lam p₀ = fun s => prob0 e0 p₀ s + prob1R e0 e1 ga lam p₀ s := rfl
  rw [hfun]
  convert h using 1
  unfold posteriorR revHazard
  rw [hfun] at hS ⊢
  field_simp
  ring

/-- Initial condition `p_0 = p₀`. -/
theorem posteriorR_zero : posteriorR e0 e1 ga lam p₀ 0 = p₀ := by
  simp [posteriorR, survR, prob0, prob1R, cumHaz]

end LemMixed

/-! ## Lemma `lem:instantORnever` -/

/-! ### Solutions of scalar autonomous equations are monotone

The one-sided extremum lemmas (`rderiv_nonneg`, `eventually_lt_of_rderiv_pos`, …) and
"Markov ⇒ monotone" (`RevealingRR.monotoneOn_of_autonomous`,
`RevealingRR.monotoneOn_or_antitoneOn_of_autonomous`) are in `Common.lean`. -/

@[deprecated RevealingRR.monotoneOn_of_autonomous (since := "2026-10-29")]
alias monotoneOn_of_autonomous := RevealingRR.monotoneOn_of_autonomous

/-! ### The belief path before any revelation -/

/-- Right-hand side of the belief law of motion `eq:revODEp` under Markov strategies
`e⁰_t = E0 (p_t)`, `e¹_t = E1 (p_t)`, `g_t = G (p_t)`: `(1 − p)(E0 p − p E1 p − G p)`. -/
def drift (E0 E1 G : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x) * (E0 x - x * E1 x - G x)

/-- **Hypotheses of Lemma `lem:instantORnever` on the pre-revelation belief path.** The path
`p` is continuous on `t ≥ 0`, starts at `p_0 = 0`, stays in `[0, 1)`, and has right derivative
given by equation (15) `eq:dotpt:mixed` with Markov strategies (`drift E0 E1 G (p_t)`). Right
derivatives match the paper's right-continuous strategies; continuity of `p` is the paper's "since `G` is finite,
`p_t` cannot drop discretely". The bound `p_t < 1` is assumed (the paper allows `p_M ∈ [0, 1]`);
it is harmless, since `p_0 = 0` and finite hazards keep `p < 1`. -/
structure MarkovBeliefPath (p E0 E1 G : ℝ → ℝ) : Prop where
  cont : ContinuousOn p (Ici 0)
  deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt p (drift E0 E1 G (p t)) (Ici t) t
  init : p 0 = 0
  nonneg : ∀ t ∈ Ici (0 : ℝ), 0 ≤ p t
  lt_one : ∀ t ∈ Ici (0 : ℝ), p t < 1

namespace MarkovBeliefPath

variable {p E0 E1 G : ℝ → ℝ}

/-- `lem:instantORnever`, monotonicity: the belief is non-decreasing. -/
theorem monotoneOn (h : MarkovBeliefPath p E0 E1 G) : MonotoneOn p (Ici 0) :=
  RevealingRR.monotoneOn_of_autonomous h.cont h.deriv fun t ht => by
    rw [h.init]; exact h.nonneg t ht

/-- The drift is non-negative along the path (`ṗ_t ≥ 0`). -/
theorem drift_nonneg (h : MarkovBeliefPath p E0 E1 G) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ drift E0 E1 G (p t) := by
  refine rderiv_nonneg (h.deriv t ht) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact h.monotoneOn (mem_Ici.2 ht) (mem_Ici.2 (ht.trans (le_of_lt hy))) (le_of_lt hy)

/-- The upper bound on the revelation hazard stated after `lem:instantORnever`:
`G(p_t) ≤ E0(p_t) − p_t E1(p_t)`. -/
theorem G_le (h : MarkovBeliefPath p E0 E1 G) {t : ℝ} (ht : 0 ≤ t) :
    G (p t) ≤ E0 (p t) - p t * E1 (p t) := by
  have h1 := h.drift_nonneg ht
  have h2 : 0 < 1 - p t := sub_pos.2 (h.lt_one t ht)
  unfold drift at h1
  have := (mul_nonneg_iff_of_pos_left h2).1 h1
  linarith

/-- If the firms do not reveal with certainty at `t = 0` (`G 0 < E0 0`), then `p_t > 0` for all
`t > 0`. -/
theorem pos_of_G_lt (h : MarkovBeliefPath p E0 E1 G) (hG : G 0 < E0 0) {t : ℝ} (ht : 0 < t) :
    0 < p t := by
  have hd := h.deriv 0 (mem_Ici.2 le_rfl)
  have hpos : 0 < drift E0 E1 G (p 0) := by
    simp only [drift, h.init]; linarith
  have hev := eventually_lt_of_rderiv_pos hd hpos
  obtain ⟨y, hy, hyt⟩ := (hev.and (Ioo_mem_nhdsGT ht)).exists
  rw [h.init] at hy
  exact lt_of_lt_of_le hy (h.monotoneOn (mem_Ici.2 hyt.1.le) (mem_Ici.2 ht.le) hyt.2.le)

/-- `lem:instantORnever`, last sentence: if the firms do not reveal with certainty at `t = 0`,
then at every `t ≥ 0` they reveal with probability strictly less than one: `G(p_t) < E0(p_t)`.
(Needs `E1 > 0` on `(0, 1)`, i.e. `v¹ < v`.) -/
theorem G_lt (h : MarkovBeliefPath p E0 E1 G) (hG : G 0 < E0 0)
    (hE1 : ∀ x, 0 < x → x < 1 → 0 < E1 x) {t : ℝ} (ht : 0 ≤ t) : G (p t) < E0 (p t) := by
  rcases eq_or_lt_of_le ht with h0 | hpos
  · rw [← h0, h.init]; exact hG
  · have hp := h.pos_of_G_lt hG hpos
    have := h.G_le ht
    have := mul_pos hp (hE1 _ hp (h.lt_one t ht))
    linarith

/-- **Revealing with certainty at belief 0 forces instant revelation (with a regularity
condition).** If `E0 − G` vanishes at `0` at most linearly, `E0 x − G x ≤ L x` (e.g. `E0 − G`
Lipschitz near `0` with `G 0 = E0 0`), and `E1 ≥ 0`, then the belief stays at `0` forever, so the
firms reveal with certainty at all times. The paper's argument ("the payoff-relevant state does not
change") presupposes this; without some such regularity a non-Lipschitz `G` could let `p` leave
`0` although `G 0 = E0 0`. -/
theorem eq_zero_of_lip (h : MarkovBeliefPath p E0 E1 G) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x ∈ Ico (0 : ℝ) 1, E0 x - G x ≤ L * x) (hE1 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ E1 x)
    {t : ℝ} (ht : 0 ≤ t) : p t = 0 := by
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := L) (a := 0) (b := t)
    (h.cont.mono Icc_subset_Ici_self) (fun x hx => h.deriv x (mem_Ici.2 hx.1)) h.init ?_ t
    ⟨ht, le_rfl⟩
  intro x hx
  have hx0 : 0 ≤ x := hx.1
  have hp0 := h.nonneg x hx0
  have hp1 := h.lt_one x hx0
  have hdn := h.drift_nonneg hx0
  have hl := hlip (p x) ⟨hp0, hp1⟩
  have he := hE1 (p x) ⟨hp0, hp1⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdn, abs_of_nonneg hp0]
  unfold drift
  have hpe : 0 ≤ p x * E1 (p x) := mul_nonneg hp0 he
  rcases le_or_gt (E0 (p x) - G (p x)) 0 with hneg | hpos
  · nlinarith [mul_nonneg hL hp0]
  · nlinarith

end MarkovBeliefPath

/-- **Lemma `lem:instantORnever`** (finite-hazard part; the infinite-hazard case is treated by
`atom_wait_gt_reveal_tie` / `atom_wait_gt_reveal_preempt` below). Along a pre-revelation belief
path with Markov strategies (`MarkovBeliefPath`):
(a) the belief `p_t` is non-decreasing;
(b) the revelation hazard obeys `G(p_t) ≤ E0(p_t) − p_t E1(p_t)`;
(c) if the equilibrium is not instant revelation in the sense that the firms do not reveal with
certainty at `t = 0` (`G 0 < E0 0`), then `G(p_t) < E0(p_t)` for every `t ≥ 0`.
Conversely (`MarkovBeliefPath.eq_zero_of_lip`), `G 0 = E0 0` plus a Lipschitz-type condition
forces `p ≡ 0`, i.e. instant revelation.

The paper's statement quantifies over equilibria; this is its path-level consequence, with "other
than instant revelation" read as `G 0 < E0 0`. The infinite-hazard case
uses an explicit tie rule for simultaneous revelation (`atom_wait_gt_reveal_tie`) that the paper
does not state. -/
theorem lem_instantORnever {p E0 E1 G : ℝ → ℝ} (h : MarkovBeliefPath p E0 E1 G)
    (hE1 : ∀ x, 0 < x → x < 1 → 0 < E1 x) :
    MonotoneOn p (Ici 0) ∧ (∀ t, 0 ≤ t → G (p t) ≤ E0 (p t) - p t * E1 (p t)) ∧
      (G 0 < E0 0 → ∀ t, 0 ≤ t → G (p t) < E0 (p t)) :=
  ⟨h.monotoneOn, fun _ ht => h.G_le ht, fun hG _ ht => h.G_lt hG hE1 ht⟩

/-! ### The infinite-hazard case: atoms of revelation

`g_t = +∞` means that the rival, if successful, reveals at the instant `t` with a positive
probability `α ∈ (0, 1]` (an atom of its revelation time). Let `p = p_t > 0` be the belief just
before `t`. If the rival does not reveal at `t`, Bayes' rule gives the belief `postAtom p α`. -/

/-- Bayes update when an atom of revelation (probability `α` of revealing, given state 1) does
not materialise: `p⁺ = p(1 − α)/(1 − pα)`. -/
noncomputable def postAtom (p α : ℝ) : ℝ := p * (1 - α) / (1 - p * α)

theorem postAtom_spec {p α : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ postAtom p α ∧ postAtom p α ≤ p ∧ p * α + (1 - p * α) * postAtom p α = p := by
  have hd : 0 < 1 - p * α := by nlinarith
  unfold postAtom
  refine ⟨div_nonneg (mul_nonneg hp0 (by linarith)) hd.le, ?_, ?_⟩
  · rw [div_le_iff₀ hd]; nlinarith [mul_nonneg hp0 hα0, mul_nonneg (mul_nonneg hp0 hα0) hp0]
  · field_simp; ring

/-- With `q = postAtom p α`, the probabilities `pα` (rival reveals at the atom) and `1 − pα`
equal `(p − q)/(1 − q)` and `(1 − p)/(1 − q)`. -/
theorem postAtom_weights {p α : ℝ} (hp1 : p < 1) (hα1 : α ≤ 1) (hp0 : 0 ≤ p) :
    p * α = (p - postAtom p α) / (1 - postAtom p α) ∧
      1 - p * α = (1 - p) / (1 - postAtom p α) := by
  have hd : 0 < 1 - p * α := by nlinarith
  have hq : 1 - postAtom p α = (1 - p) / (1 - p * α) := by
    unfold postAtom; field_simp; ring
  have h1p : 0 < 1 - p := by linarith
  rw [hq]
  constructor
  · unfold postAtom; field_simp; ring
  · field_simp

/-- **Infinite hazard, tie rule.** Suppose the rival reveals at `t` with an atom (`α > 0`) at a
belief `p > 0`, and simultaneous revelation makes both breakthroughs public (complete
information, value `v^{11}_C`). Revealing at `t` gives `pα v^{11}_C + (1 − pα) V^{1,A}_A(p⁺)`;
waiting an instant gives `pα V^{1,B}_A(p⁺) + (1 − pα) W` with `W ≥ V^{1,A}_A(p⁺)` (the firm can
still reveal just after `t`). Since `V^{1,B}_A > v^{11}_C` (first part of `prop:NRS`, from Lemma
`lem:EAB`), waiting is strictly better, so no firm reveals at the atom: in a symmetric
equilibrium the hazard is finite. -/
theorem atom_wait_gt_reveal_tie {p α V11 V1B V1A W : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hα : 0 < α)
    (hα1 : α ≤ 1) (hB : V11 < V1B) (hW : V1A ≤ W) :
    p * α * V11 + (1 - p * α) * V1A < p * α * V1B + (1 - p * α) * W := by
  have h1 : 0 < p * α := mul_pos hp hα
  have h2 : 0 ≤ 1 - p * α := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hW h2]

/-- **Infinite hazard, preemption rule.** If instead a firm revealing at `t` preempts the rival's
atom, revealing gives `V^{1,A}_A(p)` and waiting gives (with `q = postAtom p α`, see
`postAtom_weights`) `((p − q) V^{1,B}_A(q) + (1 − p) V^{1,A}_A(q))/(1 − q)`. The belief drop
`p → q` changes `V^{1,A}_A` at first order. Waiting is still strictly better if
`V̄(q) = V^{1,A}_A(q) + (1 − q)(V^{1,A}_A)'(q) < V^{1,B}_A(q)` (N4, a hypothesis of Lemma F.2
(ii) `lem:postponeRcor`) and `V^{1,A}_A` lies below its tangent at `q` on `[q, p]` (e.g.
concavity, an extra hypothesis). -/
theorem atom_wait_gt_reveal_preempt {p q V1Ap V1Aq V1Bq D : ℝ} (hqp : q < p) (hp1 : p < 1)
    (htan : V1Ap ≤ V1Aq + (p - q) * D) (hN : V1Aq + (1 - q) * D < V1Bq) :
    V1Ap < ((p - q) * V1Bq + (1 - p) * V1Aq) / (1 - q) := by
  have hq1 : 0 < 1 - q := by linarith
  rw [lt_div_iff₀ hq1]
  nlinarith [mul_lt_mul_of_pos_left hN (sub_pos.2 hqp)]

/-! ## Mixed-strategy equilibria -/

/-! ### Appendix F.4 (`apdx:mixed`): HJB relations, postponement benefit, mixing hazard -/

/-- **`eq:revODE1` from the HJB equation** (Appendix `apdx:mixed`). A successful firm that has
not revealed patents at rate `e` (value `v`); the rival reveals at rate `g` (value
`V^{1,B}_A(p)`) and patents at rate `p e¹` (value 0). The maximized HJB equation is `eq:revODE1`
with the first-order condition `a e¹ = v − v¹`. -/
theorem revODE1_iff {a v r g V1B p e1R v1 v1d e1 : ℝ} (ha : 0 < a) (hv1 : v1 < v) :
    HJBRel a r v V1B g 0 (p * e1R) v1 v1d e1 ↔
      a * e1 = v - v1 ∧ -v1d = a / 2 * e1 ^ 2 + g * V1B - (r + g + p * e1R) * v1 := by
  rw [HJBRel_iff ha hv1]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [h2]; ring⟩

/-- **`eq:revODE0` from the HJB equation**: a firm in state 0 moves to `v¹` at rate `e`; the rival
reveals at rate `g` (value `V^{0,B}_A(p)`) and patents at rate `p e¹`. -/
theorem revODE0_iff {a r g V0B p e1R v0 v0d e0 v1 : ℝ} (ha : 0 < a) (hv : v0 < v1) :
    HJBRel a r v1 V0B g 0 (p * e1R) v0 v0d e0 ↔
      a * e0 = v1 - v0 ∧ -v0d = a / 2 * e0 ^ 2 + g * V0B - (r + g + p * e1R) * v0 := by
  rw [HJBRel_iff ha hv]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [h2]; ring⟩

/-- Payoff of a successful firm that reveals at `t + Δ` instead of `t` (Supplementary Appendix
SF, derivation of equation (S21) `eq:R`), with its optimal effort `E^{1,A}_A` substituted:
`(a/2) E² Δ + g Δ V^{1,B}_A + (1 − (r + g + h) Δ) V^{1,A}_A(p_{t+Δ})`, where `h = p e¹` is the
rival's patenting hazard and `VA Δ = V^{1,A}_A(p_{t+Δ})`. -/
noncomputable def postponePayoff (a r E g V1B h : ℝ) (VA : ℝ → ℝ) (Δ : ℝ) : ℝ :=
  a / 2 * E ^ 2 * Δ + g * Δ * V1B + (1 - (r + g + h) * Δ) * VA Δ

/-- The benefit `R` from postponing (SA, `eq:R`) as the right derivative at `Δ = 0` of the payoff
of revealing at `t + Δ`. -/
theorem postponePayoff_hasDerivWithinAt {a r E g V1B h dVA : ℝ} {VA : ℝ → ℝ}
    (hVA : HasDerivWithinAt VA dVA (Ici 0) 0) :
    HasDerivWithinAt (postponePayoff a r E g V1B h VA)
      (a / 2 * E ^ 2 + g * (V1B - VA 0) - (r + h) * VA 0 + dVA) (Ici 0) 0 := by
  have h1 : HasDerivWithinAt (fun Δ : ℝ => a / 2 * E ^ 2 * Δ + g * Δ * V1B)
      (a / 2 * E ^ 2 + g * V1B) (Ici 0) 0 := by
    have := ((hasDerivAt_id' (x := (0 : ℝ))).const_mul (a / 2 * E ^ 2)).add
      (((hasDerivAt_id' (x := (0 : ℝ))).const_mul g).mul_const V1B)
    convert this.hasDerivWithinAt using 1; ring
  have h2 : HasDerivWithinAt (fun Δ : ℝ => 1 - (r + g + h) * Δ) (-(r + g + h)) (Ici 0) 0 := by
    have := ((hasDerivAt_id' (x := (0 : ℝ))).const_mul (r + g + h)).const_sub 1
    convert this.hasDerivWithinAt using 1; ring
  have := h1.add (h2.mul hVA)
  unfold postponePayoff
  convert this using 1
  simp only [mul_zero, sub_zero]
  ring

/-- The postponement benefit `R(g)` of equation (S21) `eq:R`, with
`V̄ = V^{1,A}_A(p) + (1 − p)(V^{1,A}_A)'(p)`:
`R(g) = g (V^{1,B}_A − V̄) + (a/2) (E^{1,A}_A)² + (e⁰ − p e¹) V̄ − (r + e⁰) V^{1,A}_A`. -/
noncomputable def postponeR (a r p e0 e1 E VA VBar V1B g : ℝ) : ℝ :=
  g * (V1B - VBar) + a / 2 * E ^ 2 + (e0 - p * e1) * VBar - (r + e0) * VA

/-- Substituting the law of motion (`eq:dotpt:mixed`) into the derivative gives `eq:R`. -/
theorem postpone_deriv_eq {a r p e0 e1 E VA D V1B g : ℝ} :
    a / 2 * E ^ 2 + g * (V1B - VA) - (r + p * e1) * VA + D * ((1 - p) * (e0 - p * e1 - g)) =
      postponeR a r p e0 e1 E VA (VA + (1 - p) * D) V1B g := by
  unfold postponeR; ring

/-- **Equation (S21) `eq:R` along the equilibrium path.** If the belief has right derivative
`(1 − p)(e⁰ − p e¹ − g)` at `t` (`eq:dotpt:mixed`) and `V^{1,A}_A` is differentiable at `p_t`,
then the payoff of revealing at `t + Δ` has right derivative `R_t(g)` at `Δ = 0`. -/
theorem postpone_benefit {a r e0 e1 E g t : ℝ} {p V1A V1B : ℝ → ℝ} {D : ℝ}
    (hp : HasDerivWithinAt p ((1 - p t) * (e0 - p t * e1 - g)) (Ici t) t)
    (hV : HasDerivAt V1A D (p t)) :
    HasDerivWithinAt (postponePayoff a r E g (V1B (p t)) (p t * e1) (fun Δ => V1A (p (t + Δ))))
      (postponeR a r (p t) e0 e1 E (V1A (p t)) (V1A (p t) + (1 - p t) * D) (V1B (p t)) g)
      (Ici 0) 0 := by
  have hadd : HasDerivWithinAt (fun Δ : ℝ => t + Δ) 1 (Ici 0) 0 := by
    convert ((hasDerivAt_id' (x := (0 : ℝ))).const_add t).hasDerivWithinAt using 1
  have hp' : HasDerivWithinAt p ((1 - p t) * (e0 - p t * e1 - g)) (Ici t) (t + 0) := by
    simpa using hp
  have hshift : HasDerivWithinAt (fun Δ : ℝ => p (t + Δ)) ((1 - p t) * (e0 - p t * e1 - g))
      (Ici 0) 0 := by
    have := hp'.comp (0 : ℝ) hadd (fun x hx => by simp only [mem_Ici] at hx ⊢; linarith)
    rw [mul_one] at this
    exact this
  have hV' : HasDerivAt V1A D (p (t + 0)) := by simpa using hV
  have hcomp := hV'.comp_hasDerivWithinAt (0 : ℝ) hshift
  have := postponePayoff_hasDerivWithinAt (a := a) (r := r) (E := E) (g := g) (V1B := V1B (p t))
    (h := p t * e1) hcomp
  convert this using 1
  · rfl
  · rw [← postpone_deriv_eq]
    simp only [add_zero, Function.comp_apply]

/-- The mixing hazard of `eq:revODEthetamix`:
`g = [(a/2)(E^{1,A}_A)² − (r + e⁰) V^{1,A}_A + (e⁰ − p E^{1,A}_A) V̄] / (V̄ − V^{1,B}_A)`. -/
noncomputable def thetaMix (a r p e0 E VA VBar V1B : ℝ) : ℝ :=
  (a / 2 * E ^ 2 - (r + e0) * VA + (e0 - p * E) * VBar) / (VBar - V1B)

/-- Indifference to postponing, `R_t(g) = 0`, is equivalent to `eq:revODEthetamix` (when
`V̄ ≠ V^{1,B}_A`). -/
theorem postponeR_eq_zero_iff {a r p e0 E VA VBar V1B g : ℝ} (hden : VBar ≠ V1B) :
    postponeR a r p e0 E E VA VBar V1B g = 0 ↔ g = thetaMix a r p e0 E VA VBar V1B := by
  unfold postponeR thetaMix
  have : VBar - V1B ≠ 0 := sub_ne_zero.2 hden
  rw [eq_div_iff this]
  constructor <;> intro h <;> linarith

/-- **Strategic substitutes** (Supplementary Appendix SF, after equation (S21) `eq:R`). If `V̄ < V^{1,B}_A` (numerical fact
**N4**), `R` is strictly increasing in the rival's hazard: postponing is strictly better iff the
rival's hazard exceeds the threshold `ḡ = thetaMix`. -/
theorem postponeR_pos_iff {a r p e0 E VA VBar V1B g : ℝ} (hN4 : VBar < V1B) :
    0 < postponeR a r p e0 E E VA VBar V1B g ↔ thetaMix a r p e0 E VA VBar V1B < g := by
  unfold postponeR thetaMix
  have h : VBar - V1B < 0 := sub_neg.2 hN4
  rw [div_lt_iff_of_neg h]
  constructor <;> intro h' <;> nlinarith

/-- **Mixing hazard from indifference** (Appendix `apdx:mixed`, proof of `prop:charmix` (ii)).
If at `t` the value of a successful firm equals the value of revealing, `v¹ = V^{1,A}_A(p)`, and
`v¹` obeys `eq:revODE1` with `a e¹ = v − v¹`, while along the path
`v̇¹ = (V^{1,A}_A)'(p) ṗ` with `ṗ` from `eq:dotpt:mixed`, then `g` is given by `eq:revODEthetamix`
(provided `V̄ ≠ V^{1,B}_A`). Equivalently `R_t(g) = 0`. -/
theorem g_eq_thetaMix {a v r p e0 e1 g v1 v1d VA V1B D : ℝ} (ha : 0 < a) (hind : v1 = VA)
    (hfoc : a * e1 = v - v1)
    (hode : -v1d = a / 2 * e1 ^ 2 + g * V1B - (r + g + p * e1) * v1)
    (hchain : v1d = D * ((1 - p) * (e0 - p * e1 - g))) (hden : VA + (1 - p) * D ≠ V1B) :
    g = thetaMix a r p e0 ((v - VA) / a) VA (VA + (1 - p) * D) V1B := by
  have he1 : e1 = (v - VA) / a := by rw [← hind]; field_simp; linarith
  rw [← postponeR_eq_zero_iff hden, ← he1, ← postpone_deriv_eq]
  subst hind
  rw [hchain] at hode
  linarith

/-- Change of variables `t ↦ p` behind the ODE for `V^0_M(p)` in the main text: if
`v⁰_t = V⁰_M(p_t)` near `t` (on `[t, t + ε)`), `V⁰_M` is differentiable at `p_t`, `v⁰` has right
derivative `v0d` and `p` has right derivative `pd ≠ 0`, then `(V⁰_M)'(p_t) = v0d / pd`. -/
theorem changeOfVariables {v0 V0M p : ℝ → ℝ} {t ε D v0d pd : ℝ} (hε : 0 < ε)
    (heq : ∀ s ∈ Ico t (t + ε), v0 s = V0M (p s)) (hV : HasDerivAt V0M D (p t))
    (hv0 : HasDerivWithinAt v0 v0d (Ici t) t) (hp : HasDerivWithinAt p pd (Ici t) t)
    (hpd : pd ≠ 0) : D = v0d / pd := by
  have hcomp := hV.comp_hasDerivWithinAt t hp
  have hev : v0 =ᶠ[𝓝[Ici t] t] (V0M ∘ p) := by
    filter_upwards [Ico_mem_nhdsGE (show t < t + ε by linarith)] with s hs using heq s hs
  have h2 := hcomp.congr_of_eventuallyEq hev (heq t ⟨le_rfl, by linarith⟩)
  have := (uniqueDiffWithinAt_Ici t).eq_deriv _ hv0 h2
  rw [this]; field_simp

/-! ### Proposition `prop:charmix`: mixed-revelation equilibria -/

/-- **Equilibrium conditions before any revelation** (main text after `lem:instantORnever`;
Appendix `apdx:mixed`), for a symmetric equilibrium other than instant revelation, along the time
path `t ≥ 0`. Strategies are Markov: `e⁰_t = E0 (p_t)`, `e¹_t = E1 (p_t)`, `g_t = G (p_t)`.
Derivatives are right derivatives (strategies are right-continuous). Inputs are the value
functions `V1A = V^{1,A}_A`, `V1B = V^{1,B}_A`, `V0B = V^{0,B}_A` of Section `sec:ass`.
* `belief`: the belief path obeys `eq:revODEp` (`eq:dotpt:mixed`), with `p_0 = 0`, `p_t ∈ [0, 1)`;
* `v1_deriv`, `foc1`: `eq:revODE1` with `a e¹ = v − v¹` (`revODE1_iff`);
* `v0_deriv`, `foc0`: `eq:revODE0` with `a e⁰ = v¹ − v⁰` (`revODE0_iff`);
* `v1_cont`: `v¹` is continuous (the paper: "it is associated to a fixed state");
* `G_nonneg`, `G_rcont`: the hazard is non-negative and right-continuous in `t`;
* `option`: `v¹_t ≥ V^{1,A}_A(p_t)` (the firm can always reveal);
* `indiff`: `eq:mix:indifference`, `v¹_t = V^{1,A}_A(p_t)` whenever `g_t > 0`.
The constraints `v⁰, v¹ ∈ (0, v)`, `v⁰ < v¹` of the paper are omitted; this only weakens the
hypotheses of `prop_charmix`. -/
structure MixedEqPath (a v r : ℝ) (V1A V1B V0B : ℝ → ℝ) (p E0 E1 G v0 v1 : ℝ → ℝ) : Prop where
  belief : MarkovBeliefPath p E0 E1 G
  v1_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt v1
    (-(a / 2 * E1 (p t) ^ 2 + G (p t) * V1B (p t) - (r + G (p t) + p t * E1 (p t)) * v1 t))
    (Ici t) t
  foc1 : ∀ t, 0 ≤ t → a * E1 (p t) = v - v1 t
  v0_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt v0
    (-(a / 2 * E0 (p t) ^ 2 + G (p t) * V0B (p t) - (r + G (p t) + p t * E1 (p t)) * v0 t))
    (Ici t) t
  foc0 : ∀ t, 0 ≤ t → a * E0 (p t) = v1 t - v0 t
  v1_cont : ContinuousOn v1 (Ici 0)
  G_nonneg : ∀ t, 0 ≤ t → 0 ≤ G (p t)
  G_rcont : ∀ t, 0 ≤ t → ContinuousWithinAt (fun s => G (p s)) (Ici t) t
  option : ∀ t, 0 ≤ t → V1A (p t) ≤ v1 t
  indiff : ∀ t, 0 ≤ t → 0 < G (p t) → v1 t = V1A (p t)

/-- The end of the revelation phase, `T = inf {T₀ ≥ 0 : g_t = 0 for all t ≥ T₀}`
(as in Lemma F.2 `lem:postponeRcor`). -/
noncomputable def revEnd (g : ℝ → ℝ) : ℝ := sInf {T₀ | 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → g t = 0}

/-- Properties of `revEnd` for a non-negative, right-continuous hazard that eventually vanishes
and is positive somewhere: `T > 0`, `g = 0` on `[T, ∞)`, and `g > 0` at times arbitrarily close
to `T` from the left. -/
theorem revEnd_spec {g : ℝ → ℝ} (hnn : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hrc : ∀ t, 0 ≤ t → ContinuousWithinAt g (Ici t) t) (hev : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → g t = 0)
    (hpos : ∃ t, 0 ≤ t ∧ 0 < g t) :
    0 < revEnd g ∧ (∀ t, revEnd g ≤ t → g t = 0) ∧
      ∀ ε, 0 < ε → ε ≤ revEnd g → ∃ s, revEnd g - ε < s ∧ s < revEnd g ∧ 0 < g s := by
  set A := {T₀ | 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → g t = 0}
  have hne : A.Nonempty := hev
  have hbdd : BddBelow A := ⟨0, fun x hx => hx.1⟩
  set T := revEnd g
  have hT0 : 0 ≤ T := le_csInf hne fun x hx => hx.1
  have hgt : ∀ t, T < t → g t = 0 := by
    intro t ht
    obtain ⟨T₀, hT₀, hlt⟩ := exists_lt_of_csInf_lt hne ht
    exact hT₀.2 t hlt.le
  have hT : g T = 0 := by
    have h1 : Tendsto g (𝓝[>] T) (𝓝 (g T)) := (hrc T hT0).mono Ioi_subset_Ici_self
    have h2 : Tendsto g (𝓝[>] T) (𝓝 0) :=
      tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with t ht
                                    using (hgt t ht).symm)
    exact tendsto_nhds_unique h1 h2
  have hge : ∀ t, T ≤ t → g t = 0 := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [← h]; exact hT
    · exact hgt t h
  obtain ⟨t0, ht0, hgt0⟩ := hpos
  have hTpos : 0 < T := by
    by_contra hle
    have := hge t0 (le_trans (not_lt.1 hle) ht0)
    linarith
  refine ⟨hTpos, hge, fun ε hε hεT => ?_⟩
  by_contra hno
  push Not at hno
  have hmem : T - ε / 2 ∈ A := by
    refine ⟨by linarith, fun t ht => ?_⟩
    rcases lt_or_ge t T with h | h
    · exact le_antisymm (hno t (by linarith) h) (hnn t (by linarith))
    · exact hge t h
  have h3 : T ≤ T - ε / 2 := csInf_le hbdd hmem
  linarith

/-- **Proposition 12 `prop:charmix`, the part that needs no monotonicity input.** Let
`(p, E0, E1, G, v0, v1)` satisfy the equilibrium conditions `MixedEqPath`, and suppose the
equilibrium involves randomization (`g_t > 0` for some `t`). Inputs:
* `hNR` (analytic: Proposition 2 `prop:uniqeq` uniqueness applied to the time-shifted path; a
  hypothesis here, proved for equilibrium paths as `IsEqPath.v1_eq` in `MainTheorem.lean`): once revelation has stopped for good (`g = 0` on `[T₀, ∞)`), the continuation is the
  private-information game, `v¹_t = V^1_S(p_t)`;
* `hconv` (analytic, Proposition 3 `prop:eincdec` for that continuation): the belief converges
  to `p*_S`;
* `hV1A`: `V^{1,A}_A` has derivative `V1A'` within `[0, ∞)` at every `p ∈ [0, 1)` (a right
  derivative at `p = 0`); `a E^{1,A}_A = v − V^{1,A}_A` (`eq:ODE1p:efforts`);
* `hstop` — **a conclusion of Proposition 12 taken as a hypothesis here** ((iii); Lemma F.3
  `nlem:mixing` (i)): `g_t = 0` from some time on. The paper derives it from N5 by a phase-plane
  argument for the planar mixing system; this is proved in `D4ii.lean` (`D4ii.D4ii_of_N5`;
  `NumericalReductions.N5_crit_iff` is the algebraic part).
Numerical inputs:
* `N2a` (N2(a), Lemma F.1 `nlem:vpCritical`): `V^{1,A}_A(p*_S) < V^1_S(p*_S)`;
* `N4` (N4, at the beliefs actually used): `V̄(p_t) < V^{1,B}_A(p_t)` for `t ∈ [0, T)`.
  Since `p_t ≤ p_T` and `p_T` is a zero of `D`, hence `< p*_BA` (N2(a)), N4 below the zeros of
  `D` discharges it (proved in Lean from the F2–F4 certificate: `F234.HN4w`,
  `MainTheoremF234.lean`).
Conclusion, with `T = revEnd g`: `T > 0`; (i) `V^{1,A}_A(p_T) = V^1_S(p_T)` and `p_T < p*_S`;
(iii) `g_t = 0` for `t ≥ T`; and `eq:revODEthetamix` at every `t ∈ [0, T)` from which the hazard
stays positive up to `T`. -/
theorem prop_charmix_core {a v r pS : ℝ} {V1A V1A' V1B V0B V1S E1A : ℝ → ℝ}
    {p E0 E1 G v0 v1 : ℝ → ℝ} (ha : 0 < a) (hE : MixedEqPath a v r V1A V1B V0B p E0 E1 G v0 v1)
    (hrand : ∃ t, 0 ≤ t ∧ 0 < G (p t))
    (hNR : ∀ T₀, 0 ≤ T₀ → (∀ t, T₀ ≤ t → G (p t) = 0) → ∀ t, T₀ ≤ t → v1 t = V1S (p t))
    (hconv : Tendsto p atTop (𝓝 pS))
    (hV1A : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt V1A (V1A' x) (Ici 0) x)
    (hE1A : ∀ x, a * E1A x = v - V1A x)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0)
    (N2a : V1A pS < V1S pS)
    (N4 : ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
      V1A (p t) + (1 - p t) * V1A' (p t) < V1B (p t)) :
    let T := revEnd fun t => G (p t)
    0 < T ∧ (V1A (p T) = V1S (p T) ∧ p T < pS) ∧
      (∀ t ∈ Ico 0 T, (∀ s ∈ Ico t T, 0 < G (p s)) →
        G (p t) = thetaMix a r (p t) (E0 (p t)) (E1A (p t)) (V1A (p t))
          (V1A (p t) + (1 - p t) * V1A' (p t)) (V1B (p t))) ∧
      ∀ t, T ≤ t → G (p t) = 0 := by
  intro T
  have hB := hE.belief
  obtain ⟨hTpos, hzero, hnear⟩ := revEnd_spec (g := fun t => G (p t)) hE.G_nonneg hE.G_rcont
    hstop hrand
  have hpT : p T ∈ Ico (0 : ℝ) 1 := ⟨hB.nonneg T hTpos.le, hB.lt_one T hTpos.le⟩
  -- (i) indifference at `T`, by continuity of `v¹ − V^{1,A}_A(p)`
  have hv1T : v1 T = V1A (p T) := by
    have hTn : Ici (0 : ℝ) ∈ 𝓝 T := Ici_mem_nhds hTpos
    have hc1 : ContinuousAt v1 T := hE.v1_cont.continuousAt hTn
    have hc2 : ContinuousAt (fun s => V1A (p s)) T := by
      have hcw : ContinuousWithinAt (fun s => V1A (p s)) (Ici 0) T :=
        ContinuousWithinAt.comp (g := V1A) (hV1A (p T) hpT).continuousWithinAt
          (hB.cont T (mem_Ici.2 hTpos.le)) (fun s hs => mem_Ici.2 (hB.nonneg s hs))
      exact hcw.continuousAt hTn
    by_contra hne
    have hev : ∀ᶠ s in 𝓝 T, v1 s - V1A (p s) ≠ 0 :=
      (hc1.sub hc2).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨s, hs1, hs2, hs3⟩ := hnear (min δ T) (lt_min hδ hTpos) (min_le_right _ _)
    have hs0 : 0 ≤ s := by have := min_le_right δ T; linarith
    have hds : dist s T < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      have := min_le_left δ T; linarith
    exact hball hds (sub_eq_zero.2 (hE.indiff s hs0 hs3))
  have hi1 : V1A (p T) = V1S (p T) := by
    rw [← hv1T]; exact hNR T hTpos.le hzero T le_rfl
  have hi2 : p T < pS := by
    have hle : p T ≤ pS := ge_of_tendsto hconv (by
      filter_upwards [eventually_ge_atTop T] with t ht
      exact hB.monotoneOn (mem_Ici.2 hTpos.le) (mem_Ici.2 (hTpos.le.trans ht)) ht)
    refine lt_of_le_of_ne hle ?_
    intro h
    rw [h] at hi1
    linarith
  refine ⟨hTpos, ⟨hi1, hi2⟩, fun t ht hposI => ?_, hzero⟩
  -- the formula `eq:revODEthetamix`, from indifference on `[t, T)`
  have ht0' : 0 ≤ t := ht.1
  have hpt : p t ∈ Ico (0 : ℝ) 1 := ⟨hB.nonneg t ht0', hB.lt_one t ht0'⟩
  have hind : ∀ s ∈ Ico t T, v1 s = V1A (p s) := fun s hs =>
    hE.indiff s (ht0'.trans hs.1) (hposI s hs)
  have hcomp := (hV1A (p t) hpt).comp t (hB.deriv t (mem_Ici.2 ht0'))
    (fun s hs => mem_Ici.2 (hB.nonneg s (ht0'.trans hs)))
  have hevq : v1 =ᶠ[𝓝[Ici t] t] (V1A ∘ p) := by
    filter_upwards [Ico_mem_nhdsGE ht.2] with s hs using hind s hs
  have h2 := hcomp.congr_of_eventuallyEq hevq (hind t ⟨le_rfl, ht.2⟩)
  have hderiv := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hE.v1_deriv t ht0') h2
  have hE1A' : E1A (p t) = (v - V1A (p t)) / a := by
    rw [eq_div_iff ha.ne', mul_comm]; exact hE1A (p t)
  have key := g_eq_thetaMix (a := a) (v := v) (r := r) (p := p t) (e0 := E0 (p t))
    (e1 := E1 (p t)) (g := G (p t)) (v1 := v1 t) (v1d := V1A' (p t) * drift E0 E1 G (p t))
    (VA := V1A (p t)) (V1B := V1B (p t)) (D := V1A' (p t)) ha (hind t ⟨le_rfl, ht.2⟩)
    (hE.foc1 t ht0') (by rw [← hderiv]; ring) (by unfold drift; ring)
    (ne_of_lt (N4 t ht))
  rw [key, hE1A']

/-- **Proposition 12 `prop:charmix`** (logical reduction). Hypotheses of
`prop_charmix_core`, plus
* `hdecr` — **a conclusion of Proposition 12 taken as a hypothesis here** ((ii), "the hazard
  decreases over time"; Lemma F.3 `nlem:mixing` (iii)): `t ↦ g_t` is strictly decreasing on
  `[0, T)`. The paper derives it from N6 (monotone hazard of the backward mixing solution from
  `p̄_M`, in `p`) and the identification of the path with that backward solution (Lemma F.2 (ii)
  `lem:postponeRcor`); both are proved in later modules (`IsEqPath.follows_mix` in
  `MainTheorem.lean`; N6 in `N6Wiring.lean`, `N6DataCert.lean`). Proposition 8 `nprop:alleq`
  needs only `g > 0` on `[0, T)`, which follows from the no-restart step (once the
  hazard reaches `0` it stays `0`) and N7(a), not from N6 (N6 is not among the hypotheses of
  `MainTheorem.prop_alleq_SM`).
Conclusion, with `T = revEnd g > 0`: (i) `V^{1,A}_A(p_T) = V^1_S(p_T)` and `p_T < p*_S`;
(ii) on `[0, T)` the hazard is positive, strictly decreasing and equals `eq:revODEthetamix`;
(iii) `g_t = 0` for `t ≥ T`. What is proved, rather than assumed: `T > 0`, (i), positivity on
`[0, T)` (from `hdecr` and `g ≥ 0`), and the formula. -/
theorem prop_charmix {a v r pS : ℝ} {V1A V1A' V1B V0B V1S E1A : ℝ → ℝ}
    {p E0 E1 G v0 v1 : ℝ → ℝ} (ha : 0 < a) (hE : MixedEqPath a v r V1A V1B V0B p E0 E1 G v0 v1)
    (hrand : ∃ t, 0 ≤ t ∧ 0 < G (p t))
    (hNR : ∀ T₀, 0 ≤ T₀ → (∀ t, T₀ ≤ t → G (p t) = 0) → ∀ t, T₀ ≤ t → v1 t = V1S (p t))
    (hconv : Tendsto p atTop (𝓝 pS))
    (hV1A : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivWithinAt V1A (V1A' x) (Ici 0) x)
    (hE1A : ∀ x, a * E1A x = v - V1A x)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0)
    (hdecr : StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))))
    (N2a : V1A pS < V1S pS)
    (N4 : ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
      V1A (p t) + (1 - p t) * V1A' (p t) < V1B (p t)) :
    let T := revEnd fun t => G (p t)
    0 < T ∧ (V1A (p T) = V1S (p T) ∧ p T < pS) ∧
      (∀ t ∈ Ico 0 T, 0 < G (p t) ∧
        G (p t) = thetaMix a r (p t) (E0 (p t)) (E1A (p t)) (V1A (p t))
          (V1A (p t) + (1 - p t) * V1A' (p t)) (V1B (p t))) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 T) ∧ ∀ t, T ≤ t → G (p t) = 0 := by
  intro T
  obtain ⟨hTpos, hi, hform, hzero⟩ :=
    prop_charmix_core ha hE hrand hNR hconv hV1A hE1A hstop N2a N4
  have hposI : ∀ t ∈ Ico 0 T, 0 < G (p t) := by
    intro t ht
    have hm : (t + T) / 2 ∈ Ico 0 T := ⟨by linarith [ht.1, ht.2], by linarith [ht.2]⟩
    have := hdecr ht hm (by linarith [ht.2])
    have := hE.G_nonneg ((t + T) / 2) hm.1
    simp only at *
    linarith
  exact ⟨hTpos, hi, fun t ht => ⟨hposI t ht, hform t ht fun s hs =>
    hposI s ⟨ht.1.trans hs.1, hs.2⟩⟩, hdecr, hzero⟩

end RevealingRR.Revelation
