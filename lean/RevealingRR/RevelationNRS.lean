import RevealingRR.Revelation
import RevealingRR.AsymmetricDynamics

/-!
# Proposition 9 `prop:NRS`, second part: never reveal second

This file formalizes a short complete proof of the second part, which needs neither Lemma SE.3
`lem:EAB` nor `p ≤ p*_{BA}`.

Setting (after firm `A` has revealed its breakthrough; time `t ≥ 0`, values prior to `B`'s
revelation, all as explicit inputs at the HJB level, as in `Revelation.lean`):
* `g t ≥ 0`: firm `B`'s revelation hazard (from `A`'s perspective), arbitrary;
* `p t ∈ [0, 1)`: `A`'s belief that `B` has a breakthrough;
* `w t`: `B`'s equilibrium continuation value in state 1, with effort `a e^{1,B} = v − w`
  (first-order condition) and `w ≥ v^{11}_C` (`B` can reveal at any time, which yields the
  complete-information value `v^{11}_C`);
* `V t`, `e1A t`: `A`'s value and effort, solving the HJB relation
  `−V̇ = max_e {v e − a e²/2 − e V} + g (v^{11}_C − V) − (r + p e^{1,B}) V`;
* `W t`, `eW t`: `B`'s value and effort if it never reveals,
  `−Ẇ = max_e {v e − a e²/2 − e W} − (r + e^{1,A}) W`;
* complete information `(1,1)`: `a e^{11}_C = v − v^{11}_C`,
  `(r + e^{11}_C) v^{11}_C = a (e^{11}_C)²/2`.

## Results
* `pos_of_linODE` (`Common.lean`): a solution of `u̇ = k u − f` with `k ≥ c > 0`, `f > 0`, bounded
  below, is positive (the "bounded solution `∫ e^{−∫k} f > 0`" step of the proof, proved by a barrier
  argument instead of the integral formula).
* `prop_NRS_part2`: `V > v^{11}_C` and `e^{1,A} < e^{11}_C` at all times; `W > v^{11}_C` at all
  times; and, if `B` reveals only when revealing is optimal (`g > 0 ⇒ w ≤ v^{11}_C`) and never
  revealing is a feasible strategy (`W ≤ w`), then `g ≡ 0`.
-/

namespace RevealingRR.Revelation

open Set Filter Topology

/-- The first-order condition of the HJB relation also when `w = U` (then `e₀ = 0`). -/
theorem HJBRel.foc_of_le {a r U J₁ h₁ J₂ h₂ w wd e₀ : ℝ} (ha : 0 < a) (hwU : w ≤ U)
    (h : HJBRel a r U J₁ h₁ J₂ h₂ w wd e₀) :
    a * e₀ = U - w ∧ -wd = a / 2 * e₀ ^ 2 + J₁ * h₁ + J₂ * h₂ - (r + h₁ + h₂) * w := by
  rcases hwU.lt_or_eq with hlt | heq
  · exact (HJBRel_iff ha hlt).1 h
  · have h0 := h.eq_zero_of_le ha heq.ge
    obtain ⟨-, hq, -⟩ := h
    subst h0
    refine ⟨by rw [heq]; ring, ?_⟩
    rw [hq]; unfold hjbObj; ring

/-- **Proposition 9 `prop:NRS`, second part**.
After firm `A` has revealed, fix any revelation hazard `g ≥ 0` of firm `B` and `A`'s belief path
`p ∈ [0, 1)`. Since `B` can reveal at any time, its equilibrium value is `w ≥ v^{11}_C`, so its
effort is `e^{1,B} ≤ e^{11}_C`. Then:
1. `A`'s value is `V > v^{11}_C`, so `A`'s effort is `e^{1,A} < e^{11}_C`;
2. `B`'s value from never revealing is `W > v^{11}_C` at every date: `B` strictly prefers not to
   reveal;
3. hence, if `B` reveals only when that is optimal (`g t > 0 ⇒ w t ≤ v^{11}_C`; with
   `g = (1 − p) e⁰ ĝ + p λ` of `revHazard_eq`, either part being positive requires a firm in
   state 1 to weakly prefer revealing) and `W ≤ w` (never revealing is a feasible strategy),
   then `g ≡ 0`: the continuation is the game of Section `sec:ass`, with `V^{1,B}_A > v^{11}_C`.

Inputs: the values are bounded (`0 ≤ V, W ≤ v`, `w ≤ v`), continuous, and satisfy the HJB
relations (`HJBRel`) with right derivatives `V'`, `W'`; complete-information `(1,1)`:
`a e^{11}_C = v − v^{11}_C`, `(r + e^{11}_C) v^{11}_C = a (e^{11}_C)²/2`, `e^{11}_C > 0`. -/
theorem prop_NRS_part2 {a v r e11 v11 : ℝ} {g p e1A e1B w V V' W W' eW : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r)
    (he11 : 0 < e11) (hfoc11 : a * e11 = v - v11) (hstat11 : (r + e11) * v11 = a / 2 * e11 ^ 2)
    (hp : ∀ t, 0 ≤ t → 0 ≤ p t ∧ p t < 1) (hg : ∀ t, 0 ≤ t → 0 ≤ g t)
    (hwrev : ∀ t, 0 ≤ t → v11 ≤ w t) (hwv : ∀ t, 0 ≤ t → w t ≤ v)
    (hfocB : ∀ t, 0 ≤ t → a * e1B t = v - w t)
    (hVc : ContinuousOn V (Ici 0)) (hVd : ∀ t, 0 ≤ t → HasDerivWithinAt V (V' t) (Ici t) t)
    (hV : ∀ t, 0 ≤ t → 0 ≤ V t ∧ V t ≤ v)
    (hVhjb : ∀ t, 0 ≤ t → HJBRel a r v v11 (g t) 0 (p t * e1B t) (V t) (V' t) (e1A t))
    (hWc : ContinuousOn W (Ici 0)) (hWd : ∀ t, 0 ≤ t → HasDerivWithinAt W (W' t) (Ici t) t)
    (hW : ∀ t, 0 ≤ t → 0 ≤ W t ∧ W t ≤ v)
    (hWhjb : ∀ t, 0 ≤ t → HJBRel a r v 0 (e1A t) 0 0 (W t) (W' t) (eW t)) :
    (∀ t, 0 ≤ t → v11 < V t ∧ e1A t < e11) ∧ (∀ t, 0 ≤ t → v11 < W t) ∧
      ((∀ t, 0 ≤ t → W t ≤ w t) → (∀ t, 0 ≤ t → 0 < g t → w t ≤ v11) →
        ∀ t, 0 ≤ t → g t = 0 ∧ v11 < w t) := by
  -- complete information: `0 < v^{11}_C < v`
  have hv11 : 0 < v11 := by
    have : 0 < (r + e11) * v11 := by rw [hstat11]; positivity
    exact pos_of_mul_pos_right this (by linarith)
  have hv11v : v11 < v := by nlinarith
  have hsq11 : (v - v11) ^ 2 = 2 * a * ((r + e11) * v11) := by
    rw [hstat11, ← hfoc11]; ring
  -- `B`'s effort: `0 ≤ e^{1,B} ≤ e^{11}_C`
  have he1B : ∀ t, 0 ≤ t → 0 ≤ e1B t ∧ e1B t ≤ e11 := by
    intro t ht
    have h1 := hfocB t ht; have h2 := hwrev t ht; have h3 := hwv t ht
    constructor
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
  -- 1. `A`'s value
  have hA : ∀ t, 0 ≤ t → a * e1A t = v - V t ∧
      -V' t = a / 2 * e1A t ^ 2 + v11 * g t - (r + g t + p t * e1B t) * V t := by
    intro t ht
    obtain ⟨h1, h2⟩ := (hVhjb t ht).foc_of_le ha (hV t ht).2
    exact ⟨h1, by rw [h2]; ring⟩
  have hVpos : ∀ t, 0 ≤ t → 0 < V t - v11 := by
    refine pos_of_linODE (u' := V') (B := -v11) (c := r)
      (k := fun t => r + g t + p t * e1B t + (2 * v - V t - v11) / (2 * a))
      (f := fun t => (e11 - p t * e1B t) * v11) hr (hVc.sub continuousOn_const)
      (fun t ht => (hVd t ht).sub_const v11) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => by linarith [(hV t ht).1])
    · obtain ⟨h1, h2⟩ := hA t ht
      have hsq : (v - V t) ^ 2 = a ^ 2 * e1A t ^ 2 := by rw [← h1]; ring
      field_simp
      linear_combination (-2 * a) * h2 + hsq - hsq11
    · have := hg t ht; have := (hp t ht).1; have := (he1B t ht).1; have := (hV t ht).2
      have : 0 ≤ (2 * v - V t - v11) / (2 * a) := div_nonneg (by linarith) (by positivity)
      have : 0 ≤ p t * e1B t := mul_nonneg (hp t ht).1 (he1B t ht).1
      change r ≤ r + g t + p t * e1B t + (2 * v - V t - v11) / (2 * a)
      linarith
    · have h1 : p t * e1B t ≤ p t * e11 := mul_le_mul_of_nonneg_left (he1B t ht).2 (hp t ht).1
      have h2 : p t * e11 < e11 := by nlinarith [(hp t ht).2]
      exact mul_pos (by linarith) hv11
  have hVA : ∀ t, 0 ≤ t → v11 < V t ∧ e1A t < e11 := by
    intro t ht
    have h1 := hVpos t ht
    refine ⟨by linarith, ?_⟩
    have := (hA t ht).1
    by_contra h; push Not at h; nlinarith
  have he1A0 : ∀ t, 0 ≤ t → 0 ≤ e1A t := by
    intro t ht
    have := (hA t ht).1; have := (hV t ht).2
    by_contra h; push Not at h; nlinarith
  -- 2. `B`'s value from never revealing
  have hB : ∀ t, 0 ≤ t → a * eW t = v - W t ∧
      -W' t = a / 2 * eW t ^ 2 - (r + e1A t) * W t := by
    intro t ht
    obtain ⟨h1, h2⟩ := (hWhjb t ht).foc_of_le ha (hW t ht).2
    exact ⟨h1, by rw [h2]; ring⟩
  have hWpos : ∀ t, 0 ≤ t → 0 < W t - v11 := by
    refine pos_of_linODE (u' := W') (B := -v11) (c := r)
      (k := fun t => r + e1A t + (2 * v - W t - v11) / (2 * a))
      (f := fun t => (e11 - e1A t) * v11) hr (hWc.sub continuousOn_const)
      (fun t ht => (hWd t ht).sub_const v11) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      (fun t ht => by linarith [(hW t ht).1])
    · obtain ⟨h1, h2⟩ := hB t ht
      have hsq : (v - W t) ^ 2 = a ^ 2 * eW t ^ 2 := by rw [← h1]; ring
      field_simp
      linear_combination (-2 * a) * h2 + hsq - hsq11
    · have := he1A0 t ht; have := (hW t ht).2
      have : 0 ≤ (2 * v - W t - v11) / (2 * a) := div_nonneg (by linarith) (by positivity)
      change r ≤ r + e1A t + (2 * v - W t - v11) / (2 * a)
      linarith
    · exact mul_pos (by linarith [(hVA t ht).2]) hv11
  refine ⟨hVA, fun t ht => by linarith [hWpos t ht], fun hopt hmix t ht => ?_⟩
  -- 3. no revelation
  have hw : v11 < w t := by linarith [hWpos t ht, hopt t ht]
  refine ⟨?_, hw⟩
  rcases (hg t ht).lt_or_eq with h | h
  · exact absurd (hmix t ht h) (not_le.2 hw)
  · exact h.symm

end RevealingRR.Revelation
