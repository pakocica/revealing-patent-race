import Mathlib

/-!
# Belief law of motion (equation (3) `eq:dotpt`, Lemma A.2 `lem:lom`; definition (2) `eq:belief`)

Firm `j`'s progress is a pure-jump process `0 → 1 → 2` whose jump hazards are the firm's
efforts: `e0 t` while in state 0 and `e1 t` while in state 1. Along the path on which the race
is still running, these effort paths are deterministic functions of time (in an MPBE they are
functions of the deterministic belief path). The rival's posterior `eq:belief` is

  `p_t = Pr[k_t = 1 | k_t < 2] = Pr[k_t = 1] / (Pr[k_t = 0] + Pr[k_t = 1])`.

## Modelling choices

* Effort paths `e0 e1 : ℝ → ℝ` are continuous (the paper allows right-continuous paths; at
  points of continuity the result is the same) and `e0 ≥ 0`. The initial belief is
  `p₀ = Pr[k_0 = 1] ∈ [0,1]` (the paper's `hat p`; `p₀ = 0` in the main game).
* The state probabilities are not derived from a measure-theoretic construction of the jump
  process; they are *defined* by the standard hazard-rate formulas, which is what "effort is the
  hazard rate of a breakthrough" means:
  - `prob0 t = Pr[k_t = 0] = (1 − p₀) · exp(−∫₀ᵗ e0)` (no first breakthrough by `t`);
  - `prob1 t = Pr[k_t = 1] = p₀ · exp(−∫₀ᵗ e1)
       + (1 − p₀) ∫₀ᵗ e0(s) exp(−∫₀ˢ e0) · exp(−∫ₛᵗ e1) ds`
    (first breakthrough at `s`, with density `e0(s) exp(−∫₀ˢ e0)`, and no second one in `(s,t]`).
* The posterior is the ratio `posterior = prob1 / (prob0 + prob1)`; the denominator is the
  survival probability `Pr[k_t < 2]` (the rival has not patented), which is the only event the
  observing firm conditions on.

## Results

* `prob0_hasDerivAt`, `prob1_hasDerivAt`: the Kolmogorov forward equations
  `π̇₀ = −e0 π₀`, `π̇₁ = e0 π₀ − e1 π₁` are *derived* from the formulas (FTC);
* `belief_hasDerivAt_of_forward`: any `π₀, π₁` obeying those equations give
  `d/dt [π₁/(π₀+π₁)] = (1 − p)(e0 − p e1)`;
* `lem_dotpt`: the posterior satisfies `ṗ_t = (1 − p_t)(e0_t − p_t e1_t)` for all `t ≥ 0`
  (equation (3) `eq:dotpt`), with `posterior_zero`: `p_0 = p₀`.
-/

namespace RevealingRR.Belief

open Real

/-- Cumulative hazard `∫₀ᵗ e`. -/
noncomputable def cumHaz (e : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, e s

/-- `Pr[k_t = 0]`: initially in state 0 (probability `1 − p₀`) and no breakthrough by `t`. -/
noncomputable def prob0 (e0 : ℝ → ℝ) (p₀ t : ℝ) : ℝ := (1 - p₀) * exp (-cumHaz e0 t)

/-- `Pr[k_t = 1]`: either initially in state 1 and no second breakthrough by `t`, or the first
breakthrough at some `s ∈ (0, t]` (density `e0 s · exp(−∫₀ˢ e0)`) and no second one in `(s, t]`. -/
noncomputable def prob1 (e0 e1 : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  p₀ * exp (-cumHaz e1 t) +
    (1 - p₀) * ∫ s in (0 : ℝ)..t, e0 s * exp (-cumHaz e0 s) * exp (-∫ u in s..t, e1 u)

/-- The rival's posterior `eq:belief`: `p_t = Pr[k_t = 1 | k_t < 2]`. -/
noncomputable def posterior (e0 e1 : ℝ → ℝ) (p₀ t : ℝ) : ℝ :=
  prob1 e0 e1 p₀ t / (prob0 e0 p₀ t + prob1 e0 e1 p₀ t)

variable {e0 e1 : ℝ → ℝ} {p₀ : ℝ}

theorem hasDerivAt_cumHaz {e : ℝ → ℝ} (he : Continuous e) (t : ℝ) :
    HasDerivAt (cumHaz e) (e t) t :=
  (he.integral_hasStrictDerivAt 0 t).hasDerivAt

theorem continuous_cumHaz {e : ℝ → ℝ} (he : Continuous e) : Continuous (cumHaz e) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_cumHaz he t).continuousAt

/-- Kolmogorov forward equation for state 0: `d/dt Pr[k_t = 0] = −e0_t Pr[k_t = 0]`. -/
theorem prob0_hasDerivAt (he0 : Continuous e0) (t : ℝ) :
    HasDerivAt (prob0 e0 p₀) (-e0 t * prob0 e0 p₀ t) t := by
  have h := ((hasDerivAt_cumHaz he0 t).neg.exp).const_mul (1 - p₀)
  unfold prob0
  convert h using 1
  simp only [Pi.neg_apply]
  ring

/-- `∫ₛᵗ e1 = ∫₀ᵗ e1 − ∫₀ˢ e1`, which lets us factor `exp(−∫₀ᵗ e1)` out of `prob1`. -/
theorem prob1_eq (he1 : Continuous e1) (t : ℝ) :
    prob1 e0 e1 p₀ t = exp (-cumHaz e1 t) *
      (p₀ + (1 - p₀) * ∫ s in (0 : ℝ)..t, e0 s * exp (-cumHaz e0 s) * exp (cumHaz e1 s)) := by
  have key : ∀ s, e0 s * exp (-cumHaz e0 s) * exp (-∫ u in s..t, e1 u) =
      exp (-cumHaz e1 t) * (e0 s * exp (-cumHaz e0 s) * exp (cumHaz e1 s)) := by
    intro s
    have hsub : ∫ u in s..t, e1 u = cumHaz e1 t - cumHaz e1 s := by
      unfold cumHaz
      rw [intervalIntegral.integral_interval_sub_left (he1.intervalIntegrable _ _)
        (he1.intervalIntegrable _ _)]
    rw [hsub, show -(cumHaz e1 t - cumHaz e1 s) = -cumHaz e1 t + cumHaz e1 s by ring, exp_add]
    ring
  unfold prob1
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- Kolmogorov forward equation for state 1:
`d/dt Pr[k_t = 1] = e0_t Pr[k_t = 0] − e1_t Pr[k_t = 1]`. -/
theorem prob1_hasDerivAt (he0 : Continuous e0) (he1 : Continuous e1) (t : ℝ) :
    HasDerivAt (prob1 e0 e1 p₀) (e0 t * prob0 e0 p₀ t - e1 t * prob1 e0 e1 p₀ t) t := by
  have hg : Continuous fun s => e0 s * exp (-cumHaz e0 s) * exp (cumHaz e1 s) := by
    have := continuous_cumHaz he0
    have := continuous_cumHaz he1
    fun_prop
  have hI := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hE := (hasDerivAt_cumHaz he1 t).neg.exp
  have h := hE.mul ((hI.const_mul (1 - p₀)).const_add p₀)
  convert h using 1
  · funext s; simp only [Pi.mul_apply, Pi.neg_apply]; exact prob1_eq he1 s
  rw [prob1_eq he1 t]
  unfold prob0
  simp only [Pi.neg_apply]
  have : exp (-cumHaz e1 t) * exp (cumHaz e1 t) = 1 := by rw [← exp_add]; simp
  linear_combination (-(1 - p₀) * e0 t * exp (-cumHaz e0 t)) * this

/-- The survival probability `Pr[k_t < 2]` decays at the patenting hazard:
`d/dt (π₀ + π₁) = −e1_t π₁`, i.e. the conditional hazard of patenting is `p_t e1_t`. -/
theorem survival_hasDerivAt (he0 : Continuous e0) (he1 : Continuous e1) (t : ℝ) :
    HasDerivAt (fun s => prob0 e0 p₀ s + prob1 e0 e1 p₀ s) (-e1 t * prob1 e0 e1 p₀ t) t := by
  convert (prob0_hasDerivAt (p₀ := p₀) he0 t).add (prob1_hasDerivAt he0 he1 t) using 1
  ring

/-- **Bayes step.** If `π₀, π₁` satisfy the forward equations `π̇₀ = −a₀ π₀`,
`π̇₁ = a₀ π₀ − a₁ π₁` at `t` and `π₀ + π₁ ≠ 0`, then `p = π₁ / (π₀ + π₁)` satisfies
`ṗ = (1 − p)(a₀ − p a₁)` at `t`. -/
theorem belief_hasDerivAt_of_forward {π₀ π₁ : ℝ → ℝ} {a₀ a₁ t : ℝ}
    (h₀ : HasDerivAt π₀ (-a₀ * π₀ t) t) (h₁ : HasDerivAt π₁ (a₀ * π₀ t - a₁ * π₁ t) t)
    (hS : π₀ t + π₁ t ≠ 0) :
    HasDerivAt (fun s => π₁ s / (π₀ s + π₁ s))
      ((1 - π₁ t / (π₀ t + π₁ t)) * (a₀ - π₁ t / (π₀ t + π₁ t) * a₁)) t := by
  have h := h₁.div (h₀.add h₁) hS
  convert h using 1
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The survival probability `Pr[k_t < 2] = prob0 + prob1` is positive for `t ≥ 0`. -/
theorem survival_pos (he0nn : ∀ s, 0 ≤ e0 s) (hp₀ : p₀ ∈ Set.Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : 0 < prob0 e0 p₀ t + prob1 e0 e1 p₀ t := by
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, e0 s * exp (-cumHaz e0 s) * exp (-∫ u in s..t, e1 u) :=
    intervalIntegral.integral_nonneg ht fun s _ => by have := he0nn s; positivity
  obtain ⟨h0, h1⟩ := hp₀
  unfold prob0 prob1
  have a := exp_pos (-cumHaz e0 t)
  have b := exp_pos (-cumHaz e1 t)
  rcases eq_or_lt_of_le h1 with h1 | h1
  · subst h1; simp only [sub_self, zero_mul, add_zero, one_mul, zero_add]; exact b
  · have : 0 < (1 - p₀) * exp (-cumHaz e0 t) := mul_pos (by linarith) a
    nlinarith [mul_nonneg h0 b.le, mul_nonneg (sub_nonneg.2 h1.le) hI]

/-- Initial condition: `p_0 = p₀`. -/
theorem posterior_zero : posterior e0 e1 p₀ 0 = p₀ := by
  simp [posterior, prob0, prob1, cumHaz]

/-- **The law of motion of beliefs (equation (3) `eq:dotpt`).** For continuous effort paths with
`e0 ≥ 0` and an initial belief `p₀ ∈ [0,1]`, the Bayesian posterior `p_t = Pr[k_t = 1 | k_t < 2]` is
differentiable at every `t ≥ 0` with `ṗ_t = (1 − p_t)(e0_t − p_t e1_t)`. -/
theorem lem_dotpt (he0 : Continuous e0) (he1 : Continuous e1) (he0nn : ∀ s, 0 ≤ e0 s)
    (hp₀ : p₀ ∈ Set.Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (posterior e0 e1 p₀)
      ((1 - posterior e0 e1 p₀ t) * (e0 t - posterior e0 e1 p₀ t * e1 t)) t :=
  belief_hasDerivAt_of_forward (prob0_hasDerivAt he0 t) (prob1_hasDerivAt he0 he1 t)
    (survival_pos (e1 := e1) he0nn hp₀ ht).ne'

end RevealingRR.Belief
