import RevealingRR.ModelNecessity
import RevealingRR.ModelBounds

/-!
# Symmetric MPBE ⇔ Problem 1 `prob:ODEsyme`

Statements `SymNecessityStatement` (P5.1) and `SymSufficiencyStatement` (P5.2) of
`ModelInterface.lean`. The game is the private‑information race of Section
`sec:priv:unknown` (Section 5) at `a = v = 1`, `r = ρ`; Problem 1 `prob:ODEsyme`
(equations (32)–(34) `eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`, `Symmetric.Prob1Sol`) is derived in
Appendix C (`apdx:value`) from the HJB equations with the first‑order condition `eq:priv:foc`.

## Necessity (`symNecessity`)

From `val1`/`opt1` (state 1, up‑value `1`) and `val0`/`opt0` with `W = v1` (state 0, up‑value
`v1`), P3.1 (`hjbEq_of_opt`) gives the HJB equations with right derivatives. The constraints
`0 < v⁰ < v¹ < 1` are proved:
* `v¹ < 1`: `payoff_lt_U` (the flow `e − e²/2` is below `ρ + e + h`);
* `v¹ > 0`: `opt1` against the constant effort `1` (`payoff_pos_of_const`);
* `v⁰ < v¹`: with `e¹ = 1 − v¹` (first‑order condition), `D = v¹ − v⁰` solves
  `Ḋ = (ρ + e⁰ + h) D − (e¹² + e⁰²)/2` and `e¹ > 0`, so `D > 0` (`Common.pos_of_linODE`);
* `v⁰ > 0`: `opt0` against the deviation "effort `v¹_s` at `s`", whose flow is `(v¹)²/2 > 0`.
Then the first‑order conditions `e¹ = 1 − v¹`, `e⁰ = v¹ − v⁰` (`HJBEq.foc_of_le`) make the
efforts continuous, hence the right derivatives continuous, hence two‑sided for `t > 0`
(`Sym.hasDerivAt_of_rderiv`): `Prob1Sol` wants `HasDerivWithinAt … (Ici 0) t`.

## Sufficiency (`symSufficiency`)

`σ := ⟨E¹, E⁰⟩` from the Markov property, `v¹ = 1 − e¹`, `v⁰ = 1 − e¹ − e⁰`. The HJB objective
is `F¹ − (e − e¹)²/2` (state 1) and `F¹ + F⁰ − (e − e⁰)²/2` (state 0), so the HJB inequalities
hold with equality at the equilibrium efforts; P2.1 gives `opt1`, `opt0` (after P1.6 for
`W ≤ v¹`), P2.3 gives `val1`, `val0`.

`prob1Sol_iff_isSymMPBE` packages both directions.

## Premises

Statements taken as hypotheses (this file imports `ModelNecessity`, not `ModelPayoff`,
`ModelVerification`): necessity uses `PayoffBoundStatement` (P1.2), `PayoffBellmanStatement`
(P1.3), `PayoffLocalStatement` (P1.4), `PayoffDerivStatement` (P1.5),
`OneShotAdmissibleStatement` (P1.7); sufficiency uses `PayoffMonoStatement` (P1.6),
`VerificationStatement` (P2.1), `VerificationEqStatement` (P2.3). All are proved in
`ModelPayoff.lean` (`payoff_bound`, …, `oneShot_admissible`) and `ModelVerification.lean`
(`verification`, `verificationEq`, from `payoff_integrable`). The prior bounds
`0 ≤ ph < 1` of P5.1 are not used (`bayes` provides `p ∈ [0, 1)`).
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (drift)
open RevealingRR.Symmetric (F1 F0 Fp Prob1Sol)

namespace Sym

/-! ## Two‑sided derivatives from continuous right derivatives -/

/-- A function continuous on `[0, ∞)` with right derivative `f' s` at every `s ≥ 0`, where `f'` is
continuous on `[0, ∞)`, is differentiable at every `t > 0` with derivative `f' t`. (On
`[t/2, t + 1]` it agrees with `f(t/2) + ∫_{t/2}^x f'`, which has the same right derivatives:
`eq_of_has_deriv_right_eq`; then the FTC.) -/
theorem hasDerivAt_of_rderiv {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici s) s) (hf' : ContinuousOn f' (Ici 0))
    {t : ℝ} (ht : 0 < t) : HasDerivAt f (f' t) t := by
  have ha : 0 < t / 2 := by positivity
  have hat : t / 2 < t := by linarith
  have hFd : ∀ x, 0 < x →
      HasDerivAt (fun x => f (t / 2) + ∫ y in t / 2..x, f' y) (f' x) x := by
    intro x hx
    have hii : IntervalIntegrable f' volume (t / 2) x :=
      (hf'.mono fun y (hy : y ∈ uIcc (t / 2) x) => by
        rw [mem_uIcc] at hy
        rcases hy with hy | hy <;> simp only [mem_Ici] <;> linarith [hy.1]).intervalIntegrable
    have hsm : StronglyMeasurableAtFilter f' (𝓝 x) :=
      (hf'.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi x hx
    have hca : ContinuousAt f' x := hf'.continuousAt (Ici_mem_nhds hx)
    exact (intervalIntegral.integral_hasDerivAt_right hii hsm hca).const_add (f (t / 2))
  have heq : ∀ y ∈ Icc (t / 2) (t + 1), f y = f (t / 2) + ∫ z in t / 2..y, f' z := by
    refine eq_of_has_deriv_right_eq (f' := f') (fun x hx => hd x (ha.le.trans hx.1))
      (fun x hx => (hFd x (ha.trans_le hx.1)).hasDerivWithinAt)
      (hf.mono fun y hy => ha.le.trans hy.1)
      (fun y hy => (hFd y (ha.trans_le hy.1)).continuousAt.continuousWithinAt) ?_
    simp
  have hev : f =ᶠ[𝓝 t] fun x => f (t / 2) + ∫ y in t / 2..x, f' y := by
    filter_upwards [Icc_mem_nhds hat (by linarith : t < t + 1)] with y hy using heq y hy
  exact (hFd t ht).congr_of_eventuallyEq hev

/-- The form `Prob1Sol` needs: under the hypotheses of `hasDerivAt_of_rderiv`, `f` has the
derivative `f' t` within `[0, ∞)` at every `t ≥ 0` (right derivative at `0`, two‑sided for
`t > 0`). -/
theorem hasDerivWithinAt_Ici_zero {f f' : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hd : ∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici s) s) (hf' : ContinuousOn f' (Ici 0)) :
    ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t := by
  intro t ht
  rcases ht.lt_or_eq with ht | rfl
  · exact (hasDerivAt_of_rderiv hf hd hf' ht).hasDerivWithinAt
  · exact hd 0 le_rfl

/-! ## The rival's patenting hazard -/

/-- The rival's patenting hazard `p_t E¹(p_t)` (`symHazard`) is admissible when the belief path
is Bayes‑consistent (continuous, in `[0, 1)`) and the state‑1 effort path is admissible. -/
theorem symHazard_admissible {ph : ℝ} {σ : SymStrategy} {G p : ℝ → ℝ}
    (hb : BayesPath ph σ.E0 σ.E1 G p) (h1 : AdmissiblePath (σ.E1 ∘ p)) :
    AdmissiblePath (symHazard σ p) where
  meas := (hb.cont.aestronglyMeasurable measurableSet_Ici).mul h1.meas
  nonneg := fun s hs => mul_nonneg (hb.nonneg s hs) (h1.nonneg s hs)
  bdd := by
    obtain ⟨M, hM⟩ := h1.bdd
    exact ⟨M, fun s hs =>
      (mul_le_of_le_one_left (h1.nonneg s hs) (hb.lt_one s hs).le).trans (hM s hs)⟩
  rcont := fun s hs => ((hb.cont s hs).mono (Ici_subset_Ici.2 hs)).mul (h1.rcont s hs)

/-! ## Necessity: the analytic core -/

/-- **Necessity core**, stated for effort paths `e¹`, `e⁰`, a hazard `h = p e¹` and a belief
path `p` with the law of motion of beliefs (equation (3) `eq:dotpt`). If the
values are the payoffs of the efforts (`val1`, `val0`) and no admissible deviation does better
(`opt1`, `opt0`), then `0 < v⁰ < v¹ < 1`, the first‑order conditions `e¹ = 1 − v¹`,
`e⁰ = v¹ − v⁰` (`eq:priv:foc`) hold, and `(e¹, e⁰, p)` solves equations (32)–(34)
`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3` with derivatives within `[0, ∞)`. Premises: P1.2, P1.3, P1.4,
P1.5, P1.7. -/
theorem necessity_core (hBnd : PayoffBoundStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) {ρ : ℝ} {e1 e0 h p v1 v0 : ℝ → ℝ} (hρ : 0 < ρ)
    (he1 : AdmissiblePath e1) (he0 : AdmissiblePath e0) (hh : AdmissiblePath h)
    (hhdef : ∀ s, h s = p s * e1 s) (hpc : ContinuousOn p (Ici 0))
    (hpd : ∀ t, 0 ≤ t → HasDerivWithinAt p ((1 - p t) * (e0 t - p t * e1 t)) (Ici t) t)
    (val1 : ∀ t, 0 ≤ t → v1 t = payoff 1 ρ (fun _ => 1) (fun _ => 0) h e1 t)
    (val0 : ∀ t, 0 ≤ t → v0 t = payoff 1 ρ v1 (fun _ => 0) h e0 t)
    (opt1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
      payoff 1 ρ (fun _ => 1) (fun _ => 0) h e t ≤ v1 t)
    (opt0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W →
      (∀ s, 0 ≤ s → W s ≤ v1 s) → payoff 1 ρ W (fun _ => 0) h e t ≤ v0 t) :
    (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) ∧
    (∀ t, 0 ≤ t → e1 t = 1 - v1 t ∧ e0 t = v1 t - v0 t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt e1 (F1 ρ (e1 t) (e0 t) (p t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt e0 (F0 ρ (e1 t) (e0 t) (p t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt p (Fp ρ (e1 t) (e0 t) (p t)) (Ici 0) t) := by
  have hU1 : BoundedPath (fun _ : ℝ => (1 : ℝ)) := Bounds.boundedPath_const 1
  have hJ0 : BoundedPath (fun _ : ℝ => (0 : ℝ)) := Bounds.boundedPath_const 0
  -- state 1: continuity, bound, HJB equation (P3.1)
  have hv1c := Bounds.value_continuousOn hDeriv hρ hU1 hJ0 hh he1 val1
  obtain ⟨M1, hM1⟩ := Bounds.value_bdd hBnd hρ hU1 hJ0 hh he1 val1
  have hv1B : BoundedPath v1 := Bounds.boundedPath_of_continuousOn hv1c ⟨M1, hM1⟩
  have hjb1 := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ hU1 hJ0 hh he1 val1 opt1
  -- state 0 (deviations with continuation `W = v1`)
  have hv0c := Bounds.value_continuousOn hDeriv hρ hv1B hJ0 hh he0 val0
  obtain ⟨M0, hM0⟩ := Bounds.value_bdd hBnd hρ hv1B hJ0 hh he0 val0
  have hjb0 := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ hv1B hJ0 hh he0 val0
    fun t ht e he => opt0 t ht e v1 he hv1B fun _ _ => le_rfl
  -- `v¹ < 1`
  have hv1lt : ∀ t, 0 ≤ t → v1 t < 1 := fun t ht => by
    rw [val1 t ht]
    exact payoff_lt_U hBnd hDeriv hρ hU1 hJ0 hh he1 zero_le_one one_pos (fun _ _ => le_rfl)
      (fun s hs => by simpa using hh.nonneg s hs) t ht
  -- `v¹ > 0`: the constant effort `1` earns a positive payoff
  have hv1pos : ∀ t, 0 ≤ t → 0 < v1 t := fun t ht =>
    (payoff_pos_of_const hBnd hDeriv hρ hU1 hJ0 hh (m := 1) one_pos (by norm_num)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) t ht).trans_le
      (opt1 t ht _ (admissible_const zero_le_one))
  -- first‑order condition in state 1
  have hfoc1 : ∀ t, 0 ≤ t → e1 t = 1 - v1 t := fun t ht => by
    simpa using HJBEq.foc_of_le (hjb1 t ht).2 one_pos (hv1lt t ht).le
  -- `v⁰ < v¹`: `D = v¹ − v⁰` solves `Ḋ = (ρ + e⁰ + h) D − (e¹² + e⁰²)/2`
  have hD : ∀ t, 0 ≤ t → 0 < v1 t - v0 t := by
    refine pos_of_linODE (u := fun t => v1 t - v0 t)
      (u' := fun t => (exitRate ρ h e1 t * v1 t - flow 1 (fun _ => 1) (fun _ => 0) e1 t) -
        (exitRate ρ h e0 t * v0 t - flow 1 v1 (fun _ => 0) e0 t))
      (k := fun t => ρ + e0 t + h t) (f := fun t => (e1 t ^ 2 + e0 t ^ 2) / 2) (B := -M1 - M0)
      hρ (hv1c.sub hv0c) (fun t ht => (hjb1 t ht).1.sub (hjb0 t ht).1) (fun t ht => ?_)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · simp only [exitRate, flow]
      linear_combination e1 t * hfoc1 t ht
    · have := he0.nonneg t ht; have := hh.nonneg t ht; linarith
    · have : 0 < e1 t := by rw [hfoc1 t ht]; linarith [hv1lt t ht]
      positivity
    · have := (abs_le.1 (hM1 t ht)).1; have := (abs_le.1 (hM0 t ht)).2; linarith
  -- `v⁰ > 0`: the deviation "effort `v¹_s` at `s`" (continuation `v¹`) has flow `(v¹)²/2 > 0`
  have hv1adm : AdmissiblePath v1 := Bounds.admissible_of_continuousOn hv1c
    (fun s hs => (hv1pos s hs).le) ⟨1, fun s hs => (hv1lt s hs).le⟩
  have hv0pos : ∀ t, 0 ≤ t → 0 < v0 t := by
    intro t ht
    refine lt_of_lt_of_le ?_ (opt0 t ht v1 v1 hv1adm hv1B fun _ _ => le_rfl)
    refine payoff_pos_of_flow_pos hBnd hDeriv hρ hv1B hJ0 hh hv1adm (fun s hs => ?_) t ht
    have := hv1pos s hs
    simp only [flow]
    nlinarith
  -- first‑order condition in state 0
  have hfoc0 : ∀ t, 0 ≤ t → e0 t = v1 t - v0 t := fun t ht => by
    simpa using HJBEq.foc_of_le (hjb0 t ht).2 one_pos (by linarith [hD t ht])
  -- continuity of the efforts, the hazard and the right derivatives
  have he1c : ContinuousOn e1 (Ici 0) :=
    ((continuousOn_const (c := (1 : ℝ))).sub hv1c).congr fun t ht => hfoc1 t ht
  have he0c : ContinuousOn e0 (Ici 0) := (hv1c.sub hv0c).congr fun t ht => hfoc0 t ht
  have hhc : ContinuousOn h (Ici 0) := (hpc.mul he1c).congr fun t _ => hhdef t
  have hwd1c : ContinuousOn
      (fun t => exitRate ρ h e1 t * v1 t - flow 1 (fun _ => 1) (fun _ => 0) e1 t) (Ici 0) := by
    simp only [exitRate, flow]; fun_prop
  have hwd0c : ContinuousOn
      (fun t => exitRate ρ h e0 t * v0 t - flow 1 v1 (fun _ => 0) e0 t) (Ici 0) := by
    simp only [exitRate, flow]; fun_prop
  have hpdc : ContinuousOn (fun t => (1 - p t) * (e0 t - p t * e1 t)) (Ici 0) := by fun_prop
  -- two‑sided derivatives for `t > 0`
  have hv1d := hasDerivWithinAt_Ici_zero hv1c (fun t ht => (hjb1 t ht).1) hwd1c
  have hv0d := hasDerivWithinAt_Ici_zero hv0c (fun t ht => (hjb0 t ht).1) hwd0c
  have hpd' := hasDerivWithinAt_Ici_zero hpc hpd hpdc
  refine ⟨fun t ht => ⟨hv0pos t ht, by linarith [hD t ht], hv1lt t ht⟩,
    fun t ht => ⟨hfoc1 t ht, hfoc0 t ht⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => hpd' t ht⟩
  · refine (((hv1d t ht).const_sub 1).congr_of_mem (fun s hs => hfoc1 s hs) ht).congr_deriv ?_
    simp only [exitRate, flow, F1]
    rw [hhdef]
    linear_combination (-(ρ + e1 t + p t * e1 t)) * hfoc1 t ht
  · refine (((hv1d t ht).sub (hv0d t ht)).congr_of_mem (fun s hs => hfoc0 s hs) ht).congr_deriv ?_
    simp only [exitRate, flow, F0]
    rw [hhdef]
    linear_combination e1 t * hfoc1 t ht - (ρ + e0 t + p t * e1 t) * hfoc0 t ht

end Sym

/-! ## P5.1 and P5.2 -/

/-- **P5.1 Necessity: symmetric MPBE ⇒ Problem 1 `prob:ODEsyme`** (`SymNecessityStatement`;
Section `sec:priv:unknown`, Appendix C `apdx:value`). At `a = v = 1`, `r = ρ > 0`, the equilibrium
efforts `e¹ = E¹ ∘ p`, `e⁰ = E⁰ ∘ p` and the belief path `p` of a symmetric MPBE solve Problem 1
`prob:ODEsyme`, with `v¹ = 1 − e¹`, `v⁰ = 1 − e¹ − e⁰`; the constraints are proved. Premises (as
hypotheses): P1.2, P1.3, P1.4, P1.5, P1.7. -/
theorem symNecessity (hBnd : PayoffBoundStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) : SymNecessityStatement := by
  intro ρ ph σ p v1 v0 hρ _ _ H
  have hh := Sym.symHazard_admissible H.bayes H.adm1
  obtain ⟨hcons, hfoc, hd1, hd0, hdp⟩ := Sym.necessity_core hBnd hBell hLoc hDeriv hOne hρ
    H.adm1 H.adm0 hh (fun _ => rfl) H.bayes.cont
    (fun t ht => (H.bayes.deriv t ht).congr_deriv (by simp [drift])) H.val1 H.val0 H.opt1 H.opt0
  refine ⟨⟨hd1, hd0, hdp, H.bayes.init, ?_, σ.E1, σ.E0, fun _ _ => ⟨rfl, rfl⟩⟩, ?_⟩
  · intro t ht
    obtain ⟨h0, h01, h1⟩ := hcons t ht
    obtain ⟨f1, f0⟩ := hfoc t ht
    simp only [Function.comp_apply] at f1 f0 ⊢
    exact ⟨by linarith, by linarith, by linarith, by linarith, H.bayes.nonneg t ht,
      H.bayes.lt_one t ht⟩
  · intro t ht
    obtain ⟨f1, f0⟩ := hfoc t ht
    simp only [Function.comp_apply] at f1 f0
    constructor <;> linarith

/-- **P5.2 Sufficiency: Problem 1 `prob:ODEsyme` ⇒ symmetric MPBE** (`SymSufficiencyStatement`;
Appendix C `apdx:value`). Every solution of Problem 1 `prob:ODEsyme` is the path of a symmetric
MPBE with the Markov strategy `⟨E¹, E⁰⟩` of its `markov` field and values `1 − e¹`,
`1 − e¹ − e⁰`. Premises (as hypotheses): P1.6, P2.1, P2.3. -/
theorem symSufficiency (hMono : PayoffMonoStatement) (hVer : VerificationStatement)
    (hVerEq : VerificationEqStatement) : SymSufficiencyStatement := by
  intro ρ ph e1 e0 p hρ hP
  obtain ⟨E1, E0, hE⟩ := hP.markov
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = e1 t := fun t ht => (hE t ht).1.symm
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = e0 t := fun t ht => (hE t ht).2.symm
  have he1c : ContinuousOn e1 (Ici 0) := fun t ht => (hP.d1 t ht).continuousWithinAt
  have he0c : ContinuousOn e0 (Ici 0) := fun t ht => (hP.d0 t ht).continuousWithinAt
  have hpc : ContinuousOn p (Ici 0) := fun t ht => (hP.dp t ht).continuousWithinAt
  -- admissibility of the induced effort paths (D‑DEV)
  have hadm1 : AdmissiblePath (E1 ∘ p) := Bounds.admissible_of_continuousOn
    (he1c.congr fun t ht => hE1 t ht)
    (fun t ht => by rw [Function.comp_apply, hE1 t ht]; exact (hP.cons t ht).1.le)
    ⟨1, fun t ht => by rw [Function.comp_apply, hE1 t ht]; exact (hP.cons t ht).2.1.le⟩
  have hadm0 : AdmissiblePath (E0 ∘ p) := Bounds.admissible_of_continuousOn
    (he0c.congr fun t ht => hE0 t ht)
    (fun t ht => by rw [Function.comp_apply, hE0 t ht]; exact (hP.cons t ht).2.2.1.le)
    ⟨1, fun t ht => by
      rw [Function.comp_apply, hE0 t ht]
      obtain ⟨a1, -, -, a4, -⟩ := hP.cons t ht
      linarith⟩
  -- Bayes consistency (D‑BAYES, equation (3) `eq:dotpt`)
  have hbayes : BayesPath ph (⟨E1, E0⟩ : SymStrategy).E0 (⟨E1, E0⟩ : SymStrategy).E1
      (fun _ => 0) p :=
    { cont := hpc
      deriv := fun t ht => ((hP.dp t ht).mono (Ici_subset_Ici.2 ht)).congr_deriv
        (by simp [drift, Fp, hE1 t ht, hE0 t ht])
      init := hP.init
      nonneg := fun t ht => (hP.cons t ht).2.2.2.2.1
      lt_one := fun t ht => (hP.cons t ht).2.2.2.2.2 }
  have hh : AdmissiblePath (symHazard ⟨E1, E0⟩ p) := Sym.symHazard_admissible hbayes hadm1
  have hhdef : ∀ t, 0 ≤ t → symHazard ⟨E1, E0⟩ p t = p t * e1 t := fun t ht => by
    change p t * E1 (p t) = p t * e1 t
    rw [hE1 t ht]
  -- the value paths `v¹ = 1 − e¹`, `v⁰ = 1 − e¹ − e⁰`
  have hU1 : BoundedPath (fun _ : ℝ => (1 : ℝ)) := Bounds.boundedPath_const 1
  have hJ0 : BoundedPath (fun _ : ℝ => (0 : ℝ)) := Bounds.boundedPath_const 0
  have hv1c : ContinuousOn (fun t => 1 - e1 t) (Ici 0) := continuousOn_const.sub he1c
  have hv1b : ∃ M, ∀ t, 0 ≤ t → |1 - e1 t| ≤ M := ⟨1, fun t ht => by
    obtain ⟨a1, a2, -⟩ := hP.cons t ht
    rw [abs_le]; constructor <;> linarith⟩
  have hv1B : BoundedPath (fun t => 1 - e1 t) := Bounds.boundedPath_of_continuousOn hv1c hv1b
  have hv0c : ContinuousOn (fun t => 1 - e1 t - e0 t) (Ici 0) :=
    (continuousOn_const.sub he1c).sub he0c
  have hv0b : ∃ M, ∀ t, 0 ≤ t → |1 - e1 t - e0 t| ≤ M := ⟨1, fun t ht => by
    obtain ⟨a1, a2, a3, a4, -⟩ := hP.cons t ht
    rw [abs_le]; constructor <;> linarith⟩
  have hv1d : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => 1 - e1 t)
      (-F1 ρ (e1 t) (e0 t) (p t)) (Ici t) t := fun t ht =>
    ((hP.d1 t ht).mono (Ici_subset_Ici.2 ht)).const_sub 1
  have hv0d : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => 1 - e1 t - e0 t)
      (-F1 ρ (e1 t) (e0 t) (p t) - F0 ρ (e1 t) (e0 t) (p t)) (Ici t) t := fun t ht =>
    (((hP.d1 t ht).mono (Ici_subset_Ici.2 ht)).const_sub 1).sub
      ((hP.d0 t ht).mono (Ici_subset_Ici.2 ht))
  -- the HJB objective: `F¹ − (e − e¹)²/2` in state 1, `F¹ + F⁰ − (e − e⁰)²/2` in state 0
  have hobj1 : ∀ t, 0 ≤ t → ∀ e, obj 1 ρ 1 0 (symHazard ⟨E1, E0⟩ p t) (1 - e1 t) e =
      F1 ρ (e1 t) (e0 t) (p t) - (e - e1 t) ^ 2 / 2 := fun t ht e => by
    rw [hhdef t ht]; simp only [obj, F1]; ring
  have hobj0 : ∀ t, 0 ≤ t → ∀ e,
      obj 1 ρ (1 - e1 t) 0 (symHazard ⟨E1, E0⟩ p t) (1 - e1 t - e0 t) e =
        F1 ρ (e1 t) (e0 t) (p t) + F0 ρ (e1 t) (e0 t) (p t) - (e - e0 t) ^ 2 / 2 :=
    fun t ht e => by rw [hhdef t ht]; simp only [obj, F1, F0]; ring
  have hineq1 : ∀ t, 0 ≤ t → HJBIneq 1 ρ 1 0 (symHazard ⟨E1, E0⟩ p t) (1 - e1 t)
      (-F1 ρ (e1 t) (e0 t) (p t)) := by
    intro t ht e _
    rw [hobj1 t ht e, neg_neg]
    nlinarith [sq_nonneg (e - e1 t)]
  have hineq0 : ∀ t, 0 ≤ t → HJBIneq 1 ρ (1 - e1 t) 0 (symHazard ⟨E1, E0⟩ p t)
      (1 - e1 t - e0 t) (-F1 ρ (e1 t) (e0 t) (p t) - F0 ρ (e1 t) (e0 t) (p t)) := by
    intro t ht e _
    rw [hobj0 t ht e]
    nlinarith [sq_nonneg (e - e0 t)]
  have heq1 : ∀ t, 0 ≤ t → -(-F1 ρ (e1 t) (e0 t) (p t)) =
      obj 1 ρ 1 0 (symHazard ⟨E1, E0⟩ p t) (1 - e1 t) ((E1 ∘ p) t) := fun t ht => by
    rw [Function.comp_apply, hE1 t ht, hobj1 t ht]; ring
  have heq0 : ∀ t, 0 ≤ t → -(-F1 ρ (e1 t) (e0 t) (p t) - F0 ρ (e1 t) (e0 t) (p t)) =
      obj 1 ρ (1 - e1 t) 0 (symHazard ⟨E1, E0⟩ p t) (1 - e1 t - e0 t) ((E0 ∘ p) t) :=
    fun t ht => by rw [Function.comp_apply, hE0 t ht, hobj0 t ht]; ring
  refine ⟨⟨E1, E0⟩, fun t => 1 - e1 t, fun t => 1 - e1 t - e0 t, ?_,
    fun t ht => ⟨hE1 t ht, hE0 t ht, rfl, rfl⟩⟩
  exact
    { adm1 := hadm1
      adm0 := hadm0
      bayes := hbayes
      val1 := hVerEq 1 ρ (fun _ => 1) (fun _ => 0) (symHazard ⟨E1, E0⟩ p) (fun t => 1 - e1 t)
        (fun t => -F1 ρ (e1 t) (e0 t) (p t)) (E1 ∘ p) one_pos hρ hU1 hJ0 hh hadm1 hv1c hv1b
        hv1d heq1
      val0 := hVerEq 1 ρ (fun t => 1 - e1 t) (fun _ => 0) (symHazard ⟨E1, E0⟩ p)
        (fun t => 1 - e1 t - e0 t)
        (fun t => -F1 ρ (e1 t) (e0 t) (p t) - F0 ρ (e1 t) (e0 t) (p t)) (E0 ∘ p) one_pos hρ
        hv1B hJ0 hh hadm0 hv0c hv0b hv0d heq0
      opt1 := fun t ht e he => hVer 1 ρ (fun _ => 1) (fun _ => 0) (symHazard ⟨E1, E0⟩ p)
        (fun t => 1 - e1 t) (fun t => -F1 ρ (e1 t) (e0 t) (p t)) one_pos hρ hU1 hJ0 hh hv1c
        hv1b hv1d hineq1 e he t ht
      opt0 := fun t ht e W he hW hWle =>
        (hMono 1 ρ W (fun t => 1 - e1 t) (fun _ => 0) (fun _ => 0) (symHazard ⟨E1, E0⟩ p) e hρ
          hW hv1B hJ0 hJ0 hh he hWle (fun _ _ => le_rfl) t ht).trans
        (hVer 1 ρ (fun t => 1 - e1 t) (fun _ => 0) (symHazard ⟨E1, E0⟩ p)
          (fun t => 1 - e1 t - e0 t)
          (fun t => -F1 ρ (e1 t) (e0 t) (p t) - F0 ρ (e1 t) (e0 t) (p t)) one_pos hρ hv1B hJ0
          hh hv0c hv0b hv0d hineq0 e he t ht) }

/-! ## `IsSymMPBE ⇔ Prob1Sol` -/

/-- Problem 1 `prob:ODEsyme` only sees the paths on `[0, ∞)`: a solution stays a solution when the effort paths
are changed off `[0, ∞)` (`Prob1Sol` uses derivatives within `Ici 0`). -/
theorem Sym.prob1Sol_congr {ρ ph : ℝ} {e1 e0 e1' e0' p : ℝ → ℝ} (h : Prob1Sol ρ ph e1 e0 p)
    (h1 : ∀ t, 0 ≤ t → e1' t = e1 t) (h0 : ∀ t, 0 ≤ t → e0' t = e0 t) :
    Prob1Sol ρ ph e1' e0' p := by
  obtain ⟨E1, E0, hE⟩ := h.markov
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, h.init, fun t ht => ?_,
    E1, E0, fun t ht => ?_⟩
  · rw [h1 t ht, h0 t ht]; exact (h.d1 t ht).congr_of_mem h1 ht
  · rw [h1 t ht, h0 t ht]; exact (h.d0 t ht).congr_of_mem h0 ht
  · rw [h1 t ht, h0 t ht]; exact h.dp t ht
  · rw [h1 t ht, h0 t ht]; exact h.cons t ht
  · rw [h1 t ht, h0 t ht]; exact hE t ht

/-- **`IsSymMPBE ⇔ Prob1Sol`** (Section `sec:priv:unknown`, Problem 1 `prob:ODEsyme`, Appendix C
`apdx:value`). At `a = v = 1`, `r = ρ > 0`, prior `ph ∈ [0, 1)`: a triple `(e¹, e⁰, p)` solves
Problem 1 `prob:ODEsyme` iff it is the path of a symmetric MPBE, i.e. there are a
Markov strategy `σ` with `σ.E¹ ∘ p = e¹`, `σ.E⁰ ∘ p = e⁰` on `[0, ∞)` and value paths with
`IsSymMPBE 1 1 ρ ph σ p v1 v0`. Premises: those of `symNecessity` and `symSufficiency`. -/
theorem prob1Sol_iff_isSymMPBE (hBnd : PayoffBoundStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) (hMono : PayoffMonoStatement)
    (hVer : VerificationStatement) (hVerEq : VerificationEqStatement) {ρ ph : ℝ}
    {e1 e0 p : ℝ → ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    Prob1Sol ρ ph e1 e0 p ↔ ∃ (σ : SymStrategy) (v1 v0 : ℝ → ℝ),
      IsSymMPBE 1 1 ρ ph σ p v1 v0 ∧ ∀ t, 0 ≤ t → σ.E1 (p t) = e1 t ∧ σ.E0 (p t) = e0 t := by
  constructor
  · intro hP
    obtain ⟨σ, v1, v0, H, hv⟩ := symSufficiency hMono hVer hVerEq ρ ph e1 e0 p hρ hP
    exact ⟨σ, v1, v0, H, fun t ht => ⟨(hv t ht).1, (hv t ht).2.1⟩⟩
  · rintro ⟨σ, v1, v0, H, hσ⟩
    exact Sym.prob1Sol_congr
      (symNecessity hBnd hBell hLoc hDeriv hOne ρ ph σ p v1 v0 hρ hph0 hph1 H).1
      (fun t ht => (hσ t ht).1.symm) (fun t ht => (hσ t ht).2.symm)

end RevealingRR.Model
