import RevealingRR.ModelNecessity

/-!
# The asymmetric game: MPBE ⇔ Problem S1, and the informed value

The statements `AsymNecessityStatement` (P6.1), `AsymSufficiencyStatement` (P6.2) and
`InformedValueODEStatement` (P6.3) of `ModelInterface.lean`. The game is that of Section `sec:ass`
(one firm known to have a breakthrough) with the normalization `a = v = 1`, `r = ρ` of
Supplementary Appendix SE `SA:I`; its equilibria are, by Appendix C `apdx:value`, the solutions of
the value system `eq:ODE1p-eq1`–`eq:ODE1p-eq4` with the efforts `eq:ODE1p:efforts`, i.e. of
Problem S1 `prob:ODE1pe` (`Asymmetric.IsProblemSol`).

## Necessity (P6.1)

From `valA`, `optA` (and `valB1`, `optB1`; `valB0`, `optB0` with the continuation `W = v^{1,B}`)
the one‑shot argument (P3, `hjbEq_of_opt`) gives the HJB equations with right derivatives. The
constraints of Problem S1 `prob:ODE1pe` (`Asymmetric.Admissible`) are **proved** from the payoff
functional, not assumed:
* `v^{1,A}, v^{1,B} ≤ 1/(1 + ρ) < 1`: the constant `1/(1 + ρ)` is a supersolution of the state‑1
  HJB (verification, P2.1; `payoff_le_of_up_one`);
* `v^{1,A}, v^{1,B} > 0`: the constant effort `1` earns a positive payoff (`payoff_pos`);
* `v^{0,B} < v^{1,B}`: `v^{1,B} − δ` is a supersolution of the state‑0 HJB for a small `δ > 0`,
  because the state‑1 HJB has the slack `(1 − v^{1,B})²/2 ≥ (ρ/(1 + ρ))²/2` (`obj0_le_obj1`);
* `v^{0,B} > 0`: the effort path `v^{1,B}` itself earns `∫ disc · (v^{1,B})²/2 > 0`.
Then the first‑order conditions (`foc_of_hjbEq`) are `eq:ODE1p:efforts`, and the right derivatives
are the field of `prob:ODE1pe` (the algebra of `Asymmetric.efforts_of_values`, with right
derivatives). The belief equation is `BayesPath.deriv` (equation (3) `eq:dotpt`, D‑BAYES).

## Sufficiency (P6.2)

Given a solution `x` and any Markov strategy reproducing its efforts along the path
(`asym_mpbe_of_sol`; its `markov` field supplies one, `asym_sufficiency`), the values
`1 − e^{1,A}`, `1 − e^{1,B}`, `1 − e^{1,B} − e^{0,B}` solve the HJB equations with maximizers the
efforts (the maximizer of the concave quadratic objective at `a = 1` is `U − w`,
`obj_le_obj_foc`), so P2.3 (attainment) gives `val*` and P2.1 (verification, after P1.6 for
`optB0`) gives `opt*`. The prescribed‑strategy form serves P10 (one strategy for all priors).

## The informed value (P6.3)

`informedValue` (D‑INF) is a payoff functional, so P1.5 gives its ODE and P1.2 its
bound.

## Premises

Statements taken as explicit hypotheses (proved in `ModelPayoff.lean`,
`ModelVerification.lean`): P1.1 `PayoffIntegrableStatement`, P1.2 `PayoffBoundStatement`,
P1.3 `PayoffBellmanStatement`, P1.4 `PayoffLocalStatement`, P1.5 `PayoffDerivStatement`,
P1.6 `PayoffMonoStatement`, P1.7 `OneShotAdmissibleStatement`, P2.1 `VerificationStatement`,
P2.3 `VerificationEqStatement`. Imports only P3 (`ModelNecessity`). No P4 statement is
needed (the belief law of motion is the `BayesPath` field). Uniqueness at `p̂ = p*_{BA}` does
not arise here: P6.1 and P6.2 hold for every prior; it is P10's
`AsymCritUniqueStatement`. Helper lemmas live in the namespace `Model.AsymP6`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Asymmetric (IsProblemSol Admissible field F1A F1B F0B Fp field_zero
  field_one field_two field_three)
open RevealingRR.Revelation (drift)

namespace AsymP6

/-! ## Paths -/

/-- A constant path is a bounded path (D‑PAY inputs `U`, `J`). -/
theorem boundedPath_const (c : ℝ) : BoundedPath (fun _ => c) where
  meas := aestronglyMeasurable_const
  bdd := ⟨|c|, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- A path continuous and bounded on `[0, ∞)` is a bounded path. -/
theorem boundedPath_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hb : ∃ M, ∀ s, 0 ≤ s → |f s| ≤ M) : BoundedPath f where
  meas := hf.aestronglyMeasurable measurableSet_Ici
  bdd := hb
  rcont := fun s hs => (hf s hs).mono (Ici_subset_Ici.2 hs)

/-- A path continuous, non‑negative and bounded on `[0, ∞)` is admissible (D‑DEV). -/
theorem admissible_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hnn : ∀ s, 0 ≤ s → 0 ≤ f s) (hb : ∃ M, ∀ s, 0 ≤ s → f s ≤ M) : AdmissiblePath f where
  meas := hf.aestronglyMeasurable measurableSet_Ici
  nonneg := hnn
  bdd := hb
  rcont := fun s hs => (hf s hs).mono (Ici_subset_Ici.2 hs)

/-- The hazard `p E^{1,B}(p)` of `B` patenting, from `A`'s perspective: the product of a
continuous belief path in `[0, 1]` and an admissible path is admissible. -/
theorem admissible_mul {p e : ℝ → ℝ} (hp : ContinuousOn p (Ici 0))
    (hp0 : ∀ s, 0 ≤ s → 0 ≤ p s) (hp1 : ∀ s, 0 ≤ s → p s ≤ 1) (he : AdmissiblePath e) :
    AdmissiblePath (fun s => p s * e s) where
  meas := (hp.aestronglyMeasurable measurableSet_Ici).mul he.meas
  nonneg := fun s hs => mul_nonneg (hp0 s hs) (he.nonneg s hs)
  bdd := by
    obtain ⟨M, hM⟩ := he.bdd
    exact ⟨M, fun s hs => by
      nlinarith [mul_nonneg (sub_nonneg.2 (hp1 s hs)) (he.nonneg s hs), hM s hs]⟩
  rcont := fun s hs => ((hp s hs).mono (Ici_subset_Ici.2 hs)).mul (he.rcont s hs)

/-! ## The HJB objective at `a = 1` -/

/-- The objective `U e − e²/2 + J − (r + e + h) w` is maximized at `e = U − w`:
`obj(U − w) − obj(e) = (e − (U − w))²/2` (Appendix C `apdx:value`, first‑order condition
`eq:priv:foc`). -/
theorem obj_le_obj_foc (r U J h w e : ℝ) : obj 1 r U J h w e ≤ obj 1 r U J h w (U - w) := by
  unfold obj; nlinarith [sq_nonneg (e - (U - w))]

/-- If `−wd` is the objective at `U − w`, the HJB inequality holds. -/
theorem hjbIneq_of_foc {r U J h w wd : ℝ} (hwd : -wd = obj 1 r U J h w (U - w)) :
    HJBIneq 1 r U J h w wd := fun e _ => by rw [hwd]; exact obj_le_obj_foc r U J h w e

/-- **First‑order condition** (`eq:ODE1p:efforts`): if `w ≤ U`, the maximizer of the HJB
equation at `a = 1` is `U − w`. -/
theorem foc_of_hjbEq {r U J h w wd e₀ : ℝ} (hE : HJBEq 1 r U J h w wd e₀) (hw : w ≤ U) :
    e₀ = U - w := by
  obtain ⟨_, heq, hineq⟩ := hE
  have h1 := hineq (U - w) (sub_nonneg.2 hw)
  rw [heq] at h1
  unfold obj at h1
  have h2 : (e₀ - (U - w)) ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h2
  linarith

/-- The slack used for `v^{0,B} < v^{1,B}`: if `v ≤ 1/(1 + ρ)`, `0 ≤ h ≤ H` and
`0 ≤ δ ≤ 1` with `δ (1/2 + ρ + H) ≤ (ρ/(1 + ρ))²/2`, the state‑0 objective at the value `v − δ`
(up‑value `v`) is below the state‑1 objective at `v` and effort `1 − v`. -/
theorem obj0_le_obj1 {ρ h H v δ e : ℝ} (hρ : 0 < ρ) (hv : v ≤ 1 / (1 + ρ)) (hh : h ≤ H)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδm : δ * (1 / 2 + ρ + H) ≤ (ρ / (1 + ρ)) ^ 2 / 2) :
    obj 1 ρ v 0 h (v - δ) e ≤ obj 1 ρ 1 0 h v (1 - v) := by
  have h1 : ρ / (1 + ρ) ≤ 1 - v := by
    have : ρ / (1 + ρ) = 1 - 1 / (1 + ρ) := by field_simp; ring
    linarith
  have h2 : (ρ / (1 + ρ)) ^ 2 ≤ (1 - v) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hρ.le (by linarith)) h1 2
  unfold obj
  nlinarith [sq_nonneg (e - δ), mul_le_mul_of_nonneg_left hh hδ0,
    mul_le_mul_of_nonneg_left hδ1 hδ0]

/-! ## Value bounds -/

/-- `0 < disc`. -/
theorem disc_pos (K : ℝ → ℝ) (t s : ℝ) : 0 < disc K t s := Real.exp_pos _

/-- **Upper bound** `payoff ≤ 1/(1 + r)` for a firm whose breakthrough is worth `1` (no exogenous
flow value): the constant `1/(1 + r)` satisfies the HJB inequality, so verification (P2.1)
applies. Premise: P2.1. -/
theorem payoff_le_of_up_one (hVer : VerificationStatement) {r : ℝ} {h e : ℝ → ℝ} (hr : 0 < r)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t : ℝ} (ht : 0 ≤ t) :
    payoff 1 r (fun _ => 1) (fun _ => 0) h e t ≤ 1 / (1 + r) := by
  refine hVer 1 r (fun _ => 1) (fun _ => 0) h (fun _ => 1 / (1 + r)) (fun _ => 0) one_pos hr
    (boundedPath_const 1) (boundedPath_const 0) hh continuousOn_const
    ⟨|1 / (1 + r)|, fun _ _ => le_rfl⟩ (fun _ _ => hasDerivWithinAt_const _ _ _) ?_ e he t ht
  intro s hs c _
  have hh0 := hh.nonneg s hs
  have hk0 : 0 < 1 / (1 + r) := by positivity
  have hk1 : 1 - 1 / (1 + r) = r * (1 / (1 + r)) := by field_simp; ring
  have hrk : r * (1 / (1 + r)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  have key : obj 1 r 1 0 (h s) (1 / (1 + r)) c =
      -(c - r * (1 / (1 + r))) ^ 2 / 2 + r * (1 / (1 + r)) * (r * (1 / (1 + r)) / 2 - 1) -
        h s * (1 / (1 + r)) := by
    unfold obj; linear_combination c * hk1
  have h3 : r * (1 / (1 + r)) * (r * (1 / (1 + r)) / 2 - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  change obj 1 r 1 0 (h s) (1 / (1 + r)) c ≤ -0
  rw [key]
  nlinarith [sq_nonneg (c - r * (1 / (1 + r))), mul_nonneg hh0 hk0.le]

/-- **Positivity**: a payoff whose flow is positive after `t` is positive (the integrand is
positive on `(t, ∞)`, which has infinite measure). Premise: P1.1. -/
theorem payoff_pos (hInt : PayoffIntegrableStatement) {a r : ℝ} {U J h e : ℝ → ℝ} (hr : 0 < r)
    (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {t : ℝ} (ht : 0 ≤ t) (hpos : ∀ s, t < s → 0 < flow a U J e s) :
    0 < payoff a r U J h e t := by
  have hI := hInt a r U J h e hr hU hJ hh he t ht
  have hp : ∀ s ∈ Ioi t, 0 < disc (exitRate r h e) t s * flow a U J e s :=
    fun s hs => mul_pos (disc_pos _ _ _) (hpos s hs)
  unfold payoff
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => (hp s hs).le))
    hI).2 ?_
  have hsub : Ioi t ⊆ Function.support
      (fun s => disc (exitRate r h e) t s * flow a U J e s) ∩ Ioi t :=
    fun s hs => ⟨(hp s hs).ne', hs⟩
  exact lt_of_lt_of_le (by simp [Real.volume_Ioi]) (measure_mono hsub)

/-! ## The asymmetric state along a path -/

@[simp] theorem asymState_zero (τ : AsymStrategy) (p : ℝ → ℝ) (t : ℝ) :
    asymState τ p t 0 = τ.E1A (p t) := rfl
@[simp] theorem asymState_one (τ : AsymStrategy) (p : ℝ → ℝ) (t : ℝ) :
    asymState τ p t 1 = τ.E1B (p t) := rfl
@[simp] theorem asymState_two (τ : AsymStrategy) (p : ℝ → ℝ) (t : ℝ) :
    asymState τ p t 2 = τ.E0B (p t) := rfl
@[simp] theorem asymState_three (τ : AsymStrategy) (p : ℝ → ℝ) (t : ℝ) :
    asymState τ p t 3 = p t := rfl

end AsymP6

open AsymP6

/-! ## P6.1 Necessity -/

/-- **P6.1 Necessity: MPBE ⇒ Problem S1** (`AsymNecessityStatement`; Section `sec:ass`, value
system `eq:ODE1p-eq1`–`eq:ODE1p-eq4`, efforts `eq:ODE1p:efforts`, Problem S1 `prob:ODE1pe`;
Appendix C `apdx:value` for the HJB). Every MPBE of the asymmetric game at
`a = v = 1`, `r = ρ > 0` induces a solution `asymState τ p` of Problem S1 `prob:ODE1pe`, with
`v^{1,A} = 1 − e^{1,A}`, `v^{1,B} = 1 − e^{1,B}`, `v^{0,B} = 1 − e^{1,B} − e^{0,B}`. The
constraints (`Asymmetric.Admissible`) are proved, not assumed.

Premises: P1.1 (`PayoffIntegrableStatement`), P1.3 (`PayoffBellmanStatement`), P1.4
(`PayoffLocalStatement`), P1.5 (`PayoffDerivStatement`), P1.7 (`OneShotAdmissibleStatement`),
P2.1 (`VerificationStatement`). The hypotheses `0 ≤ ph < 1` of the statement are not used (they
follow from `bayes`). -/
theorem asym_necessity (hInt : PayoffIntegrableStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) (hVer : VerificationStatement) :
    AsymNecessityStatement := by
  intro ρ ph τ p v1A v1B v0B hρ _hph0 _hph1 hM
  have U1 := boundedPath_const (1 : ℝ)
  have J0 := boundedPath_const (0 : ℝ)
  have hk1 : 1 / (1 + ρ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  -- the hazard of `B` patenting, from `A`'s perspective
  have hAadm : AdmissiblePath (fun s => p s * τ.E1B (p s)) :=
    admissible_mul hM.bayes.cont hM.bayes.nonneg (fun s hs => (hM.bayes.lt_one s hs).le) hM.admB1
  -- HJB equations in state 1 (`A` and `B`)
  have HA := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ U1 J0 hAadm hM.admA hM.valA hM.optA
  have HB1 :=
    hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ U1 J0 hM.admA hM.admB1 hM.valB1 hM.optB1
  -- continuity of the values
  have cA : ContinuousOn v1A (Ici 0) :=
    (hDeriv 1 ρ _ _ _ _ hρ U1 J0 hAadm hM.admA).1.congr fun t ht => hM.valA t ht
  have cB1 : ContinuousOn v1B (Ici 0) :=
    (hDeriv 1 ρ _ _ _ _ hρ U1 J0 hM.admA hM.admB1).1.congr fun t ht => hM.valB1 t ht
  -- bounds in state 1
  have uA : ∀ t, 0 ≤ t → v1A t ≤ 1 / (1 + ρ) := fun t ht => by
    rw [hM.valA t ht]; exact payoff_le_of_up_one hVer hρ hAadm hM.admA ht
  have uB1 : ∀ t, 0 ≤ t → v1B t ≤ 1 / (1 + ρ) := fun t ht => by
    rw [hM.valB1 t ht]; exact payoff_le_of_up_one hVer hρ hM.admA hM.admB1 ht
  have hflow1 : ∀ s, (0 : ℝ) < flow 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) s := fun s => by
    norm_num [flow]
  have lA : ∀ t, 0 ≤ t → 0 < v1A t := fun t ht =>
    (payoff_pos hInt hρ U1 J0 hAadm (admissible_const zero_le_one) ht
      fun s _ => hflow1 s).trans_le (hM.optA t ht _ (admissible_const zero_le_one))
  have lB1 : ∀ t, 0 ≤ t → 0 < v1B t := fun t ht =>
    (payoff_pos hInt hρ U1 J0 hM.admA (admissible_const zero_le_one) ht
      fun s _ => hflow1 s).trans_le (hM.optB1 t ht _ (admissible_const zero_le_one))
  -- `v^{1,B}` as the up‑value of `B` in state 0, and as an effort path
  have bB1 : ∀ s, 0 ≤ s → |v1B s| ≤ 1 := fun s hs =>
    abs_le.2 ⟨by linarith [lB1 s hs], by linarith [uB1 s hs]⟩
  have hv1B : BoundedPath v1B := boundedPath_of_continuousOn cB1 ⟨1, bB1⟩
  have hv1Badm : AdmissiblePath v1B :=
    admissible_of_continuousOn cB1 (fun s hs => (lB1 s hs).le)
      ⟨1, fun s hs => (abs_le.1 (bB1 s hs)).2⟩
  -- HJB equation in state 0 (`B`), with continuation `W = v^{1,B}`
  have HB0 := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ hv1B J0 hM.admA hM.admB0 hM.valB0
    (fun t ht e he => hM.optB0 t ht e v1B he hv1B fun _ _ => le_rfl)
  -- `v^{0,B} < v^{1,B}`: `v^{1,B} − δ` is a supersolution of the state‑0 HJB
  obtain ⟨H, hH⟩ := hM.admA.bdd
  have hH' : ∀ s, 0 ≤ s → τ.E1A (p s) ≤ max H 0 := fun s hs => (hH s hs).trans (le_max_left _ _)
  have hD : 0 < 1 / 2 + ρ + max H 0 := by linarith [le_max_right H 0]
  have hm : 0 < (ρ / (1 + ρ)) ^ 2 / 2 := by positivity
  set δ := min 1 ((ρ / (1 + ρ)) ^ 2 / 2 / (1 / 2 + ρ + max H 0)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hm hD)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδm : δ * (1 / 2 + ρ + max H 0) ≤ (ρ / (1 + ρ)) ^ 2 / 2 :=
    (le_div_iff₀ hD).1 (min_le_right _ _)
  have uB0 : ∀ t, 0 ≤ t → v0B t ≤ v1B t - δ := by
    intro t ht
    rw [hM.valB0 t ht]
    refine hVer 1 ρ v1B (fun _ => 0) (τ.E1A ∘ p) (fun s => v1B s - δ)
      (fun s => exitRate ρ (τ.E1A ∘ p) (τ.E1B ∘ p) s * v1B s -
        flow 1 (fun _ => 1) (fun _ => 0) (τ.E1B ∘ p) s) one_pos hρ hv1B J0 hM.admA
      (cB1.sub continuousOn_const)
      ⟨2, fun s hs => abs_le.2 ⟨by linarith [lB1 s hs], by linarith [uB1 s hs]⟩⟩
      (fun s hs => (HB1 s hs).1.sub_const δ) ?_ _ hM.admB0 t ht
    intro s hs e _
    have h1 := (HB1 s hs).2.2.2 (1 - v1B s) (by linarith [uB1 s hs])
    exact (obj0_le_obj1 hρ (uB1 s hs) (hH' s hs) hδ0.le hδ1 hδm).trans h1
  have lB0 : ∀ t, 0 ≤ t → 0 < v0B t := fun t ht =>
    (payoff_pos hInt hρ hv1B J0 hM.admA hv1Badm ht fun s hst => by
      have := lB1 s (ht.trans hst.le)
      simp only [flow]; nlinarith).trans_le (hM.optB0 t ht v1B v1B hv1Badm hv1B fun _ _ => le_rfl)
  -- first‑order conditions `eq:ODE1p:efforts`
  have fA : ∀ t, 0 ≤ t → τ.E1A (p t) = 1 - v1A t := fun t ht =>
    foc_of_hjbEq (HA t ht).2 (by linarith [uA t ht])
  have fB1 : ∀ t, 0 ≤ t → τ.E1B (p t) = 1 - v1B t := fun t ht =>
    foc_of_hjbEq (HB1 t ht).2 (by linarith [uB1 t ht])
  have fB0 : ∀ t, 0 ≤ t → τ.E0B (p t) = v1B t - v0B t := fun t ht =>
    foc_of_hjbEq (HB0 t ht).2 (by linarith [uB0 t ht])
  -- the solution
  refine ⟨⟨⟨?_, ?_⟩, hM.bayes.init, ?_, τ.E1A, τ.E1B, τ.E0B, fun _ _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  · -- continuity on `[0, ∞)`
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    · exact (continuousOn_const.sub cA).congr fun s hs => fA s hs
    · exact (continuousOn_const.sub cB1).congr fun s hs => fB1 s hs
    · have cB0 : ContinuousOn v0B (Ici 0) :=
        (hDeriv 1 ρ _ _ _ _ hρ hv1B J0 hM.admA hM.admB0).1.congr fun t ht => hM.valB0 t ht
      exact (cB1.sub cB0).congr fun s hs => fB0 s hs
    · exact hM.bayes.cont
  · -- right derivatives: the field of `prob:ODE1pe`
    intro t ht
    have vA := fA t ht
    have vB1 := fB1 t ht
    have vB0 := fB0 t ht
    refine hasDerivWithinAt_pi.2 fun i => ?_
    fin_cases i
    · refine (((HA t ht).1.const_sub 1).congr (f₁ := fun s => asymState τ p s 0)
        (fun s hs => fA s (ht.trans hs)) vA).congr_deriv ?_
      simp only [Fin.zero_eta, Fin.isValue, field_zero, asymState_zero, asymState_one,
        asymState_three, F1A, exitRate, flow, Function.comp_apply]
      rw [vA, vB1]; ring
    · refine (((HB1 t ht).1.const_sub 1).congr (f₁ := fun s => asymState τ p s 1)
        (fun s hs => fB1 s (ht.trans hs)) vB1).congr_deriv ?_
      simp only [Fin.mk_one, Fin.isValue, field_one, asymState_zero, asymState_one, F1B,
        exitRate, flow, Function.comp_apply]
      rw [vA, vB1]; ring
    · refine (((HB1 t ht).1.sub (HB0 t ht).1).congr (f₁ := fun s => asymState τ p s 2)
        (fun s hs => fB0 s (ht.trans hs)) vB0).congr_deriv ?_
      simp only [Fin.reduceFinMk, Fin.isValue, field_two, asymState_zero, asymState_one,
        asymState_two, F0B, exitRate, flow, Function.comp_apply]
      rw [vA, vB1, vB0]; ring
    · refine (hM.bayes.deriv t ht).congr_deriv ?_
      simp only [Fin.reduceFinMk, Fin.isValue, field_three, asymState_one,
        asymState_two, asymState_three, Fp, drift]
      ring
  · -- the constraints
    intro t ht
    have := uA t ht; have := lA t ht; have := uB1 t ht; have := lB1 t ht
    have := uB0 t ht; have := lB0 t ht
    exact ⟨by simp [fA t ht]; linarith, by simp [fA t ht]; linarith,
      by simp [fB1 t ht]; linarith, by simp [fB1 t ht]; linarith,
      by simp [fB0 t ht]; linarith, by simp [fB0 t ht, fB1 t ht]; linarith,
      by simpa using hM.bayes.nonneg t ht, by simpa using hM.bayes.lt_one t ht⟩
  · -- the values
    intro t ht
    refine ⟨by linarith [fA t ht], by linarith [fB1 t ht], by linarith [fB1 t ht, fB0 t ht]⟩

/-! ## P6.2 Sufficiency -/

/-- **P6.2 with a prescribed strategy** (for P10: one strategy for all priors). If `x` solves
Problem S1 `prob:ODE1pe` and the Markov strategy `τ` reproduces its efforts
along the path (`x t 0 = τ.E1A (x t 3)`, …, for `t ≥ 0`; e.g. `IsProblemSol.markov`), then
`(τ, p = x · 3)` with the values `1 − e^{1,A}`, `1 − e^{1,B}`, `1 − e^{1,B} − e^{0,B}`
(`eq:ODE1p:efforts`) is an MPBE of the asymmetric game (Section `sec:ass`). All ten fields of
`IsAsymMPBE`: `admA`, `admB1`, `admB0` from continuity and `Asymmetric.Admissible`; `bayes` from the
fourth equation (equation (3) `eq:dotpt`); `valA`, `valB1`, `valB0` by attainment (P2.3); `optA`,
`optB1` by verification (P2.1); `optB0` by monotonicity in the continuation (P1.6), then P2.1.

Premises: P1.6 (`PayoffMonoStatement`), P2.1 (`VerificationStatement`), P2.3
(`VerificationEqStatement`). -/
theorem asym_mpbe_of_sol (hMono : PayoffMonoStatement) (hVer : VerificationStatement)
    (hVerEq : VerificationEqStatement) {ρ ph : ℝ} {x : ℝ → Fin 4 → ℝ} (hρ : 0 < ρ)
    (hx : IsProblemSol ρ ph x) (τ : AsymStrategy)
    (hτ : ∀ t, 0 ≤ t → x t 0 = τ.E1A (x t 3) ∧ x t 1 = τ.E1B (x t 3) ∧ x t 2 = τ.E0B (x t 3)) :
    IsAsymMPBE 1 1 ρ ph τ (fun t => x t 3) (fun t => 1 - x t 0) (fun t => 1 - x t 1)
      (fun t => 1 - x t 1 - x t 2) := by
  obtain ⟨E1A, E1B, E0B⟩ := τ
  have hmk : ∀ t, 0 ≤ t → x t 0 = E1A (x t 3) ∧ x t 1 = E1B (x t 3) ∧ x t 2 = E0B (x t 3) := hτ
  have U1 := boundedPath_const (1 : ℝ)
  have J0 := boundedPath_const (0 : ℝ)
  have c : ∀ i, ContinuousOn (fun s => x s i) (Ici 0) := hx.sol.coord_cont
  have d : ∀ i t, 0 ≤ t → HasDerivWithinAt (fun s => x s i) (field ρ (x t) i) (Ici t) t :=
    fun i t ht => hx.sol.coord i ht
  have adm := hx.adm
  -- the induced paths
  have eAadm : AdmissiblePath (fun s => E1A (x s 3)) :=
    admissible_of_continuousOn ((c 0).congr fun s hs => (hmk s hs).1.symm)
      (fun s hs => by rw [← (hmk s hs).1]; exact (adm s hs).e1A_pos.le)
      ⟨1, fun s hs => by rw [← (hmk s hs).1]; exact (adm s hs).e1A_lt.le⟩
  have eBadm : AdmissiblePath (fun s => E1B (x s 3)) :=
    admissible_of_continuousOn ((c 1).congr fun s hs => (hmk s hs).2.1.symm)
      (fun s hs => by rw [← (hmk s hs).2.1]; exact (adm s hs).e1B_pos.le)
      ⟨1, fun s hs => by rw [← (hmk s hs).2.1]; exact (adm s hs).e1B_lt.le⟩
  have eCadm : AdmissiblePath (fun s => E0B (x s 3)) :=
    admissible_of_continuousOn ((c 2).congr fun s hs => (hmk s hs).2.2.symm)
      (fun s hs => by rw [← (hmk s hs).2.2]; exact (adm s hs).e0B_pos.le)
      ⟨1, fun s hs => by
        rw [← (hmk s hs).2.2]; linarith [(adm s hs).e0B_lt, (adm s hs).e1B_pos]⟩
  have hAadm : AdmissiblePath (fun s => x s 3 * E1B (x s 3)) :=
    admissible_mul (c 3) (fun s hs => (adm s hs).p_nonneg) (fun s hs => (adm s hs).p_lt.le) eBadm
  have hv1B : BoundedPath (fun t => 1 - x t 1) :=
    boundedPath_of_continuousOn (continuousOn_const.sub (c 1)) ⟨1, fun s hs =>
      abs_le.2 ⟨by linarith [(adm s hs).e1B_lt], by linarith [(adm s hs).e1B_pos]⟩⟩
  -- value paths: continuity, bounds, right derivatives
  have cA : ContinuousOn (fun t => 1 - x t 0) (Ici 0) := continuousOn_const.sub (c 0)
  have cB1 : ContinuousOn (fun t => 1 - x t 1) (Ici 0) := continuousOn_const.sub (c 1)
  have cB0 : ContinuousOn (fun t => 1 - x t 1 - x t 2) (Ici 0) := cB1.sub (c 2)
  have bA : ∃ M, ∀ t, 0 ≤ t → |1 - x t 0| ≤ M := ⟨1, fun s hs =>
    abs_le.2 ⟨by linarith [(adm s hs).e1A_lt], by linarith [(adm s hs).e1A_pos]⟩⟩
  have bB1 : ∃ M, ∀ t, 0 ≤ t → |1 - x t 1| ≤ M := hv1B.bdd
  have bB0 : ∃ M, ∀ t, 0 ≤ t → |1 - x t 1 - x t 2| ≤ M := ⟨1, fun s hs =>
    abs_le.2 ⟨by linarith [(adm s hs).e0B_lt, (adm s hs).e1B_pos],
      by linarith [(adm s hs).e0B_lt, (adm s hs).e1B_pos, (adm s hs).e0B_pos]⟩⟩
  have dA : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => 1 - x t 0) (-field ρ (x t) 0) (Ici t) t :=
    fun t ht => (d 0 t ht).const_sub 1
  have dB1 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => 1 - x t 1) (-field ρ (x t) 1) (Ici t) t :=
    fun t ht => (d 1 t ht).const_sub 1
  have dB0 : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => 1 - x t 1 - x t 2)
      (-field ρ (x t) 1 - field ρ (x t) 2) (Ici t) t :=
    fun t ht => (dB1 t ht).sub (d 2 t ht)
  -- the HJB equations hold with the efforts as maximizers
  have oA : ∀ t, 0 ≤ t → -(-field ρ (x t) 0) =
      obj 1 ρ 1 0 (x t 3 * E1B (x t 3)) (1 - x t 0) (1 - (1 - x t 0)) := fun t ht => by
    rw [← (hmk t ht).2.1]; simp only [field_zero, F1A, obj]; ring
  have oB1 : ∀ t, 0 ≤ t → -(-field ρ (x t) 1) =
      obj 1 ρ 1 0 (E1A (x t 3)) (1 - x t 1) (1 - (1 - x t 1)) := fun t ht => by
    rw [← (hmk t ht).1]; simp only [field_one, F1B, obj]; ring
  have oB0 : ∀ t, 0 ≤ t → -(-field ρ (x t) 1 - field ρ (x t) 2) =
      obj 1 ρ (1 - x t 1) 0 (E1A (x t 3)) (1 - x t 1 - x t 2)
        ((1 - x t 1) - (1 - x t 1 - x t 2)) := fun t ht => by
    rw [← (hmk t ht).1]; simp only [field_one, field_two, F1B, F0B, obj]; ring
  refine ⟨eAadm, eBadm, eCadm, ⟨c 3, fun t ht => ?_, hx.init, fun t ht => (adm t ht).p_nonneg,
    fun t ht => (adm t ht).p_lt⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `bayes`: equation (3) `eq:dotpt` is the fourth equation of `prob:ODE1pe`
    refine (d 3 t ht).congr_deriv ?_
    simp only [field_three, Fp, drift]
    rw [← (hmk t ht).2.1, ← (hmk t ht).2.2]; ring
  · -- `valA` (P2.3)
    refine hVerEq 1 ρ _ _ _ _ _ _ one_pos hρ U1 J0 hAadm eAadm cA bA dA fun t ht => ?_
    change _ = obj 1 ρ 1 0 (x t 3 * E1B (x t 3)) (1 - x t 0) (E1A (x t 3))
    rw [oA t ht, ← (hmk t ht).1, sub_sub_cancel]
  · -- `valB1` (P2.3)
    refine hVerEq 1 ρ _ _ _ _ _ _ one_pos hρ U1 J0 eAadm eBadm cB1 bB1 dB1 fun t ht => ?_
    change _ = obj 1 ρ 1 0 (E1A (x t 3)) (1 - x t 1) (E1B (x t 3))
    rw [oB1 t ht, ← (hmk t ht).2.1, sub_sub_cancel]
  · -- `valB0` (P2.3), with up‑value `v^{1,B}`
    refine hVerEq 1 ρ _ _ _ _ _ _ one_pos hρ hv1B J0 eAadm eCadm cB0 bB0 dB0 fun t ht => ?_
    change _ = obj 1 ρ (1 - x t 1) 0 (E1A (x t 3)) (1 - x t 1 - x t 2) (E0B (x t 3))
    rw [oB0 t ht, ← (hmk t ht).2.2, sub_sub_cancel]
  · -- `optA` (P2.1)
    exact fun t ht e he => hVer 1 ρ _ _ _ _ _ one_pos hρ U1 J0 hAadm cA bA dA
      (fun s hs => hjbIneq_of_foc (oA s hs)) e he t ht
  · -- `optB1` (P2.1)
    exact fun t ht e he => hVer 1 ρ _ _ _ _ _ one_pos hρ U1 J0 eAadm cB1 bB1 dB1
      (fun s hs => hjbIneq_of_foc (oB1 s hs)) e he t ht
  · -- `optB0` (P1.6, then P2.1)
    intro t ht e W he hW hWle
    exact (hMono 1 ρ W _ _ _ _ e hρ hW hv1B J0 J0 eAadm he hWle (fun _ _ => le_rfl) t ht).trans
      (hVer 1 ρ _ _ _ _ _ one_pos hρ hv1B J0 eAadm cB0 bB0 dB0
        (fun s hs => hjbIneq_of_foc (oB0 s hs)) e he t ht)

/-- **P6.2 Sufficiency: Problem S1 ⇒ MPBE** (`AsymSufficiencyStatement`; Problem S1
`prob:ODE1pe`, Section `sec:ass`). Every solution `x` of Problem S1 `prob:ODE1pe` is the
path of an MPBE of the asymmetric game whose strategy is the solution's own Markov representation
(`IsProblemSol.markov`) and whose values are `1 − e^{1,A}`, `1 − e^{1,B}`, `1 − e^{1,B} − e^{0,B}`
(`eq:ODE1p:efforts`): `asym_mpbe_of_sol` with that strategy.

Premises: P1.6 (`PayoffMonoStatement`), P2.1 (`VerificationStatement`), P2.3
(`VerificationEqStatement`). -/
theorem asym_sufficiency (hMono : PayoffMonoStatement) (hVer : VerificationStatement)
    (hVerEq : VerificationEqStatement) : AsymSufficiencyStatement := by
  intro ρ ph x hρ hx
  obtain ⟨E1A, E1B, E0B, hmk⟩ := hx.markov
  exact ⟨⟨E1A, E1B, E0B⟩, _, _, _, asym_mpbe_of_sol hMono hVer hVerEq hρ hx ⟨E1A, E1B, E0B⟩ hmk,
    fun t ht => ⟨(hmk t ht).1.symm, (hmk t ht).2.1.symm, (hmk t ht).2.2.symm, rfl, rfl, rfl⟩⟩

/-! ## P6.3 The informed‑perspective value -/

/-- **P6.3 The informed value** (`InformedValueODEStatement`; D‑INF; Proposition 6 `prop:e1Ae1B`).
The value `v^{1,A/B}` of `A`'s equilibrium path against the hazard `E^{1,B}(p)` of a rival known to
be in state 1 is bounded and solves equation (35) `eq:vAB`,
`−v̇ = e^{1,A} − (e^{1,A})²/2 − (ρ + e^{1,A} + e^{1,B}) v`, with right derivatives.

Premises: P1.2 (`PayoffBoundStatement`), P1.5 (`PayoffDerivStatement`). -/
theorem informedValue_ode (hBound : PayoffBoundStatement) (hDeriv : PayoffDerivStatement) :
    InformedValueODEStatement := by
  intro ρ ph τ p v1A v1B v0B hρ hM
  have U1 := boundedPath_const (1 : ℝ)
  have J0 := boundedPath_const (0 : ℝ)
  obtain ⟨M, hMb⟩ := hM.admA.bdd
  refine ⟨⟨(M + M ^ 2 / 2) / ρ, fun t ht =>
    hBound 1 ρ (M + M ^ 2 / 2) _ _ _ _ hρ U1 J0 hM.admB1 hM.admA (fun s hs => ?_) t ht⟩,
    fun t ht => ?_⟩
  · have h0 := hM.admA.nonneg s hs
    have h1 := hMb s hs
    simp only [flow, Function.comp_apply] at h0 h1 ⊢
    rw [abs_le]; constructor <;> nlinarith
  · have := (hDeriv 1 ρ _ _ _ _ hρ U1 J0 hM.admB1 hM.admA).2 t ht
    unfold informedValue
    convert this using 1
    simp only [exitRate, flow, Function.comp_apply]
    ring

end RevealingRR.Model
