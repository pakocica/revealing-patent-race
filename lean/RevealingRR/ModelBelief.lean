import RevealingRR.ModelInterface

/-!
# P4: Bayes with right-continuous hazards (equations `eq:dotpt`, `eq:dotpt:mixed`; flag D‑BAYES)

Definitional choice D‑BAYES. The game's belief path is defined (`Model.BayesPath`) by the law of
motion of beliefs, equation (3) `eq:dotpt` / equation (15) `eq:dotpt:mixed`, with right
derivatives. This file justifies that choice: the hazard‑rate posterior `Revelation.posteriorR` of
right‑continuous hazards obeys the law of motion (P4.2, P4.3), and, conversely, every `BayesPath`
is the posterior of its own hazards (P4.4).

`Belief.lean` / `Revelation.lean` prove these laws of motion for **continuous** effort paths
(two‑sided derivatives, `Belief.lem_dotpt`, `Revelation.lem_mixed`). The game's strategies induce
only right‑continuous paths (D‑DEV), so here the same forward equations are proved with right
derivatives, from the one‑sided fundamental theorem of calculus
(`intervalIntegral.integral_hasDerivWithinAt_right`).

## Results (the P4 statements of `ModelInterface.lean`)

* `bayesPath_zero_iff : BayesPathZeroStatement` (P4.1);
* `posteriorR_rderiv : PosteriorRDerivStatement` (P4.2, equation (15) `eq:dotpt:mixed` for
  right‑continuous hazards; equation (3) `eq:dotpt` is the case `ga = lam = 0`);
* `posteriorR_isBayesPath : PosteriorRIsBayesPathStatement` (P4.3);
* `bayesPath_isPosteriorR : BayesPathIsPosteriorRStatement` (P4.4, uniqueness of the belief ODE
  in time with frozen coefficient paths, by Grönwall:
  `eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right`).

Premises consumed: only the hypotheses of the statements and the
model‑free Revelation lemmas `posteriorR_zero`, `revHazard_eq` (pure algebra, no hypotheses beyond
`survR ≠ 0`). No numerical input.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Belief (cumHaz prob0)
open RevealingRR.Revelation (exit1 prob1R survR posteriorR revHazard drift MarkovBeliefPath)

namespace BayesRC

/-! ## 1. Primitives of right‑continuous paths on `[0, ∞)` -/

/-- What the one‑sided FTC on `[0, ∞)` needs of a path: a.e.‑strongly measurable on `[0, ∞)`,
integrable on every `[0, T]`, right‑continuous at every `s ≥ 0`. -/
structure LocPath (f : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict (Ici 0))
  integ : ∀ T, IntegrableOn f (Icc 0 T)
  rcont : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s

/-- Continuity on `[0, ∞)` from continuity on every `[0, T]`. -/
theorem continuousOn_Ici_of_Icc {f : ℝ → ℝ} (h : ∀ T, 0 ≤ T → ContinuousOn f (Icc 0 T)) :
    ContinuousOn f (Ici 0) := by
  intro t ht
  have ht' : (0 : ℝ) ≤ t := ht
  refine (h (t + 1) (by linarith) t ⟨ht', by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx => ⟨hx.2, le_of_lt hx.1⟩⟩

/-- A bounded, a.e.‑strongly measurable, right‑continuous path on `[0, ∞)` is a `LocPath`. -/
theorem LocPath.of_bdd {f : ℝ → ℝ} (hm : AEStronglyMeasurable f (volume.restrict (Ici 0)))
    {M : ℝ} (hb : ∀ s, 0 ≤ s → |f s| ≤ M) (hrc : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s) :
    LocPath f where
  meas := hm
  integ _ := Integrable.of_bound (hm.mono_set Icc_subset_Ici_self) M
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun s hs => by
      rw [Real.norm_eq_abs]; exact hb s hs.1))
  rcont := hrc

/-- Admissible paths (D‑DEV) are `LocPath`s. -/
theorem LocPath.of_admissible {f : ℝ → ℝ} (h : AdmissiblePath f) : LocPath f := by
  obtain ⟨M, hM⟩ := h.bdd
  exact .of_bdd h.meas (fun s hs => by rw [abs_of_nonneg (h.nonneg s hs)]; exact hM s hs) h.rcont

theorem LocPath.add {f g : ℝ → ℝ} (hf : LocPath f) (hg : LocPath g) :
    LocPath (fun s => f s + g s) where
  meas := hf.meas.add hg.meas
  integ T := (hf.integ T).add (hg.integ T)
  rcont s hs := (hf.rcont s hs).add (hg.rcont s hs)

theorem LocPath.intervalIntegrable {f : ℝ → ℝ} (hf : LocPath f) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable f volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht).2 (hf.integ t)

/-- The primitive `x ↦ ∫₀ˣ f` is continuous on `[0, ∞)`. -/
theorem LocPath.continuousOn_prim {f : ℝ → ℝ} (hf : LocPath f) :
    ContinuousOn (fun x => ∫ u in (0 : ℝ)..x, f u) (Ici 0) :=
  continuousOn_Ici_of_Icc fun T hT => by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := T)
      (f := f) (by rw [uIcc_of_le hT]; exact hf.integ T)
    rwa [uIcc_of_le hT] at this

/-- One‑sided FTC: the right derivative of `x ↦ ∫₀ˣ f` at `t ≥ 0` is `f t`. -/
theorem LocPath.hasDerivWithinAt_prim {f : ℝ → ℝ} (hf : LocPath f) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun x => ∫ u in (0 : ℝ)..x, f u) (f t) (Ici t) t :=
  intervalIntegral.integral_hasDerivWithinAt_right (hf.intervalIntegrable ht)
    ⟨Ici 0, mem_of_superset self_mem_nhdsWithin fun _x hx => le_trans ht (le_of_lt hx), hf.meas⟩
    ((hf.rcont t ht).mono Ioi_subset_Ici_self)

/-! ## 2. The forward equations with right derivatives -/

/-- The hypotheses of P4.2 on the hazard paths: `e0`, `e1`, `lam` admissible (D‑DEV), `ga`
measurable, right‑continuous, with values in `[0, 1]` on `[0, ∞)`. -/
structure Hazards (e0 e1 ga lam : ℝ → ℝ) : Prop where
  he0 : AdmissiblePath e0
  he1 : AdmissiblePath e1
  hlam : AdmissiblePath lam
  ga_meas : AEStronglyMeasurable ga (volume.restrict (Ici 0))
  ga_mem : ∀ s, 0 ≤ s → ga s ∈ Icc (0 : ℝ) 1
  ga_rcont : ∀ s, 0 ≤ s → ContinuousWithinAt ga (Ici s) s

variable {e0 e1 ga lam : ℝ → ℝ} {p₀ : ℝ}

namespace Hazards

theorem loc0 (H : Hazards e0 e1 ga lam) : LocPath e0 := .of_admissible H.he0

theorem loc1 (H : Hazards e0 e1 ga lam) : LocPath (exit1 e1 lam) :=
  (LocPath.of_admissible H.he1).add (.of_admissible H.hlam)

theorem cont0 (H : Hazards e0 e1 ga lam) : ContinuousOn (cumHaz e0) (Ici 0) :=
  H.loc0.continuousOn_prim

theorem cont1 (H : Hazards e0 e1 ga lam) : ContinuousOn (cumHaz (exit1 e1 lam)) (Ici 0) :=
  H.loc1.continuousOn_prim

/-- The integrand of `prob1R` after factoring out `exp(−∫₀ᵗ (e1 + λ))`. -/
noncomputable def F (e0 e1 ga lam : ℝ → ℝ) (s : ℝ) : ℝ :=
  e0 s * (1 - ga s) * Real.exp (-cumHaz e0 s) * Real.exp (cumHaz (exit1 e1 lam) s)

theorem locF (H : Hazards e0 e1 ga lam) : LocPath (F e0 e1 ga lam) := by
  have hE0 : ContinuousOn (fun s => Real.exp (-cumHaz e0 s)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn H.cont0.neg
  have hE1 : ContinuousOn (fun s => Real.exp (cumHaz (exit1 e1 lam) s)) (Ici 0) :=
    Real.continuous_exp.comp_continuousOn H.cont1
  obtain ⟨M, hM⟩ := H.he0.bdd
  have hg : LocPath (fun s => e0 s * (1 - ga s)) := by
    refine .of_bdd (H.he0.meas.mul (aestronglyMeasurable_const.sub H.ga_meas)) (M := M)
      (fun s hs => ?_) (fun s hs => (H.he0.rcont s hs).mul
        (continuousWithinAt_const.sub (H.ga_rcont s hs)))
    have h0 := H.he0.nonneg s hs
    have h1 := H.ga_mem s hs
    rw [abs_of_nonneg (mul_nonneg h0 (by linarith [h1.2]))]
    nlinarith [hM s hs, h1.1, h1.2]
  refine ⟨((hg.meas.mul (hE0.aestronglyMeasurable measurableSet_Ici)).mul
      (hE1.aestronglyMeasurable measurableSet_Ici)), fun T => ?_, fun s hs => ?_⟩
  · exact ((hg.integ T).mul_continuousOn (hE0.mono Icc_subset_Ici_self)
      isCompact_Icc).mul_continuousOn (hE1.mono Icc_subset_Ici_self) isCompact_Icc
  · have hsub : Ici s ⊆ Ici 0 := Ici_subset_Ici.2 hs
    exact ((hg.rcont s hs).mul ((hE0 s hs).mono hsub)).mul ((hE1 s hs).mono hsub)

/-- Factoring `exp(−∫₀ᵗ (e1 + λ))` out of `prob1R` (as `Revelation.prob1R_eq`, for integrable
rather than continuous hazards). -/
theorem prob1R_eq (H : Hazards e0 e1 ga lam) {t : ℝ} (ht : 0 ≤ t) :
    prob1R e0 e1 ga lam p₀ t = Real.exp (-cumHaz (exit1 e1 lam) t) *
      (p₀ + (1 - p₀) * ∫ s in (0 : ℝ)..t, F e0 e1 ga lam s) := by
  have key : EqOn (fun s => e0 s * (1 - ga s) * Real.exp (-cumHaz e0 s) *
      Real.exp (-∫ u in s..t, exit1 e1 lam u))
      (fun s => Real.exp (-cumHaz (exit1 e1 lam) t) * F e0 e1 ga lam s) (uIcc 0 t) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    have hsub : ∫ u in s..t, exit1 e1 lam u =
        cumHaz (exit1 e1 lam) t - cumHaz (exit1 e1 lam) s := by
      unfold cumHaz
      rw [intervalIntegral.integral_interval_sub_left (H.loc1.intervalIntegrable ht)
        (H.loc1.intervalIntegrable hs.1)]
    simp only [F]
    rw [hsub, show -(cumHaz (exit1 e1 lam) t - cumHaz (exit1 e1 lam) s) =
      -cumHaz (exit1 e1 lam) t + cumHaz (exit1 e1 lam) s by ring, Real.exp_add]
    ring
  unfold prob1R
  rw [intervalIntegral.integral_congr key, intervalIntegral.integral_const_mul]
  ring

/-- `Pr[k_t = 0] > 0` when the prior is `p₀ < 1`. -/
theorem prob0_pos (hp₁ : p₀ < 1) (t : ℝ) : 0 < prob0 e0 p₀ t :=
  mul_pos (by linarith) (Real.exp_pos _)

/-- `Pr[k_t = 1, no revelation by t] ≥ 0`. -/
theorem prob1R_nonneg (H : Hazards e0 e1 ga lam) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ ≤ 1) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ prob1R e0 e1 ga lam p₀ t := by
  have hI : 0 ≤ ∫ s in (0 : ℝ)..t, e0 s * (1 - ga s) * Real.exp (-cumHaz e0 s) *
      Real.exp (-∫ u in s..t, exit1 e1 lam u) :=
    intervalIntegral.integral_nonneg ht fun s hs => by
      have := H.he0.nonneg s hs.1
      have := sub_nonneg.2 (H.ga_mem s hs.1).2
      positivity
  unfold prob1R
  have := Real.exp_pos (-cumHaz (exit1 e1 lam) t)
  have : 0 ≤ 1 - p₀ := by linarith
  positivity

theorem survR_pos (H : Hazards e0 e1 ga lam) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ < 1) {t : ℝ} (ht : 0 ≤ t) :
    0 < survR e0 e1 ga lam p₀ t :=
  add_pos_of_pos_of_nonneg (prob0_pos hp₁ t) (H.prob1R_nonneg hp₀ hp₁.le ht)

/-- Forward equation for state 0 with a right derivative: `π̇₀ = −e0 π₀`. -/
theorem prob0_rderiv (H : Hazards e0 e1 ga lam) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (prob0 e0 p₀) (-e0 t * prob0 e0 p₀ t) (Ici t) t := by
  have h0 : HasDerivWithinAt (cumHaz e0) (e0 t) (Ici t) t := H.loc0.hasDerivWithinAt_prim ht
  have h := (h0.neg.exp).const_mul (1 - p₀)
  convert h using 1
  · funext y; rfl
  · simp only [prob0, Pi.neg_apply]; ring

/-- Forward equation for "state 1, unrevealed" with a right derivative:
`π̇₁ = e0 (1 − ĝ) π₀ − (e1 + λ) π₁` (as `Revelation.prob1R_hasDerivAt`). -/
theorem prob1R_rderiv (H : Hazards e0 e1 ga lam) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (prob1R e0 e1 ga lam p₀)
      (e0 t * (1 - ga t) * prob0 e0 p₀ t - (e1 t + lam t) * prob1R e0 e1 ga lam p₀ t)
      (Ici t) t := by
  have hE := (H.loc1.hasDerivWithinAt_prim ht).neg.exp
  have hI := ((H.locF.hasDerivWithinAt_prim ht).const_mul (1 - p₀)).const_add p₀
  have h := (hE.mul hI).congr_of_mem (fun x hx => H.prob1R_eq (p₀ := p₀) (ht.trans hx))
    (mem_Ici.2 le_rfl)
  convert h using 1
  rw [H.prob1R_eq ht]
  simp only [prob0, F, exit1, cumHaz]
  have : Real.exp (-∫ u in (0 : ℝ)..t, exit1 e1 lam u) *
      Real.exp (∫ u in (0 : ℝ)..t, exit1 e1 lam u) = 1 := by
    rw [← Real.exp_add]; simp
  simp only [exit1] at this
  linear_combination (-(1 - p₀) * e0 t * (1 - ga t) * Real.exp (-∫ u in (0 : ℝ)..t, e0 u)) * this

/-- Continuity of `prob1R` on `[0, ∞)`. -/
theorem prob1R_cont (H : Hazards e0 e1 ga lam) :
    ContinuousOn (prob1R e0 e1 ga lam p₀) (Ici 0) := by
  have hc : ContinuousOn (fun x => Real.exp (-cumHaz (exit1 e1 lam) x) *
      (p₀ + (1 - p₀) * ∫ s in (0 : ℝ)..x, F e0 e1 ga lam s)) (Ici 0) :=
    (Real.continuous_exp.comp_continuousOn H.cont1.neg).mul
      (continuousOn_const.add (continuousOn_const.mul H.locF.continuousOn_prim))
  exact hc.congr fun x hx => H.prob1R_eq hx

theorem survR_cont (H : Hazards e0 e1 ga lam) : ContinuousOn (survR e0 e1 ga lam p₀) (Ici 0) :=
  (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn H.cont0.neg)).add H.prob1R_cont

end Hazards

/-! ## 3. The law of motion of beliefs for right‑continuous hazards -/

/-- **Equation (15) `eq:dotpt:mixed` with right derivatives** (P4.2; equation (3) `eq:dotpt` for
`ga = lam = 0`):
the posterior `p = π₁/(π₀ + π₁)` has right derivative `(1 − p)(e0 − p e1 − g)` at every `t ≥ 0`,
with `g = revHazard` the revelation hazard from the rival's perspective. -/
theorem Hazards.posteriorR_rderiv (H : Hazards e0 e1 ga lam) (hp₀ : 0 ≤ p₀) (hp₁ : p₀ < 1)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (posteriorR e0 e1 ga lam p₀)
      ((1 - posteriorR e0 e1 ga lam p₀ t) *
        (e0 t - posteriorR e0 e1 ga lam p₀ t * e1 t - revHazard e0 e1 ga lam p₀ t)) (Ici t) t := by
  have hS := (H.survR_pos hp₀ hp₁ ht).ne'
  have h1 := H.prob1R_rderiv (p₀ := p₀) ht
  have hsum := (H.prob0_rderiv (p₀ := p₀) ht).add h1
  have h := h1.div hsum hS
  change HasDerivWithinAt (prob1R e0 e1 ga lam p₀ / (prob0 e0 p₀ + prob1R e0 e1 ga lam p₀)) _ _ _
  convert h using 1
  simp only [Pi.add_apply]
  unfold survR at hS
  unfold posteriorR revHazard survR
  field_simp
  ring

end BayesRC

open BayesRC

/-! ## 4. The four P4 statements -/

/-- **P4.1** (D‑BAYES): for the prior `0`, `BayesPath` is
`Revelation.MarkovBeliefPath`, the hypotheses of Lemma `lem:instantORnever`. Fields match one by
one (`cont`, `deriv`, `init`, `nonneg`, `lt_one`; `t ∈ Ici 0` is `0 ≤ t`). -/
theorem bayesPath_zero_iff : BayesPathZeroStatement := fun _ _ _ _ =>
  ⟨fun h => ⟨h.cont, h.deriv, h.init, h.nonneg, h.lt_one⟩,
    fun h => ⟨h.cont, h.deriv, h.init, h.nonneg, h.lt_one⟩⟩

/-- **P4.2 Equation (15) `eq:dotpt:mixed` for right‑continuous hazards** (justifies D‑BAYES;
equation (3) `eq:dotpt` is the case `ga = lam = 0`). For admissible `e0`, `e1`, `lam`
and a measurable right‑continuous `ga ∈ [0, 1]`, the hazard‑rate posterior with prior
`p₀ ∈ [0, 1)` is continuous on `[0, ∞)`, starts at `p₀`, stays in `[0, 1)` and has the right
derivative `(1 − p)(e0 − p e1 − g)`. -/
theorem posteriorR_rderiv : PosteriorRDerivStatement := by
  intro e0 e1 ga lam p₀ he0 he1 hlam hgm hg01 hgrc hp₀ hp₁
  have H : Hazards e0 e1 ga lam := ⟨he0, he1, hlam, hgm, hg01, hgrc⟩
  refine ⟨?_, Revelation.posteriorR_zero, fun t ht => ⟨?_, ?_⟩, fun t ht => ?_⟩
  · exact H.prob1R_cont.div H.survR_cont fun x hx => (H.survR_pos hp₀ hp₁ hx).ne'
  · exact div_nonneg (H.prob1R_nonneg hp₀ hp₁.le ht) (H.survR_pos hp₀ hp₁ ht).le
  · rw [posteriorR, div_lt_one (H.survR_pos hp₀ hp₁ ht), survR]
    linarith [Hazards.prob0_pos (e0 := e0) hp₁ t]
  · exact H.posteriorR_rderiv hp₀ hp₁ ht

/-- **P4.3 Bayes ⇒ `BayesPath`** (D‑BAYES, equation (15) `eq:dotpt:mixed`): if the
hazards are Markov in the posterior itself, the posterior is a `BayesPath` with the revelation
hazard `G x = (1 − x) E0 x ĝ x + x λ x` (`Revelation.revHazard_eq`). -/
theorem posteriorR_isBayesPath : PosteriorRIsBayesPathStatement := by
  intro E0 E1 ga lam p p₀ hE0 hE1 hlam hgm hg01 hgrc hp₀ hp₁ hp
  have H : Hazards (E0 ∘ p) (E1 ∘ p) (ga ∘ p) (lam ∘ p) := ⟨hE0, hE1, hlam, hgm, hg01, hgrc⟩
  obtain ⟨hc, h0, hr, hd⟩ := posteriorR_rderiv _ _ _ _ p₀ hE0 hE1 hlam hgm hg01 hgrc hp₀ hp₁
  refine ⟨hc.congr hp, fun t ht => ?_, by rw [hp 0 le_rfl, h0], fun t ht => ?_,
    fun t ht => ?_⟩
  · have h := (hd t ht).congr_of_mem (fun x hx => hp x (ht.trans hx)) (mem_Ici.2 le_rfl)
    convert h using 1
    rw [Revelation.revHazard_eq (H.survR_pos hp₀ hp₁ ht).ne', ← hp t ht]
    simp only [drift, Function.comp_apply]
  · rw [hp t ht]; exact (hr t ht).1
  · rw [hp t ht]; exact (hr t ht).2

/-- **P4.4 `BayesPath` ⇒ Bayes** (D‑BAYES, converse of equation
(15) `eq:dotpt:mixed`): a `BayesPath` whose induced hazards are admissible, with `E0 > 0` and
`G ≤ (1 − p) E0` along the path, is the hazard‑rate posterior of those hazards with
`ĝ = G / ((1 − p) E0)` and `λ = 0`. Both `p` and the posterior `q` solve, in time,
`ẋ = (1 − x) e0 − (1 − x)² e0 ĝ − x (1 − x) e1` with the frozen coefficient paths
`e0 = E0 ∘ p`, `e1 = E1 ∘ p`, `ĝ`; the difference obeys `(p − q)' = K (p − q)` with
`|K| ≤ sup e0 + sup e1`, and Grönwall gives `p = q`. -/
theorem bayesPath_isPosteriorR : BayesPathIsPosteriorRStatement := by
  intro E0 E1 G p ph hB hE0 hE1 hG hpos t ht
  set gh : ℝ → ℝ := fun s => G (p s) / ((1 - p s) * E0 (p s)) with hgh_def
  have hden : ∀ s, 0 ≤ s → 0 < (1 - p s) * E0 (p s) := fun s hs =>
    mul_pos (sub_pos.2 (hB.lt_one s hs)) (hpos s hs).1
  have hph0 : 0 ≤ ph := hB.init ▸ hB.nonneg 0 le_rfl
  have hph1 : ph < 1 := hB.init ▸ hB.lt_one 0 le_rfl
  -- the hazard paths of the posterior
  have hpc : ∀ s, 0 ≤ s → ContinuousWithinAt p (Ici s) s := fun s hs =>
    (hB.cont s hs).mono (Ici_subset_Ici.2 hs)
  have hgm : AEStronglyMeasurable gh (volume.restrict (Ici 0)) := by
    have hpm : AEStronglyMeasurable p (volume.restrict (Ici 0)) :=
      hB.cont.aestronglyMeasurable measurableSet_Ici
    exact (hG.meas.aemeasurable.div
      ((aestronglyMeasurable_const.sub hpm).mul hE0.meas).aemeasurable).aestronglyMeasurable
  have hg01 : ∀ s, 0 ≤ s → gh s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (hG.nonneg s hs) (hden s hs).le,
      (div_le_one (hden s hs)).2 (by have := (hpos s hs).2; linarith)⟩
  have hgrc : ∀ s, 0 ≤ s → ContinuousWithinAt gh (Ici s) s := fun s hs =>
    (hG.rcont s hs).div ((continuousWithinAt_const.sub (hpc s hs)).mul (hE0.rcont s hs))
      (hden s hs).ne'
  have hlam : AdmissiblePath (fun _ : ℝ => (0 : ℝ)) :=
    ⟨aestronglyMeasurable_const, fun _ _ => le_rfl, ⟨0, fun _ _ => le_rfl⟩,
      fun _ _ => continuousWithinAt_const⟩
  have H : Hazards (E0 ∘ p) (E1 ∘ p) gh (fun _ => 0) := ⟨hE0, hE1, hlam, hgm, hg01, hgrc⟩
  obtain ⟨hqc, hq0, hqr, hqd⟩ :=
    posteriorR_rderiv _ _ _ _ ph hE0 hE1 hlam hgm hg01 hgrc hph0 hph1
  set q := posteriorR (E0 ∘ p) (E1 ∘ p) gh (fun _ => 0) ph with hq_def
  -- bounds on the frozen coefficients
  obtain ⟨M0, hM0⟩ := hE0.bdd
  obtain ⟨M1, hM1⟩ := hE1.bdd
  -- the difference solves a linear equation with a bounded coefficient
  have hdiff : ∀ x, 0 ≤ x →
      drift E0 E1 G (p x) - (1 - q x) * ((E0 ∘ p) x - q x * (E1 ∘ p) x -
        revHazard (E0 ∘ p) (E1 ∘ p) gh (fun _ => 0) ph x) =
      (p x - q x) * (-E0 (p x) + E0 (p x) * gh x * (2 - p x - q x) -
        E1 (p x) * (1 - p x - q x)) := by
    intro x hx
    have hGx : G (p x) = (1 - p x) * E0 (p x) * gh x := by
      have h1 : 1 - p x ≠ 0 := (sub_pos.2 (hB.lt_one x hx)).ne'
      have h2 : E0 (p x) ≠ 0 := (hpos x hx).1.ne'
      simp only [hgh_def]; field_simp
    rw [Revelation.revHazard_eq (H.survR_pos hph0 hph1 hx).ne', ← hq_def]
    simp only [drift, Function.comp_apply]
    rw [hGx]
    ring
  have hzero := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := M0 + M1)
    (a := 0) (b := t) (f := fun x => p x - q x)
    (f' := fun x => drift E0 E1 G (p x) - (1 - q x) * ((E0 ∘ p) x - q x * (E1 ∘ p) x -
      revHazard (E0 ∘ p) (E1 ∘ p) gh (fun _ => 0) ph x))
    ((hB.cont.sub hqc).mono Icc_subset_Ici_self)
    (fun x hx => (hB.deriv x hx.1).sub (hqd x hx.1))
    (show p 0 - q 0 = 0 by rw [hB.init, hq0, sub_self])
    (fun x hx => by
      have hx0 : 0 ≤ x := hx.1
      simp only [Real.norm_eq_abs]
      rw [hdiff x hx0, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have he0 := hE0.nonneg x hx0
      have he1 := hE1.nonneg x hx0
      have hm0 := hM0 x hx0
      have hm1 := hM1 x hx0
      simp only [Function.comp_apply] at he0 he1 hm0 hm1
      have hg := hg01 x hx0
      have hp0 := hB.nonneg x hx0
      have hp1 := hB.lt_one x hx0
      have hq := hqr x hx0
      have hA : 0 ≤ E0 (p x) * gh x * (2 - p x - q x) :=
        mul_nonneg (mul_nonneg he0 hg.1) (by linarith [hq.2])
      have hB' : E0 (p x) * gh x * (2 - p x - q x) ≤ 2 * E0 (p x) := by
        have : gh x * (2 - p x - q x) ≤ 2 := by nlinarith [hg.1, hg.2, hq.1]
        nlinarith
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg he1 hp0, mul_nonneg he1 hq.1,
        mul_le_mul_of_nonneg_left hp1.le he1, mul_le_mul_of_nonneg_left hq.2.le he1])
  have := hzero t ⟨ht, le_rfl⟩
  linarith

end RevealingRR.Model
