import RevealingRR.ModelVerification
import RevealingRR.ModelNecessity

/-!
# P9: the equilibrium paths of the Lean development are MPBE of the game

Definitions: D‑PAY, D‑DEV, D‑REV, D‑LIP. This file proves
the two P9 statements of `ModelInterface.lean`, the converse of P8 (`ModelRevelationNec.lean`):

* `revSufficiency : PayoffIntegrableStatement → RevSufficiencyStatement` (**P9.1**): an
  equilibrium path other than instant revelation in the sense of `MainTheorem.IsEqPath` (the
  conditions `MixedEqPath` of Appendix `apdx:mixed`, i.e. `eq:revODE1`, `eq:revODE0`,
  `eq:revODEp`, the first‑order conditions, `eq:mix:indifference`, the option to reveal, the
  constraints `0 < v⁰ < v¹ < 1`), together with D‑LIP and admissibility of the hazard path
  `G ∘ p`, is a pre‑revelation MPBE `IsRevMPBE` of the optional‑revelation game
  (Section `sec:optional`), with the strategy `⟨E1, E0, G⟩`;
* `irSufficiency : PayoffIntegrableStatement → IRSufficiencyStatement` (**P9.2**): an
  instant‑revelation equilibrium `MainTheorem.IsIREq` (`prop:IR`, HJB level) is a pre‑revelation
  MPBE with constant strategy `E¹ = 1 − V^{1,A}_A(0)`, `E⁰ = G = e⁰`, `p ≡ 0`.

The hypothesis `AdmissiblePath (G ∘ p)` of P9.1 is redundant.
`aestronglyMeasurable_of_rcont` proves that a path right‑continuous on `[0, ∞)` is measurable
there (not in Mathlib; dyadic‑type approximation `t ↦ ⌈t(n+1)⌉/(n+1)` from the right), so
`admG_of_isEqPath` derives `AdmissiblePath (G ∘ p)` from `IsEqPath` alone, and
`revSufficiency_noAdmG` is P9.1 without that hypothesis. D‑LIP (`lipAtZero`) stays a hypothesis:
it constrains `E⁰ − G` as a function of the belief, which `IsEqPath` does not.

## Proof

*P9.1.* With `a = v = 1`, `U = 1`, `J = G(p) V^{1,B}_A(p)`, `h = p E¹(p) + G(p)` (state 1) and
`U = v¹` (or any `W ≤ v¹`), `J = G(p) V^{0,B}_A(p)` (state 0), the right derivatives of `v¹`, `v⁰`
given by `eq:revODE1`, `eq:revODE0` (`MixedEqPath.v1_deriv`, `v0_deriv`) satisfy the HJB
inequality, because with `e¹ = 1 − v¹` (`foc1`) the objective
`e − e²/2 + J − (r + e + h) v¹` equals `−v̇¹ − (e − e¹)²/2` (`hjb1`; state 0: `hjb0`, using
`W ≤ v¹` and `e ≥ 0`), with equality at the equilibrium effort (`obj1_eq`, `obj0_eq`). Then
* `opt1` is P2.1 (`verification`), `opt0` is P2.1 with `U = W` (no monotonicity P1.6 needed);
* `opt1_reveal` is P2.2 (`verificationUpTo`) with `Vterm = V^{1,A}_A(p_s) ≤ v¹_s` (`option`);
* `supp_withhold` and `val0` are P2.3 (`verificationEq`): `v¹` is the payoff of withholding
  forever with the equilibrium effort, `v⁰` the payoff of the equilibrium effort in state 0;
* `supp_reveal` is `eq:mix:indifference` (`indiff`);
* `adm1`, `adm0`: `E¹(p) = 1 − v¹`, `E⁰(p) = v¹ − v⁰` are continuous with values in `[0, 1]`;
* `bayes` is `MixedEqPath.belief`, `G_pw` is `IsEqPath.G_pw`; `admG`, `lipAtZero` are hypotheses.

*P9.2.* All paths are constant. `hjb0` of `prop:IR` is the stationary HJB of state 0, so `val0`
(P2.3 with `wd = 0`) and `opt0` (P2.1, `W ≤ V^{1,A}_A(0)`) follow. For state 1, the stationary
withholding equation has a solution `w̃ < 1` (`exists_withhold_hjb`, intermediate
value theorem; only `V^{1,B}_A(0) ≤ 1` is needed, where `Revelation.tildev_existsUnique` asks
`< 1`), `noDev` gives `w̃ ≤ V^{1,A}_A(0)`, and the HJB objective is decreasing in the value, so
the constant `V^{1,A}_A(0)` satisfies the HJB inequality: `opt1` by P2.1 and `opt1_reveal` by P2.2
(terminal value `V^{1,A}_A(p_s) = V^{1,A}_A(0)`). `supp_reveal` holds by definition of `v¹`,
`supp_withhold` is vacuous (`G(0) = E⁰(0)`, `p ≡ 0`: the held type at `p = 0` has probability zero,
D‑REV), `bayes` is the zero drift, `lipAtZero` holds with `L = 0`.

## Premises

* Assumed (`ModelPayoff.lean`, not imported): `PayoffIntegrableStatement` (P1.1) only,
  as the hypothesis `hInt`, passed to P2's `verification`, `verificationUpTo`, `verificationEq`.
* `IsEqPath` fields used: `path` (below), `v0_cont`, `cons` (all three inequalities: bounds of
  `v⁰`, `v¹` and signs of the efforts), `G_pw`. Not used: `notIR` (no role in sufficiency).
* `MixedEqPath` fields used: `belief` (for `bayes`, and its `cont`, `nonneg`, `lt_one` for the
  continuity of `V^{1,B}_A ∘ p`, `V^{0,B}_A ∘ p` and the hazard), `v1_deriv`, `foc1`, `v0_deriv`,
  `foc0`, `v1_cont`, `option`, `indiff`. `G_nonneg`, `G_rcont` are not used by P9.1 (the
  hypothesis `AdmissiblePath (G ∘ p)` covers them); `admG_of_isEqPath` uses them and
  `MarkovBeliefPath.G_le` (bound of the hazard).
* `SubgameValues` fields used: P9.1 `bddB1`, `bddB0`, `contB1`, `contB0` (`V^{1,A}_A` enters only
  through `option`, `indiff`); P9.2 `bddA` (`V^{1,A}_A(0) ≤ 1`, so `E¹ ≥ 0`) and `bddB1` at `0`.
* `IsIREq` (= `IsInstantRevEq`) fields used: `hjb0` (all three parts), `noDev`.
* `0 < ρ`: passed to P2, and `F(1) < 0` in `exists_withhold_hjb`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (hjbObj HJBRel HJBRel_iff MarkovBeliefPath drift)
open RevealingRR.MainTheorem (IsEqPath IsIREq V1A V1B V0B piecewiseCont_const)

noncomputable section

namespace RevSuf

/-! ## Generic facts on paths -/

/-- **Right‑continuous paths are measurable** (not in Mathlib). A function right‑continuous at every `s ≥ 0` is a.e.‑strongly measurable on `[0, ∞)`: it
is the pointwise limit, from the right, of the step functions `t ↦ f(⌈t(n+1)⌉/(n+1))`, which are
measurable (`Int.ceil` is measurable and `ℤ` is discrete). -/
theorem aestronglyMeasurable_of_rcont {f : ℝ → ℝ}
    (hf : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s) :
    AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
  have hg : ∀ n : ℕ,
      Measurable (fun t : ℝ => f ((⌈t * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1))) := by
    intro n
    have h1 : Measurable (fun t : ℝ => ⌈t * ((n : ℝ) + 1)⌉) :=
      Int.measurable_ceil.comp (measurable_id.mul_const _)
    exact (Measurable.of_discrete (f := fun k : ℤ => f ((k : ℝ) / ((n : ℝ) + 1)))).comp h1
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hg n).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun t ht => ?_)
  have hle : ∀ n : ℕ, t ≤ (⌈t * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1) := fun n => by
    rw [le_div_iff₀ (by positivity)]; exact Int.le_ceil _
  have hub : ∀ n : ℕ, (⌈t * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1) ≤ t + 1 / ((n : ℝ) + 1) :=
    fun n => by
      rw [div_le_iff₀ (by positivity), add_mul, one_div_mul_cancel (by positivity)]
      exact (Int.ceil_lt_add_one _).le
  have hseq : Tendsto (fun n : ℕ => (⌈t * ((n : ℝ) + 1)⌉ : ℝ) / ((n : ℝ) + 1)) atTop
      (𝓝[Ici t] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hle⟩
    have hup : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hle hub
  exact (hf t ht).tendsto.comp hseq

/-- A constant path is a `BoundedPath`. -/
theorem boundedPath_const (c : ℝ) : BoundedPath (fun _ => c) where
  meas := aestronglyMeasurable_const
  bdd := ⟨|c|, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- A path continuous on `[0, ∞)`, non‑negative and bounded above there is admissible (D‑DEV). -/
theorem admissible_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hnn : ∀ s, 0 ≤ s → 0 ≤ f s) (hb : ∃ M, ∀ s, 0 ≤ s → f s ≤ M) : AdmissiblePath f where
  meas := hc.aestronglyMeasurable measurableSet_Ici
  nonneg := hnn
  bdd := hb
  rcont := fun s hs => (hc s hs).mono (Ici_subset_Ici.2 hs)

/-- A path continuous and bounded on `[0, ∞)` is a `BoundedPath`. -/
theorem boundedPath_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hb : ∃ M, ∀ s, 0 ≤ s → |f s| ≤ M) : BoundedPath f where
  meas := hc.aestronglyMeasurable measurableSet_Ici
  bdd := hb
  rcont := fun s hs => (hc s hs).mono (Ici_subset_Ici.2 hs)

/-- An admissible path is a `BoundedPath`. -/
theorem boundedPath_of_admissible {f : ℝ → ℝ} (h : AdmissiblePath f) : BoundedPath f where
  meas := h.meas
  bdd := by
    obtain ⟨M, hM⟩ := h.bdd
    exact ⟨M, fun s hs => by rw [abs_of_nonneg (h.nonneg s hs)]; exact hM s hs⟩
  rcont := h.rcont

/-- Products of `BoundedPath`s (the flow values `J = G(p) · V(p)`). -/
theorem boundedPath_mul {f g : ℝ → ℝ} (hf : BoundedPath f) (hg : BoundedPath g) :
    BoundedPath (fun s => f s * g s) where
  meas := hf.meas.mul hg.meas
  bdd := by
    obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    refine ⟨M * N, fun s hs => ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hM s hs) (hN s hs) (abs_nonneg _) ((abs_nonneg _).trans (hM s hs))
  rcont := fun s hs => (hf.rcont s hs).mul (hg.rcont s hs)

/-- Sums of admissible paths (the total hazard `p E¹(p) + G(p)`). -/
theorem admissible_add {f g : ℝ → ℝ} (hf : AdmissiblePath f) (hg : AdmissiblePath g) :
    AdmissiblePath (fun s => f s + g s) where
  meas := hf.meas.add hg.meas
  nonneg := fun s hs => add_nonneg (hf.nonneg s hs) (hg.nonneg s hs)
  bdd := by
    obtain ⟨M, hM⟩ := hf.bdd
    obtain ⟨N, hN⟩ := hg.bdd
    exact ⟨M + N, fun s hs => add_le_add (hM s hs) (hN s hs)⟩
  rcont := fun s hs => (hf.rcont s hs).add (hg.rcont s hs)

/-! ## Consequences of `IsEqPath` -/

section EqPath

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- The right derivative of `v¹` in `eq:revODE1` (`MixedEqPath.v1_deriv` at `a = v = 1`). -/
def wd1 (ρ : ℝ) (p E1 G v1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 * E1 (p t) ^ 2 + G (p t) * V1B ρ (p t) - (ρ + G (p t) + p t * E1 (p t)) * v1 t)

/-- The right derivative of `v⁰` in `eq:revODE0` (`MixedEqPath.v0_deriv` at `a = v = 1`). -/
def wd0 (ρ : ℝ) (p E0 E1 G v0 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 * E0 (p t) ^ 2 + G (p t) * V0B ρ (p t) - (ρ + G (p t) + p t * E1 (p t)) * v0 t)

/-- First‑order condition `e¹ = 1 − v¹` (`MixedEqPath.foc1`, `a = v = 1`). -/
theorem E1_eq (H : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t) : E1 (p t) = 1 - v1 t := by
  have := H.path.foc1 t ht; linarith

/-- First‑order condition `e⁰ = v¹ − v⁰` (`MixedEqPath.foc0`, `a = 1`). -/
theorem E0_eq (H : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t) :
    E0 (p t) = v1 t - v0 t := by
  have := H.path.foc0 t ht; linarith

theorem v1_bdd (H : IsEqPath ρ p E0 E1 G v0 v1) : ∃ M, ∀ t, 0 ≤ t → |v1 t| ≤ M :=
  ⟨1, fun t ht => by
    obtain ⟨h0, h1, h2⟩ := H.cons t ht
    rw [abs_le]; constructor <;> linarith⟩

theorem v0_bdd (H : IsEqPath ρ p E0 E1 G v0 v1) : ∃ M, ∀ t, 0 ≤ t → |v0 t| ≤ M :=
  ⟨1, fun t ht => by
    obtain ⟨h0, h1, h2⟩ := H.cons t ht
    rw [abs_le]; constructor <;> linarith⟩

theorem E1p_cont (H : IsEqPath ρ p E0 E1 G v0 v1) : ContinuousOn (E1 ∘ p) (Ici 0) :=
  (continuousOn_const.sub H.path.v1_cont).congr fun _ hs => E1_eq H hs

/-- `adm1`: the state‑1 effort path `E¹ ∘ p = 1 − v¹` is admissible. -/
theorem adm1 (H : IsEqPath ρ p E0 E1 G v0 v1) : AdmissiblePath (E1 ∘ p) :=
  admissible_of_continuousOn (E1p_cont H)
    (fun s hs => by
      change 0 ≤ E1 (p s)
      rw [E1_eq H hs]; linarith [(H.cons s hs).2.2])
    ⟨1, fun s hs => by
      change E1 (p s) ≤ 1
      rw [E1_eq H hs]; linarith [(H.cons s hs).1, (H.cons s hs).2.1]⟩

/-- `adm0`: the state‑0 effort path `E⁰ ∘ p = v¹ − v⁰` is admissible. -/
theorem adm0 (H : IsEqPath ρ p E0 E1 G v0 v1) : AdmissiblePath (E0 ∘ p) :=
  admissible_of_continuousOn
    ((H.path.v1_cont.sub H.v0_cont).congr fun _ hs => E0_eq H hs)
    (fun s hs => by
      change 0 ≤ E0 (p s)
      rw [E0_eq H hs]; linarith [(H.cons s hs).2.1])
    ⟨1, fun s hs => by
      change E0 (p s) ≤ 1
      rw [E0_eq H hs]; linarith [(H.cons s hs).1, (H.cons s hs).2.2]⟩

/-- `v¹` as a continuation‑value path (`U` of state 0). -/
theorem v1_boundedPath (H : IsEqPath ρ p E0 E1 G v0 v1) : BoundedPath v1 :=
  boundedPath_of_continuousOn H.path.v1_cont (v1_bdd H)

/-- A subgame value composed with the belief path is a `BoundedPath` (continuity on `[0, 1)` and
the bounds `[0, 1]` of `SubgameValues`). -/
theorem subgame_comp (H : IsEqPath ρ p E0 E1 G v0 v1) {V : ℝ → ℝ} (hc : ContinuousOn V (Ico 0 1))
    (hb : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ V x ∧ V x ≤ 1) : BoundedPath (V ∘ p) := by
  have hmaps : MapsTo p (Ici 0) (Ico 0 1) := fun s hs =>
    ⟨H.path.belief.nonneg s hs, H.path.belief.lt_one s hs⟩
  refine boundedPath_of_continuousOn (hc.comp H.path.belief.cont hmaps) ⟨1, fun s hs => ?_⟩
  obtain ⟨h0, h1⟩ := hb (p s) (hmaps hs)
  change |V (p s)| ≤ 1
  rw [abs_le]; constructor <;> linarith

/-- The total exogenous hazard `p E¹(p) + G(p)` (`revHaz`) is admissible. -/
theorem revHaz_adm (H : IsEqPath ρ p E0 E1 G v0 v1) (hG : AdmissiblePath (G ∘ p)) :
    AdmissiblePath (revHaz ⟨E1, E0, G⟩ p) := by
  have hpe : AdmissiblePath (fun s => p s * E1 (p s)) :=
    admissible_of_continuousOn (H.path.belief.cont.mul (E1p_cont H))
      (fun s hs => mul_nonneg (H.path.belief.nonneg s hs) ((adm1 H).nonneg s hs))
      ⟨1, fun s hs => by
        have h1 := H.path.belief.lt_one s hs
        have h2 := H.path.belief.nonneg s hs
        have h3 : E1 (p s) ≤ 1 := by rw [E1_eq H hs]; linarith [(H.cons s hs).1, (H.cons s hs).2.1]
        have h4 : 0 ≤ E1 (p s) := (adm1 H).nonneg s hs
        nlinarith⟩
  exact admissible_add hpe hG

/-- **HJB inequality, state 1** (`eq:revODE1` with `e¹ = 1 − v¹`): for every effort `e ≥ 0`,
`e − e²/2 + G V^{1,B} − (ρ + e + p E¹ + G) v¹ = −v̇¹ − (e − e¹)²/2 ≤ −v̇¹`. -/
theorem hjb1 (H : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t) :
    HJBIneq 1 ρ 1 (revJ1 (V1B ρ) ⟨E1, E0, G⟩ p t) (revHaz ⟨E1, E0, G⟩ p t) (v1 t)
      (wd1 ρ p E1 G v1 t) := by
  intro e _
  have hv : v1 t = 1 - E1 (p t) := by rw [E1_eq H ht]; ring
  simp only [obj, revJ1, revHaz, wd1]
  rw [hv]
  nlinarith [sq_nonneg (e - E1 (p t))]

/-- Equality in the state‑1 HJB at the equilibrium effort `E¹(p_t)`. -/
theorem obj1_eq (H : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t) :
    -wd1 ρ p E1 G v1 t =
      obj 1 ρ 1 (revJ1 (V1B ρ) ⟨E1, E0, G⟩ p t) (revHaz ⟨E1, E0, G⟩ p t) (v1 t) ((E1 ∘ p) t) := by
  have hv : v1 t = 1 - E1 (p t) := by rw [E1_eq H ht]; ring
  simp only [obj, revJ1, revHaz, wd1, Function.comp_apply]
  rw [hv]; ring

/-- **HJB inequality, state 0** (`eq:revODE0` with `e⁰ = v¹ − v⁰`), for any continuation `W ≤ v¹`
after the breakthrough (D‑DEV): `W e − e²/2 + G V^{0,B} − (ρ + e + p E¹ + G) v⁰ ≤ −v̇⁰`. -/
theorem hjb0 (H : IsEqPath ρ p E0 E1 G v0 v1) {W : ℝ} {t : ℝ} (ht : 0 ≤ t) (hW : W ≤ v1 t) :
    HJBIneq 1 ρ W (revJ0 (V0B ρ) ⟨E1, E0, G⟩ p t) (revHaz ⟨E1, E0, G⟩ p t) (v0 t)
      (wd0 ρ p E0 E1 G v0 t) := by
  intro e he
  have hv : v1 t = E0 (p t) + v0 t := by rw [E0_eq H ht]; ring
  have hWe : W * e ≤ v1 t * e := mul_le_mul_of_nonneg_right hW he
  simp only [obj, revJ0, revHaz, wd0]
  rw [hv] at hWe
  nlinarith [sq_nonneg (e - E0 (p t))]

/-- Equality in the state‑0 HJB at the equilibrium effort `E⁰(p_t)` with up‑value `v¹`. -/
theorem obj0_eq (H : IsEqPath ρ p E0 E1 G v0 v1) {t : ℝ} (ht : 0 ≤ t) :
    -wd0 ρ p E0 E1 G v0 t =
      obj 1 ρ (v1 t) (revJ0 (V0B ρ) ⟨E1, E0, G⟩ p t) (revHaz ⟨E1, E0, G⟩ p t) (v0 t)
        ((E0 ∘ p) t) := by
  have hv : v1 t = E0 (p t) + v0 t := by rw [E0_eq H ht]; ring
  simp only [obj, revJ0, revHaz, wd0, Function.comp_apply]
  rw [hv]; ring

/-- **Admissibility of the hazard path.** Along an `IsEqPath` the hazard path `G ∘ p` is
admissible: measurable (`aestronglyMeasurable_of_rcont` with `G_rcont`), non‑negative
(`G_nonneg`), bounded by `E⁰(p) − p E¹(p) ≤ v¹ − v⁰ ≤ 1` (`MarkovBeliefPath.G_le`, the bound after
`lem:instantORnever`) and right‑continuous (`G_rcont`). -/
theorem admG_of_isEqPath (H : IsEqPath ρ p E0 E1 G v0 v1) : AdmissiblePath (G ∘ p) where
  meas := aestronglyMeasurable_of_rcont H.path.G_rcont
  nonneg := H.path.G_nonneg
  bdd := ⟨1, fun s hs => by
    have h1 := H.path.belief.G_le hs
    have h2 := E0_eq H hs
    have h3 : 0 ≤ p s * E1 (p s) :=
      mul_nonneg (H.path.belief.nonneg s hs) ((adm1 H).nonneg s hs)
    obtain ⟨c0, c1, c2⟩ := H.cons s hs
    change G (p s) ≤ 1
    linarith⟩
  rcont := H.path.G_rcont

end EqPath

/-! ## Instant revelation: the stationary withholding equation -/

/-- **The withholding value `ṽ` of Proposition 11 `prop:IR`** (`q(ṽ) = 0` in its proof): for
`ρ > 0`, `e⁰ ≥ 0` and `0 ≤ V^{1,B}_A(0) ≤ 1`, the stationary HJB of a successful firm that withholds
forever (`U = 1`, the rival reveals at rate `e⁰`, value `V^{1,B}_A(0)`) has a solution `w < 1`
(intermediate value theorem on `F(w) = (1 − w)²/2 + e⁰ V^{1,B} − (ρ + e⁰) w`, `F(0) > 0 > F(1)`).
`Revelation.tildev_existsUnique` gives this under `V^{1,B} < 1`; `SubgameValues` gives only `≤`. -/
theorem exists_withhold_hjb {ρ e0 VB : ℝ} (hρ : 0 < ρ) (he0 : 0 ≤ e0) (hB0 : 0 ≤ VB)
    (hB1 : VB ≤ 1) : ∃ w e, w < 1 ∧ HJBRel 1 ρ 1 VB e0 0 0 w 0 e := by
  set F : ℝ → ℝ := fun w => 1 / 2 * (1 - w) ^ 2 + e0 * VB - (ρ + e0) * w with hF
  have hF0 : 0 < F 0 := by simp only [F]; nlinarith [mul_nonneg he0 hB0]
  have hF1 : F 1 < 0 := by simp only [F]; nlinarith [mul_le_mul_of_nonneg_left hB1 he0]
  have hFc : ContinuousOn F (Icc 0 1) := by simp only [F]; fun_prop
  obtain ⟨w, ⟨-, hw1⟩, hFw⟩ := intermediate_value_Ioo' zero_le_one hFc ⟨hF1, hF0⟩
  refine ⟨w, 1 - w, hw1, (HJBRel_iff one_pos hw1).2 ⟨by ring, ?_⟩⟩
  simp only [F] at hFw
  linarith

end RevSuf

open RevSuf

/-! ## P9.1: `IsEqPath` ⇒ pre‑revelation MPBE -/

/-- **P9.1 Sufficiency, mixed and no revelation** (`IsEqPath` ⇒ `IsRevMPBE`; the
converse of P8.1 `RevNecessityStatement`). An equilibrium path other than instant revelation in the
sense of `MainTheorem.IsEqPath` (Appendix `apdx:mixed`: `eq:revODE1`, `eq:revODE0`, `eq:revODEp`,
the first‑order conditions, `eq:mix:indifference`, `v¹ ≥ V^{1,A}_A(p)`, `0 < v⁰ < v¹ < 1`), with
D‑LIP and an admissible hazard path, is a symmetric pre‑revelation MPBE of the optional‑revelation
game (Section `sec:optional`, D‑REV) for the strategy `⟨E1, E0, G⟩`, with value paths `v⁰`, `v¹`.
Assumes P1.1 (`PayoffIntegrableStatement`), through P2. -/
theorem revSufficiency (hInt : PayoffIntegrableStatement) : RevSufficiencyStatement := by
  intro ρ p E0 E1 G v0 v1 hρ hSV H hLip hG
  have hJ1 : BoundedPath (revJ1 (V1B ρ) ⟨E1, E0, G⟩ p) :=
    boundedPath_mul (boundedPath_of_admissible hG) (subgame_comp H hSV.contB1 hSV.bddB1)
  have hJ0 : BoundedPath (revJ0 (V0B ρ) ⟨E1, E0, G⟩ p) :=
    boundedPath_mul (boundedPath_of_admissible hG) (subgame_comp H hSV.contB0 hSV.bddB0)
  have hh := revHaz_adm H hG
  exact
    { adm1 := adm1 H
      adm0 := adm0 H
      admG := hG
      G_pw := H.G_pw
      lipAtZero := hLip
      bayes := H.path.belief
      opt1 := fun t ht e he =>
        verification hInt 1 ρ _ _ _ v1 (wd1 ρ p E1 G v1) one_pos hρ (boundedPath_const 1) hJ1 hh
          H.path.v1_cont (v1_bdd H) H.path.v1_deriv (fun s hs => hjb1 H hs) e he t ht
      opt1_reveal := fun t ht e s he hts =>
        verificationUpTo hInt 1 ρ _ _ _ v1 (wd1 ρ p E1 G v1) one_pos hρ (boundedPath_const 1) hJ1
          hh H.path.v1_cont H.path.v1_deriv (fun s hs => hjb1 H hs) e he t s _ ht hts
          (H.path.option s (ht.trans hts))
      supp_reveal := fun t ht hGt => (H.path.indiff t ht hGt).symm
      supp_withhold := fun t ht _ =>
        (verificationEq hInt 1 ρ _ _ _ v1 (wd1 ρ p E1 G v1) (E1 ∘ p) one_pos hρ
          (boundedPath_const 1) hJ1 hh (adm1 H) H.path.v1_cont (v1_bdd H) H.path.v1_deriv
          (fun s hs => obj1_eq H hs) t ht).symm
      val0 := fun t ht =>
        verificationEq hInt 1 ρ v1 _ _ v0 (wd0 ρ p E0 E1 G v0) (E0 ∘ p) one_pos hρ
          (v1_boundedPath H) hJ0 hh (adm0 H) H.v0_cont (v0_bdd H) H.path.v0_deriv
          (fun s hs => obj0_eq H hs) t ht
      opt0 := fun t ht e W he hW hWv =>
        verification hInt 1 ρ W _ _ v0 (wd0 ρ p E0 E1 G v0) one_pos hρ hW hJ0 hh H.v0_cont
          (v0_bdd H) H.path.v0_deriv (fun s hs => hjb0 H hs (hWv s hs)) e he t ht }

/-- **P9.1 without the admissibility hypothesis on `G ∘ p`**: it follows from
`IsEqPath` (`admG_of_isEqPath`). Only D‑LIP remains to be checked for a concrete equilibrium
(for the mixed path of `exists_mix_path` it is `mixHazardLip`, `ModelMain.lean`). -/
theorem revSufficiency_noAdmG (hInt : PayoffIntegrableStatement) :
    ∀ (ρ : ℝ) (p E0 E1 G v0 v1 : ℝ → ℝ), 0 < ρ → SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) →
      IsEqPath ρ p E0 E1 G v0 v1 →
      (∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Ico (0 : ℝ) δ, |(E0 x - G x) - (E0 0 - G 0)| ≤ L * x) →
        IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) ⟨E1, E0, G⟩ p v0 v1 :=
  fun ρ p E0 E1 G v0 v1 hρ hSV H hLip =>
    revSufficiency hInt ρ p E0 E1 G v0 v1 hρ hSV H hLip (admG_of_isEqPath H)

/-! ## P9.2: `IsIREq` ⇒ pre‑revelation MPBE -/

/-- **P9.2 Sufficiency, instant revelation** (`prop:IR`): an instant‑revelation
equilibrium `MainTheorem.IsIREq ρ e⁰ v⁰` (HJB level: `hjb0`, `noDev`) is a symmetric pre‑revelation
MPBE of the optional‑revelation game with the constant strategy `E¹ = 1 − V^{1,A}_A(0)`,
`E⁰ = G = e⁰` (reveal with certainty, D‑REV), belief `p ≡ 0`, values `v⁰` and
`v¹ ≡ V^{1,A}_A(0)`. Assumes P1.1 (`PayoffIntegrableStatement`), through P2. -/
theorem irSufficiency (hInt : PayoffIntegrableStatement) : IRSufficiencyStatement := by
  intro ρ e0 v0 hρ hSV hIR
  have hIR' : Revelation.IsInstantRevEq 1 1 ρ (V1A ρ 0) (V1B ρ 0) (V0B ρ 0) e0 v0 := hIR
  have hA := hSV.bddA 0 ⟨le_rfl, zero_lt_one⟩
  have hB := hSV.bddB1 0 ⟨le_rfl, zero_lt_one⟩
  obtain ⟨he0, hEq0, hMax0⟩ := hIR'.hjb0
  obtain ⟨w, ew, -, hw⟩ := exists_withhold_hjb hρ he0 hB.1 hB.2
  have hwA : w ≤ V1A ρ 0 := hIR'.noDev w ew hw
  -- the constant paths of the strategy `⟨1 − V1A ρ 0, e0, e0⟩` along `p ≡ 0`
  have hJ1 : BoundedPath (revJ1 (V1B ρ) ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩
      (fun _ => 0)) := boundedPath_const (e0 * V1B ρ 0)
  have hJ0 : BoundedPath (revJ0 (V0B ρ) ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩
      (fun _ => 0)) := boundedPath_const (e0 * V0B ρ 0)
  have hh : AdmissiblePath (revHaz ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩
      (fun _ => 0)) := admissible_const (c := 0 * (1 - V1A ρ 0) + e0) (by linarith)
  have hd : ∀ (c t : ℝ), 0 ≤ t → HasDerivWithinAt (fun _ => c) ((fun _ => (0 : ℝ)) t) (Ici t) t :=
    fun c t _ => hasDerivWithinAt_const t _ c
  -- state 1: the constant `V1A ρ 0` satisfies the HJB inequality (it is `≥ w̃`)
  have hHJB1 : ∀ t, 0 ≤ t → HJBIneq 1 ρ 1
      (revJ1 (V1B ρ) ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩ (fun _ => 0) t)
      (revHaz ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩ (fun _ => 0) t) (V1A ρ 0) 0 := by
    intro t _ e he
    have h1 := hw.2.2 e he
    simp only [hjbObj] at h1
    simp only [obj, revJ1, revHaz]
    nlinarith [mul_nonneg (by linarith : 0 ≤ ρ + e + e0) (sub_nonneg.2 hwA)]
  exact
    { adm1 := admissible_const (c := 1 - V1A ρ 0) (sub_nonneg.2 hA.2)
      adm0 := admissible_const he0
      admG := admissible_const he0
      G_pw := piecewiseCont_const e0
      lipAtZero := ⟨0, 1, one_pos, fun x _ => by simp⟩
      bayes :=
        { cont := continuousOn_const
          deriv := fun t _ => (hasDerivWithinAt_const t _ 0).congr_deriv (by simp [drift])
          init := rfl
          nonneg := fun _ _ => le_rfl
          lt_one := fun _ _ => zero_lt_one }
      opt1 := fun t ht e he =>
        verification hInt 1 ρ _ _ _ (fun _ => V1A ρ 0) (fun _ => 0) one_pos hρ
          (boundedPath_const 1) hJ1 hh continuousOn_const ⟨|V1A ρ 0|, fun _ _ => le_rfl⟩
          (hd _) hHJB1 e he t ht
      opt1_reveal := fun t ht e s he hts =>
        verificationUpTo hInt 1 ρ _ _ _ (fun _ => V1A ρ 0) (fun _ => 0) one_pos hρ
          (boundedPath_const 1) hJ1 hh continuousOn_const (hd _) hHJB1 e he t s _ ht hts le_rfl
      supp_reveal := fun _ _ _ => rfl
      supp_withhold := fun t _ h => by
        exfalso
        rcases h with h | h
        · exact lt_irrefl e0 h
        · exact lt_irrefl (0 : ℝ) h
      val0 := fun t ht =>
        verificationEq hInt 1 ρ _ _ _ (fun _ => v0) (fun _ => 0) _ one_pos hρ
          (boundedPath_const (V1A ρ 0)) hJ0 hh (admissible_const he0) continuousOn_const
          ⟨|v0|, fun _ _ => le_rfl⟩ (hd _) (fun s _ => by
            simp only [hjbObj] at hEq0
            simp only [obj, revJ0, revHaz]
            linarith) t ht
      opt0 := fun t ht e W he hW hWv =>
        verification hInt 1 ρ W _ _ (fun _ => v0) (fun _ => 0) one_pos hρ hW hJ0 hh
          continuousOn_const ⟨|v0|, fun _ _ => le_rfl⟩ (hd _) (fun s hs e' he' => by
            have h1 := hMax0 e' he'
            have h2 : W s * e' ≤ V1A ρ 0 * e' := mul_le_mul_of_nonneg_right (hWv s hs) he'
            simp only [hjbObj] at h1
            simp only [obj, revJ0, revHaz]
            linarith) e he t ht }

end

end RevealingRR.Model
