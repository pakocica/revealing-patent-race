import RevealingRR.ModelInterface
import RevealingRR.Common

/-!
# Value bounds for the payoff functional

The constraints `0 < v⁰ < v¹ < v` of Problem 1 `prob:ODEsyme`, Problem S1 `prob:ODE1pe` and
`IsEqPath` hold in every equilibrium (Appendix C, `apdx:value`); at the game level they are
theorems about the payoff functional of D‑PAY, proved here once.

## Contents

* Paths: constant paths, admissible ⇒ bounded, continuous‑and‑bounded ⇒ bounded/admissible
  (`boundedPath_const`, `boundedPath_of_admissible`, `boundedPath_of_continuousOn`,
  `admissible_of_continuousOn`), the flow bound `flow_bdd`.
* A value path `v = payoff e` on `[0, ∞)` is continuous, bounded, a `BoundedPath`, and has the
  right derivative of P1.5 (`value_continuousOn`, `value_bdd`, `value_boundedPath`,
  `value_hasDerivWithinAt`).
* **Comparison** (`payoff_lt_of_flow_lt`, `lt_payoff_of_lt_flow`): the payoff stays below
  (above) a constant `c` if the flow is below (above) `K c`, `K = r + e + h` the exit rate.
  Proof: `u = c − payoff` solves `u̇ = K u − (K c − flow)` (P1.5), and `Common.pos_of_linODE`.
* **`payoff_lt_U`**: the payoff is `< c` when the up‑value is `≤ c`, the exogenous flow value is
  `≤ c h` and `c > 0` (no payoff reaches the patent value: `v¹ < 1`).
* **`payoff_pos_of_flow_pos`**, **`payoff_pos_of_const`**: a positive flow gives a positive payoff
  (`v¹ > 0`, `v⁰ > 0` via a positive deviation).
* `HJBEq.foc_of_le`: the first‑order condition `a e₀ = U − w` of the HJB equation when `w ≤ U`
  (Appendix C, equation (31) `eq:priv:foc`).

## Premises

The P1 statements `PayoffBoundStatement` (P1.2) and `PayoffDerivStatement` (P1.5) enter as
explicit hypotheses `hBnd`, `hDeriv` (proved in `ModelPayoff.lean`; this file does
not import it). Generic analysis, no paper content beyond D‑PAY/D‑DEV.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

namespace Bounds

/-! ## Paths -/

/-- A constant path is a `BoundedPath` (the up‑value `v = 1`, the zero flow value). -/
theorem boundedPath_const (c : ℝ) : BoundedPath (fun _ => c) where
  meas := aestronglyMeasurable_const
  bdd := ⟨|c|, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- An admissible path (D‑DEV) is a `BoundedPath`. -/
theorem boundedPath_of_admissible {f : ℝ → ℝ} (hf : AdmissiblePath f) : BoundedPath f where
  meas := hf.meas
  bdd := by
    obtain ⟨M, hM⟩ := hf.bdd
    exact ⟨M, fun s hs => by rw [abs_of_nonneg (hf.nonneg s hs)]; exact hM s hs⟩
  rcont := hf.rcont

/-- A path continuous and bounded on `[0, ∞)` is a `BoundedPath`. -/
theorem boundedPath_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hb : ∃ M, ∀ s, 0 ≤ s → |f s| ≤ M) : BoundedPath f where
  meas := hc.aestronglyMeasurable measurableSet_Ici
  bdd := hb
  rcont := fun s hs => (hc s hs).mono (Ici_subset_Ici.2 hs)

/-- A path continuous, non‑negative and bounded on `[0, ∞)` is admissible (D‑DEV). -/
theorem admissible_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hnn : ∀ s, 0 ≤ s → 0 ≤ f s) (hb : ∃ M, ∀ s, 0 ≤ s → f s ≤ M) : AdmissiblePath f where
  meas := hc.aestronglyMeasurable measurableSet_Ici
  nonneg := hnn
  bdd := hb
  rcont := fun s hs => (hc s hs).mono (Ici_subset_Ici.2 hs)

/-- The flow `U e − a e²/2 + J` of bounded `U`, `J` and an admissible `e` is bounded. -/
theorem flow_bdd {a : ℝ} {U J e : ℝ → ℝ} (hU : BoundedPath U) (hJ : BoundedPath J)
    (he : AdmissiblePath e) : ∃ M, ∀ s, 0 ≤ s → |flow a U J e s| ≤ M := by
  obtain ⟨MU, hMU⟩ := hU.bdd
  obtain ⟨MJ, hMJ⟩ := hJ.bdd
  obtain ⟨Me, hMe⟩ := he.bdd
  refine ⟨MU * Me + |a| / 2 * Me ^ 2 + MJ, fun s hs => ?_⟩
  have h0 := he.nonneg s hs
  have h1 := hMe s hs
  have hU' := hMU s hs
  have hJ' := hMJ s hs
  have e1 : |U s * e s| ≤ MU * Me := by
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hU' h1 h0 ((abs_nonneg _).trans hU')
  have e2 : |a / 2 * e s ^ 2| ≤ |a| / 2 * Me ^ 2 := by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg (sq_nonneg (e s))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 h1 2) (by positivity)
  unfold flow
  calc |U s * e s - a / 2 * e s ^ 2 + J s|
      ≤ |U s * e s - a / 2 * e s ^ 2| + |J s| := abs_add_le _ _
    _ ≤ |U s * e s| + |a / 2 * e s ^ 2| + |J s| := by gcongr; exact abs_sub _ _
    _ ≤ MU * Me + |a| / 2 * Me ^ 2 + MJ := by linarith

/-- The exit rate `r + e + h` is at least `r` (efforts and hazards are non‑negative). -/
theorem le_exitRate {r : ℝ} {h e : ℝ → ℝ} (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {s : ℝ} (hs : 0 ≤ s) : r ≤ exitRate r h e s := by
  have := hh.nonneg s hs; have := he.nonneg s hs
  simp only [exitRate]; linarith

/-! ## Value paths (P1.2, P1.5) -/

section Value

variable {a r : ℝ} {U J h e v : ℝ → ℝ}

/-- The payoff is bounded on `[0, ∞)` (P1.2). -/
theorem payoff_bdd (hBnd : PayoffBoundStatement) (hr : 0 < r) (hU : BoundedPath U)
    (hJ : BoundedPath J) (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    ∃ M, ∀ t, 0 ≤ t → |payoff a r U J h e t| ≤ M := by
  obtain ⟨M, hM⟩ := flow_bdd (a := a) hU hJ he
  exact ⟨M / r, hBnd a r M U J h e hr hU hJ hh he hM⟩

/-- A value path (`v = payoff e` on `[0, ∞)`, the fields `val…` of the equilibrium definitions) is
continuous on `[0, ∞)` (P1.5). -/
theorem value_continuousOn (hDeriv : PayoffDerivStatement) (hr : 0 < r) (hU : BoundedPath U)
    (hJ : BoundedPath J) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    (hval : ∀ t, 0 ≤ t → v t = payoff a r U J h e t) : ContinuousOn v (Ici 0) :=
  (hDeriv a r U J h e hr hU hJ hh he).1.congr fun t ht => hval t ht

/-- A value path is bounded on `[0, ∞)` (P1.2). -/
theorem value_bdd (hBnd : PayoffBoundStatement) (hr : 0 < r) (hU : BoundedPath U)
    (hJ : BoundedPath J) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    (hval : ∀ t, 0 ≤ t → v t = payoff a r U J h e t) : ∃ M, ∀ t, 0 ≤ t → |v t| ≤ M := by
  obtain ⟨M, hM⟩ := payoff_bdd (a := a) hBnd hr hU hJ hh he
  exact ⟨M, fun t ht => by rw [hval t ht]; exact hM t ht⟩

/-- A value path is a `BoundedPath`, so it can serve as the up‑value of the state below
(`val0`, `opt0` with `W = v1`). -/
theorem value_boundedPath (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hval : ∀ t, 0 ≤ t → v t = payoff a r U J h e t) : BoundedPath v :=
  boundedPath_of_continuousOn (value_continuousOn hDeriv hr hU hJ hh he hval)
    (value_bdd hBnd hr hU hJ hh he hval)

/-- A value path has the right derivative `(r + e + h) v − flow` of P1.5 at every `t ≥ 0`. -/
theorem value_hasDerivWithinAt (hDeriv : PayoffDerivStatement) (hr : 0 < r)
    (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    (hval : ∀ t, 0 ≤ t → v t = payoff a r U J h e t) :
    ∀ t, 0 ≤ t → HasDerivWithinAt v (exitRate r h e t * v t - flow a U J e t) (Ici t) t := by
  intro t ht
  have hEq : EqOn v (payoff a r U J h e) (Ici t) := fun s hs => hval s (ht.trans hs)
  rw [hval t ht]
  exact ((hDeriv a r U J h e hr hU hJ hh he).2 t ht).congr hEq (hval t ht)

end Value

end Bounds

/-! ## Comparison with constants -/

section Compare

open Bounds

variable {a r : ℝ} {U J h e : ℝ → ℝ}

/-- **Upper comparison.** If the flow stays below `K c` (`K = r + e + h`), the payoff stays below
`c` on `[0, ∞)`. (`u = c − payoff` solves `u̇ = K u − (K c − flow)` by P1.5, with `K ≥ r > 0` and
`K c − flow > 0`; `Common.pos_of_linODE`.) Premises: P1.2, P1.5. -/
theorem payoff_lt_of_flow_lt (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) {c : ℝ} (hlt : ∀ s, 0 ≤ s → flow a U J e s < exitRate r h e s * c) :
    ∀ t, 0 ≤ t → payoff a r U J h e t < c := by
  obtain ⟨M, hM⟩ := payoff_bdd (a := a) hBnd hr hU hJ hh he
  have hd := hDeriv a r U J h e hr hU hJ hh he
  have key := pos_of_linODE (u := fun t => c - payoff a r U J h e t)
    (u' := fun t => -(exitRate r h e t * payoff a r U J h e t - flow a U J e t))
    (k := exitRate r h e) (f := fun t => exitRate r h e t * c - flow a U J e t) (B := c - M) hr
    (continuousOn_const.sub hd.1) (fun t ht => (hd.2 t ht).const_sub c) (fun t _ => by ring)
    (fun t ht => le_exitRate hh he ht) (fun t ht => by have := hlt t ht; linarith)
    (fun t ht => by have := (abs_le.1 (hM t ht)).2; linarith)
  intro t ht
  have := key t ht
  linarith

/-- **Lower comparison.** If the flow stays above `K c`, the payoff stays above `c` on `[0, ∞)`.
Premises: P1.2, P1.5. -/
theorem lt_payoff_of_lt_flow (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) {c : ℝ} (hlt : ∀ s, 0 ≤ s → exitRate r h e s * c < flow a U J e s) :
    ∀ t, 0 ≤ t → c < payoff a r U J h e t := by
  obtain ⟨M, hM⟩ := payoff_bdd (a := a) hBnd hr hU hJ hh he
  have hd := hDeriv a r U J h e hr hU hJ hh he
  have key := pos_of_linODE (u := fun t => payoff a r U J h e t - c)
    (u' := fun t => exitRate r h e t * payoff a r U J h e t - flow a U J e t)
    (k := exitRate r h e) (f := fun t => flow a U J e t - exitRate r h e t * c) (B := -M - c) hr
    (hd.1.sub continuousOn_const) (fun t ht => (hd.2 t ht).sub_const c) (fun t _ => by ring)
    (fun t ht => le_exitRate hh he ht) (fun t ht => by have := hlt t ht; linarith)
    (fun t ht => by have := (abs_le.1 (hM t ht)).1; linarith)
  intro t ht
  have := key t ht
  linarith

/-- **`payoff_lt_U`** (the strict constraint `v¹ < v`). If the
up‑value is at most `c > 0`, the exogenous flow value is at most `c · h` (each exogenous event is
worth at most `c`) and `a ≥ 0`, then the payoff is `< c` on `[0, ∞)`: the flow
`U e − a e²/2 + J ≤ c e + c h` is below `K c = r c + c e + c h`. Premises: P1.2, P1.5. -/
theorem payoff_lt_U (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) {c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hUc : ∀ s, 0 ≤ s → U s ≤ c)
    (hJc : ∀ s, 0 ≤ s → J s ≤ c * h s) : ∀ t, 0 ≤ t → payoff a r U J h e t < c := by
  refine payoff_lt_of_flow_lt hBnd hDeriv hr hU hJ hh he fun s hs => ?_
  have h1 : U s * e s ≤ c * e s := mul_le_mul_of_nonneg_right (hUc s hs) (he.nonneg s hs)
  have h2 : 0 ≤ a / 2 * e s ^ 2 := by positivity
  have h3 := hJc s hs
  have h4 : 0 < r * c := mul_pos hr hc
  simp only [flow, exitRate]
  nlinarith

/-- **Positive flow ⇒ positive payoff** (the case `c = 0` of `lt_payoff_of_lt_flow`).
Premises: P1.2, P1.5. -/
theorem payoff_pos_of_flow_pos (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hpos : ∀ s, 0 ≤ s → 0 < flow a U J e s) :
    ∀ t, 0 ≤ t → 0 < payoff a r U J h e t :=
  lt_payoff_of_lt_flow hBnd hDeriv hr hU hJ hh he fun s hs => by
    rw [mul_zero]; exact hpos s hs

/-- **`payoff_pos_of_const`** (the constraint `v > 0`). If the
up‑value is at least `m`, the exogenous flow value is non‑negative, and the constant effort
`c > 0` satisfies `a c < 2 m`, then the payoff of the constant path `c` is positive on `[0, ∞)`
(its flow is `≥ c (m − a c/2) > 0`). With `opt`, every equilibrium value is positive.
Premises: P1.2, P1.5. -/
theorem payoff_pos_of_const (hBnd : PayoffBoundStatement) (hDeriv : PayoffDerivStatement)
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    {m c : ℝ} (hc : 0 < c) (hac : a * c < 2 * m) (hUm : ∀ s, 0 ≤ s → m ≤ U s)
    (hJ0 : ∀ s, 0 ≤ s → 0 ≤ J s) : ∀ t, 0 ≤ t → 0 < payoff a r U J h (fun _ => c) t := by
  have hcadm : AdmissiblePath (fun _ : ℝ => c) :=
    admissible_of_continuousOn continuousOn_const (fun _ _ => hc.le) ⟨c, fun _ _ => le_rfl⟩
  refine payoff_pos_of_flow_pos hBnd hDeriv hr hU hJ hh hcadm fun s hs => ?_
  have h1 : m * c ≤ U s * c := mul_le_mul_of_nonneg_right (hUm s hs) hc.le
  have h2 : 0 < c * (2 * m - a * c) := mul_pos hc (by linarith)
  have h3 := hJ0 s hs
  simp only [flow]
  nlinarith

end Compare

/-! ## The first‑order condition of the HJB equation -/

/-- **First‑order condition** (Appendix C `apdx:value`, equation (31) `eq:priv:foc`;
`Symmetric.foc_max`): if `HJBEq` holds with maximizer `e₀` and the gain `U − w` is non‑negative, then `a e₀ = U − w`
(the objective is the concave quadratic `(U − w) e − a e²/2 + const`, maximized over `e ≥ 0` at
`(U − w)/a`). -/
theorem HJBEq.foc_of_le {a r U J h w wd e₀ : ℝ} (H : HJBEq a r U J h w wd e₀) (ha : 0 < a)
    (hwU : w ≤ U) : a * e₀ = U - w := by
  obtain ⟨_, heq, hmax⟩ := H
  set E := (U - w) / a with hEdef
  have hU : U = a * E + w := by rw [hEdef]; field_simp; ring
  have hm := hmax E (div_nonneg (sub_nonneg.2 hwU) ha.le)
  have key : obj a r U J h w E - obj a r U J h w e₀ = a / 2 * (E - e₀) ^ 2 := by
    simp only [obj]; rw [hU]; ring
  have h3 : a * (E - e₀) ^ 2 ≤ 0 := by linarith
  have h4 : (E - e₀) ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h3 ha) (sq_nonneg _)
  have h5 : E = e₀ := by have := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h4; linarith
  rw [← h5, hU]; ring

end RevealingRR.Model
