import RevealingRR.ModelInterface
import RevealingRR.Common

/-!
# Equilibrium ⇒ HJB: the one‑shot deviation argument

Statement `NecessityStatement` (P3.1) of `ModelInterface.lean`. This is the paper's `Δt → 0`
derivation of the HJB equation (equation (24) `eq:max`, Appendix A `apdx:prelim`; for private
information Appendix C `apdx:value`, whose first‑order condition is (31) `eq:priv:foc`; used for
Problem 1 `prob:ODEsyme`, Problem S1 `prob:ODE1pe` and the HJBs of Section 7 `sec:optional`), done
for the payoff functional of D‑PAY against the deviation class of D‑DEV.

## The argument

Fix `t ≥ 0`, an effort `c ≥ 0`, and write `w := payoff e`, `P := payoff (const c)`,
`K_c := r + c + h` (the exit rate under effort `c`). For `Δ > 0` the one‑shot deviation
`oneShot e t Δ c` (effort `c` on `[t, t + Δ)`, then `e`) earns, by the Bellman identity (P1.3) at
`t + Δ`, locality (P1.4: from `t + Δ` on it is `e`) and the Bellman identity of the constant path
`c` (the two integrands differ at the single date `t + Δ` only),
`φ(Δ) := P t + exp(−∫_t^{t+Δ} K_c) · (w (t + Δ) − P (t + Δ))`.
So `φ(Δ) ≤ w t = φ(0)` for `Δ > 0` (no profitable one‑shot deviation). The right derivative of `φ`
at `0` (one‑sided FTC for the discount factor, P1.5 for `w` and `P`) is
`obj(c) − (−wd_t)`, with `wd_t = (r + e_t + h_t) w_t − flow_t` the right derivative of `w`
(P1.5); it is `≤ 0` (`Common.rderiv_zero_nonpos`), which is the HJB inequality. The equality part
of `HJBEq` is the definition of `wd_t` (algebra).

Using the constant path `c` (whose payoff is differentiable by P1.5) avoids differentiating an
integral with a `Δ`‑dependent integrand: the only FTC needed is for `Δ ↦ ∫_t^{t+Δ} K_c`.

## Premises

`necessity` assumes the P1 statements `PayoffBellmanStatement` (P1.3), `PayoffLocalStatement`
(P1.4), `PayoffDerivStatement` (P1.5, only its derivative half) and `OneShotAdmissibleStatement`
(P1.7), each as an explicit hypothesis (P1 is proved in `ModelPayoff.lean`); it uses
neither `0 < a` nor the bound/integrability statements directly. The corollary `hjbEq_of_opt` is
the form the statements P5–P8 use: value = payoff of the equilibrium path, and no admissible path
does better.

Generic analysis, no paper content beyond D‑PAY/D‑DEV.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

/-! ## Small analytic lemmas -/

/-- A constant non‑negative effort path is admissible (D‑DEV). -/
theorem admissible_const {c : ℝ} (hc : 0 ≤ c) : AdmissiblePath (fun _ => c) where
  meas := aestronglyMeasurable_const
  nonneg := fun _ _ => hc
  bdd := ⟨c, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- An interval integral over `[a, b]` sees only the open interval `(a, b)`: integrands that agree
there have the same integral (no integrability needed). -/
theorem intervalIntegral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ x ∈ Ioo a b, f x = g x) : ∫ x in a..b, f x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo h

/-- Shifting a right derivative at `t` to a right derivative at `Δ = 0` of `Δ ↦ f (t + Δ)`. -/
theorem hasDerivWithinAt_shift {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivWithinAt f f' (Ici t) t) :
    HasDerivWithinAt (fun Δ => f (t + Δ)) f' (Ici 0) 0 := by
  have h1 : HasDerivWithinAt f f' (Ici t) (t + 0) := by rw [add_zero]; exact hf
  have hadd : HasDerivWithinAt (fun Δ : ℝ => t + Δ) 1 (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).hasDerivWithinAt
  have hmaps : MapsTo (fun Δ : ℝ => t + Δ) (Ici 0) (Ici t) := fun x hx => by
    simp only [mem_Ici] at hx ⊢; linarith
  simpa [Function.comp_def] using h1.comp (0 : ℝ) hadd hmaps

/-- Right derivative at `Δ = 0` of the survival‑and‑discount factor `Δ ↦ exp(−∫_t^{t+Δ} K)` of a
rate `K` that is measurable on `[0, ∞)` and right‑continuous at `t ≥ 0`: it is `−K t`
(one‑sided FTC, `intervalIntegral.integral_hasDerivWithinAt_right`; probe `ProbeFTC`). -/
theorem hasDerivWithinAt_disc_shift {K : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmeas : AEStronglyMeasurable K (volume.restrict (Ici 0)))
    (hc : ContinuousWithinAt K (Ici t) t) :
    HasDerivWithinAt (fun Δ => disc K t (t + Δ)) (-K t) (Ici 0) 0 := by
  have hsm : StronglyMeasurableAtFilter K (𝓝[>] t) :=
    ⟨Ici 0, mem_of_superset self_mem_nhdsWithin fun _x hx => le_trans ht (le_of_lt hx), hmeas⟩
  have h1 : HasDerivWithinAt (fun u => ∫ x in t..u, K x) (K t) (Ici t) t :=
    intervalIntegral.integral_hasDerivWithinAt_right IntervalIntegrable.refl hsm
      (hc.mono Ioi_subset_Ici_self)
  have h2 := (hasDerivWithinAt_shift h1).neg.exp
  unfold disc
  convert h2 using 1
  simp

/-! ## The one‑shot deviation payoff -/

section OneShot

variable {a r : ℝ} {U J h e : ℝ → ℝ} {t c : ℝ}

/-- **The value of a one‑shot deviation** (the paper's `Δt` deviation in
`eq:max`, Appendix A, and Appendix C `apdx:value`). For `Δ > 0`, effort `c ≥ 0` on
`[t, t + Δ)` and then `e` earns `P t + exp(−∫_t^{t+Δ} (r + c + h)) (w (t + Δ) − P (t + Δ))`,
with `w = payoff e` and `P` the payoff of the constant path `c`. Premises: P1.3 (Bellman, for
the deviation and for the constant path), P1.4 (locality, from `t + Δ` on), P1.7 (the deviation
is admissible). -/
theorem payoff_oneShot_eq (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hOne : OneShotAdmissibleStatement) (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) (ht : 0 ≤ t) (hc : 0 ≤ c) {Δ : ℝ}
    (hΔ : 0 < Δ) :
    payoff a r U J h (oneShot e t Δ c) t =
      payoff a r U J h (fun _ => c) t + disc (exitRate r h (fun _ => c)) t (t + Δ) *
        (payoff a r U J h e (t + Δ) - payoff a r U J h (fun _ => c) (t + Δ)) := by
  have htΔ : t ≤ t + Δ := by linarith
  have hadm' := hOne e t Δ c he hc
  have hB1 := hBell a r U J h (oneShot e t Δ c) hr hU hJ hh hadm' t (t + Δ) ht htΔ
  have hB2 := hBell a r U J h (fun _ => c) hr hU hJ hh (admissible_const hc) t (t + Δ) ht htΔ
  have hL := hLoc a r U J h e (oneShot e t Δ c) hr hU hJ hh he hadm' (t + Δ) (by linarith)
    (fun s hs => by simp [oneShot, not_lt.2 hs])
  -- on `[t, s] ⊆ [t, t + Δ]` the exit rates agree except possibly at `t + Δ`
  have hdisc : ∀ s, t ≤ s → s ≤ t + Δ →
      disc (exitRate r h (oneShot e t Δ c)) t s = disc (exitRate r h (fun _ => c)) t s := by
    intro s hts hs
    unfold disc
    rw [intervalIntegral_congr_Ioo hts (g := exitRate r h (fun _ => c))]
    intro u hu
    simp [exitRate, oneShot, show u < t + Δ by linarith [hu.2]]
  have hI : (∫ s in t..t + Δ, disc (exitRate r h (oneShot e t Δ c)) t s *
        flow a U J (oneShot e t Δ c) s) =
      ∫ s in t..t + Δ, disc (exitRate r h (fun _ => c)) t s * flow a U J (fun _ => c) s := by
    apply intervalIntegral_congr_Ioo htΔ
    intro s hs
    rw [hdisc s hs.1.le hs.2.le]
    simp [flow, oneShot, hs.2]
  simp only [payoffUpTo] at hB1 hB2
  rw [hB1, hI, hdisc (t + Δ) htΔ le_rfl, ← hL]
  linear_combination (-1 : ℝ) * hB2

end OneShot

/-! ## P3.1: necessity of the HJB equation -/

/-- **P3.1 Necessity** (`NecessityStatement`; the HJB derivation from `eq:max`
in Appendix A `apdx:prelim:effort` and Section 7 `sec:optional`). If no one‑shot deviation from an
admissible path `e` is profitable at any date, then at every `t ≥ 0` the payoff `w = payoff e`
satisfies the HJB equation `HJBEq` with maximizer `e t` and right derivative
`wd_t = (r + e_t + h_t) w_t − flow_t` (P1.5).

Premises (as hypotheses, proved in `ModelPayoff.lean`): `PayoffBellmanStatement` (P1.3),
`PayoffLocalStatement` (P1.4), `PayoffDerivStatement` (P1.5), `OneShotAdmissibleStatement` (P1.7).
The statement's `0 < a` is not used. -/
theorem necessity (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) :
    NecessityStatement := by
  intro a r U J h e _ha hr hU hJ hh he hdev t ht
  refine ⟨he.nonneg t ht, by simp only [obj, exitRate, flow]; ring, ?_⟩
  intro c hc
  have hcadm := admissible_const hc
  -- the deviation value `φ` (`payoff_oneShot_eq`) and its right derivative at `Δ = 0`
  have hwd := (hDeriv a r U J h e hr hU hJ hh he).2 t ht
  have hPd := (hDeriv a r U J h (fun _ => c) hr hU hJ hh hcadm).2 t ht
  have hKeq : exitRate r h (fun _ => c) = fun s => (r + c) + h s := by
    funext s; simp [exitRate]
  have hKd : HasDerivWithinAt (fun Δ => disc (exitRate r h (fun _ => c)) t (t + Δ))
      (-exitRate r h (fun _ => c) t) (Ici 0) 0 := by
    refine hasDerivWithinAt_disc_shift ht ?_ ?_ <;> rw [hKeq]
    · exact aestronglyMeasurable_const.add hh.meas
    · exact continuousWithinAt_const.add (hh.rcont t ht)
  have hφd : HasDerivWithinAt (fun Δ => payoff a r U J h (fun _ => c) t +
        disc (exitRate r h (fun _ => c)) t (t + Δ) *
          (payoff a r U J h e (t + Δ) - payoff a r U J h (fun _ => c) (t + Δ)))
      (-exitRate r h (fun _ => c) t * (payoff a r U J h e t - payoff a r U J h (fun _ => c) t) +
        ((exitRate r h e t * payoff a r U J h e t - flow a U J e t) -
          (exitRate r h (fun _ => c) t * payoff a r U J h (fun _ => c) t -
            flow a U J (fun _ => c) t))) (Ici 0) 0 := by
    convert (hKd.mul ((hasDerivWithinAt_shift hwd).sub (hasDerivWithinAt_shift hPd))).const_add
      (payoff a r U J h (fun _ => c) t) using 1
    simp [disc]
  -- `φ(Δ) ≤ φ(0) = w t` for `Δ > 0`
  have hle := rderiv_zero_nonpos hφd (fun Δ hΔ => by
    rw [← payoff_oneShot_eq hBell hLoc hOne hr hU hJ hh he ht hc hΔ]
    simpa [disc] using hdev t ht c Δ hc hΔ)
  simp only [obj, exitRate, flow] at hle ⊢
  linear_combination hle

/-- **The form the statements P5–P8 use** (from `val`, `opt` and P3.1). If the value path
`v` is the payoff of the equilibrium path `e` (`val1`, `val0`, …) and no admissible effort path
earns more than `v` at any date (`opt1`, `opt0` with `W` fixed, …), then at every `t ≥ 0`, `v` has
the right derivative `wd_t = (r + e_t + h_t) v_t − flow_t` and satisfies `HJBEq` with maximizer
`e t`. Premises: the four P1 statements of `necessity`. -/
theorem hjbEq_of_opt (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) {a r : ℝ}
    {U J h e v : ℝ → ℝ} (ha : 0 < a) (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e)
    (hval : ∀ t, 0 ≤ t → v t = payoff a r U J h e t)
    (hopt : ∀ t, 0 ≤ t → ∀ e', AdmissiblePath e' → payoff a r U J h e' t ≤ v t) :
    ∀ t, 0 ≤ t →
      HasDerivWithinAt v (exitRate r h e t * v t - flow a U J e t) (Ici t) t ∧
      HJBEq a r (U t) (J t) (h t) (v t) (exitRate r h e t * v t - flow a U J e t) (e t) := by
  intro t ht
  have hEq : EqOn v (payoff a r U J h e) (Ici t) := fun s hs => hval s (ht.trans hs)
  have hd := (hDeriv a r U J h e hr hU hJ hh he).2 t ht
  rw [hval t ht]
  refine ⟨hd.congr hEq (hval t ht), ?_⟩
  refine necessity hBell hLoc hDeriv hOne a r U J h e ha hr hU hJ hh he ?_ t ht
  intro s hs c Δ hc hΔ
  rw [← hval s hs]
  exact hopt s hs _ (hOne e s Δ c he hc)

end RevealingRR.Model
