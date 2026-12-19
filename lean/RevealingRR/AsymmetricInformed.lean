import RevealingRR.AsymmetricDynamics

/-!
# Proposition 6 `prop:e1Ae1B`, last claim: existence of the informed-perspective value `v^{1,A/B}`

Proposition `prop:e1Ae1B` compares `v^{1,B}` with the value `v^{1,A/B}` of firm `A` "from an
informed
perspective", a bounded solution of a linear equation along the equilibrium path (equation (35)
`eq:vAB`). `prop_e1Ae1B_sol` (`AsymmetricDynamics.lean`) proves the comparison for
*every* bounded solution; this file proves that exactly one exists (`prop_e1Ae1B_exists`), so the
claim is about a well-defined object.

* `exists_bounded_linODE`: `u̇ = k u − f` with `k ≥ c > 0`, `f` bounded and continuous, has the
  bounded solution `u t = ∫_t^∞ f(s) e^{−∫_t^s k} ds`.
* `nonpos_of_linODE_hom`, `bounded_linODE_unique`: bounded solutions are unique.
-/

open Set Filter Topology MeasureTheory

namespace RevealingRR

/-- **Existence of a bounded solution of a linear equation.** If `k`, `f` are continuous on
`[0, ∞)`, `k ≥ c > 0` and `|f| ≤ M` there, then `u̇ = k u − f` has a solution on `[0, ∞)` with
`|u| ≤ M / c`, namely `u t = ∫_t^∞ f(s) e^{−∫_t^s k} ds`. (Written as
`u t = e^{K t} (C − ∫_0^t f e^{−K})` with `K = ∫_0^· k` and `C = ∫_0^∞ f e^{−K}`, it is
differentiable by the fundamental theorem of calculus.) -/
theorem exists_bounded_linODE {k f : ℝ → ℝ} {c M : ℝ} (hc : 0 < c)
    (hk : ContinuousOn k (Ici 0)) (hf : ContinuousOn f (Ici 0))
    (hkc : ∀ t, 0 ≤ t → c ≤ k t) (hfM : ∀ t, 0 ≤ t → |f t| ≤ M) :
    ∃ u : ℝ → ℝ, Continuous u ∧
      (∀ t, 0 ≤ t → HasDerivAt u (k t * u t - f t) t) ∧
      (∀ t, 0 ≤ t → |u t| ≤ M / c) := by
  -- extend `k` and `f` continuously to `ℝ` by their values at `0`
  have hmax : Continuous fun t : ℝ => max t 0 := continuous_id.max continuous_const
  have hmem : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => le_max_right t 0
  set k' : ℝ → ℝ := fun t => k (max t 0)
  set f' : ℝ → ℝ := fun t => f (max t 0)
  have hk'c : Continuous k' := hk.comp_continuous hmax hmem
  have hf'c : Continuous f' := hf.comp_continuous hmax hmem
  have hk'e : ∀ t, 0 ≤ t → k' t = k t := fun t ht => by simp [k', max_eq_left ht]
  have hf'e : ∀ t, 0 ≤ t → f' t = f t := fun t ht => by simp [f', max_eq_left ht]
  -- `K = ∫_0^· k` grows at rate at least `c`
  set K : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, k' s
  have hKd : ∀ t, HasDerivAt K (k' t) t := fun t =>
    (hk'c.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hKc : Continuous K := continuous_iff_continuousAt.2 fun t => (hKd t).continuousAt
  have hKinc : ∀ t s, 0 ≤ t → t ≤ s → K t + c * (s - t) ≤ K s := fun t s ht hts =>
    ge_of_rderiv_ge hts hKc.continuousOn (fun τ _ => (hKd τ).hasDerivWithinAt)
      (fun τ hτ => by rw [hk'e τ (ht.trans hτ.1)]; exact hkc τ (ht.trans hτ.1))
  -- the integrand `g = f e^{−K}` decays like `e^{−c s}`
  set g : ℝ → ℝ := fun s => f' s * Real.exp (-K s) with hg
  have hgc : Continuous g := hf'c.mul (Real.continuous_exp.comp hKc.neg)
  have hgb : ∀ t s, 0 ≤ t → t ≤ s → ‖g s‖ ≤ M * Real.exp (c * t - K t) * Real.exp (-c * s) := by
    intro t s ht hts
    have h1 : |f' s| ≤ M := by rw [hf'e s (ht.trans hts)]; exact hfM s (ht.trans hts)
    have h2 : Real.exp (-K s) ≤ Real.exp (c * t - K t) * Real.exp (-c * s) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith [hKinc t s ht hts])
    rw [Real.norm_eq_abs, hg, abs_mul, Real.abs_exp, mul_assoc]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le ((abs_nonneg _).trans h1)
  have hbi : ∀ t, IntegrableOn (fun s => M * Real.exp (c * t - K t) * Real.exp (-c * s)) (Ioi t) :=
    fun t => (exp_neg_integrableOn_Ioi t hc).const_mul _
  have hgi : ∀ t, 0 ≤ t → IntegrableOn g (Ioi t) := fun t ht =>
    Integrable.mono' (hbi t) hgc.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
        hgb t s ht (le_of_lt hs)))
  -- the solution
  set C : ℝ := ∫ s in Ioi 0, g s
  refine ⟨fun t => Real.exp (K t) * (C - ∫ s in (0 : ℝ)..t, g s), ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact (Real.continuous_exp.comp hKc).mul
      (continuous_const.sub (continuous_iff_continuousAt.2 fun t =>
        (hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt))
  · have := ((hKd t).exp).mul ((hgc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub C)
    convert this using 1
    rw [hk'e t ht, ← hf'e t ht]
    simp only [g, Real.exp_neg]
    field_simp
    ring
  · have htail : C - ∫ s in (0 : ℝ)..t, g s = ∫ s in Ioi t, g s := by
      have := intervalIntegral.integral_Ioi_sub_Ioi (hgi 0 le_rfl) ht
      linarith
    have hint : ∫ s in Ioi t, M * Real.exp (c * t - K t) * Real.exp (-c * s)
        = M * Real.exp (-K t) / c := by
      have : Real.exp (c * t - K t) * Real.exp (-c * t) = Real.exp (-K t) := by
        rw [← Real.exp_add]; ring_nf
      rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) t, neg_div_neg_eq]
      calc M * Real.exp (c * t - K t) * (Real.exp (-c * t) / c)
          = M * (Real.exp (c * t - K t) * Real.exp (-c * t)) / c := by ring
        _ = M * Real.exp (-K t) / c := by rw [this]
    have hle : ‖∫ s in Ioi t, g s‖ ≤ M * Real.exp (-K t) / c := by
      rw [← hint]
      exact norm_integral_le_of_norm_le (hbi t)
        ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs =>
          hgb t s ht (le_of_lt hs)))
    simp only
    rw [htail, abs_mul, Real.abs_exp]
    rw [Real.norm_eq_abs] at hle
    calc Real.exp (K t) * |∫ s in Ioi t, g s|
        ≤ Real.exp (K t) * (M * Real.exp (-K t) / c) :=
          mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      _ = M / c := by rw [Real.exp_neg]; field_simp

/-- A solution of `ẇ = k w` (right derivatives), `k ≥ c > 0`, that is bounded above on `[0, ∞)`
is `≤ 0` there: where `w ≥ w t₀ > 0`, `ẇ ≥ c w t₀`, so `w` would be unbounded. -/
theorem nonpos_of_linODE_hom {k w : ℝ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hkc : ∀ t, 0 ≤ t → c ≤ k t) (hw : ContinuousOn w (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt w (k t * w t) (Ici t) t)
    (hB : ∀ t, 0 ≤ t → w t ≤ B) : ∀ t, 0 ≤ t → w t ≤ 0 := by
  intro t₀ ht₀
  by_contra hpos
  push Not at hpos
  have := lt_of_barrier_up (z := w) (z' := fun t => k t * w t) (K := w t₀) (c := c * w t₀ / 2)
    (B := B) (by positivity) (hw.mono (Ici_subset_Ici.2 ht₀)) (fun t ht => hd t (ht₀.trans ht))
    (fun t ht hwt => by
      have h1 := mul_le_mul_of_nonneg_right (hkc t (ht₀.trans ht)) (hpos.le.trans hwt)
      have h2 := mul_le_mul_of_nonneg_left hwt hc.le
      have h3 : 0 < c * w t₀ := mul_pos hc hpos
      linarith)
    (fun t ht => hB t (ht₀.trans ht)) t₀ le_rfl
  exact lt_irrefl _ this

/-- **Uniqueness of the bounded solution of a linear equation.** Two bounded solutions of
`u̇ = k u − f` (right derivatives) on `[0, ∞)` with `k ≥ c > 0` coincide: their difference solves
`ẇ = k w` and is bounded (`nonpos_of_linODE_hom`). -/
theorem bounded_linODE_unique {k u v : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hkc : ∀ t, 0 ≤ t → c ≤ k t)
    (hu : ContinuousOn u (Ici 0)) (hv : ContinuousOn v (Ici 0)) {f : ℝ → ℝ}
    (hdu : ∀ t, 0 ≤ t → HasDerivWithinAt u (k t * u t - f t) (Ici t) t)
    (hdv : ∀ t, 0 ≤ t → HasDerivWithinAt v (k t * v t - f t) (Ici t) t)
    (hub : ∃ M, ∀ t, 0 ≤ t → |u t| ≤ M) (hvb : ∃ M, ∀ t, 0 ≤ t → |v t| ≤ M) :
    ∀ t, 0 ≤ t → u t = v t := by
  obtain ⟨Mu, hMu⟩ := hub
  obtain ⟨Mv, hMv⟩ := hvb
  have h1 := nonpos_of_linODE_hom (w := fun t => u t - v t) (B := Mu + Mv) hc hkc (hu.sub hv)
    (fun t ht => by convert (hdu t ht).sub (hdv t ht) using 1; ring)
    (fun t ht => by
      have := abs_le.1 (hMu t ht); have := abs_le.1 (hMv t ht); linarith)
  have h2 := nonpos_of_linODE_hom (w := fun t => v t - u t) (B := Mu + Mv) hc hkc (hv.sub hu)
    (fun t ht => by convert (hdv t ht).sub (hdu t ht) using 1; ring)
    (fun t ht => by
      have := abs_le.1 (hMu t ht); have := abs_le.1 (hMv t ht); linarith)
  intro t ht
  have := h1 t ht; have := h2 t ht
  linarith

end RevealingRR

namespace RevealingRR.Asymmetric

/-- **The informed-perspective value `v^{1,A/B}` of Proposition 6 `prop:e1Ae1B` exists.**
Along any solution `x` of Problem S1 `prob:ODE1pe`, equation (35) `eq:vAB`,
`−v̇^{1,A/B} = χ(e^{1,A}) − (r + e^{1,A} + e^{1,B}) v^{1,A/B}` with
`χ(z) = z − z²/2`, has exactly one bounded solution (`exists_bounded_linODE`,
`bounded_linODE_unique`; here `k = r + e^{1,A} + e^{1,B} ≥ r` and `χ(e^{1,A}) ∈ [0, 1/2]`), and it
satisfies `v^{1,A/B}_t < 1 − e^{1,B}_t` (`prop_e1Ae1B_sol`). So equation (35) determines
`v^{1,A/B}` uniquely among bounded paths. -/
theorem prop_e1Ae1B_exists {r ph : ℝ} (hr : 0 < r) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol r ph x) :
    ∃ vAB : ℝ → ℝ,
      (∀ t, 0 ≤ t → HasDerivWithinAt vAB
        (-(x t 0 - 1 / 2 * x t 0 ^ 2 - (r + x t 0 + x t 1) * vAB t)) (Ici 0) t) ∧
      (∃ M, ∀ t, 0 ≤ t → |vAB t| ≤ M) ∧
      (∀ w : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt w
        (-(x t 0 - 1 / 2 * x t 0 ^ 2 - (r + x t 0 + x t 1) * w t)) (Ici 0) t) →
        (∃ M, ∀ t, 0 ≤ t → |w t| ≤ M) → ∀ t, 0 ≤ t → w t = vAB t) ∧
      ∀ t, 0 ≤ t → vAB t < 1 - x t 1 := by
  have hA := hx.sol.coord_cont 0
  obtain ⟨v, hvc, hvd, hvb⟩ := RevealingRR.exists_bounded_linODE
    (k := fun t => r + x t 0 + x t 1) (f := fun t => x t 0 - 1 / 2 * x t 0 ^ 2) (M := 1 / 2) hr
    ((continuousOn_const.add hA).add (hx.sol.coord_cont 1))
    (hA.sub (continuousOn_const.mul (hA.pow 2)))
    (fun t ht => by have := (hx.adm t ht).e1A_pos; have := (hx.adm t ht).e1B_pos; linarith)
    (fun t ht => by
      have := (hx.adm t ht).e1A_pos; have := (hx.adm t ht).e1A_lt
      rw [abs_le]; constructor <;> nlinarith)
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt v
      (-(x t 0 - 1 / 2 * x t 0 ^ 2 - (r + x t 0 + x t 1) * v t)) (Ici 0) t := fun t ht => by
    convert (hvd t ht).hasDerivWithinAt using 1; ring
  refine ⟨v, hd, ⟨1 / 2 / r, hvb⟩, fun w hw hwb => ?_, (prop_e1Ae1B_sol hr hx).2 v hd
    ⟨1 / 2 / r, hvb⟩⟩
  exact RevealingRR.bounded_linODE_unique (k := fun t => r + x t 0 + x t 1)
    (f := fun t => x t 0 - 1 / 2 * x t 0 ^ 2) hr
    (fun t ht => by have := (hx.adm t ht).e1A_pos; have := (hx.adm t ht).e1B_pos; linarith)
    (fun t ht => (hw t ht).continuousWithinAt) hvc.continuousOn
    (fun t ht => by convert (hw t ht).mono (Ici_subset_Ici.2 ht) using 1; ring)
    (fun t ht => (hvd t ht).hasDerivWithinAt) hwb ⟨1 / 2 / r, hvb⟩

end RevealingRR.Asymmetric
