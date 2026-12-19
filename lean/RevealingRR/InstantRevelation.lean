import Mathlib

/-!
# Instant-revelation equilibrium: the effort `e⁰_I`

Proposition 11 `prop:IR` defines `e⁰_I` as
"the unique positive solution to the quadratic equation" (`eq:e0bullet`)

  0 = (a/2) e² + e · V^{0,B}_A(0) − (r + e) (V^{1,A}_A(0) − a e),

and states `e⁰_I ∈ (0, V^{1,A}_A(0)/a)`. Here we prove exactly that, treating the
continuation values `V1A = V^{1,A}_A(0) > 0` and `V0B = V^{0,B}_A(0) ≥ 0` as parameters;
`a` is the effort-cost parameter and `r` the discount rate.
-/

namespace RevealingRR

/-- Right-hand side of equation `eq:e0bullet` as a function of the effort `e`. -/
noncomputable def qIR (a r V1A V0B e : ℝ) : ℝ := a / 2 * e ^ 2 + e * V0B - (r + e) * (V1A - a * e)

/-- `eq:e0bullet` has at most one positive solution. -/
theorem qIR_pos_root_unique {a r V1A V0B e₁ e₂ : ℝ} (ha : 0 < a) (hr : 0 < r) (hV : 0 < V1A)
    (h₁ : 0 < e₁) (h₂ : 0 < e₂) (q₁ : qIR a r V1A V0B e₁ = 0) (q₂ : qIR a r V1A V0B e₂ = 0) :
    e₁ = e₂ := by
  unfold qIR at q₁ q₂
  by_contra hne
  have hprod : (e₁ - e₂) * (3 * a / 2 * (e₁ + e₂) + (V0B + r * a - V1A)) = 0 := by
    linear_combination q₁ - q₂
  have h3 : 3 * a / 2 * (e₁ + e₂) + (V0B + r * a - V1A) = 0 :=
    (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hne)
  have : -(3 * a / 2 * e₁ * e₂) - r * V1A = 0 := by linear_combination q₁ - e₁ * h3
  nlinarith [mul_pos (mul_pos ha h₁) h₂, mul_pos hr hV]

/-- `eq:e0bullet` has a solution in `(0, V1A / a)`. -/
theorem qIR_exists_root {a r V1A V0B : ℝ} (ha : 0 < a) (hr : 0 < r) (hV : 0 < V1A)
    (hV0 : 0 ≤ V0B) : ∃ e, 0 < e ∧ e < V1A / a ∧ qIR a r V1A V0B e = 0 := by
  have hb : (0 : ℝ) ≤ V1A / a := (div_pos hV ha).le
  have hc : ContinuousOn (qIR a r V1A V0B) (Set.Icc 0 (V1A / a)) := by
    unfold qIR; fun_prop
  have h0 : qIR a r V1A V0B 0 < 0 := by
    have : qIR a r V1A V0B 0 = -(r * V1A) := by unfold qIR; ring
    linarith [mul_pos hr hV]
  have h1 : 0 < qIR a r V1A V0B (V1A / a) := by
    have : qIR a r V1A V0B (V1A / a) = V1A ^ 2 / (2 * a) + V1A * V0B / a := by
      unfold qIR; field_simp; ring
    rw [this]; positivity
  obtain ⟨e, ⟨he0, he1⟩, hfe⟩ := intermediate_value_Ioo hb hc ⟨h0, h1⟩
  exact ⟨e, he0, he1, hfe⟩

/-- Proposition `prop:IR`, definition of `e⁰_I`: the quadratic `eq:e0bullet` has a unique
positive solution, and it lies in `(0, V1A / a)`. -/
theorem e0I_exists_unique {a r V1A V0B : ℝ} (ha : 0 < a) (hr : 0 < r) (hV : 0 < V1A)
    (hV0 : 0 ≤ V0B) : ∃! e, 0 < e ∧ qIR a r V1A V0B e = 0 ∧ e < V1A / a := by
  obtain ⟨e, he0, he1, hq⟩ := qIR_exists_root ha hr hV hV0
  exact ⟨e, ⟨he0, hq, he1⟩, fun e' ⟨h', q', _⟩ => qIR_pos_root_unique ha hr hV h' he0 q' hq⟩

end RevealingRR
