import RevealingRR.CertCheckTubeChart

/-!
# CertCheckSinglePoint: `CritQS`, `CritQA` for the point design (b) (`ρ = 1/7`, `v = 0`)

The tube centres of design (b) (`Tube.Data_single`, `TubeData.lean`) are polynomials in `u` only:
`TubeCenter.ofPoly2 rows w (fun _ => -1) (fun _ => 0)`, so the chart form of
`CertCheckTubeChart.lean` (`v = (2s − s_a − s_b)/(s_b − s_a)`, here `s_a = s_b = 7/8`) does not
apply as a checkable statement (its `v` divides by `0`). This file gives the same glue with
`v = 0`:

* `ChartForm0`, the point-chart form of a centre (`rfl` for the design-(b) centres);
* `critQS_point_of_atoms`, `critQA_point_of_atoms`: as `critQS_chart_of_atoms`,
  `critQA_chart_of_atoms`, with the conclusion atoms `CritAtomsPointS`, `CritAtomsPointA` (`v = 0`);
* `vacPointS ρ₀`: the vacuity condition `ρ_S(q) ≠ ρ₀` of `J = {ρ₀}` for the symmetric critical point
  (for the asymmetric one, `CertCheckTubeChart.vacIcc ρ₀ ρ₀` applies to `{ρ₀} ⊆ Icc ρ₀ ρ₀`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-- The point-chart form of a centre: `Z q ρ i = hz2 (rows i) (q w(ρ) − 1) 0`,
`w(ρ) = 2(1 + ρ)/q_max`. -/
def ChartForm0 {m : ℕ} (c : TubeCenter m) (rows : Fin m → List (List ℚ)) (qmax : ℝ) : Prop :=
  ∀ q ρ i, c.Z q ρ i = hz2 (rows i) (q * (2 * (1 + ρ) / qmax) + -1) 0

/-- The conclusion of `CritQS` for a point-chart centre in regular form (`CritAtomsChartS` with
`v = 0`): `s = N/DS`, `u = DS/((1 + q − q²) q_max) − 1`. -/
def CritAtomsPointS (rows : Fin 2 → List (List ℚ)) (qmax Rz q : ℝ) : Prop :=
  0 < qmax * Nq q - q * DSq q ∧
    0 < Rz ^ 2 * (Nq q / DSq q) ^ 2 -
      ((E1q q - hz2 (rows 0) (DSq q / ((1 + q - q ^ 2) * qmax) - 1) 0) ^ 2 +
        (q * E1q q - hz2 (rows 1) (DSq q / ((1 + q - q ^ 2) * qmax) - 1) 0) ^ 2)

/-- **`CritQS` for a point-chart centre** from a statement on `q ∈ [0, 1]` (every `ρ ∈ J` is
`≥ 0`). -/
theorem critQS_point_of_atoms {J : Set ℝ} {c : TubeCenter 2} (rows : Fin 2 → List (List ℚ))
    {qmax Rz : ℝ} (hc : ChartForm0 c rows qmax) (hqmax : 0 < qmax)
    (hJ : ∀ ρ ∈ J, 0 ≤ ρ) (V : ℝ → Prop) (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (h : ∀ q, 0 ≤ q → q ≤ 1 → V q ∨ CritAtomsPointS rows qmax Rz q) :
    CritQS J c (chartPmax qmax) (chartR Rz) := by
  intro q hq hρ
  rcases h q hq.1.le hq.2.le with h1 | ⟨hp, hR⟩
  · exact absurd h1 (hV q hq.1 hq.2 hρ)
  have hq0 := hq.1
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith [hq.2]
  have hN : 0 < Nq q := by unfold Nq; positivity
  have h1 : 0 < 1 + rhoSq q := by linarith [hJ _ hρ]
  have hDS : DSq q = Nq q * (1 + rhoSq q) := by
    unfold DSq rhoSq Nq; field_simp
  have hDS0 : 0 < DSq q := by rw [hDS]; positivity
  have hs : sChart (rhoSq q) = Nq q / DSq q := by
    unfold sChart; rw [hDS]; field_simp
  have hu : q * (2 * (1 + rhoSq q) / qmax) + -1 = DSq q / ((1 + q - q ^ 2) * qmax) - 1 := by
    rw [hDS]; unfold Nq; field_simp; ring
  have hZ : ∀ i, c.Z q (rhoSq q) i = hz2 (rows i) (DSq q / ((1 + q - q ^ 2) * qmax) - 1) 0 := by
    intro i
    rw [hc q (rhoSq q) i, hu]
  constructor
  · unfold chartPmax
    rw [hs, mul_div_assoc', le_div_iff₀ hDS0]
    linarith
  · rw [sqDist_two]
    simp only [hZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold chartR
    rw [hs, mul_pow]
    linarith

/-- The conclusion of `CritQA` for a point-chart centre in the regular variables of `(q, g)`
(`CritAtomsChartA` with `v = 0`): `P1 = q (1 + ρ)`, `s = q/P1`, `u = 2 P1/q_max − 1`. -/
def CritAtomsPointA (rows : Fin 3 → List (List ℚ)) (qmax Rz q g : ℝ) : Prop :=
  0 < qmax - P1q q g ∧
    0 < Rz ^ 2 * (q / P1q q g) ^ 2 -
      ((aOf q g - hz2 (rows 0) (2 * P1q q g / qmax - 1) 0) ^ 2 +
        (E1q q - hz2 (rows 1) (2 * P1q q g / qmax - 1) 0) ^ 2 +
        (q * E1q q - hz2 (rows 2) (2 * P1q q g / qmax - 1) 0) ^ 2)

/-- **`CritQA` for a point-chart centre** from a statement on `(q, g)` with the conclusion
`CritAtomsPointA` (every `ρ ∈ J` is `≥ 0`). -/
theorem critQA_point_of_atoms {J : Set ℝ} {c : TubeCenter 3} (rows : Fin 3 → List (List ℚ))
    {qmax Rz : ℝ} (hc : ChartForm0 c rows qmax) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        CritAtomsPointA rows qmax Rz q g) :
    CritQA J c (chartPmax qmax) (chartR Rz) := by
  refine critQA_of_qgC V _ hV ?_ h
  intro q g hq _ _ hP hρ ⟨hp, hR⟩
  set ρ := Kq q - aOf q g
  have h1 : 0 < 1 + ρ := by linarith [hJ ρ hρ]
  have hP0 : 0 < P1q q g := by rw [← hP]; positivity
  have hs : sChart ρ = q / P1q q g := by
    unfold sChart; rw [← hP]; field_simp
  have hu : q * (2 * (1 + ρ) / qmax) + -1 = 2 * P1q q g / qmax - 1 := by
    rw [← hP]; ring
  have hZ : ∀ i, c.Z q ρ i = hz2 (rows i) (2 * P1q q g / qmax - 1) 0 := by
    intro i
    rw [hc q ρ i, hu]
  constructor
  · unfold chartPmax
    rw [hs, mul_div_assoc', le_div_iff₀ hP0]
    nlinarith
  · rw [sqDist_three]
    simp only [hZ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    unfold chartR
    rw [hs, mul_pow]
    linarith

/-- The vacuity conditions of `J = {ρ₀}` for the symmetric critical point: `ρ_S(q) ≠ ρ₀`, in the
regular form `ρ_S(q) · 2q(1 + q − q²) = (1 − q²)(1 − 3q²)`. -/
theorem vacPointS (ρ0 : ℝ) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ ({ρ0} : Set ℝ) →
      ¬ (0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - ρ0 * (2 * q * (1 + q - q ^ 2)) ∨
        0 < ρ0 * (2 * q * (1 + q - q ^ 2)) - (1 - q ^ 2) * (1 - 3 * q ^ 2)) := by
  intro q hq hq1 hρ h
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hD : 0 < 2 * q * (1 + q - q ^ 2) := by positivity
  have he : rhoSq q * (2 * q * (1 + q - q ^ 2)) = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
    unfold rhoSq; field_simp
  rw [mem_singleton_iff.1 hρ] at he
  rcases h with h | h <;> linarith

end RevealingRR.CertCheck.TubeCert
