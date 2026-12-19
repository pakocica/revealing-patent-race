import RevealingRR.CertCheckFamChart
import RevealingRR.TubeDataProp5b

/-!
# CertCheckFamProp5b: the chart glue of the footnote to Proposition 5 `prop:1peff`

Glue for `QU`, `QW` on `ρ ∈ Ioi 0`. Certificate `Prop5Footnote.Data_prop5b.Certificate`
(`TubeDataProp5b.lean`). Chart `s = 1/(1 + ρ) ∈ (0, 1)`, `p = t (53/100) s`,
`δ_i = (49/100000) s⁵ η_i`; the A tube of design (a) is `ev2 (rowsA i) (2t − 1) (2s − 1)`.

* `qu_of`: `s · QU φ ρ y = quS s y` with `s ρ = 1 − s` (a `ring` identity), so `QU > 0` on the
  tube follows from `quChart > 0` on the closed box `s ∈ [0, 1]`, `t ∈ [0, 1]`, `η ∈ [−1, 1]³`;
* `qw_of`: the z-form `Z_i = e₀,ᵢ + s Q_i` (`e₀ = (1, 1, 0)`, kernel identities `polyIdChk`, then
  `FamChart.zform_of`) gives `QW φ y = s · qwz …` (a `ring` identity), so `QW ≥ 0` follows from
  `qwChart > 0` on the same box.

The bounded hypotheses are, by `rfl`, the `Goal.holds` of the generated goals.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.FamProp5b

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
  RevealingRR.CertCheck.FamChart RevealingRR.Prop5Footnote RevealingRR.Prop5Footnote.Data_prop5b

/-- `s · QU φ ρ y` with `s ρ = 1 − s`. -/
noncomputable def quS (s y0 y1 y2 y3 : ℝ) : ℝ :=
  phi * y1 * (s * y0 + (1 - s) + s * y2) -
    s * ((1 - phi) * (phi * y1 * (y2 - y3 * y1) + (1 - y3) * y1 ^ 2 + y3 * phi * (1 - y0) * y2))

/-- `quS` at the chart point `(s, t, η)` of the tube. -/
noncomputable def quChart (s t e0 e1 e2 : ℝ) : ℝ :=
  quS s (ev2 (Data_exclusive.rowsA 0) (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 5 * e0)
    (ev2 (Data_exclusive.rowsA 1) (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 5 * e1)
    (ev2 (Data_exclusive.rowsA 2) (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 5 * e2)
    (t * (53 / 100 * s))

/-- `QW / s` in the z-form `y = (1 + s x₀, 1 + s x₁, s x₂, s q)`. -/
noncomputable def qwz (s q x0 x1 x2 : ℝ) : ℝ :=
  x2 * (1 + s * x1) ^ 2 * (1 - s * q) -
    phi * (-x1 * (1 + s * x1) ^ 2 - x2 * (1 + s * x1) ^ 2 * (1 - s * q) + s ^ 3 * x2 ^ 2 * q * x0)

/-- `qwz` at the chart point `(s, t, η)`, with the z-form quotients `Q₀, Q₁, Q₂`. -/
noncomputable def qwChart (Q0 Q1 Q2 : P2) (s t e0 e1 e2 : ℝ) : ℝ :=
  qwz s (53 / 100 * t) (ev2 Q0 (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 4 * e0)
    (ev2 Q1 (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 4 * e1)
    (ev2 Q2 (2 * t - 1) (2 * s - 1) + 49 / 100000 * s ^ 4 * e2)

/-- The chart point of `ρ > 0`, `p ∈ [0, p_max]`, `|δ_i| ≤ θ′`, and the tube coordinates. -/
theorem chart_point {ρ p : ℝ} (hρ : ρ ∈ Ioi (0 : ℝ)) (hp : p ∈ Icc 0 (chartPmax (53 / 100) ρ)) :
    let s := sChart ρ
    let t := p / (53 / 100 * s)
    0 < s ∧ s ≤ 1 ∧ (1 + ρ) * s = 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧ p = t * (53 / 100 * s) ∧
      ∀ i : Fin 3, Data_exclusive.centerA.Z p ρ i =
        ev2 (Data_exclusive.rowsA i) (2 * t - 1) (2 * s - 1) := by
  intro s t
  have h1 : (-1 : ℝ) < ρ := by linarith [mem_Ioi.1 hρ]
  have hs : 0 < s := sChart_pos h1
  have hρs : (1 + ρ) * s = 1 := one_add_mul_sChart h1
  have hs1 : s ≤ 1 := (sChart_anti (a := 0) (by norm_num) (mem_Ioi.1 hρ).le).trans
    (by norm_num [sChart])
  obtain ⟨ht, hpt⟩ := chart_t (qmax := 53 / 100) (by norm_num) hs hp
  refine ⟨hs, hs1, hρs, ht, hpt, fun i => ?_⟩
  rw [Data_exclusive.centerA, ofPoly2_Z]
  have hv : Data_exclusive.vA ρ = 2 * s - 1 := by
    have : (1 + ρ) ≠ 0 := by linarith
    simp only [Data_exclusive.vA, s, sChart]
    field_simp
    ring
  have hu : p * Data_exclusive.wA ρ + -1 = 2 * t - 1 := by
    rw [hpt]
    exact centerChart_u (qmax := 53 / 100) (by norm_num) hρs
  rw [hu, hv]

/-- **`Data_prop5b.Certificate.qu`** from `quChart > 0` on the closed chart box. -/
theorem qu_of
    (H : ∀ s t e0 e1 e2 : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → 0 < quChart s t e0 e1 e2) :
    ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 < QU phi ρ (state ρ p δ) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨hs, hs1, hρs, ht, hpt, hZ⟩ := chart_point hρ hp
  set s := sChart ρ
  set t := p / (53 / 100 * s)
  have hη : ∀ i, δ i / (49 / 100000 * s ^ 5) ∈ Icc (-1 : ℝ) 1 ∧
      49 / 100000 * s ^ 5 * (δ i / (49 / 100000 * s ^ 5)) = δ i := fun i => chart_eta (hδ i)
  have key := H s t _ _ _ ⟨hs.le, hs1⟩ ht (hη 0).1 (hη 1).1 (hη 2).1
  unfold quChart at key
  rw [(hη 0).2, (hη 1).2, (hη 2).2] at key
  have e : quS s (ev2 (Data_exclusive.rowsA 0) (2 * t - 1) (2 * s - 1) + δ 0)
      (ev2 (Data_exclusive.rowsA 1) (2 * t - 1) (2 * s - 1) + δ 1)
      (ev2 (Data_exclusive.rowsA 2) (2 * t - 1) (2 * s - 1) + δ 2) (t * (53 / 100 * s)) =
      s * QU phi ρ (state ρ p δ) := by
    change _ = s * QU phi ρ ![Data_exclusive.centerA.Z p ρ 0 + δ 0,
      Data_exclusive.centerA.Z p ρ 1 + δ 1, Data_exclusive.centerA.Z p ρ 2 + δ 2, p]
    rw [hZ 0, hZ 1, hZ 2]
    simp only [quS, QU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [← hpt]
    linear_combination (-(phi * (ev2 (Data_exclusive.rowsA 1) (2 * t - 1) (2 * s - 1) + δ 1))) * hρs
  rw [e] at key
  exact pos_of_mul_pos_right key hs.le

/-- **`Data_prop5b.Certificate.qw`** from the z-form identities (kernel) and `qwChart > 0` on
the closed chart box. -/
theorem qw_of (Q0 Q1 Q2 : P2)
    (h0 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
      (Dpoly (1 / 2) (1 / 2)) 1 Q0 = true)
    (h1 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
      (Dpoly (1 / 2) (1 / 2)) 1 Q1 = true)
    (h2 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
      (Dpoly (1 / 2) (1 / 2)) 1 Q2 = true)
    (H : ∀ s t e0 e1 e2 : ℝ, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → 0 < qwChart Q0 Q1 Q2 s t e0 e1 e2) :
    ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 ≤ QW phi (state ρ p δ) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨hs, hs1, -, ht, hpt, hZ⟩ := chart_point hρ hp
  set s := sChart ρ
  set t := p / (53 / 100 * s)
  have hη : ∀ i, δ i / (49 / 100000 * s ^ 5) ∈ Icc (-1 : ℝ) 1 ∧
      49 / 100000 * s ^ 5 * (δ i / (49 / 100000 * s ^ 5)) = δ i := fun i => chart_eta (hδ i)
  have key := H s t _ _ _ ⟨hs.le, hs1⟩ ht (hη 0).1 (hη 1).1 (hη 2).1
  set η0 := δ 0 / (49 / 100000 * s ^ 5)
  set η1 := δ 1 / (49 / 100000 * s ^ 5)
  set η2 := δ 2 / (49 / 100000 * s ^ 5)
  have hD : ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * (2 * s - 1) = s := by push_cast; ring
  have z0 := zform_of h0 (2 * t - 1) (2 * s - 1)
  have z1 := zform_of h1 (2 * t - 1) (2 * s - 1)
  have z2 := zform_of h2 (2 * t - 1) (2 * s - 1)
  rw [hD, pow_one] at z0 z1 z2
  have e : QW phi (state ρ p δ) = s * qwChart Q0 Q1 Q2 s t η0 η1 η2 := by
    change QW phi ![Data_exclusive.centerA.Z p ρ 0 + δ 0, Data_exclusive.centerA.Z p ρ 1 + δ 1,
      Data_exclusive.centerA.Z p ρ 2 + δ 2, p] = _
    rw [hZ 0, hZ 1, hZ 2, z0, z1, z2, ← (hη 0).2, ← (hη 1).2, ← (hη 2).2, hpt]
    simp only [QW, qwChart, qwz, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    ring
  rw [e]
  exact (mul_pos hs key).le

end RevealingRR.CertCheck.FamProp5b
