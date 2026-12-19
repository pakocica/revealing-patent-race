import RevealingRR.CertCheckChartProp5b

/-!
# CertCheckFamINegChart: the chart glue of `Data_thresholds.Certificate.iNeg2` (`ρ ∈ Ici (19/100)`)

`iNeg2 : INegIneq (Ici (19/100)) Data_exclusive.centerA (chartθ' (49/100000) 4)` (`Δ_I < 0` on
`[0.19, ∞)`, `TubeThresholds.lean`) quantifies over an unbounded `ρ`, so the kernel checks it in the
chart `s = 1/(1 + ρ) ∈ (0, 100/119]`
(`s² PiI(Z + s⁵ η) = s⁷ F(s, η)`).

At `p = 0` the A tube of design (a) is, in the z-form of `FamChart.zform_of` (the quotients
`ChartProp5b.Q0`–`Q2`, kernel identities `ChartProp5b.hQ0`–`hQ2`), `x_i = e₀,ᵢ + s a_i` with
`e₀ = (1, 1, 0)`, `a_i = q_i(s) + s⁴ k_i`, `q_i(s) = qv Q_i s`, `k_i = θ_z η_i`. Then

* `PiI_chart`: with `ρ s = 1 − s`, `PiI ρ x₀ x₁ x₂ = PiS s (sigq s a₀) (a₁ − a₀) (Mq s a₀ a₁ a₂) a₀`
  (a `field_simp; ring` identity);
* `PiS_expand`: from the exact divisions `sigq s q₀ = s S`, `q₁ − q₀ = s D`,
  `PiS s (sigq s q₀) (q₁ − q₀) (Mq s q₀ q₁ q₂) q₀ = s⁵ F` (in the data module: kernel `polyIdChk`,
  `ident_of`), `PiS` at `a = q + s⁴ k` is `s⁵ (F + Fd …)` (a `ring` identity in free atoms);
* `x₁ − x₀ = s² (D + s³ (k₁ − k₀))`.

So `iNeg2` follows from the bounded goal `iNegChart` on `s ∈ [0, 100/119]`, `η ∈ [−1, 1]³`
(`iNeg2_of`; the second disjunct `Π < 0` of `INegIneq`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.FamINegChart

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
  RevealingRR.CertCheck.FamChart

/-- A centre polynomial at `p = 0` (`u = −1`) in the chart: `ev2 P (−1) (2s − 1)`. -/
noncomputable def qv (P : P2) (s : ℝ) : ℝ := ev2 P (-1) (2 * s - 1)

/-- `σ = ½ A² − ρ (1 − A)` at `A = 1 + s a₀`, `ρ s = 1 − s`. -/
noncomputable def sigq (s q0 : ℝ) : ℝ := 1 / 2 + q0 + 1 / 2 * s ^ 2 * q0 ^ 2

/-- `s (A − B − C + ρ)` at `x = (1 + s a₀, 1 + s a₁, s a₂)`, `ρ s = 1 − s`. -/
noncomputable def Mq (s q0 q1 q2 : ℝ) : ℝ := s ^ 2 * (q0 - q1 - q2) + 1 - s

/-- `PiI` in the chart (`PiI_chart`). -/
noncomputable def PiS (s σ d M a0 : ℝ) : ℝ :=
  3 / 2 * σ ^ 2 + σ * d * M + (1 - s) * s ^ 2 * a0 * d ^ 2

/-- `(sigq s (q₀ + s⁴ k₀) − sigq s q₀) / s⁴`. -/
noncomputable def shat (s q0 k0 : ℝ) : ℝ := k0 * (1 + s ^ 2 * q0) + 1 / 2 * s ^ 6 * k0 ^ 2

/-- `(Mq at q + s⁴ k − Mq at q) / s⁴`. -/
noncomputable def mhat (s k0 k1 k2 : ℝ) : ℝ := s ^ 2 * (k0 - k1 - k2)

/-- `(PiS at q + s⁴ k − PiS at q) / s⁵`, given `sigq s q₀ = s S` and `q₁ − q₀ = s D`
(`PiS_expand`). -/
noncomputable def Fd (s q0 q1 q2 S D k0 k1 k2 : ℝ) : ℝ :=
  3 * S * shat s q0 k0 + 3 / 2 * s ^ 3 * shat s q0 k0 ^ 2 +
    (s * S * D * mhat s k0 k1 k2 + S * (k1 - k0) * Mq s q0 q1 q2 +
      s ^ 4 * S * (k1 - k0) * mhat s k0 k1 k2 + shat s q0 k0 * D * Mq s q0 q1 q2 +
      s ^ 4 * shat s q0 k0 * D * mhat s k0 k1 k2 +
      s ^ 3 * shat s q0 k0 * (k1 - k0) * Mq s q0 q1 q2 +
      s ^ 7 * shat s q0 k0 * (k1 - k0) * mhat s k0 k1 k2) +
    (1 - s) * (2 * q0 * s ^ 2 * D * (k1 - k0) + q0 * s ^ 5 * (k1 - k0) ^ 2 + s ^ 3 * k0 * D ^ 2 +
      2 * s ^ 6 * k0 * D * (k1 - k0) + s ^ 9 * k0 * (k1 - k0) ^ 2)

/-- **The bounded goal** of `iNeg2` at the chart point `(s, η)`: `x₀ < x₁` (divided by `s²`) and
`Π < 0` (divided by `s⁵`), with `k_i = θ_z η_i`, `θ_z = 49/100000`. -/
def iNegChart (SS DD F0 : P2) (s e0 e1 e2 : ℝ) : Prop :=
  0 < qv DD s + s ^ 3 * (49 / 100000 * e1 - 49 / 100000 * e0) ∧
    0 < -(qv F0 s + Fd s (qv ChartProp5b.Q0 s) (qv ChartProp5b.Q1 s) (qv ChartProp5b.Q2 s)
      (qv SS s) (qv DD s) (49 / 100000 * e0) (49 / 100000 * e1) (49 / 100000 * e2))

/-- **An exact division in the chart, from the kernel** (`polyIdChk` on the env `[u, s]` with
`s = ½ + ½ v`): `E [−1, s] = s^m · qv R s`. -/
theorem ident_of {E : Ex} {m : ℕ} {R : P2}
    (h : polyIdChk E [X2, Dpoly (1 / 2) (1 / 2)] (Dpoly (1 / 2) (1 / 2)) m R = true) (s : ℝ) :
    E.eval [-1, s] = s ^ m * qv R s := by
  have h' := polyIdChk_sound h (-1) (2 * s - 1)
  have hs : ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * (2 * s - 1) = s := by push_cast; ring
  simp only [List.map_cons, List.map_nil, ev2_X2, ev2_Dpoly, Dval, hs] at h'
  exact h'

/-- `PiI` in the chart: with `ρ = (1 − s)/s` and `x = (1 + s a₀, 1 + s a₁, s a₂)`. -/
theorem PiI_chart {s : ℝ} (hs : s ≠ 0) (a0 a1 a2 : ℝ) :
    PiI ((1 - s) / s) (1 + s * a0) (1 + s * a1) (s * a2) =
      PiS s (sigq s a0) (a1 - a0) (Mq s a0 a1 a2) a0 := by
  unfold PiI sigmaI Asymmetric.F1A PiS sigq Mq
  field_simp
  ring

/-- **The expansion around the centre**: the exact divisions give `PiS = s⁵ (F + Fd)` at
`a = q + s⁴ k` (a `ring` identity; `shat`, `mhat`, `Mq` are atoms). -/
theorem PiS_expand {s q0 q1 q2 S D F : ℝ} (k0 k1 k2 : ℝ) (hS : sigq s q0 = s * S)
    (hD : q1 - q0 = s * D) (hF : PiS s (sigq s q0) (q1 - q0) (Mq s q0 q1 q2) q0 = s ^ 5 * F) :
    PiS s (sigq s (q0 + s ^ 4 * k0)) (q1 + s ^ 4 * k1 - (q0 + s ^ 4 * k0))
        (Mq s (q0 + s ^ 4 * k0) (q1 + s ^ 4 * k1) (q2 + s ^ 4 * k2)) (q0 + s ^ 4 * k0) =
      s ^ 5 * (F + Fd s q0 q1 q2 S D k0 k1 k2) := by
  have e1 : sigq s (q0 + s ^ 4 * k0) = s * S + s ^ 4 * shat s q0 k0 := by
    rw [← hS]; unfold sigq shat; ring
  have e2 : q1 + s ^ 4 * k1 - (q0 + s ^ 4 * k0) = s * D + s ^ 4 * (k1 - k0) := by
    linear_combination hD
  have e3 : Mq s (q0 + s ^ 4 * k0) (q1 + s ^ 4 * k1) (q2 + s ^ 4 * k2) =
      Mq s q0 q1 q2 + s ^ 4 * mhat s k0 k1 k2 := by
    unfold Mq mhat; ring
  rw [e1, e2, e3]
  rw [hS, hD] at hF
  unfold PiS Fd at *
  linear_combination hF

/-- The chart point of `ρ ≥ 19/100` and the A tube of design (a) at `p = 0` in the z-form. -/
theorem chart_point0 {ρ : ℝ} (hρ : ρ ∈ Ici (19 / 100 : ℝ)) :
    let s := sChart ρ
    0 < s ∧ s ≤ 100 / 119 ∧ (1 + ρ) * s = 1 ∧
      Data_exclusive.centerA.Z 0 ρ 0 = 1 + s * qv ChartProp5b.Q0 s ∧
      Data_exclusive.centerA.Z 0 ρ 1 = 1 + s * qv ChartProp5b.Q1 s ∧
      Data_exclusive.centerA.Z 0 ρ 2 = s * qv ChartProp5b.Q2 s := by
  intro s
  have h1 : (-1 : ℝ) < ρ := by linarith [mem_Ici.1 hρ]
  have hs : 0 < s := sChart_pos h1
  have hρs : (1 + ρ) * s = 1 := one_add_mul_sChart h1
  have hsK : s ≤ 100 / 119 :=
    (sChart_anti (a := 19 / 100) (by norm_num) (mem_Ici.1 hρ)).trans (by norm_num [sChart])
  have hv : Data_exclusive.vA ρ = 2 * s - 1 := by
    have : (1 + ρ) ≠ 0 := by linarith
    simp only [Data_exclusive.vA, s, sChart]
    field_simp
    ring
  have hZ : ∀ i, Data_exclusive.centerA.Z 0 ρ i =
      ev2 (Data_exclusive.rowsA i) (-1) (2 * s - 1) := by
    intro i
    rw [Data_exclusive.centerA, ofPoly2_Z, hv, zero_mul, zero_add]
  have hD : ((1 / 2 : ℚ) : ℝ) + ((1 / 2 : ℚ) : ℝ) * (2 * s - 1) = s := by push_cast; ring
  have z0 := zform_of ChartProp5b.hQ0 (-1) (2 * s - 1)
  have z1 := zform_of ChartProp5b.hQ1 (-1) (2 * s - 1)
  have z2 := zform_of ChartProp5b.hQ2 (-1) (2 * s - 1)
  rw [hD, pow_one] at z0 z1 z2
  simp only [Rat.cast_zero, Rat.cast_one, zero_add] at z0 z1 z2
  refine ⟨hs, hsK, hρs, ?_, ?_, ?_⟩
  · rw [hZ 0, z0, qv]
  · rw [hZ 1, z1, qv]
  · rw [hZ 2, z2, qv]

/-- **`Data_thresholds.Certificate.iNeg2`** from the three exact divisions and the bounded goal
`iNegChart` on the closed chart box `s ∈ [0, 100/119]`, `η ∈ [−1, 1]³`. -/
theorem iNeg2_of (SS DD F0 : P2)
    (hS : ∀ s : ℝ, sigq s (qv ChartProp5b.Q0 s) = s ^ 1 * qv SS s)
    (hD : ∀ s : ℝ, qv ChartProp5b.Q1 s - qv ChartProp5b.Q0 s = s ^ 1 * qv DD s)
    (hF : ∀ s : ℝ, PiS s (sigq s (qv ChartProp5b.Q0 s)) (qv ChartProp5b.Q1 s - qv ChartProp5b.Q0 s)
      (Mq s (qv ChartProp5b.Q0 s) (qv ChartProp5b.Q1 s) (qv ChartProp5b.Q2 s))
      (qv ChartProp5b.Q0 s) =
        s ^ 5 * qv F0 s)
    (H : ∀ s e0 e1 e2 : ℝ, s ∈ Icc (0 : ℝ) (100 / 119) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → iNegChart SS DD F0 s e0 e1 e2) :
    INegIneq (Ici (19 / 100)) Data_exclusive.centerA (chartθ' (49 / 100000) 4) := by
  intro ρ hρ δ hδ x
  obtain ⟨hs, hsK, hρs, hZ0, hZ1, hZ2⟩ := chart_point0 hρ
  set s := sChart ρ
  have hη : ∀ i, δ i / (49 / 100000 * s ^ 5) ∈ Icc (-1 : ℝ) 1 ∧
      49 / 100000 * s ^ 5 * (δ i / (49 / 100000 * s ^ 5)) = δ i := fun i => chart_eta (hδ i)
  set η0 := δ 0 / (49 / 100000 * s ^ 5)
  set η1 := δ 1 / (49 / 100000 * s ^ 5)
  set η2 := δ 2 / (49 / 100000 * s ^ 5)
  obtain ⟨Hd, HF⟩ := H s η0 η1 η2 ⟨hs.le, hsK⟩ (hη 0).1 (hη 1).1 (hη 2).1
  set q0 := qv ChartProp5b.Q0 s
  set q1 := qv ChartProp5b.Q1 s
  set q2 := qv ChartProp5b.Q2 s
  set k0 := 49 / 100000 * η0 with hk0
  set k1 := 49 / 100000 * η1 with hk1
  set k2 := 49 / 100000 * η2 with hk2
  have hx0 : x 0 = 1 + s * (q0 + s ^ 4 * k0) := by
    change Data_exclusive.centerA.Z 0 ρ 0 + δ 0 = _
    rw [hZ0, ← (hη 0).2, hk0]; ring
  have hx1 : x 1 = 1 + s * (q1 + s ^ 4 * k1) := by
    change Data_exclusive.centerA.Z 0 ρ 1 + δ 1 = _
    rw [hZ1, ← (hη 1).2, hk1]; ring
  have hx2 : x 2 = s * (q2 + s ^ 4 * k2) := by
    change Data_exclusive.centerA.Z 0 ρ 2 + δ 2 = _
    rw [hZ2, ← (hη 2).2, hk2]; ring
  have hS' : sigq s q0 = s * qv SS s := by rw [hS s, pow_one]
  have hD' : q1 - q0 = s * qv DD s := by rw [hD s, pow_one]
  refine ⟨?_, Or.inr ?_⟩
  · rw [hx0, hx1]
    have : 1 + s * (q1 + s ^ 4 * k1) - (1 + s * (q0 + s ^ 4 * k0)) =
        s ^ 2 * (qv DD s + s ^ 3 * (k1 - k0)) := by linear_combination s * hD'
    have hpos : 0 < s ^ 2 * (qv DD s + s ^ 3 * (k1 - k0)) := mul_pos (by positivity) Hd
    linarith
  · have hρ' : ρ = (1 - s) / s := by
      field_simp
      linear_combination hρs
    rw [hx0, hx1, hx2, hρ', PiI_chart hs.ne', PiS_expand k0 k1 k2 hS' hD' (hF s)]
    have h5 : 0 < s ^ 5 := by positivity
    have := mul_pos h5 HF
    linarith

end RevealingRR.CertCheck.FamINegChart
