import RevealingRR.CertCheckTube
import RevealingRR.N7bC1TubeW

/-!
# CertCheckTubeChart: generic tube lemmas for the other centres and systems

Companion of `CertCheckTube.lean` (plain centre, system `symA`: used for T5). Here:

* §1 **repulsion on chart tubes** (`μ = chartμ μ_z ρ = μ_z/s`): the positivity tests are invariant
  under `M ↦ s M`, `μ ↦ s μ` (`s > 0`), so the ball `Goal` checks the atoms of `s · J` with `μ_z`,
  which are polynomial in `(s, q, η)` (`pd3_of_scaled`, `pd2_of_scaled`); the weighted Gershgorin
  test of the root-box tubes (`symSEw`, `symAEw`) from strict atoms (`wgersh4_of`, `wgersh6_of`);
  Gershgorin with the `|·|`-free sums of `symSE`, `symAE` (`CertCheckTube.gersh4_of`, `gersh6_of`).
* §2 **`CritQA` with a general conclusion** (`critQA_of_qgC`) and its instance for the chart centre
  `centerChart rows q_max s_a s_b` (`critQA_chart_of_atoms`): in the variables `(q, g)` the chart
  quantities are regular, `s = q/P1`, `u = 2 P1/q_max − 1`.
* §3 **`CritQS` for the chart centre** (`critQS_chart_of_atoms`): `s = N/(N + (1 − q²)(1 − 3q²))`.
* §4 the **vacuity conditions** of the `ρ`-boxes `Icc ρ_a ρ_b`, `Ici ρ_a` (both systems).
* §5 **split residual**: one kernel check per component (memory: one declaration per component).

Unbounded chart boxes (`s → 0`: design (a), `T7S`, `T7A`, `T8`) need the conclusion of `CritQ…`
in the `z`-form `(e − e₀)/s`: not covered here.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-! ## 1. Repulsion: scaled and weighted tests -/

/-- `GershTest` is invariant under positive scaling. -/
theorem gersh_of_scaled {m : ℕ} {M : Fin m → Fin m → ℝ} {μ s : ℝ} (hs : 0 < s)
    (h : GershTest (fun i j => s * M i j) (s * μ)) : GershTest M μ := by
  intro i
  have hi := h i
  simp only [abs_mul, abs_of_pos hs, ← Finset.mul_sum] at hi
  have : s * (μ + ∑ j ∈ Finset.univ.erase i, |M i j|) ≤ s * M i i := by linarith
  exact le_of_mul_le_mul_left this hs

theorem sylv3_of_scaled {M : Fin 3 → Fin 3 → ℝ} {μ s : ℝ} (hs : 0 < s)
    (h : Sylv3 (fun i j => s * M i j) (s * μ)) : Sylv3 M μ := by
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : s * M 0 0 - s * μ = s * (M 0 0 - μ) := by ring
  have e2 : (s * M 0 0 - s * μ) * (s * M 1 1 - s * μ) - (s * M 0 1) ^ 2 =
      s ^ 2 * ((M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2) := by ring
  have e3 : det3 (s * M 0 0 - s * μ) (s * M 0 1) (s * M 0 2) (s * M 1 1 - s * μ) (s * M 1 2)
      (s * M 2 2 - s * μ) = s ^ 3 * det3 (M 0 0 - μ) (M 0 1) (M 0 2) (M 1 1 - μ) (M 1 2)
        (M 2 2 - μ) := by unfold det3; ring
  simp only at h1 h2 h3
  rw [e1] at h1; rw [e2] at h2; rw [e3] at h3
  exact ⟨pos_of_mul_pos_right h1 hs.le, pos_of_mul_pos_right h2 (by positivity),
    pos_of_mul_pos_right h3 (by positivity)⟩

theorem sylv2_of_scaled {M : Fin 2 → Fin 2 → ℝ} {μ s : ℝ} (hs : 0 < s)
    (h : Sylv2 (fun i j => s * M i j) (s * μ)) : Sylv2 M μ := by
  obtain ⟨h1, h2⟩ := h
  have e1 : s * M 0 0 - s * μ = s * (M 0 0 - μ) := by ring
  have e2 : (s * M 0 0 - s * μ) * (s * M 1 1 - s * μ) - (s * M 0 1) ^ 2 =
      s ^ 2 * ((M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2) := by ring
  simp only at h1 h2
  rw [e1] at h1; rw [e2] at h2
  exact ⟨pos_of_mul_pos_right h1 hs.le, pos_of_mul_pos_right h2 (by positivity)⟩

/-- **Chart repulsion, system A**: the atoms of `s · J` with `s μ` give `symA.pdTest J μ`. -/
theorem pd3_of_scaled {M : Fin 3 → Fin 3 → ℝ} {μ s : ℝ} (hs : 0 < s)
    (h : Pd3Atoms (fun i j => s * M i j) (s * μ)) : GershTest M μ ∨ Sylv3 M μ := by
  rcases pd3_of_atoms h with h | h
  · exact Or.inl (gersh_of_scaled hs h)
  · exact Or.inr (sylv3_of_scaled hs h)

/-- **Chart repulsion, system S.** -/
theorem pd2_of_scaled {M : Fin 2 → Fin 2 → ℝ} {μ s : ℝ} (hs : 0 < s)
    (h : Pd2Atoms (fun i j => s * M i j) (s * μ)) : GershTest M μ ∨ Sylv2 M μ := by
  rcases pd2_of_atoms h with h | h
  · exact Or.inl (gersh_of_scaled hs h)
  · exact Or.inr (sylv2_of_scaled hs h)

/-- Weighted Gershgorin (`symSEw`) from strict atoms. -/
theorem wgersh4_of {M : Fin 4 → Fin 4 → ℝ} {d : Fin 4 → ℝ} {μ : ℝ}
    (h0 : 0 < M 0 0 - μ - |M 0 1| * (d 1 / d 0) - |M 0 2| * (d 2 / d 0) - |M 0 3| * (d 3 / d 0))
    (h1 : 0 < M 1 1 - μ - |M 1 0| * (d 0 / d 1) - |M 1 2| * (d 2 / d 1) - |M 1 3| * (d 3 / d 1))
    (h2 : 0 < M 2 2 - μ - |M 2 0| * (d 0 / d 2) - |M 2 1| * (d 1 / d 2) - |M 2 3| * (d 3 / d 2))
    (h3 : 0 < M 3 3 - μ - |M 3 0| * (d 0 / d 3) - |M 3 1| * (d 1 / d 3) - |M 3 2| * (d 2 / d 3)) :
    WGershTest d M μ := by
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four] <;> linarith

/-- Weighted Gershgorin (`symAEw`) from strict atoms: row `i` is
`0 < M i i − μ − Σ_{j ≠ i} |M i j| (d j/d i)`. -/
theorem wgersh6_of {M : Fin 6 → Fin 6 → ℝ} {d : Fin 6 → ℝ} {μ : ℝ}
    (h : ∀ i : Fin 6, 0 < M i i - μ - ∑ j ∈ Finset.univ.erase i, |M i j| * (d j / d i)) :
    WGershTest d M μ := fun i => by have := h i; linarith

/-! ## 2. `CritQA` with a general conclusion; chart centres -/

/-- **`CritQA` on `(q, g) ∈ [0, 1] × [0, 3]` with a conclusion predicate `C`** that implies the
`CritQA` conclusion on the critical curve (`hC`, where `g² = Dn² + N²`, `q (1 + ρ) = P1`,
`ρ ∈ J`). -/
theorem critQA_of_qgC {J : Set ℝ} {c : TubeCenter 3} {pmax R : ℝ → ℝ} (V C : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (hC : ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → C q g →
      q ≤ pmax (Kq q - aOf q g) ∧
        sqDist ![aOf q g, E1q q, q * E1q q] (c.Z q (Kq q - aOf q g)) ≤ R (Kq q - aOf q g) ^ 2)
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨ C q g) :
    CritQA J c pmax R := by
  intro q hq a ha hf hρ
  obtain ⟨hg0, hg3, hgsq, hA, hP1, hro⟩ := critA_g hq ha hf
  set g := Nq q / (1 - a) - Dnq q
  have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hDn : 0 < Dnq q := by unfold Dnq; nlinarith
  rcases h q g hq.1.le hq.2.le hg0 hg3 with h1 | h1 | h1 | h1
  · rw [hgsq] at h1; linarith
  · rw [hgsq] at h1; linarith
  · exact absurd h1 (hV q g (Kq q - a) hq.1 hq.2 (by linarith) hP1 hro hρ)
  · rw [hA] at hP1 hρ ⊢
    exact hC q g hq.1 hq.2 hg0 hP1 hρ h1

/-- Double Horner evaluation (the value of `Ex.hz rows U V`). -/
noncomputable def hz2 (rows : List (List ℚ)) (U V : ℝ) : ℝ :=
  horner (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) V) U

/-- The conclusion of `CritQA` for `centerChart rows q_max s_a s_b`, `p_max = chartPmax q_max`,
`R = chartR R_z`, in the regular variables of `(q, g)`: `P1 = q (1 + ρ)`, `s = q/P1`,
`u = 2 P1/q_max − 1`, `v = (2s − s_a − s_b)/(s_b − s_a)`. -/
def CritAtomsChartA (rows : Fin 3 → List (List ℚ)) (qmax sa sb Rz q g : ℝ) : Prop :=
  0 < qmax - P1q q g ∧
    0 < Rz ^ 2 * (q / P1q q g) ^ 2 -
      ((aOf q g - hz2 (rows 0) (2 * P1q q g / qmax - 1)
          ((2 * (q / P1q q g) - sa - sb) / (sb - sa))) ^ 2 +
        (E1q q - hz2 (rows 1) (2 * P1q q g / qmax - 1)
          ((2 * (q / P1q q g) - sa - sb) / (sb - sa))) ^ 2 +
        (q * E1q q - hz2 (rows 2) (2 * P1q q g / qmax - 1)
          ((2 * (q / P1q q g) - sa - sb) / (sb - sa))) ^ 2)

/-- The chart form of a centre:
`Z q ρ i = hz2 (rows i) (q w(ρ) − 1) ((2s − s_a − s_b)/(s_b − s_a))`, `w(ρ) = 2(1 + ρ)/q_max`
(`rfl` for `N7bT.centerChart`, `centerChart_form`; a `ring` identity for the design-(a) and
threshold centres, `designA_form`). -/
def ChartForm {m : ℕ} (c : TubeCenter m) (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) : Prop :=
  ∀ q ρ i, c.Z q ρ i =
    hz2 (rows i) (q * (2 * (1 + ρ) / qmax) + -1) ((2 * sChart ρ - sa - sb) / (sb - sa))

theorem centerChart_form {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) :
    ChartForm (N7bT.centerChart rows qmax sa sb) rows qmax sa sb := fun _ _ _ => rfl

/-- The centres of `TubeData.lean`, `TubeDataThresholds.lean`
(`v = (2/(1 + ρ) − s_a − s_b)/(s_b − s_a)`). -/
theorem designA_form {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) :
    ChartForm (TubeCenter.ofPoly2 rows (fun ρ => 2 * (1 + ρ) / qmax) (fun _ => -1)
      (fun ρ => (2 / (1 + ρ) - sa - sb) / (sb - sa))) rows qmax sa sb := by
  intro q ρ i
  change hz2 (rows i) _ ((2 / (1 + ρ) - sa - sb) / (sb - sa)) = _
  unfold sChart; ring_nf

/-- **`CritQA` for a chart centre** from a statement on `(q, g)` with the conclusion
`CritAtomsChartA` (every `ρ ∈ J` is `≥ 0`). -/
theorem critQA_chart_of_atoms {J : Set ℝ} {c : TubeCenter 3} (rows : Fin 3 → List (List ℚ))
    {qmax sa sb Rz : ℝ} (hc : ChartForm c rows qmax sa sb) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        CritAtomsChartA rows qmax sa sb Rz q g) :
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
  have hZ : ∀ i, c.Z q ρ i =
      hz2 (rows i) (2 * P1q q g / qmax - 1) ((2 * (q / P1q q g) - sa - sb) / (sb - sa)) := by
    intro i
    rw [hc q ρ i, hu, hs]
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

/-! ## 3. `CritQS` for chart centres -/

/-- `N(q) + (1 − q²)(1 − 3q²) = N(q) (1 + ρ_S(q))`. -/
noncomputable def DSq (q : ℝ) : ℝ := Nq q + (1 - q ^ 2) * (1 - 3 * q ^ 2)

/-- The conclusion of `CritQS` for `centerChart rows q_max s_a s_b` in regular form:
`s = N/DS`, `u = DS/((1 + q − q²) q_max) − 1`. -/
def CritAtomsChartS (rows : Fin 2 → List (List ℚ)) (qmax sa sb Rz q : ℝ) : Prop :=
  0 < qmax * Nq q - q * DSq q ∧
    0 < Rz ^ 2 * (Nq q / DSq q) ^ 2 -
      ((E1q q - hz2 (rows 0) (DSq q / ((1 + q - q ^ 2) * qmax) - 1)
          ((2 * (Nq q / DSq q) - sa - sb) / (sb - sa))) ^ 2 +
        (q * E1q q - hz2 (rows 1) (DSq q / ((1 + q - q ^ 2) * qmax) - 1)
          ((2 * (Nq q / DSq q) - sa - sb) / (sb - sa))) ^ 2)

/-- **`CritQS` for a chart centre** from a statement on `q ∈ [0, 1]` (every `ρ ∈ J` is `≥ 0`). -/
theorem critQS_chart_of_atoms {J : Set ℝ} {c : TubeCenter 2} (rows : Fin 2 → List (List ℚ))
    {qmax sa sb Rz : ℝ} (hc : ChartForm c rows qmax sa sb) (hqmax : 0 < qmax)
    (hJ : ∀ ρ ∈ J, 0 ≤ ρ) (V : ℝ → Prop) (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (h : ∀ q, 0 ≤ q → q ≤ 1 → V q ∨ CritAtomsChartS rows qmax sa sb Rz q) :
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
  have hZ : ∀ i, c.Z q (rhoSq q) i =
      hz2 (rows i) (DSq q / ((1 + q - q ^ 2) * qmax) - 1)
        ((2 * (Nq q / DSq q) - sa - sb) / (sb - sa)) := by
    intro i
    rw [hc q (rhoSq q) i, hu, hs]
  constructor
  · unfold chartPmax
    rw [hs, mul_div_assoc', le_div_iff₀ hDS0]
    linarith
  · rw [sqDist_two]
    simp only [hZ, Matrix.cons_val_zero, Matrix.cons_val_one]
    unfold chartR
    rw [hs, mul_pow]
    linarith

/-! ## 4. Vacuity conditions of the `ρ`-boxes -/

/-- System A, `J ⊆ Icc ρ_a ρ_b`: `ρ > ρ_b` or `ρ < ρ_a` (both through `q (1 + ρ) = P1`). -/
theorem vacIcc {J : Set ℝ} (ρa ρb : ℝ) (hJ : J ⊆ Icc ρa ρb) :
    ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J →
      ¬ (0 < P1q q g - (1 + ρb) * q ∨ 0 < (1 + ρa) * q - P1q q g) := by
  intro q g ρ hq _ _ hP _ hρ h
  obtain ⟨h1, h2⟩ := hJ hρ
  rcases h with h | h
  · have : q * (1 + ρ) ≤ q * (1 + ρb) := mul_le_mul_of_nonneg_left (by linarith) hq.le
    linarith
  · have : q * (1 + ρa) ≤ q * (1 + ρ) := mul_le_mul_of_nonneg_left (by linarith) hq.le
    linarith

/-- System A, `J ⊆ Ici ρ_a`. -/
theorem vacIci {J : Set ℝ} (ρa : ℝ) (hJ : J ⊆ Ici ρa) :
    ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ (0 < (1 + ρa) * q - P1q q g) := by
  intro q g ρ hq _ _ hP _ hρ h
  have h1 : ρa ≤ ρ := hJ hρ
  have : q * (1 + ρa) ≤ q * (1 + ρ) := mul_le_mul_of_nonneg_left (by linarith) hq.le
  linarith

/-- System S, `J ⊆ Icc ρ_a ρ_b`, in the regular form `ρ_S N = (1 − q²)(1 − 3q²)`. -/
theorem vacIccS {J : Set ℝ} (ρa ρb : ℝ) (hJ : J ⊆ Icc ρa ρb) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ J →
      ¬ (0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - ρb * Nq q ∨
        0 < ρa * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) := by
  intro q hq hq1 hρ h
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hN : 0 < Nq q := by unfold Nq; positivity
  have he : rhoSq q * Nq q = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
    unfold rhoSq Nq; field_simp
  obtain ⟨h1, h2⟩ := hJ hρ
  rcases h with h | h
  · have := mul_le_mul_of_nonneg_right h2 hN.le; linarith
  · have := mul_le_mul_of_nonneg_right h1 hN.le; linarith

/-- System S, `J ⊆ Ici ρ_a`. -/
theorem vacIciS {J : Set ℝ} (ρa : ℝ) (hJ : J ⊆ Ici ρa) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ (0 < ρa * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) := by
  intro q hq hq1 hρ h
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hN : 0 < Nq q := by unfold Nq; positivity
  have he : rhoSq q * Nq q = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
    unfold rhoSq Nq; field_simp
  have h1 : ρa ≤ rhoSq q := hJ hρ
  have := mul_le_mul_of_nonneg_right h1 hN.le
  linarith

/-! ## 5. Residual split by component (one kernel declaration per component) -/

/-- `Σᵢ eᵢ²` from one bound per component (each from its own `resCheck [eᵢ] … bᵢ` or
`resCheckD [eᵢ] … bᵢ` declaration): `sqSum es ≤ Σ bᵢ`. -/
theorem sqSum_le_of_each (env : List ℝ) :
    ∀ (es : List Ex) (bs : List ℝ), List.Forall₂ (fun e b => e.eval env ^ 2 ≤ b) es bs →
      sqSum es env ≤ bs.sum
  | [], [], _ => by simp [sqSum]
  | e :: es, b :: bs, .cons h hs => by
      change e.eval env ^ 2 + sqSum es env ≤ (b :: bs).sum
      rw [List.sum_cons]
      exact add_le_add h (sqSum_le_of_each env es bs hs)

/-- One component of a plain residual: `e² ≤ b` on `[−1, 1]²` from `resCheck [e] env b`. -/
theorem sq_le_of_resCheck1 (e : Ex) (envP : List P2) (b : ℚ) (h : resCheck [e] envP b = true)
    {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1) :
    e.eval (envP.map fun P => ev2 P u v) ^ 2 ≤ b := by
  have := resCheck_sound [e] envP b h hu hv
  simpa [sqSum] using this

/-- One component of a chart residual: `e² ≤ b D(v)^{2k}` from `resCheckD … [e] env b`. -/
theorem sq_le_of_resCheckD1 {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (e : Ex) (envP : List LP)
    (b : ℚ) (h : resCheckD d0 d1 k [e] envP b = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hD : Dval d0 d1 v ≠ 0) :
    e.eval (envP.map fun x => evLP d0 d1 x u v) ^ 2 ≤ (b : ℝ) * Dval d0 d1 v ^ (2 * k) := by
  have := resCheckD_sound hd k [e] envP b h hu hv hD
  simpa [sqSum] using this

/-- **Split chart residual check**: one `resCheckD … [eᵢ] … bᵢ` per component (each its own kernel
declaration, so the peak memory is that of one component) and `Σ bᵢ ≤ θ²`. -/
theorem sqSum_le_of_checksD {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (envP : List LP) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (hD : Dval d0 d1 v ≠ 0) :
    ∀ (es : List Ex) (bs : List ℚ), List.Forall₂ (fun e b => resCheckD d0 d1 k [e] envP b = true)
      es bs → sqSum es (envP.map fun x => evLP d0 d1 x u v) ≤ (bs.sum : ℝ) * Dval d0 d1 v ^ (2 * k)
  | [], [], _ => by simp [sqSum]
  | e :: es, b :: bs, .cons h hs => by
      change e.eval _ ^ 2 + sqSum es _ ≤ (((b :: bs).sum : ℚ) : ℝ) * _
      rw [List.sum_cons, Rat.cast_add, add_mul]
      exact add_le_add (sq_le_of_resCheckD1 hd k e envP b h hu hv hD)
        (sqSum_le_of_checksD hd k envP hu hv hD es bs hs)

/-- `residual_of_resCheckD` with one kernel check per component (`sqSum_le_of_checksD`). -/
theorem residual_of_resChecksD {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax : ℝ → ℝ} {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (es : List Ex) (envP : List LP)
    (bs : List ℚ) (θz : ℝ)
    (hchk : List.Forall₂ (fun e b => resCheckD d0 d1 k [e] envP b = true) es bs)
    (uOf vOf : ℝ → ℝ → ℝ) (envOf : ℝ → ℝ → List ℝ) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (hD : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), Dval d0 d1 (vOf ρ p) = sChart ρ)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun x => evLP d0 d1 x (uOf ρ p) (vOf ρ p)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : (bs.sum : ℝ) ≤ θz ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ chartθ₀ θz k ρ ^ 2 := by
  intro ρ hρ p hp
  have hs : 0 < sChart ρ := by unfold sChart; have := hJ ρ hρ; positivity
  have hD' : Dval d0 d1 (vOf ρ p) ≠ 0 := by rw [hD ρ hρ p hp]; exact hs.ne'
  have h := sqSum_le_of_checksD hd k envP (hu ρ hρ p hp) (hv ρ hρ p hp) hD' es bs hchk
  rw [henv ρ hρ p hp, hD ρ hρ p hp] at h
  refine (hreify ρ hρ p hp).trans (h.trans ?_)
  unfold chartθ₀
  rw [mul_pow, ← pow_mul, mul_comm k 2]
  exact mul_le_mul_of_nonneg_right hθ (by positivity)

/-- One component of a chart residual in the variable `s` (`resCheckS`). -/
theorem sq_le_of_resCheckS1 (σ0 σ1 : ℚ) (k : ℕ) (e : Ex) (envP : List LP) (b : ℚ)
    (h : resCheckS σ0 σ1 k [e] envP b = true) {u v : ℝ} (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    e.eval (envP.map fun x => evLP 0 1 x u ((σ0 : ℝ) + σ1 * v)) ^ 2 ≤
      (b : ℝ) * ((σ0 : ℝ) + σ1 * v) ^ (2 * k) := by
  have := resCheckS_sound σ0 σ1 k [e] envP b h hu hv hs
  simpa [sqSum] using this

theorem sqSum_le_of_checksS (σ0 σ1 : ℚ) (k : ℕ) (envP : List LP) {u v : ℝ} (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    ∀ (es : List Ex) (bs : List ℚ), List.Forall₂ (fun e b => resCheckS σ0 σ1 k [e] envP b = true)
      es bs → sqSum es (envP.map fun x => evLP 0 1 x u ((σ0 : ℝ) + σ1 * v)) ≤
        (bs.sum : ℝ) * ((σ0 : ℝ) + σ1 * v) ^ (2 * k)
  | [], [], _ => by simp [sqSum]
  | e :: es, b :: bs, .cons h hs' => by
      change e.eval _ ^ 2 + sqSum es _ ≤ (((b :: bs).sum : ℚ) : ℝ) * _
      rw [List.sum_cons, Rat.cast_add, add_mul]
      exact add_le_add (sq_le_of_resCheckS1 σ0 σ1 k e envP b h hu hv hs)
        (sqSum_le_of_checksS σ0 σ1 k envP hu hv hs es bs hs')

/-- **(H1) on a chart tube, polynomials in `(u, s)`** (`resCheckS`, one kernel check per
component): `vOf ∈ [−1, 1]` with `σ₀ + σ₁ vOf = s = 1/(1 + ρ)`, and the variable Laurent
polynomials evaluated at `(uOf, s)` give the environment. -/
theorem residual_of_resChecksS {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax : ℝ → ℝ} (σ0 σ1 : ℚ) (k : ℕ) (es : List Ex) (envP : List LP) (bs : List ℚ) (θz : ℝ)
    (hchk : List.Forall₂ (fun e b => resCheckS σ0 σ1 k [e] envP b = true) es bs)
    (uOf vOf : ℝ → ℝ → ℝ) (envOf : ℝ → ℝ → List ℝ) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (hS : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), (σ0 : ℝ) + σ1 * vOf ρ p = sChart ρ)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun x => evLP 0 1 x (uOf ρ p) (sChart ρ)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : (bs.sum : ℝ) ≤ θz ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ chartθ₀ θz k ρ ^ 2 := by
  intro ρ hρ p hp
  have hs : 0 < sChart ρ := by unfold sChart; have := hJ ρ hρ; positivity
  have hs' : (σ0 : ℝ) + σ1 * vOf ρ p ≠ 0 := by rw [hS ρ hρ p hp]; exact hs.ne'
  have h := sqSum_le_of_checksS σ0 σ1 k envP (hu ρ hρ p hp) (hv ρ hρ p hp) hs' es bs hchk
  rw [hS ρ hρ p hp, henv ρ hρ p hp] at h
  refine (hreify ρ hρ p hp).trans (h.trans ?_)
  unfold chartθ₀
  rw [mul_pow, ← pow_mul, mul_comm k 2]
  exact mul_le_mul_of_nonneg_right hθ (by positivity)

end RevealingRR.CertCheck.TubeCert
