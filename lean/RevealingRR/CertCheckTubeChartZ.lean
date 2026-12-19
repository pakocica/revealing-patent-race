import RevealingRR.CertCheckTubeChart
import RevealingRR.CertCheckFamChart

/-!
# CertCheckTubeChartZ: chart tubes reaching `ρ = ∞`

Companion of `CertCheckTubeChart.lean` for the tubes whose `ρ`-box is unbounded (`Ici`, `Ioi`:
design (a) `S`, `A` of `TubeData.lean`; `T7S`, `T7A`, `T8` of `TubeDataN7bSrcNc.lean`). On these the
chart `s = sChart ρ = 1/(1 + ρ)` runs over `(0, s_K]`, and the ball checks run on the **closed** box
`s ∈ [0, s_K]`. Every quantity checked must therefore be regular at `s = 0`:

* **repulsion**: `s · J(ρ, e, p, z_c/s)` is polynomial in `(s, p, e, z_c)` because `s ρ = 1 − s`
  (`symA_J_chart`, `symS_J_chart`: the matrices `JAz`, `JSz`); the tests are invariant under
  `M ↦ s M`, `μ ↦ s μ` (`pd3_of_scaled`), and `s · chartμ μ_z ρ = μ_z`. Lemmas
  `repulsion_chartA`, `repulsion_chartS` (centres in chart form, `p = t q_max s`, `u = 2t − 1`) and
  `repulsion_fixedPA` (`N7bT.centerFixedP`: `p ∈ [0, 19/20]`, `z_c = s Z_p`).
* **critical point** in the `z`-form: the centre is `e₀ + s W` with `W` a polynomial in the
  chart variables (`Z_e,i − e₀,i = (d₀ + d₁ v) Q_i(u, v)`, an exact identity checked by the kernel,
  `FamChart.polyIdChk`), and the closed-form critical point is `e₀ + s A z*` with `z*` regular
  (`zS0`, `zS1`, `zA0`, `zA1`, `zA2`). Then `sqDist ≤ (R_z s)²` is `|A z* − W|² ≤ R_z²`, a statement
  regular at `q = 0` (`ρ = ∞`). Lemmas `critQS_z`, `critQA_z` (abstract `W`), with the centre
  identities `chartZ_of_polyId` (chart centres) and `fixedPZ_of_polyId` (`centerFixedP`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
open RevealingRR.CertCheck.FamChart

/-! ## 1. Repulsion on unbounded chart boxes -/

/-- The Horner derivative value (the value of `Ex.hzD rows U V`). -/
noncomputable def hz2D (rows : List (List ℚ)) (U V : ℝ) : ℝ :=
  hornerD (rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) V) U

/-- `s · symA.J ρ e p (z_c/s)` at `s ρ = 1 − s` (symmetric, upper triangle duplicated). -/
noncomputable def JAz (s p : ℝ) (e zc : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  !![s * e 0 + (1 - s) + s * (p * e 1),
      (-(s * p) * (1 - e 0) + p * (1 - p) * zc 0 - s * (1 - e 1)) / 2,
      (-(1 - p) * zc 0 + s * e 2) / 2;
    (-(s * p) * (1 - e 0) + p * (1 - p) * zc 0 - s * (1 - e 1)) / 2,
      s * e 1 + (1 - s) + s * e 0 + p * (1 - p) * zc 1,
      (-(1 - p) * zc 1 - s * e 1 + p * (1 - p) * zc 2) / 2;
    (-(1 - p) * zc 0 + s * e 2) / 2,
      (-(1 - p) * zc 1 - s * e 1 + p * (1 - p) * zc 2) / 2,
      s * e 2 + (1 - s) + s * e 0 - (1 - p) * zc 2]

/-- `s · symS.J ρ e p (z_c/s)` at `s ρ = 1 − s`. -/
noncomputable def JSz (s p : ℝ) (e zc : Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  !![s * e 0 + (1 - s) - s * p + 2 * (s * p) * e 0 + p * (1 - p) * zc 0,
      (-(1 - p) * zc 0 - s * e 0 + s * p * e 1 + p * (1 - p) * zc 1) / 2;
    (-(1 - p) * zc 0 - s * e 0 + s * p * e 1 + p * (1 - p) * zc 1) / 2,
      s * e 1 + (1 - s) + s * p * e 0 - (1 - p) * zc 1]

theorem symA_J_chart {ρ s p : ℝ} (e zc : Fin 3 → ℝ) (hs : s ≠ 0) (hρ : (1 + ρ) * s = 1) :
    (fun i j => s * symA.J ρ e p (fun k => zc k / s) i j) = JAz s p e zc := by
  have hρ' : ρ = 1 / s - 1 := by field_simp; linear_combination hρ
  subst hρ'
  funext i j
  fin_cases i <;> fin_cases j <;> simp [symA, JAz] <;> field_simp

theorem symS_J_chart {ρ s p : ℝ} (e zc : Fin 2 → ℝ) (hs : s ≠ 0) (hρ : (1 + ρ) * s = 1) :
    (fun i j => s * symS.J ρ e p (fun k => zc k / s) i j) = JSz s p e zc := by
  have hρ' : ρ = 1 / s - 1 := by field_simp; linear_combination hρ
  subst hρ'
  funext i j
  fin_cases i <;> fin_cases j <;> simp [symS, JSz] <;> field_simp

/-- A coordinate in `[−1, 1]` is a member of `etaBall`. -/
theorem mem_etaBall {η : ℝ} (h : |η| ≤ 1) : Ball.Mem 64 η etaBall := by
  rw [abs_le] at h
  exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num [etaBall]) (by norm_num [etaBall]) h.1 h.2

theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem vec3_add_eta {θ : ℝ} (hθ : θ ≠ 0) (x δ : Fin 3 → ℝ) :
    x + δ = ![x 0 + θ * (δ 0 / θ), x 1 + θ * (δ 1 / θ), x 2 + θ * (δ 2 / θ)] := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

theorem vec2_add_eta {θ : ℝ} (hθ : θ ≠ 0) (x δ : Fin 2 → ℝ) :
    x + δ = ![x 0 + θ * (δ 0 / θ), x 1 + θ * (δ 1 / θ)] := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

theorem vec3_div {s : ℝ} (hs : s ≠ 0) (z : Fin 3 → ℝ) :
    z = fun k => ![s * z 0, s * z 1, s * z 2] k / s := by
  funext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hs]

theorem vec2_div {s : ℝ} (hs : s ≠ 0) (z : Fin 2 → ℝ) :
    z = fun k => ![s * z 0, s * z 1] k / s := by
  funext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hs]

/-- The chart form of `Z_p` (`rfl` for `N7bT.centerChart`, `centerChart_formD`; a `ring_nf`
identity for the design-(a) centres, `designA_formD`). -/
def ChartFormD {m : ℕ} (c : TubeCenter m) (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) :
    Prop :=
  ∀ q ρ i, c.Zp q ρ i =
    hz2D (rows i) (q * (2 * (1 + ρ) / qmax) + -1) ((2 * sChart ρ - sa - sb) / (sb - sa)) *
      (2 * (1 + ρ) / qmax)

theorem centerChart_formD {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) :
    ChartFormD (N7bT.centerChart rows qmax sa sb) rows qmax sa sb := fun _ _ _ => rfl

theorem designA_formD {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) :
    ChartFormD (TubeCenter.ofPoly2 rows (fun ρ => 2 * (1 + ρ) / qmax) (fun _ => -1)
      (fun ρ => (2 / (1 + ρ) - sa - sb) / (sb - sa))) rows qmax sa sb := by
  intro q ρ i
  change hz2D (rows i) _ ((2 / (1 + ρ) - sa - sb) / (sb - sa)) * _ = _
  unfold sChart; ring_nf

/-- The chart point `s`, belief `t` and cube coordinates of a point of an unbounded chart box. -/
theorem chart_point {J : Set ℝ} {qmax Rz sK ρ p : ℝ} (hq : 0 < qmax) (hR : 0 < Rz)
    (hJ : ∀ ρ ∈ J, 0 ≤ ρ) (hsK : ∀ ρ ∈ J, sChart ρ ≤ sK) (hρ : ρ ∈ J)
    (hp : p ∈ Icc 0 (chartPmax qmax ρ)) :
    0 < sChart ρ ∧ sChart ρ ≤ sK ∧ (1 + ρ) * sChart ρ = 1 ∧ 0 < Rz * sChart ρ / 2 ∧
      p / (qmax * sChart ρ) ∈ Icc (0 : ℝ) 1 ∧ p / (qmax * sChart ρ) * (qmax * sChart ρ) = p ∧
      chartR Rz ρ / 2 = Rz * sChart ρ / 2 := by
  have h1 : -1 < ρ := by linarith [hJ ρ hρ]
  have hs := sChart_pos h1
  obtain ⟨ht, hpt⟩ := chart_t hq hs hp
  exact ⟨hs, hsK ρ hρ, one_add_mul_sChart h1, by positivity, ht, hpt.symm, rfl⟩

/-- **Repulsion on a chart box, system A** (`ρ ∈ J ⊆ [0, ∞)`, `s ≤ s_K`), from the polynomial
statement `H` on the closed box `s ∈ [0, s_K]`, `t ∈ [0, 1]`, `η ∈ [−1, 1]³` (`p = t q_max s`,
`δᵢ = (R_z s/2) ηᵢ`, `z_c = Ẑ (2/q_max)`). -/
theorem repulsion_chartA {J : Set ℝ} {c : TubeCenter 3} (rows : Fin 3 → List (List ℚ))
    {qmax sa sb Rz μz sK : ℝ} (hc : ChartForm c rows qmax sa sb)
    (hcD : ChartFormD c rows qmax sa sb) (hq : 0 < qmax) (hR : 0 < Rz) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hsK : ∀ ρ ∈ J, sChart ρ ≤ sK)
    (H : ∀ s t η0 η1 η2 : ℝ, 0 ≤ s → s ≤ sK → 0 ≤ t → t ≤ 1 → |η0| ≤ 1 → |η1| ≤ 1 → |η2| ≤ 1 →
      Pd3Atoms (JAz s (t * (qmax * s))
        ![hz2 (rows 0) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) + Rz * s / 2 * η0,
          hz2 (rows 1) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) + Rz * s / 2 * η1,
          hz2 (rows 2) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) + Rz * s / 2 * η2]
        ![hz2D (rows 0) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * (2 / qmax),
          hz2D (rows 1) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * (2 / qmax),
          hz2D (rows 2) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * (2 / qmax)]) μz) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (chartPmax qmax ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ chartR Rz ρ / 2) →
      symA.pdTest (symA.J ρ (c.Z p ρ + δ) p (c.Zp p ρ)) (chartμ μz ρ) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨hs, hsk, hρs, hθ, ht, hpt, hRs⟩ := chart_point hq hR hJ hsK hρ hp
  generalize p / (qmax * sChart ρ) = t at ht hpt
  subst hpt
  have hu : t * (qmax * sChart ρ) * (2 * (1 + ρ) / qmax) + -1 = 2 * t - 1 := centerChart_u hq hρs
  have hη : ∀ i, |δ i / (Rz * sChart ρ / 2)| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos hθ, div_le_one hθ]; rw [hRs] at hδ; exact hδ i
  have key := H (sChart ρ) t _ _ _ hs.le hsk ht.1 ht.2 (hη 0) (hη 1) (hη 2)
  have h1ρ : sChart ρ * (2 * (1 + ρ) / qmax) = 2 / qmax := by
    calc sChart ρ * (2 * (1 + ρ) / qmax) = 2 * ((1 + ρ) * sChart ρ) / qmax := by ring
      _ = 2 / qmax := by rw [hρs]; ring
  have he := vec3_add_eta hθ.ne' (c.Z (t * (qmax * sChart ρ)) ρ) δ
  rw [hc _ ρ 0, hc _ ρ 1, hc _ ρ 2, hu] at he
  have hz := vec3_div hs.ne' (c.Zp (t * (qmax * sChart ρ)) ρ)
  rw [hcD _ ρ 0, hcD _ ρ 1, hcD _ ρ 2, hu, mul_left_comm (sChart ρ), mul_left_comm (sChart ρ),
    mul_left_comm (sChart ρ), h1ρ] at hz
  rw [he, hz]
  refine pd3_of_scaled hs ?_
  rw [symA_J_chart _ _ hs.ne' hρs]
  have hμ : sChart ρ * chartμ μz ρ = μz := by
    unfold chartμ; linear_combination μz * hρs
  rw [hμ]
  exact key

/-- **Repulsion on a chart box, system S.** -/
theorem repulsion_chartS {J : Set ℝ} {c : TubeCenter 2} (rows : Fin 2 → List (List ℚ))
    {qmax sa sb Rz μz sK : ℝ} (hc : ChartForm c rows qmax sa sb)
    (hcD : ChartFormD c rows qmax sa sb) (hq : 0 < qmax) (hR : 0 < Rz) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hsK : ∀ ρ ∈ J, sChart ρ ≤ sK)
    (H : ∀ s t η0 η1 : ℝ, 0 ≤ s → s ≤ sK → 0 ≤ t → t ≤ 1 → |η0| ≤ 1 → |η1| ≤ 1 →
      Pd2Atoms (JSz s (t * (qmax * s))
        ![hz2 (rows 0) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) + Rz * s / 2 * η0,
          hz2 (rows 1) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) + Rz * s / 2 * η1]
        ![hz2D (rows 0) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * (2 / qmax),
          hz2D (rows 1) (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * (2 / qmax)]) μz) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (chartPmax qmax ρ), ∀ δ : Fin 2 → ℝ, (∀ i, |δ i| ≤ chartR Rz ρ / 2) →
      symS.pdTest (symS.J ρ (c.Z p ρ + δ) p (c.Zp p ρ)) (chartμ μz ρ) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨hs, hsk, hρs, hθ, ht, hpt, hRs⟩ := chart_point hq hR hJ hsK hρ hp
  generalize p / (qmax * sChart ρ) = t at ht hpt
  subst hpt
  have hu : t * (qmax * sChart ρ) * (2 * (1 + ρ) / qmax) + -1 = 2 * t - 1 := centerChart_u hq hρs
  have hη : ∀ i, |δ i / (Rz * sChart ρ / 2)| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos hθ, div_le_one hθ]; rw [hRs] at hδ; exact hδ i
  have key := H (sChart ρ) t _ _ hs.le hsk ht.1 ht.2 (hη 0) (hη 1)
  have h1ρ : sChart ρ * (2 * (1 + ρ) / qmax) = 2 / qmax := by
    calc sChart ρ * (2 * (1 + ρ) / qmax) = 2 * ((1 + ρ) * sChart ρ) / qmax := by ring
      _ = 2 / qmax := by rw [hρs]; ring
  have he := vec2_add_eta hθ.ne' (c.Z (t * (qmax * sChart ρ)) ρ) δ
  rw [hc _ ρ 0, hc _ ρ 1, hu] at he
  have hz := vec2_div hs.ne' (c.Zp (t * (qmax * sChart ρ)) ρ)
  rw [hcD _ ρ 0, hcD _ ρ 1, hu, mul_left_comm (sChart ρ), mul_left_comm (sChart ρ), h1ρ] at hz
  rw [he, hz]
  refine pd2_of_scaled hs ?_
  rw [symS_J_chart _ _ hs.ne' hρs]
  have hμ : sChart ρ * chartμ μz ρ = μz := by
    unfold chartμ; linear_combination μz * hρs
  rw [hμ]
  exact key

/-- **Repulsion on a fixed-`p` chart box, system A** (`N7bT.centerFixedP rows s_B`:
`p ∈ [0, 19/20]`, `u = 2p/(19/20) − 1`, `v = 2s/s_B − 1`, so `z_c = s Z_p = s Ẑ (2/(19/20))`). -/
theorem repulsion_fixedPA {J : Set ℝ} (rows : Fin 3 → List (List ℚ)) {sB Rz μz sK : ℝ}
    (hR : 0 < Rz) (hJ : ∀ ρ ∈ J, 0 ≤ ρ) (hsK : ∀ ρ ∈ J, sChart ρ ≤ sK)
    (H : ∀ s p η0 η1 η2 : ℝ, 0 ≤ s → s ≤ sK → 0 ≤ p → p ≤ 19 / 20 → |η0| ≤ 1 → |η1| ≤ 1 →
      |η2| ≤ 1 →
      Pd3Atoms (JAz s p
        ![hz2 (rows 0) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) + Rz * s / 2 * η0,
          hz2 (rows 1) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) + Rz * s / 2 * η1,
          hz2 (rows 2) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) + Rz * s / 2 * η2]
        ![s * (hz2D (rows 0) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) * (2 / (19 / 20))),
          s * (hz2D (rows 1) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) * (2 / (19 / 20))),
          s * (hz2D (rows 2) (p * (2 / (19 / 20)) + -1) (2 * s / sB - 1) * (2 / (19 / 20)))])
        μz) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 ((fun _ => (19 / 20 : ℝ)) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartR Rz ρ / 2) →
      symA.pdTest (symA.J ρ ((N7bT.centerFixedP rows sB).Z p ρ + δ) p
        ((N7bT.centerFixedP rows sB).Zp p ρ)) (chartμ μz ρ) := by
  intro ρ hρ p hp δ hδ
  have h1 : -1 < ρ := by linarith [hJ ρ hρ]
  have hs := sChart_pos h1
  have hρs := one_add_mul_sChart h1
  have hθ : 0 < Rz * sChart ρ / 2 := by positivity
  have hη : ∀ i, |δ i / (Rz * sChart ρ / 2)| ≤ 1 := fun i => by
    rw [abs_div, abs_of_pos hθ, div_le_one hθ]; exact hδ i
  have key := H (sChart ρ) p _ _ _ hs.le (hsK ρ hρ) hp.1 hp.2 (hη 0) (hη 1) (hη 2)
  rw [vec3_add_eta hθ.ne' _ δ, vec3_div hs.ne' ((N7bT.centerFixedP rows sB).Zp p ρ)]
  refine pd3_of_scaled hs ?_
  rw [symA_J_chart _ _ hs.ne' hρs]
  have hμ : sChart ρ * chartμ μz ρ = μz := by
    unfold chartμ; linear_combination μz * hρs
  rw [hμ]
  exact key

/-! ## 2. The critical point in the `z`-form -/

/-- `DSq q / (2 (1 + q − q²)²)`: `E1(q) = 1 − s z*` at `s = N/DS` (system S). -/
noncomputable def zS0 (q : ℝ) : ℝ := DSq q / (2 * (1 + q - q ^ 2) ^ 2)
/-- `(1 − q²) DSq q / (2 (1 + q − q²)²)`: `q E1(q) = s z*`. -/
noncomputable def zS1 (q : ℝ) : ℝ := (1 - q ^ 2) * DSq q / (2 * (1 + q - q ^ 2) ^ 2)

/-- System A at `s = q/P1`: `a = 1 − s z*₀`. -/
noncomputable def zA0 (q g : ℝ) : ℝ := (Nq q / (Dnq q + g)) ^ 2 + (1 - q ^ 2) ^ 2 / (Dnq q + g)
/-- `E1(q) = 1 − s z*₁`. -/
noncomputable def zA1 (q g : ℝ) : ℝ := P1q q g / (1 + q - q ^ 2)
/-- `q E1(q) = s z*₂`. -/
noncomputable def zA2 (q g : ℝ) : ℝ := (1 - q ^ 2) / (1 + q - q ^ 2) * P1q q g

/-- **`CritQS` in the `z`-form.** On the critical curve (`ρ = ρ_S(q) ∈ J`, `s = N/DS`) the centre is
`(1, 0) + s W` (`hZ`), `PM q` gives `q ≤ p_max`; the ball statement `h` is regular at `q = 0`. -/
theorem critQS_z {J : Set ℝ} {c : TubeCenter 2} {pmax : ℝ → ℝ} {Rz : ℝ} (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (V PM : ℝ → Prop) (W : Fin 2 → ℝ → ℝ) (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (hZ : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ∀ i,
      c.Z q (rhoSq q) i = ![1, 0] i + Nq q / DSq q * W i q)
    (hPM : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → PM q → q ≤ pmax (rhoSq q))
    (h : ∀ q, 0 ≤ q → q ≤ 1 → V q ∨
      (PM q ∧ 0 < Rz ^ 2 - ((zS0 q + W 0 q) ^ 2 + (zS1 q - W 1 q) ^ 2))) :
    CritQS J c pmax (chartR Rz) := by
  intro q hq hρ
  rcases h q hq.1.le hq.2.le with h1 | ⟨hpm, hd⟩
  · exact absurd h1 (hV q hq.1 hq.2 hρ)
  refine ⟨hPM q hq.1 hq.2 hρ hpm, ?_⟩
  have hq0 := hq.1
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith [hq.2]
  have hN : 0 < Nq q := by unfold Nq; positivity
  have h1 : 0 < 1 + rhoSq q := by linarith [hJ _ hρ]
  have hDS : DSq q = Nq q * (1 + rhoSq q) := by
    unfold DSq rhoSq Nq; field_simp
  have hDS0 : 0 < DSq q := by rw [hDS]; positivity
  have hs : sChart (rhoSq q) = Nq q / DSq q := by
    unfold sChart; rw [hDS]; field_simp
  have e0 : E1q q = 1 - Nq q / DSq q * zS0 q := by
    unfold E1q zS0; field_simp; unfold Nq; ring
  have e1 : q * E1q q = Nq q / DSq q * zS1 q := by
    unfold E1q zS1; field_simp; unfold Nq; ring
  rw [sqDist_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hZ q hq.1 hq.2 hρ]
  unfold chartR
  rw [hs]
  have key : ∀ x0 x1 s : ℝ, x0 = 1 - s * zS0 q → x1 = s * zS1 q →
      (x0 - (1 + s * W 0 q)) ^ 2 + (x1 - (0 + s * W 1 q)) ^ 2 ≤ (Rz * s) ^ 2 := by
    intro x0 x1 s h0 h1
    subst h0 h1
    have hss : 0 ≤ s ^ 2 := sq_nonneg s
    calc _ = s ^ 2 * ((zS0 q + W 0 q) ^ 2 + (zS1 q - W 1 q) ^ 2) := by ring
      _ ≤ s ^ 2 * Rz ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hss
      _ = _ := by ring
  exact key _ _ _ e0 e1

/-- **`CritQA` in the `z`-form.** On the critical curve (`ρ = K(q) − a ∈ J`, `s = q/P1`) the centre
is `(1, 1, 0) + s W` (`hZ`); `PM q g` gives `q ≤ p_max`. -/
theorem critQA_z {J : Set ℝ} {c : TubeCenter 3} {pmax : ℝ → ℝ} {Rz : ℝ} (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (V PM : ℝ → ℝ → Prop) (W : Fin 3 → ℝ → ℝ → ℝ)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (hZ : ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → ∀ i,
        c.Z q (Kq q - aOf q g) i = ![1, 1, 0] i + q / P1q q g * W i q g)
    (hPM : ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → PM q g → q ≤ pmax (Kq q - aOf q g))
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        (PM q g ∧ 0 < Rz ^ 2 - ((zA0 q g + W 0 q g) ^ 2 + (zA1 q g + W 1 q g) ^ 2 +
          (zA2 q g - W 2 q g) ^ 2))) :
    CritQA J c pmax (chartR Rz) := by
  refine critQA_of_qgC V _ hV ?_ h
  intro q g hq hq1 hg hP hρ ⟨hpm, hd⟩
  refine ⟨hPM q g hq hq1 hg hP hρ hpm, ?_⟩
  have h1 : 0 < 1 + (Kq q - aOf q g) := by linarith [hJ _ hρ]
  have hP0 : 0 < P1q q g := by rw [← hP]; positivity
  have hs : sChart (Kq q - aOf q g) = q / P1q q g := by
    unfold sChart; rw [← hP]; field_simp
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hDn : 0 < Dnq q := by unfold Dnq; nlinarith
  have hDg : 0 < Dnq q + g := by linarith
  have e0 : aOf q g = 1 - q / P1q q g * zA0 q g := by
    have hP1 : P1q q g * (Nq q / (Dnq q + g)) = q * zA0 q g := by
      unfold P1q zA0 Nq; field_simp; ring
    unfold aOf
    rw [div_mul_eq_mul_div, ← hP1, mul_div_cancel_left₀ _ hP0.ne']
  have e1 : E1q q = 1 - q / P1q q g * zA1 q g := by
    unfold E1q zA1; field_simp; ring
  have e2 : q * E1q q = q / P1q q g * zA2 q g := by
    unfold E1q zA2; field_simp
  rw [sqDist_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hZ q g hq hq1 hg hP hρ]
  unfold chartR
  rw [hs]
  have key : ∀ x0 x1 x2 s : ℝ, x0 = 1 - s * zA0 q g → x1 = 1 - s * zA1 q g → x2 = s * zA2 q g →
      (x0 - (1 + s * W 0 q g)) ^ 2 + (x1 - (1 + s * W 1 q g)) ^ 2 + (x2 - (0 + s * W 2 q g)) ^ 2 ≤
        (Rz * s) ^ 2 := by
    intro x0 x1 x2 s h0 h1 h2
    subst h0 h1 h2
    have hss : 0 ≤ s ^ 2 := sq_nonneg s
    calc _ = s ^ 2 * ((zA0 q g + W 0 q g) ^ 2 + (zA1 q g + W 1 q g) ^ 2 +
          (zA2 q g - W 2 q g) ^ 2) := by ring
      _ ≤ s ^ 2 * Rz ^ 2 := mul_le_mul_of_nonneg_left (by linarith) hss
      _ = _ := by ring
  exact key _ _ _ _ e0 e1 e2

/-- The centre identity from the kernel: `Ẑ_i(u, v) − e₀ = (d₀ + d₁ v) Q(u, v)` for all `(u, v)`. -/
theorem hz2_of_polyId {rows : List (List ℚ)} {e0 d0 d1 : ℚ} {Q : P2}
    (h : polyIdChk (.sub (.hz rows (.var 0) (.var 1)) (.rat e0)) [X2, Y2] (Dpoly d0 d1) 1 Q = true)
    (u v : ℝ) : hz2 rows u v = e0 + ((d0 : ℝ) + d1 * v) * ev2 Q u v := by
  have := polyIdChk_sound2 h u v
  rw [ev2_Dpoly, pow_one] at this
  unfold Dval at this
  change hz2 rows u v - (e0 : ℝ) = _ at this
  linarith

/-- **The chart-centre identity of `critQS_z`** (`ChartForm`, `s = d₀ + d₁ v`). -/
theorem chartZS_of_polyId {J : Set ℝ} {c : TubeCenter 2} (rows : Fin 2 → List (List ℚ))
    {qmax sa sb : ℝ} {d0 d1 : ℚ} (hc : ChartForm c rows qmax sa sb) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hd : ∀ s : ℝ, (d0 : ℝ) + d1 * ((2 * s - sa - sb) / (sb - sa)) = s) (Q : Fin 2 → P2)
    (hQ0 : polyIdChk (.sub (.hz (rows 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 0) = true)
    (hQ1 : polyIdChk (.sub (.hz (rows 1) (.var 0) (.var 1)) (.rat 0)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 1) = true) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ∀ i, c.Z q (rhoSq q) i = ![1, 0] i + Nq q / DSq q *
      ev2 (Q i) (DSq q / ((1 + q - q ^ 2) * qmax) - 1)
        ((2 * (Nq q / DSq q) - sa - sb) / (sb - sa)) := by
  intro q hq hq1 hρ
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hN : 0 < Nq q := by unfold Nq; positivity
  have h1 : 0 < 1 + rhoSq q := by linarith [hJ _ hρ]
  have hDS : DSq q = Nq q * (1 + rhoSq q) := by
    unfold DSq rhoSq Nq; field_simp
  have hs : sChart (rhoSq q) = Nq q / DSq q := by
    unfold sChart; rw [hDS]; field_simp
  have hu : q * (2 * (1 + rhoSq q) / qmax) + -1 = DSq q / ((1 + q - q ^ 2) * qmax) - 1 := by
    rw [hDS]; unfold Nq; field_simp; ring
  refine fin2_forall ?_ ?_
  · rw [hc q (rhoSq q) 0, hu, hs, hz2_of_polyId hQ0, hd]; simp
  · rw [hc q (rhoSq q) 1, hu, hs, hz2_of_polyId hQ1, hd]; simp

/-- **The chart-centre identity of `critQA_z`.** -/
theorem chartZA_of_polyId {J : Set ℝ} {c : TubeCenter 3} (rows : Fin 3 → List (List ℚ))
    {qmax sa sb : ℝ} {d0 d1 : ℚ} (hc : ChartForm c rows qmax sa sb) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hd : ∀ s : ℝ, (d0 : ℝ) + d1 * ((2 * s - sa - sb) / (sb - sa)) = s) (Q : Fin 3 → P2)
    (hQ0 : polyIdChk (.sub (.hz (rows 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 0) = true)
    (hQ1 : polyIdChk (.sub (.hz (rows 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 1) = true)
    (hQ2 : polyIdChk (.sub (.hz (rows 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 2) = true) :
    ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → ∀ i, c.Z q (Kq q - aOf q g) i = ![1, 1, 0] i + q / P1q q g *
        ev2 (Q i) (2 * P1q q g / qmax - 1) ((2 * (q / P1q q g) - sa - sb) / (sb - sa)) := by
  intro q g hq _ _ hP hρ
  have h1 : 0 < 1 + (Kq q - aOf q g) := by linarith [hJ _ hρ]
  have hs : sChart (Kq q - aOf q g) = q / P1q q g := by
    unfold sChart; rw [← hP]; field_simp
  have hu : q * (2 * (1 + (Kq q - aOf q g)) / qmax) + -1 = 2 * P1q q g / qmax - 1 := by
    rw [← hP]; ring
  refine fin3_forall ?_ ?_ ?_
  · rw [hc q _ 0, hu, hs, hz2_of_polyId hQ0, hd]; simp
  · rw [hc q _ 1, hu, hs, hz2_of_polyId hQ1, hd]; simp
  · rw [hc q _ 2, hu, hs, hz2_of_polyId hQ2, hd]; simp

/-- **The fixed-`p` centre identity of `critQA_z`** (`N7bT.centerFixedP rows s_B`,
`v = 2s/s_B − 1`, `s = d₀ + d₁ v`). -/
theorem fixedPZA_of_polyId {J : Set ℝ} (rows : Fin 3 → List (List ℚ)) {sB : ℝ} {d0 d1 : ℚ}
    (hJ : ∀ ρ ∈ J, 0 ≤ ρ) (hd : ∀ s : ℝ, (d0 : ℝ) + d1 * (2 * s / sB - 1) = s) (Q : Fin 3 → P2)
    (hQ0 : polyIdChk (.sub (.hz (rows 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 0) = true)
    (hQ1 : polyIdChk (.sub (.hz (rows 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 1) = true)
    (hQ2 : polyIdChk (.sub (.hz (rows 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2] (Dpoly d0 d1) 1
      (Q 2) = true) :
    ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → ∀ i,
        (N7bT.centerFixedP rows sB).Z q (Kq q - aOf q g) i = ![1, 1, 0] i + q / P1q q g *
          ev2 (Q i) (q * (2 / (19 / 20)) + -1) (2 * (q / P1q q g) / sB - 1) := by
  intro q g hq _ _ hP hρ
  have h1 : 0 < 1 + (Kq q - aOf q g) := by linarith [hJ _ hρ]
  have hs : sChart (Kq q - aOf q g) = q / P1q q g := by
    unfold sChart; rw [← hP]; field_simp
  have hZ : ∀ i, (N7bT.centerFixedP rows sB).Z q (Kq q - aOf q g) i =
      hz2 (rows i) (q * (2 / (19 / 20)) + -1) (2 * sChart (Kq q - aOf q g) / sB - 1) :=
    fun _ => rfl
  refine fin3_forall ?_ ?_ ?_
  · rw [hZ, hs, hz2_of_polyId hQ0, hd]; simp
  · rw [hZ, hs, hz2_of_polyId hQ1, hd]; simp
  · rw [hZ, hs, hz2_of_polyId hQ2, hd]; simp

/-- The `p_max` atom of a chart centre, system A: `P1 < q_max` gives `q ≤ q_max s`. -/
theorem pmA_chart {J : Set ℝ} {qmax : ℝ} (hJ : ∀ ρ ∈ J, 0 ≤ ρ) :
    ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → 0 < qmax - P1q q g → q ≤ chartPmax qmax (Kq q - aOf q g) := by
  intro q g hq _ _ hP hρ hpm
  set ρ := Kq q - aOf q g
  have h1 : 0 < 1 + ρ := by linarith [hJ ρ hρ]
  have hP0 : 0 < P1q q g := by rw [← hP]; positivity
  have hs : sChart ρ = q / P1q q g := by
    unfold sChart; rw [← hP]; field_simp
  unfold chartPmax
  rw [hs, mul_div_assoc', le_div_iff₀ hP0]
  nlinarith

/-- The `p_max` atom of a chart centre, system S: `DS < 2 q_max (1 + q − q²)` gives
`q ≤ q_max s`. -/
theorem pmS_chart {J : Set ℝ} {qmax : ℝ} (hJ : ∀ ρ ∈ J, 0 ≤ ρ) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → 0 < 2 * qmax * (1 + q - q ^ 2) - DSq q →
      q ≤ chartPmax qmax (rhoSq q) := by
  intro q hq hq1 hρ hpm
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hN : 0 < Nq q := by unfold Nq; positivity
  have h1 : 0 < 1 + rhoSq q := by linarith [hJ _ hρ]
  have hDS : DSq q = Nq q * (1 + rhoSq q) := by
    unfold DSq rhoSq Nq; field_simp
  have hDS0 : 0 < DSq q := by rw [hDS]; positivity
  have hs : sChart (rhoSq q) = Nq q / DSq q := by
    unfold sChart; rw [hDS]; field_simp
  unfold chartPmax
  rw [hs, mul_div_assoc', le_div_iff₀ hDS0]
  unfold Nq at *
  nlinarith

/-- System A, `J ⊆ Ici 0`, in the form regular at `q = 1`: `ρ_over < 0` gives `ρ < 0`. -/
theorem vacIci0 {J : Set ℝ} (hJ : J ⊆ Ici 0) :
    ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ (0 < -rhoOver q g) := by
  intro q g ρ hq hq1 _ _ hro hρ h
  have hq2 : 0 < 1 - q ^ 2 := by nlinarith
  have h0 : (0 : ℝ) ≤ ρ := hJ hρ
  have : ρ < 0 := by rw [hro]; nlinarith
  linarith

/-- The `p_max` atom of a constant `p_max` (`N7bT.centerFixedP`: `p_max = 19/20`). -/
theorem pmA_const {J : Set ℝ} (pm : ℝ) :
    ∀ q g, 0 < q → q < 1 → 0 ≤ g → q * (1 + (Kq q - aOf q g)) = P1q q g →
      Kq q - aOf q g ∈ J → 0 < pm - q → q ≤ (fun _ => pm) (Kq q - aOf q g) :=
  fun q _ _ _ _ _ _ h => by change q ≤ pm; linarith

end RevealingRR.CertCheck.TubeCert
