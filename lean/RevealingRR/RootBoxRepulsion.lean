import RevealingRR.RootBoxInterface
import RevealingRR.N7bC1TubeS

/-!
# The pair tube: repulsion of the `w` face

Fixed statements `HbdSStatement`, `HbdAStatement` in `RootBoxInterface.lean`.

On the clock-1 branch the slope is `W₁ = F(e₁)/F^p(e₁)` (`slS_eq`, `F^p > 0` by `FpS_pos`), so the
`w` residual `hwS` (with the exact division by `h`) equals `F^p(e₂) · speed`, where `speed` is the
field of the `w` face minus the centre derivative (`hwS_eq_speed`). The radial speed on the sphere
`|w − Z_w| = θ` is therefore `(1/F^p(e₂)) Σ d_i hwS_i`, `d = w − Z_w`. The exact midpoint identity
(`PairIneqsS.midpoint`) at the clock-1 cube point `(e₁, W₁)` (the `C¹` tube, `C1CubeS`) and the
sphere point `w` splits `Σ d_i hwS_i` into
* the residual at the centre, `≥ −θ θ₀` (Cauchy–Schwarz, field `residual`),
* the `w` block, `dᵀ D_w d ≥ μ θ²` (Gershgorin on the symmetric part, field `repulsion`),
* the coupling to the clock-1 offsets, `≥ −2 m² θ L θ₁` entrywise (field `coupling`; `m = 2`
  gives the constant `8`, `m = 3` the constant `18`),

so it is `≥ θ (μ θ − θ₀ − 2 m² L θ₁) > 0` by the field `consts` (`radial_core`, model-free).

Main results: **`hbdS : HbdSStatement`**, **`hbdA : HbdAStatement`** (the repulsion `hbd` of
`ddAtZeroS`, `ddAtZeroA`; root boxes of the thresholds of Proposition 8 `nprop:alleq`, N1, N3,
`nlem:singleCrossing`).
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

noncomputable section

/-! ## 1. The model-free radial estimate -/

/-- One coupling term is at least `−θ L θ₁` (root boxes of `nlem:singleCrossing`). -/
theorem triple_lb {x y z θ L θ₁ : ℝ} (hx : |x| ≤ θ) (hy : |y| ≤ L) (hz : |z| ≤ θ₁) :
    -(θ * (L * θ₁)) ≤ x * (y * z) := by
  have h : |x * (y * z)| ≤ θ * (L * θ₁) := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul hx (mul_le_mul hy hz (abs_nonneg _) ((abs_nonneg _).trans hy))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans hx)
  exact (abs_le.1 h).1

/-- The quadratic form of the symmetric part equals that of the matrix (`nlem:singleCrossing`). -/
theorem quadForm_symm {m : ℕ} (C : Fin m → Fin m → ℝ) (x : Fin m → ℝ) :
    quadForm (fun i j => (C i j + C j i) / 2) x = quadForm C x := by
  unfold quadForm
  have hT : ∑ i, ∑ j, x i * C j i * x j = ∑ i, ∑ j, x i * C i j * x j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsplit : ∑ i, ∑ j, x i * ((C i j + C j i) / 2) * x j =
      (∑ i, ∑ j, x i * C i j * x j + ∑ i, ∑ j, x i * C j i * x j) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, hT]
  ring

/-- **The radial estimate of the `w` face** (model-free): if
`y − r = Σ_j (A d_e + B d_W + C d_w)` (exact midpoint identity), `|r|² ≤ θ₀²` (residual),
`|d_w|² = θ²` (sphere), `|d_e|, |d_W| ≤ θ₁` (clock-1 cube), `|A|, |B| ≤ L` entrywise (coupling),
Gershgorin for the symmetric part of `C` at `μ` (repulsion) and `θ₀ + 2 m² L θ₁ < μ θ`, then
`d_w · y > 0`. Used for the root boxes of `nlem:singleCrossing` (Proposition 8 `nprop:alleq`). -/
theorem radial_core {m : ℕ} {y r dw de dW : Fin m → ℝ} {A B C : Fin m → Fin m → ℝ}
    {θ θ₁ θ₀ μ L : ℝ}
    (hmid : ∀ i, y i - r i = ∑ j, (A i j * de j + B i j * dW j + C i j * dw j))
    (hr : ∑ i, r i ^ 2 ≤ θ₀ ^ 2) (hθ : 0 < θ) (hθ₀ : 0 ≤ θ₀)
    (hdw : ∑ i, dw i ^ 2 = θ ^ 2) (he : ∀ i, |de i| ≤ θ₁) (hW : ∀ i, |dW i| ≤ θ₁)
    (hA : ∀ i j, |A i j| ≤ L) (hB : ∀ i j, |B i j| ≤ L)
    (hC : GershTest (fun i j => (C i j + C j i) / 2) μ)
    (hk : θ₀ + 2 * (m : ℝ) ^ 2 * L * θ₁ < μ * θ) :
    0 < ∑ i, dw i * y i := by
  have hdwi : ∀ i, |dw i| ≤ θ := fun i => by
    have hi : dw i ^ 2 ≤ ∑ j, dw j ^ 2 :=
      Finset.single_le_sum (f := fun j => dw j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (hdw ▸ hi) hθ.le
  have hy : ∀ i, dw i * y i = dw i * r i +
      (∑ j, (dw i * (A i j * de j) + dw i * (B i j * dW j)) + ∑ j, dw i * C i j * dw j) := by
    intro i
    have hyi : y i = r i + ∑ j, (A i j * de j + B i j * dW j + C i j * dw j) := by
      linarith [hmid i]
    rw [hyi, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun i _ => hy i, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- residual: Cauchy–Schwarz
  have h1 : -(θ * θ₀) ≤ ∑ i, dw i * r i := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ dw r
    rw [hdw] at hcs
    have hsq : (∑ i, dw i * r i) ^ 2 ≤ (θ * θ₀) ^ 2 := by
      calc (∑ i, dw i * r i) ^ 2 ≤ θ ^ 2 * ∑ i, r i ^ 2 := hcs
        _ ≤ θ ^ 2 * θ₀ ^ 2 := mul_le_mul_of_nonneg_left hr (sq_nonneg θ)
        _ = (θ * θ₀) ^ 2 := by ring
    exact (abs_le_of_sq_le_sq' hsq (mul_nonneg hθ.le hθ₀)).1
  -- coupling: entrywise
  have h2 : -(2 * (m : ℝ) ^ 2 * (θ * (L * θ₁))) ≤
      ∑ i, ∑ j, (dw i * (A i j * de j) + dw i * (B i j * dW j)) := by
    have hle : ∀ i j, -(2 * (θ * (L * θ₁))) ≤ dw i * (A i j * de j) + dw i * (B i j * dW j) :=
      fun i j => by
        linarith [triple_lb (hdwi i) (hA i j) (he j), triple_lb (hdwi i) (hB i j) (hW j)]
    calc -(2 * (m : ℝ) ^ 2 * (θ * (L * θ₁))) =
        ∑ _i : Fin m, ∑ _j : Fin m, -(2 * (θ * (L * θ₁))) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hle i j
  -- the `w` block: Gershgorin on the symmetric part
  have h3 : μ * θ ^ 2 ≤ ∑ i, ∑ j, dw i * C i j * dw j := by
    have hq := N7bT.quadLB_of_gersh (M := fun i j => (C i j + C j i) / 2)
      (fun i j => by ring) hC dw
    rw [hdw, quadForm_symm] at hq
    exact hq
  have hk' := mul_lt_mul_of_pos_left hk hθ
  nlinarith

/-! ## 2. The symmetric system (P3-S) -/

/-- **On the branch, `hwS` is `F^p(e₂)` times the speed of the `w` face** (Problem 1
`prob:ODEsyme`): with `W₁ F^p(e₁) = F(e₁)` and `F^p(e₂) ≠ 0`. -/
theorem hwS_eq_speed {ρ₁ h P₁ π v : ℝ} {e₁ W₁ w zw' : Fin 2 → ℝ} (hh : h ≠ 0)
    (hW : ∀ i, W₁ i * FpS ρ₁ e₁ (v * P₁) = FS ρ₁ e₁ (v * P₁) i)
    (hF : FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) ≠ 0) (i : Fin 2) :
    hwS ρ₁ h P₁ π v e₁ W₁ w zw' i = FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) *
      (((P₁ + h * π) * (FS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i /
        FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π))) - P₁ * W₁ i) / h - zw' i) := by
  unfold hwS
  rw [← hW i]
  generalize FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) = F at hF ⊢
  generalize FS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i = G
  field_simp
  ring

/-- A halved offset stays in the half cube (`nlem:singleCrossing`). -/
theorem half_smul_le {m : ℕ} {x : Fin m → ℝ} {t : ℝ} (h : ∀ i, |x i| ≤ t) :
    ∀ i, |((1 / 2 : ℝ) • x) i| ≤ t / 2 := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith [h i]

/-- A sum of squares equal to `θ²` bounds every term (`nlem:singleCrossing`). -/
theorem abs_le_of_sum_sq_eq {m : ℕ} {x : Fin m → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∑ i, x i ^ 2 = θ ^ 2) (i : Fin m) : |x i| ≤ θ := by
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact abs_le_of_sq_le_sq (h ▸ hi) hθ

/-- **Symmetric case** (Problem 1 `prob:ODEsyme`, Proposition 2 `prop:uniqeq`): the
repulsion `hbd` of `ddAtZeroS` on the sphere of radius `θ` around `ZwS`, from the clock-1 cube
`C1CubeS`, the parameter boxes `BridgeS` and the `w`-face inequalities `PairIneqsS`. -/
theorem hbdS : HbdSStatement := by
  intro a b hmax Plo Phi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab _ hcube hbr hP ρ₁ hρ₁ ρ₂ hρ₂
    hlt v hv w hFp hsph
  have hρ₁0 : 0 < ρ₁ := ha.trans_le hρ₁.1
  obtain ⟨hθ, hθ₀, hk⟩ := hP.consts
  -- parameters
  set h := ρ₂ - ρ₁ with hhdef
  have hh : 0 < h := sub_pos.2 hlt
  have hadd : ρ₁ + h = ρ₂ := by rw [hhdef]; ring
  set P₁ := pStarS ρ₁ with hP₁def
  set π := (pStarS (ρ₁ + h) - pStarS ρ₁) / h with hπdef
  have hP₂ : P₁ + h * π = pStarS ρ₂ := by
    rw [hπdef, hadd]
    field_simp
    ring
  obtain ⟨hP1box, hπbox⟩ := hbr ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hπbox' : π ∈ Icc πlo πhi := by rw [hπdef, hadd]; exact hπbox
  have hhbox : h ∈ Ioc 0 hmax := ⟨hh, by linarith [hρ₁.1, hρ₂.2]⟩
  have hvbox : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have hP0 : 0 < P₁ := pStarS_pos hρ₁0
  have hq : v * P₁ ∈ Ico 0 P₁ := ⟨mul_nonneg hv.1 hP0.le, by nlinarith [hv.2]⟩
  -- the clock-1 state and the centres
  set e₁ := stS ρ₁ (v * P₁) with he₁
  set W₁ := slS ρ₁ (v * P₁) with hW₁
  set Ze := ZeS c ρ₁ P₁ v with hZe
  set ZW := ZWS c ρ₁ P₁ v with hZW
  set Zw := ZwQS c ρ₁ h P₁ π v with hZw
  set zw' := ZwQS' c ρ₁ h P₁ π v with hzw'
  have hcub := hcube ρ₁ hρ₁ (v * P₁) hq
  have hde : ∀ i, |(e₁ - Ze) i| ≤ θ₁ := by
    intro i
    fin_cases i
    · simpa [he₁, hZe, stS, ZeS] using hcub 0
    · simpa [he₁, hZe, stS, ZeS] using hcub 1
  have hdW : ∀ i, |(W₁ - ZW) i| ≤ θ₁ := by
    intro i
    fin_cases i
    · simpa [hW₁, hZW, slS, ZWS] using hcub 2
    · simpa [hW₁, hZW, slS, ZWS] using hcub 3
  have hdw2 : ∑ i, (w - Zw) i ^ 2 = θ ^ 2 := hsph
  have hdw : ∀ i, |(w - Zw) i| ≤ θ := abs_le_of_sum_sq_eq hθ.le hdw2
  -- the exact midpoint identity between the centre and the actual point
  have hmid := hP.midpoint ρ₁ h P₁ π v Ze ZW Zw zw' (e₁ - Ze) (W₁ - ZW) (w - Zw) hh.ne'
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at hmid
  have hcpl := hP.coupling ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox ((1 / 2 : ℝ) • (e₁ - Ze))
    ((1 / 2 : ℝ) • (W₁ - ZW)) ((1 / 2 : ℝ) • (w - Zw)) (half_smul_le hde) (half_smul_le hdW)
    (half_smul_le hdw)
  have hrep := hP.repulsion ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox ((1 / 2 : ℝ) • (e₁ - Ze))
    ((1 / 2 : ℝ) • (W₁ - ZW)) ((1 / 2 : ℝ) • (w - Zw)) (half_smul_le hde) (half_smul_le hdW)
    (half_smul_le hdw)
  have hres := hP.residual ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox
  have hk2 : θ₀ + 2 * ((2 : ℕ) : ℝ) ^ 2 * L * θ₁ < μ * θ := by norm_num; linarith
  have hsum := radial_core hmid hres hθ hθ₀ hdw2 hde hdW (fun i j => (hcpl i j).1)
    (fun i j => (hcpl i j).2) hrep hk2
  -- on the branch: `hwS = F^p(e₂) · speed`
  have hF1 : 0 < FpS ρ₁ e₁ (v * P₁) := FpS_pos hρ₁0 _ hq
  have hW : ∀ i, W₁ i * FpS ρ₁ e₁ (v * P₁) = FS ρ₁ e₁ (v * P₁) i := fun i => by
    rw [hW₁, slS_eq, div_mul_cancel₀ _ hF1.ne']
  have hF2 : 0 < FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) := by rw [hadd, hP₂]; exact hFp
  have hid : ∀ i, (w - Zw) i * hwS ρ₁ h P₁ π v e₁ W₁ w zw' i =
      FpS ρ₂ (e₁ + h • w) (v * pStarS ρ₂) * ((w - Zw) i *
        ((pStarS ρ₂ * (FS ρ₂ (e₁ + h • w) (v * pStarS ρ₂) i / FpS ρ₂ (e₁ + h • w) (v * pStarS ρ₂)) -
          P₁ * W₁ i) / h - zw' i)) := by
    intro i
    rw [hwS_eq_speed hh.ne' hW hF2.ne' i, hadd, hP₂]
    ring
  rw [Finset.sum_congr rfl fun i _ => hid i, ← Finset.mul_sum] at hsum
  exact (mul_pos_iff_of_pos_left hFp).1 hsum

/-! ## 3. The asymmetric system (P3-A) -/

/-- **On the branch, `hwA` is `F^p(e₂)` times the speed of the `w` face** (as `hwS_eq_speed`;
Problem S1 `prob:ODE1pe`). -/
theorem hwA_eq_speed {ρ₁ h P₁ π v : ℝ} {e₁ W₁ w zw' : Fin 3 → ℝ} (hh : h ≠ 0)
    (hW : ∀ i, W₁ i * FpA ρ₁ e₁ (v * P₁) = FA ρ₁ e₁ (v * P₁) i)
    (hF : FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) ≠ 0) (i : Fin 3) :
    hwA ρ₁ h P₁ π v e₁ W₁ w zw' i = FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) *
      (((P₁ + h * π) * (FA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i /
        FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π))) - P₁ * W₁ i) / h - zw' i) := by
  unfold hwA
  rw [← hW i]
  generalize FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) = F at hF ⊢
  generalize FA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i = G
  field_simp
  ring

/-- **Asymmetric case** (Problem S1 `prob:ODE1pe`, Proposition 4 `prop:uniqeq1p`): the
repulsion `hbd` of `ddAtZeroA`, as `hbdS` (constant `18 = 2 · 3²`). -/
theorem hbdA : HbdAStatement := by
  intro a b hmax Plo Phi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab _ hcube hbr hP ρ₁ hρ₁ ρ₂ hρ₂
    hlt v hv w hFp hsph
  have hρ₁0 : 0 < ρ₁ := ha.trans_le hρ₁.1
  obtain ⟨hθ, hθ₀, hk⟩ := hP.consts
  set h := ρ₂ - ρ₁ with hhdef
  have hh : 0 < h := sub_pos.2 hlt
  have hadd : ρ₁ + h = ρ₂ := by rw [hhdef]; ring
  set P₁ := pStarA ρ₁ with hP₁def
  set π := (pStarA (ρ₁ + h) - pStarA ρ₁) / h with hπdef
  have hP₂ : P₁ + h * π = pStarA ρ₂ := by
    rw [hπdef, hadd]
    field_simp
    ring
  obtain ⟨hP1box, hπbox⟩ := hbr ρ₁ hρ₁ ρ₂ hρ₂ hlt
  have hπbox' : π ∈ Icc πlo πhi := by rw [hπdef, hadd]; exact hπbox
  have hhbox : h ∈ Ioc 0 hmax := ⟨hh, by linarith [hρ₁.1, hρ₂.2]⟩
  have hvbox : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  have hP0 : 0 < P₁ := pStarA_pos hρ₁0
  have hq : v * P₁ ∈ Ico 0 P₁ := ⟨mul_nonneg hv.1 hP0.le, by nlinarith [hv.2]⟩
  set e₁ := stA ρ₁ (v * P₁) with he₁
  set W₁ := slA ρ₁ (v * P₁) with hW₁
  set Ze := ZeA c ρ₁ P₁ v with hZe
  set ZW := ZWA c ρ₁ P₁ v with hZW
  set Zw := ZwQA c ρ₁ h P₁ π v with hZw
  set zw' := ZwQA' c ρ₁ h P₁ π v with hzw'
  have hcub := hcube ρ₁ hρ₁ (v * P₁) hq
  have hde : ∀ i, |(e₁ - Ze) i| ≤ θ₁ := by
    intro i
    fin_cases i
    · simpa [he₁, hZe, stA, ZeA] using hcub 0
    · simpa [he₁, hZe, stA, ZeA] using hcub 1
    · simpa [he₁, hZe, stA, ZeA] using hcub 2
  have hdW : ∀ i, |(W₁ - ZW) i| ≤ θ₁ := by
    intro i
    fin_cases i
    · simpa [hW₁, hZW, slA, ZWA] using hcub 3
    · simpa [hW₁, hZW, slA, ZWA] using hcub 4
    · simpa [hW₁, hZW, slA, ZWA] using hcub 5
  have hdw2 : ∑ i, (w - Zw) i ^ 2 = θ ^ 2 := hsph
  have hdw : ∀ i, |(w - Zw) i| ≤ θ := abs_le_of_sum_sq_eq hθ.le hdw2
  have hmid := hP.midpoint ρ₁ h P₁ π v Ze ZW Zw zw' (e₁ - Ze) (W₁ - ZW) (w - Zw) hh.ne'
  rw [add_sub_cancel, add_sub_cancel, add_sub_cancel] at hmid
  have hcpl := hP.coupling ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox ((1 / 2 : ℝ) • (e₁ - Ze))
    ((1 / 2 : ℝ) • (W₁ - ZW)) ((1 / 2 : ℝ) • (w - Zw)) (half_smul_le hde) (half_smul_le hdW)
    (half_smul_le hdw)
  have hrep := hP.repulsion ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox ((1 / 2 : ℝ) • (e₁ - Ze))
    ((1 / 2 : ℝ) • (W₁ - ZW)) ((1 / 2 : ℝ) • (w - Zw)) (half_smul_le hde) (half_smul_le hdW)
    (half_smul_le hdw)
  have hres := hP.residual ρ₁ hρ₁ h hhbox P₁ hP1box π hπbox' v hvbox
  have hk2 : θ₀ + 2 * ((3 : ℕ) : ℝ) ^ 2 * L * θ₁ < μ * θ := by norm_num; linarith
  have hsum := radial_core hmid hres hθ hθ₀ hdw2 hde hdW (fun i j => (hcpl i j).1)
    (fun i j => (hcpl i j).2) hrep hk2
  have hF1 : 0 < FpA ρ₁ e₁ (v * P₁) := FpA_pos hρ₁0 _ hq
  have hW : ∀ i, W₁ i * FpA ρ₁ e₁ (v * P₁) = FA ρ₁ e₁ (v * P₁) i := fun i => by
    rw [hW₁, slA_eq, div_mul_cancel₀ _ hF1.ne']
  have hF2 : 0 < FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) := by rw [hadd, hP₂]; exact hFp
  have hid : ∀ i, (w - Zw) i * hwA ρ₁ h P₁ π v e₁ W₁ w zw' i =
      FpA ρ₂ (e₁ + h • w) (v * pStarA ρ₂) * ((w - Zw) i *
        ((pStarA ρ₂ * (FA ρ₂ (e₁ + h • w) (v * pStarA ρ₂) i / FpA ρ₂ (e₁ + h • w) (v * pStarA ρ₂)) -
          P₁ * W₁ i) / h - zw' i)) := by
    intro i
    rw [hwA_eq_speed hh.ne' hW hF2.ne' i, hadd, hP₂]
    ring
  rw [Finset.sum_congr rfl fun i _ => hid i, ← Finset.mul_sum] at hsum
  exact (mul_pos_iff_of_pos_left hFp).1 hsum

end

end RevealingRR.RootBox
