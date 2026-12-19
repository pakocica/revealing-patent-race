import RevealingRR.N7bCross

/-!
# N7(b), analytic part VI: the barrier strip through `p*_{BA}` (`StripData3`)

For `ρ ≳ 0.9` the junction `p̄` lies above `p*_{BA}`, so the last mixing phase of a path crosses
the critical belief `p*_{BA}` of the asymmetric system, where Lean's slopes `F/F^p` are `0/0`. This
file supplies the true slope there and the strip argument through it:
* `tangent_both`, `aStar`, `tslopeA`: the branch is `C¹` through `p*_{BA}` (stable-manifold
  tangency from both sides), with slope `tslopeA` (`= slopeA` off `p*_{BA}`, the eigenvector
  ratio `μ₀/μ₃` at `p*_{BA}`); `hasDerivAt_E1A_true`.
* true-slope versions `VBarT`, `GMT`, `slackMT`, `QdT`, `ZqT`, `dsdvT` (equal to Lean's off
  `p*_{BA}`), and the path lemmas `delta_derivT`, `G_eq_GMT`, `restartT`.
* `StripData3` / `StripCert3` and `no_rand_of_strip3`.
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-! ## Tangency from both sides and the true slope at `p*_{BA}` -/

/-- **Tangency at `p*_{BA}` from both sides**: along the lower and the H0 upper branch,
`F_i/F^p → μᵢ/μ_p` as `p → p*_{BA}`, for one stable eigenvector `μ` of `J_A`. -/
theorem tangent_both {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) :
    ∃ (μ : Fin 4 → ℝ) (l : ℝ), l < 0 ∧ μ 3 ≠ 0 ∧
      (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
        l • μ ∧ ∀ i : Fin 4, Tendsto (fun q => Asymmetric.field ρ (xA ρ q) i /
          Asymmetric.field ρ (xA ρ q) 3) (𝓝[≠] pStarA ρ) (𝓝 (μ i / μ 3)) := by
  have hc := critA_spec hρ
  obtain ⟨C⟩ := Asymmetric.asymSM_of_statement hSM hρ hc
  set xs := ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] with hxs
  -- a solution converging to `xs` with `p ≠ p*_{BA}` gives the ratio limits along it
  have hgen : ∀ y : ℝ → Fin 4 → ℝ, Asymmetric.IsSolFrom ρ y 0 → Tendsto y atTop (𝓝 xs) →
      (∀ t, 0 ≤ t → y t 3 ≠ pStarA ρ) → ∀ i : Fin 4, Tendsto (fun t =>
        Asymmetric.field ρ (y t) i / Asymmetric.field ρ (y t) 3) atTop (𝓝 (C.μ i / C.μ 3)) := by
    intro y hy hlim hne i
    have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (Asymmetric.field ρ (y t)) (Ici 0) t := by
      intro t ht
      rcases ht.lt_or_eq with h | h
      · exact (hy.hasDerivAt h).hasDerivWithinAt
      · subst h; exact hy.deriv 0 le_rfl
    have hon := C.eventually_onCurve hy' hlim
    have hbne : ∀ᶠ t in atTop, C.ℓ (y t - xs) ≠ 0 := by
      filter_upwards [hon, eventually_ge_atTop 0] with t ht ht0 hb
      have h1 : y t = xs := by rw [ht.2, hb, C.hγ0]
      have h2 := congrFun h1 3
      simp only [hxs, Matrix.cons_val] at h2
      exact hne t ht0 (by rw [h2]; rfl)
    have hbl : Tendsto (fun t => C.ℓ (y t - xs)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨C.tendsto_coord hlim, hbne⟩
    refine ((C.tendsto_field_ratio_curve i 3 C.hμ3).comp hbl).congr' ?_
    filter_upwards [hon] with t ht
    simp only [Function.comp]
    rw [← ht.2]
  refine ⟨C.μ, C.lam, C.hlam, C.hμ3, by simpa [hxs] using C.heig, fun i => ?_⟩
  rw [← nhdsLT_sup_nhdsGT]
  refine Tendsto.sup ?_ ?_
  · -- the lower branch
    obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
    have h2 := hgen (solA ρ 0) hx.sol (Asymmetric.lem_convSS1p hρ hc hx).1
      (fun t ht => (hP.lt_lim ht).ne) i
    exact hP.tendsto_left_of_comp h2 fun t ht => by
      simp only [xA_path hSM hρ hx ht (hP.lt_lim ht).ne]
  · -- the H0 upper branch, in the variable `−p`
    set ph := (pStarS ρ + 1) / 2 with hph
    have hS1 := pStarS_lt_one hρ
    have hAph : pStarA ρ < ph := by
      have := pStarA_lt_pStarS hρ; rw [hph]; linarith
    have hph1 : ph < 1 := by rw [hph]; linarith
    have hy := solA_spec hSM hρ (by linarith [pStarA_pos hρ]) hph1 hAph.ne'
    set y := solA ρ ph
    obtain ⟨hlimy, -, hdec⟩ := Asymmetric.lem_convSS1p hρ hc hy
    have hPy : Symmetric.IncPath (fun t => -(y t 3)) (-ph) (-pStarA ρ) := by
      refine ⟨(hy.sol.coord_cont 3).neg, fun a ha b hb hab => neg_lt_neg (hdec hAph ha hb hab),
        ?_, ?_⟩
      · rw [hy.init]
      · simpa [pStarA] using ((tendsto_pi_nhds.1 hlimy) 3).neg
    have hgt : ∀ t, 0 ≤ t → pStarA ρ < y t 3 := fun t ht => by
      have h : -(y t 3) < -pStarA ρ := hPy.lt_lim ht
      linarith
    have h2 := hgen y hy.sol hlimy (fun t ht => (hgt t ht).ne') i
    have h3 := hPy.tendsto_left_of_comp
      (F := fun z => Asymmetric.field ρ (xA ρ (-z)) i / Asymmetric.field ρ (xA ρ (-z)) 3) h2
      fun t ht => by simp only [neg_neg, xA_path hSM hρ hy ht (hgt t ht).ne']
    have hneg : Tendsto (fun z : ℝ => -z) (𝓝[>] pStarA ρ) (𝓝[<] (-pStarA ρ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds,
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using mem_Iio.2 (neg_lt_neg (mem_Ioi.1 hz))
    simpa [Function.comp_def] using h3.comp hneg

/-- The true slope of `E^{1,A}_A` at `p*_{BA}`: the limit of `F^{1,A}/F^p` (`= μ₀/μ₃`,
`slopeA_tendsto`). -/
def aStar (ρ : ℝ) : ℝ := limUnder (𝓝[≠] pStarA ρ) (slopeA ρ)

/-- **The true slope of `E^{1,A}_A`**: `slopeA = F^{1,A}/F^p` off `p*_{BA}`, `aStar` at
`p*_{BA}`. -/
def tslopeA (ρ q : ℝ) : ℝ := if q = pStarA ρ then aStar ρ else slopeA ρ q

section True

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

theorem slopeA_tendsto : ∃ (μ : Fin 4 → ℝ) (l : ℝ), l < 0 ∧ μ 3 ≠ 0 ∧
    (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
      l • μ ∧ Tendsto (slopeA ρ) (𝓝[≠] pStarA ρ) (𝓝 (μ 0 / μ 3)) ∧ aStar ρ = μ 0 / μ 3 := by
  obtain ⟨μ, l, hl, hμ3, heig, htan⟩ := tangent_both hSM hρ
  have hT : Tendsto (slopeA ρ) (𝓝[≠] pStarA ρ) (𝓝 (μ 0 / μ 3)) := by
    refine (htan 0).congr' ?_
    have hP0 := pStarA_pos hρ
    have hP1 := pStarA_lt_one hρ
    filter_upwards [inter_mem_nhdsWithin {pStarA ρ}ᶜ (Ioo_mem_nhds hP0 hP1)] with q hq
    rw [field_xA hSM hρ hq.2.1.le hq.2.2]
    simp [slopeA, F1Aq, Fpq]
  exact ⟨μ, l, hl, hμ3, heig, hT, hT.limUnder_eq⟩

theorem tslopeA_contAt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : ContinuousAt (tslopeA ρ) q := by
  by_cases hq : q = pStarA ρ
  · subst hq
    obtain ⟨μ, -, -, -, -, hT, ha⟩ := slopeA_tendsto hSM hρ
    refine continuousWithinAt_compl_self.1 ?_
    unfold ContinuousWithinAt
    rw [show tslopeA ρ (pStarA ρ) = μ 0 / μ 3 by simp [tslopeA, ha]]
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [tslopeA, show y ≠ pStarA ρ from hy]
  · have hR : RegPt ρ q := ⟨hq0.le, hq1, hq⟩
    have hc : ContinuousAt (slopeA ρ) q :=
      ((hasDeriv_slopeA hSM hρ hR).hasDerivAt (Ici_mem_nhds hq0)).continuousAt
    refine hc.congr ?_
    filter_upwards [eventually_ne_nhds hq] with y hy
    simp [tslopeA, hy]

/-- **`E^{1,A}_A` is `C¹` on `(0, 1)`, with derivative `tslopeA`** (through `p*_{BA}`: one-sided
derivative extension, `hasDerivWithinAt_Ici_of_tendsto_deriv`, and tangency). -/
theorem hasDerivAt_E1A_true {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (E1A ρ) (tslopeA ρ q) q := by
  have hreg : ∀ y, 0 < y → y < 1 → y ≠ pStarA ρ → HasDerivAt (E1A ρ) (slopeA ρ y) y :=
    fun y h0 h1 hne => (hasDeriv_E1A hSM hρ ⟨h0.le, h1, hne⟩).hasDerivAt (Ici_mem_nhds h0)
  by_cases hq : q = pStarA ρ
  · subst hq
    obtain ⟨μ, -, -, -, -, hT, ha⟩ := slopeA_tendsto hSM hρ
    have hval : tslopeA ρ (pStarA ρ) = μ 0 / μ 3 := by simp [tslopeA, ha]
    rw [hval]
    have hcA : ContinuousAt (E1A ρ) (pStarA ρ) :=
      (xA_coord_contOn hSM hρ 0 (by norm_num : (19 / 20 : ℝ) < 1)).continuousAt
        (Icc_mem_nhds hq0 ((pStarA_lt_pStarS hρ).trans (pStarS_lt_19_20 hρ)))
    have hderiv : ∀ y, 0 < y → y < 1 → y ≠ pStarA ρ → deriv (E1A ρ) y = slopeA ρ y :=
      fun y h0 h1 hne => (hreg y h0 h1 hne).deriv
    have hR : HasDerivWithinAt (E1A ρ) (μ 0 / μ 3) (Ici (pStarA ρ)) (pStarA ρ) := by
      refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo (pStarA ρ) 1)
        (fun y hy =>
          (hreg y (hq0.trans hy.1) hy.2 hy.1.ne').differentiableAt.differentiableWithinAt)
        hcA.continuousWithinAt (Ioo_mem_nhdsGT hq1) ?_
      refine (hT.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hq1] with y hy
      exact (hderiv y (hq0.trans hy.1) hy.2 hy.1.ne').symm
    have hL : HasDerivWithinAt (E1A ρ) (μ 0 / μ 3) (Iic (pStarA ρ)) (pStarA ρ) := by
      refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 (pStarA ρ))
        (fun y hy =>
          (hreg y hy.1 (hy.2.trans hq1) hy.2.ne).differentiableAt.differentiableWithinAt)
        hcA.continuousWithinAt (Ioo_mem_nhdsLT hq0) ?_
      refine (hT.mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hq0] with y hy
      exact (hderiv y hy.1 (hy.2.trans hq1) hy.2.ne).symm
    have := hR.union hL
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at this
  · rw [show tslopeA ρ q = slopeA ρ q by simp [tslopeA, hq]]
    exact hreg q hq0 hq1 hq

end True

/-! ## True-slope quantities -/

def VBarT (ρ q : ℝ) : ℝ := V1A ρ q - (1 - q) * tslopeA ρ q
def GMT (ρ q v0 : ℝ) : ℝ :=
  thetaMix 1 ρ q (e0M ρ q v0) (E1A ρ q) (V1A ρ q) (VBarT ρ q) (V1B ρ q)
def slackMT (ρ q v0 : ℝ) : ℝ := e0M ρ q v0 - q * E1A ρ q - GMT ρ q v0
def QdT (ρ q v0 v1 : ℝ) : ℝ := -((1 - v1) ^ 2 / 2 - (ρ + q * (1 - v1)) * v1) +
  tslopeA ρ q * ((1 - q) * ((v1 - v0) - q * (1 - v1)))
def κdT (ρ q v1 : ℝ) : ℝ := V1B ρ q - v1 + (1 - q) * tslopeA ρ q
def ZqT (ρ q : ℝ) : ℝ := (1 - q) * tslopeA ρ q - (E1B ρ q - E1A ρ q)
def dsdvT (ρ q : ℝ) : ℝ := (E1B ρ q - E1A ρ q) / ZqT ρ q

theorem tslopeA_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : tslopeA ρ q = slopeA ρ q := by
  simp [tslopeA, hq]

theorem GMT_eq {ρ q v : ℝ} (hq : q ≠ pStarA ρ) : GMT ρ q v = GM ρ q v := by
  simp only [GMT, GM, VBarT, VBar, tslopeA_eq hq]

theorem slackMT_eq {ρ q v : ℝ} (hq : q ≠ pStarA ρ) : slackMT ρ q v = slackM ρ q v := by
  simp only [slackMT, slackM, GMT_eq hq]

theorem ZqT_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : ZqT ρ q = Zq ρ q := by
  simp only [ZqT, Zq, tslopeA_eq hq]

theorem dsdvT_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : dsdvT ρ q = dsdv ρ q := by
  simp only [dsdvT, dsdv, ZqT_eq hq]

theorem ZqT_pos_iff {ρ q : ℝ} : 0 < ZqT ρ q ↔ VBarT ρ q < V1B ρ q := by
  simp only [ZqT, VBarT, V1A, V1B]; constructor <;> intro h <;> linarith

theorem Q_at_indiffT {ρ q v0 : ℝ} (hN4 : VBarT ρ q < V1B ρ q) :
    QdT ρ q v0 (V1A ρ q) = GMT ρ q v0 * (V1B ρ q - VBarT ρ q) := by
  have hd : VBarT ρ q - V1B ρ q ≠ 0 := (sub_neg.2 hN4).ne
  simp only [QdT, GMT, thetaMix, e0M]
  rw [show V1B ρ q - VBarT ρ q = -(VBarT ρ q - V1B ρ q) by ring, mul_neg, div_mul_cancel₀ _ hd]
  simp only [VBarT, V1A]; ring

/-- The identity for `G_M` with the true slope: `G_M = e⁰_c − p a − s (1 + 1/k)`. -/
theorem GMT_eq_cone {ρ q v : ℝ} (hZ : ZqT ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    GMT ρ q v = e0c ρ q - q * E1A ρ q - slackMT ρ q v * (1 + 1 / dsdvT ρ q) := by
  have hden : VBarT ρ q - V1B ρ q ≠ 0 := by
    have : VBarT ρ q - V1B ρ q = -ZqT ρ q := by simp only [VBarT, V1A, V1B, ZqT]; ring
    rw [this]; exact neg_ne_zero.2 hZ
  simp only [slackMT, GMT, thetaMix, e0M, dsdvT, e0c, e0cN]
  simp only [VBarT, V1A, V1B, ZqT] at hden hZ ⊢
  field_simp
  ring

/-! ## Path lemmas with the true slope -/

/-- If `f` is continuous on `[β, b]` and `f (β + δ) ≤ c` for small `δ > 0`, then `f β ≤ c`. -/
theorem le_of_right_values {f : ℝ → ℝ} {β b c : ℝ} (hβb : β < b)
    (hf : ContinuousWithinAt f (Icc β b) β) (h : ∀ y ∈ Ioo β b, f y ≤ c) : f β ≤ c := by
  have h1 : Tendsto f (𝓝[>] β) (𝓝 (f β)) := hf.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT hβb)
  exact le_of_tendsto h1 (by filter_upwards [Ioo_mem_nhdsGT hβb] with y hy using h y hy)

/-- **Monotonicity with an exceptional level set.** `f` is continuous on `[a, b]`, has a
non-negative right derivative wherever the continuous `p` is `≠ P`, and does not decrease
between two dates where `p = P`. Then `f a ≤ f b`. -/
theorem mono_split {f f' p : ℝ → ℝ} {a b P : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hpc : ContinuousOn p (Icc a b))
    (hd : ∀ y ∈ Ico a b, p y ≠ P → HasDerivWithinAt f (f' y) (Ici y) y ∧ 0 ≤ f' y)
    (hmid : ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, y ≤ z → p y = P → p z = P → f y ≤ f z) :
    f a ≤ f b := by
  by_cases hE : ∃ y ∈ Icc a b, p y = P
  swap
  · push Not at hE
    have := ge_of_rderiv_ge (c := 0) hab hf
      (fun y hy => (hd y hy (hE y (Ico_subset_Icc_self hy))).1)
      fun y hy => (hd y hy (hE y (Ico_subset_Icc_self hy))).2
    linarith
  set E := Icc a b ∩ p ⁻¹' {P} with hEdef
  have hEcl : IsClosed E := hpc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hEne : E.Nonempty := hE
  have hEbdd : BddAbove E := ⟨b, fun y hy => hy.1.2⟩
  have hEbdd' : BddBelow E := ⟨a, fun y hy => hy.1.1⟩
  set α := sInf E
  set β := sSup E
  have hαE : α ∈ E := hEcl.csInf_mem hEne hEbdd'
  have hβE : β ∈ E := hEcl.csSup_mem hEne hEbdd
  have hαβ : α ≤ β := csInf_le_csSup hEne hEbdd' hEbdd
  -- `[a, α]`
  have h1 : f a ≤ f α := by
    have := ge_of_rderiv_ge (c := 0) hαE.1.1 (hf.mono (Icc_subset_Icc le_rfl hαE.1.2))
      (fun y hy => (hd y ⟨hy.1, hy.2.trans_le hαE.1.2⟩ fun h =>
        absurd (csInf_le hEbdd' ⟨⟨hy.1, hy.2.le.trans hαE.1.2⟩, h⟩) (not_le.2 hy.2)).1)
      fun y hy => (hd y ⟨hy.1, hy.2.trans_le hαE.1.2⟩ fun h =>
        absurd (csInf_le hEbdd' ⟨⟨hy.1, hy.2.le.trans hαE.1.2⟩, h⟩) (not_le.2 hy.2)).2
    linarith
  -- `[α, β]`
  have h2 : f α ≤ f β := hmid α hαE.1 β hβE.1 hαβ hαE.2 hβE.2
  -- `[β, b]`
  have h3 : f β ≤ f b := by
    rcases hβE.1.2.lt_or_eq with hlt | heq
    · refine le_of_right_values hlt (hf.mono (Icc_subset_Icc hβE.1.1 le_rfl) β ⟨le_rfl, hlt.le⟩)
        fun y hy => ?_
      have hya : a ≤ y := hβE.1.1.trans hy.1.le
      have hnot : ∀ z ∈ Icc y b, p z ≠ P := fun z hz h =>
        absurd (le_csSup hEbdd ⟨⟨hya.trans hz.1, hz.2⟩, h⟩) (not_le.2 (hy.1.trans_le hz.1))
      have := ge_of_rderiv_ge (c := 0) hy.2.le (hf.mono (Icc_subset_Icc hya le_rfl))
        (fun z hz => (hd z ⟨hya.trans hz.1, hz.2⟩ (hnot z (Ico_subset_Icc_self hz))).1)
        fun z hz => (hd z ⟨hya.trans hz.1, hz.2⟩ (hnot z (Ico_subset_Icc_self hz))).2
      linarith
    · rw [heq]
  linarith

section PathT

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
  (hP : IsEqPath ρ p E0 E1 G v0 v1)
include hSM hρ hP

theorem delta_derivT {t : ℝ} (ht : 0 ≤ t) (hq0 : 0 < p t) (hq1 : p t < 1) :
    HasDerivWithinAt (fun s => v1 s - V1A ρ (p s))
      (QdT ρ (p t) (v0 t) (v1 t) - G (p t) * κdT ρ (p t) (v1 t)) (Ici t) t := by
  have hE := hP.path
  have hB := hE.belief
  have hE1 : E1 (p t) = 1 - v1 t := by have := hE.foc1 t ht; linarith
  have hE0 : E0 (p t) = v1 t - v0 t := by have := hE.foc0 t ht; linarith
  have h1 := hE.v1_deriv t ht
  have h2 := ((hasDerivAt_E1A_true hSM hρ hq0 hq1).hasDerivWithinAt (s := Ici 0)).comp t
    (hB.deriv t (mem_Ici.2 ht)) (fun s hs => mem_Ici.2 (hB.nonneg s (mem_Ici.2 (ht.trans hs))))
  refine (h1.sub (h2.const_sub 1)).congr_deriv ?_
  simp only [QdT, κdT, drift, hE1, hE0]
  ring

theorem G_eq_GMT {y z : ℝ} (hy : 0 ≤ y) (hq0 : 0 < p y) (hq1 : p y < 1)
    (hN4 : VBarT ρ (p y) < V1B ρ (p y)) (hyz : y < z)
    (hz : ∀ x ∈ Icc y z, v1 x - V1A ρ (p x) = 0) : G (p y) = GMT ρ (p y) (v0 y) := by
  have h0 : HasDerivWithinAt (fun s => v1 s - V1A ρ (p s)) 0 (Ici y) y :=
    (hasDerivWithinAt_const y _ (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhdsGE hyz] with x hx using hz x hx) (hz y ⟨le_rfl, hyz.le⟩)
  have heq := (uniqueDiffWithinAt_Ici y).eq_deriv _ (delta_derivT hSM hρ hP hy hq0 hq1) h0
  have hv1 : v1 y = V1A ρ (p y) := by linarith [hz y ⟨le_rfl, hyz.le⟩]
  have hQ' : QdT ρ (p y) (v0 y) (v1 y) = GMT ρ (p y) (v0 y) * (V1B ρ (p y) - VBarT ρ (p y)) := by
    rw [hv1]; exact Q_at_indiffT hN4
  have hκ : κdT ρ (p y) (v1 y) = V1B ρ (p y) - VBarT ρ (p y) := by
    simp only [κdT, VBarT, hv1]; ring
  rw [hQ', hκ] at heq
  exact mul_right_cancel₀ (sub_pos.2 hN4).ne' (by linarith)

theorem restartT {a t₁ : ℝ} (ha : 0 ≤ a) (hat : a < t₁)
    (hqA : ∀ x ∈ Icc a t₁, 0 < p x ∧ p x < 1)
    (hΔ : v1 t₁ - V1A ρ (p t₁) = 0) (hQ : 0 < QdT ρ (p t₁) (v0 t₁) (v1 t₁)) :
    ∃ ε > 0, ε ≤ t₁ - a ∧ ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
  have hE := hP.path
  have hB := hE.belief
  have hsub : Icc a t₁ ⊆ Ici 0 := fun s hs => mem_Ici.2 (ha.trans hs.1)
  have cp : ContinuousOn p (Icc a t₁) := hB.cont.mono hsub
  have cv0 : ContinuousOn v0 (Icc a t₁) := hP.v0_cont.mono hsub
  have cv1 : ContinuousOn v1 (Icc a t₁) := hE.v1_cont.mono hsub
  have cA : ContinuousOn (fun t => E1A ρ (p t)) (Icc a t₁) := fun t ht =>
    (hasDerivAt_E1A_true hSM hρ (hqA t ht).1 (hqA t ht).2).continuousAt.comp_continuousWithinAt
      (cp t ht)
  have cS : ContinuousOn (fun t => tslopeA ρ (p t)) (Icc a t₁) := fun t ht =>
    (tslopeA_contAt hSM hρ (hqA t ht).1 (hqA t ht).2).comp_continuousWithinAt (cp t ht)
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc a t₁) :=
    cv1.sub (continuousOn_const.sub cA)
  have cQ : ContinuousOn (fun t => QdT ρ (p t) (v0 t) (v1 t)) (Icc a t₁) :=
    (((continuousOn_const.sub cv1).pow 2).div_const 2 |>.sub
      ((continuousOn_const.add (cp.mul (continuousOn_const.sub cv1))).mul cv1)).neg.add
      (cS.mul ((continuousOn_const.sub cp).mul ((cv1.sub cv0).sub
        (cp.mul (continuousOn_const.sub cv1)))))
  have ht₁m : t₁ ∈ Icc a t₁ := ⟨hat.le, le_rfl⟩
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((cQ t₁ ht₁m).eventually (lt_mem_nhds hQ)))
  set ε := min (δ / 2) (t₁ - a) with hε_def
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεt : ε ≤ t₁ - a := min_le_right _ _
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hI : ∀ x ∈ Icc (t₁ - ε) t₁, x ∈ Icc a t₁ := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hQI : ∀ x ∈ Icc (t₁ - ε) t₁, 0 < QdT ρ (p x) (v0 x) (v1 x) := fun x hx => hδQ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])
    (hI x hx)
  refine ⟨ε, hε, hεt, fun x hx => ?_⟩
  by_contra hne
  have hx0 := hI x hx
  have hx00 : 0 ≤ x := ha.trans hx0.1
  have hpos : 0 < v1 x - V1A ρ (p x) :=
    lt_of_le_of_ne (by linarith [hE.option x hx00]) (Ne.symm hne)
  have hxt : x < t₁ := lt_of_le_of_ne hx.2 fun h => hne (h ▸ hΔ)
  have hb := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun s => -(v1 s - V1A ρ (p s)))
    (f' := fun s => -(QdT ρ (p s) (v0 s) (v1 s) - G (p s) * κdT ρ (p s) (v1 s)))
    (a := x) (b := t₁) (B := fun _ => -((v1 x - V1A ρ (p x)) / 2)) (B' := fun _ => 0)
    (cΔ.neg.mono (Icc_subset_Icc hx0.1 le_rfl))
    (fun s hs => (delta_derivT hSM hρ hP (hx00.trans hs.1)
      (hqA s ⟨hx0.1.trans hs.1, hs.2.le⟩).1 (hqA s ⟨hx0.1.trans hs.1, hs.2.le⟩).2).neg)
    (by linarith) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs hfs => by
      have hs0 : 0 ≤ s := hx00.trans hs.1
      have hG0 : G (p s) = 0 := by
        rcases (hE.G_nonneg s hs0).lt_or_eq with h | h
        · have := hE.indiff s hs0 h; linarith
        · exact h.symm
      rw [hG0, zero_mul, sub_zero]
      linarith [hQI s ⟨hx.1.trans hs.1, hs.2.le⟩]) ⟨hxt.le, le_rfl⟩
  linarith [hΔ]

end PathT

/-! ## The strip through `p*_{BA}` -/

/-- **`G_M(p̄) > 0` from `D′(p̄) < 0`, true slope** (`N7_J1_pos_iff` with `dA = tslopeA`): at a zero
`p̄ ∈ (0, p*_S)` of `D`, also at `p̄ = p*_{BA}`. -/
theorem GM_junction_posT {ρ pb : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hpb0 : 0 < pb) (hpbS : pb < pStarS ρ) (hD : D ρ pb = 0) (hN4 : VBarT ρ pb < V1B ρ pb)
    (hDd : slopeS ρ pb - tslopeA ρ pb < 0) : 0 < GMT ρ pb (V0S ρ pb) := by
  obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  have hSol := solS_spec hSM hρ ⟨hpb0.le, hpbS⟩
  obtain ⟨-, -, -, -, -, -, hsig⟩ :=
    Symmetric.prop_eincdec hSM hρ hc he1s hps0.le hps1 hpb0.le hpbS hSol
  obtain ⟨hσ, -, -⟩ := hsig 0 le_rfl
  have hE1S : E1S ρ pb = (solS ρ pb).1 0 := by simp [E1S, hpbS.ne]
  have hE0S : E0S ρ pb = (solS ρ pb).2.1 0 := by simp [E0S, hpbS.ne]
  have hpb00 : (solS ρ pb).2.2 0 = pb := hSol.init
  rw [hpb00, ← hE1S, ← hE0S] at hσ
  have hEA : E1A ρ pb = E1S ρ pb := by
    have := hD; simp only [D, V1A, V1S] at this; linarith
  set e := E1S ρ pb
  set e0 := E0S ρ pb
  have hS : slopeS ρ pb * Symmetric.Fp ρ e e0 pb = Symmetric.F1 ρ e e0 pb := by
    simp only [slopeS]; exact div_mul_cancel₀ _ hσ.ne'
  have hN4pb : (1 - e) - (1 - pb) * tslopeA ρ pb < 1 - E1B ρ pb := by
    simp only [VBarT, V1A, V1B] at hN4; rw [hEA] at hN4; linarith
  have hGeq : GMT ρ pb (V0S ρ pb) = thetaMix 1 ρ pb e0 e (1 - e)
      ((1 - e) - (1 - pb) * tslopeA ρ pb) (1 - E1B ρ pb) := by
    simp only [GMT, e0M, V1A, V0S, VBarT, V1B, hEA]; congr 1; ring
  rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
  exact hDd

/-- **The barrier-strip data, version 3**: as `StripData`, for a junction `p̄` on either side of
`p*_{BA}`, with
* the curve part `[p_e, p̄]` (the backward integration, or `p_e = p̄`), not containing `p*_{BA}`
  when `p_e < p̄`
  (`curve_reg`); the slack and `G_M` on it with the true slope (`slackMT`, `GMT`), so that
  `p_e = p̄ = p*_{BA}` is allowed;
* `N4` (`Z > 0`) on `[p_lo, p̄]` with the true slope (`ZqT`; `μ₀/μ₃` at `p*_{BA}`);
* `level` and `rate` (which involve `a″`) only at `q ≠ p*_{BA}`, `p_c2 ≠ p*_{BA}`, and the
  **band**: `ds/dt > 0` for `S ∈ [σ − η, σ]` at every `q ∈ [p_lo, p_e]`, `0 < |q − p*_{BA}| ≤ η`;
* `GM_strip` in the form of `gm_at_slack`, `e⁰_c − q a − S (1 + 1/k) > 0`, with the true `k`
  (`dsdvT`) at every `q ∈ [p_lo, p_e]`. -/
structure StripData3 (ρ pb pe sig plo pc2 κ η : ℝ) (V0M : ℝ → ℝ) : Prop where
  plo_pos : 0 < plo
  plo_lt : plo < pc2
  pc2_lt : pc2 < pe
  pe_le : pe ≤ pb
  κ_pos : 0 < κ
  κ_ge : sig ^ 2 ≤ 2 * κ * (pc2 - plo)
  η_pos : 0 < η
  curve_reg : pe < pb → pStarA ρ ∉ Icc pe pb
  pc2_ne : pc2 ≠ pStarA ρ
  term : V0M pb = V0S ρ pb
  deriv : ∀ q ∈ Icc pe pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc pe pb) q
  slack_pos : ∀ q ∈ Icc pe pb, 0 < slackMT ρ q (V0M q)
  slack_pe : slackMT ρ pe (V0M pe) < sig
  N4 : ∀ q ∈ Icc plo pb, 0 < ZqT ρ q
  level : ∀ q ∈ Icc plo pe, q ≠ pStarA ρ → 0 < sdotS ρ q sig
  band : ∀ q ∈ Icc plo pe, q ≠ pStarA ρ → |q - pStarA ρ| ≤ η →
    ∀ S ∈ Icc (sig - η) sig, 0 < sdotS ρ q S
  rate : ∀ q ∈ Icc plo pc2, q ≠ pStarA ρ → ∀ S ∈ Icc 0 sig, κ < sdotS ρ q S
  GM_curve : (∀ q ∈ Icc pe pb, 0 < GMT ρ q (V0M q)) ∨
    (pe = pb ∧ slopeS ρ pb - tslopeA ρ pb < 0)
  GM_strip : ∀ q ∈ Icc plo pe, ∀ S ∈ Icc 0 sig,
    0 < e0c ρ q - q * E1A ρ q - S * (1 + 1 / dsdvT ρ q)

/-- **N7(b) by the barrier strip, version 3**: `D(p*_S) ≠ 0` and every zero `p̄ ∈ [0, p*_S)` of `D`
has the data of `StripData3` (junctions on either side of `p*_{BA}`). -/
def StripCert3 (ρ : ℝ) : Prop :=
  D ρ (pStarS ρ) ≠ 0 ∧
    ∀ pb ∈ Ico 0 (pStarS ρ), D ρ pb = 0 →
      ∃ pe sig plo pc2 κ η : ℝ, ∃ V0M : ℝ → ℝ, StripData3 ρ pb pe sig plo pc2 κ η V0M

/-- **The barrier strip through `p*_{BA}` excludes randomizing equilibrium paths.** -/
theorem no_rand_of_strip3 {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (hS : StripCert3 ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  obtain ⟨hDS, hS⟩ := hS
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t) with hTdef
  set pb := p T with hpbdef
  obtain ⟨pe, sig, plo, pc2, κ, η, V0M, hd⟩ := hS pb ⟨hp0.le, hpTS⟩ hDT
  set PA := pStarA ρ with hPA
  have hE := hP.path
  have hB := hE.belief
  have hS19 := pStarS_lt_19_20 hρ
  have hpb19 : pb < 19 / 20 := hpTS.trans hS19
  have hpb1 : pb < 1 := by linarith
  have hploe : plo < pe := hd.plo_lt.trans hd.pc2_lt
  have hplob : plo ≤ pb := hploe.le.trans hd.pe_le
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hppos : ∀ t, 0 < t → 0 < p t := fun t ht => hB.pos_of_G_lt hP.notIR ht
  have hp00 : p 0 = 0 := hB.init
  have hba : ∀ q ∈ Icc 0 pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (xA_bounds hSM hρ hq.1 (hq.2.trans_lt hpb1)).1
  have hX : (19 / 20 : ℝ) < 1 := by norm_num
  have cE1A : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX
  have cE1B : ContinuousOn (E1B ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 1 hX
  have hmaps19 : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 (19 / 20) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans hpb19.le⟩
  -- `G_M > 0` on the curve `[p_e, p̄]` (true slope)
  have hGMc : ∀ q ∈ Icc pe pb, 0 < GMT ρ q (V0M q) := by
    rcases hd.GM_curve with h | ⟨hpe, hDd⟩
    · exact h
    · intro q hq
      have hq' : q = pb := le_antisymm hq.2 (hpe ▸ hq.1)
      rw [hq', hd.term]
      exact GM_junction_posT hSM hρ (hd.plo_pos.trans_le hplob) hpTS hDT
        (ZqT_pos_iff.1 (hd.N4 pb ⟨hplob, le_rfl⟩)) hDd
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) :=
    (hE.v1_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.sub (cE1A.comp cp hmaps19))
  have hΔT : v1 T - V1A ρ (p T) = 0 := by rw [hv1T]; ring
  -- `t₁`: the start of the last mixing phase
  set A := {t | t ∈ Icc 0 T ∧ ∀ x ∈ Icc t T, v1 x - V1A ρ (p x) = 0} with hAdef
  have hTA : T ∈ A :=
    ⟨⟨hTpos.le, le_rfl⟩, fun x hx => by rw [le_antisymm hx.2 hx.1]; exact hΔT⟩
  have hAne : A.Nonempty := ⟨T, hTA⟩
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set t₁ := sInf A with ht₁def
  have ht₁0 : 0 ≤ t₁ := le_csInf hAne fun x hx => hx.1.1
  have ht₁T : t₁ ≤ T := csInf_le hAbdd hTA
  have hgt1 : ∀ x ∈ Ioc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hAne hx.1
    exact ha.2 x ⟨hax.le, hx.2⟩
  have hΔ1 : ∀ x ∈ Icc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · exact hgt1 x ⟨h, hx.2⟩
    · rw [← h]
      rcases ht₁T.lt_or_eq with h' | h'
      · exact MixedPhase.eq_of_right_lim (f := fun s => v1 s - V1A ρ (p s)) h'
          ((cΔ t₁ ⟨ht₁0, ht₁T⟩).mono (Icc_subset_Icc ht₁0 le_rfl)) hgt1
      · rw [h']; exact hΔT
  have hv1eq : ∀ x ∈ Icc t₁ T, v1 x = V1A ρ (p x) := fun x hx => by linarith [hΔ1 x hx]
  have hnot : ∀ ε, 0 < ε → ε ≤ t₁ → ¬ ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
    intro ε hε hεt h
    have hmem : t₁ - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => by
      rcases le_or_gt x t₁ with h' | h'
      · exact h x ⟨hx.1, h'⟩
      · exact hΔ1 x ⟨h'.le, hx.2⟩⟩
    have := csInf_le hAbdd hmem
    linarith
  have hN4t : ∀ t ∈ Icc t₁ T, plo ≤ p t → VBarT ρ (p t) < V1B ρ (p t) := fun t ht h =>
    ZqT_pos_iff.1 (hd.N4 _ ⟨h, (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩).2⟩)
  have hQeq : ∀ t ∈ Icc t₁ T, VBarT ρ (p t) < V1B ρ (p t) →
      QdT ρ (p t) (v0 t) (v1 t) = GMT ρ (p t) (v0 t) * (V1B ρ (p t) - VBarT ρ (p t)) := by
    intro t ht hN4
    rw [hv1eq t ht]; exact Q_at_indiffT hN4
  have hreg01 : ∀ x, 0 < x → x ≤ T → 0 < p x ∧ p x < 1 := fun x hx hxT =>
    ⟨hppos x hx, (hmaps x ⟨hx.le, hxT⟩).2.trans_lt hpb1⟩
  -- a restart of the hazard at `t₁ > 0` needs `G_M ≤ 0` there (true slope)
  have hnoRestart : 0 < t₁ → plo ≤ p t₁ → GMT ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0 hpl
    by_contra h2
    push Not at h2
    have hN4 := hN4t t₁ ⟨le_rfl, ht₁T⟩ hpl
    have hQ : 0 < QdT ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hQeq t₁ ⟨le_rfl, ht₁T⟩ hN4]; exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restartT hSM hρ hP (a := t₁ / 2) (by positivity)
      (by linarith) (fun x hx => hreg01 x (by linarith [hx.1]) (hx.2.trans ht₁T))
      (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- the mixing phase is nondegenerate: `t₁ < T`
  have ht₁T' : t₁ < T := by
    refine lt_of_le_of_ne ht₁T fun h => ?_
    have hpbX : pb ∈ Icc pe pb := ⟨hd.pe_le, le_rfl⟩
    have hN4pb := hN4t T ⟨ht₁T, le_rfl⟩ hplob
    have hQT : 0 < QdT ρ (p T) (v0 T) (v1 T) := by
      rw [hQeq T ⟨ht₁T, le_rfl⟩ hN4pb]
      have : v0 T = V0M pb := by rw [hv0T, hd.term]
      rw [this]
      exact mul_pos (hGMc pb hpbX) (sub_pos.2 hN4pb)
    obtain ⟨ε, hε, hεT, hεΔ⟩ := restartT hSM hρ hP (a := T / 2) (by positivity) (by linarith)
      (fun x hx => hreg01 x (by linarith [hx.1]) hx.2) hΔT hQT
    have hmem : T - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => hεΔ x ⟨by linarith [hx.1],
      hx.2⟩⟩
    have := csInf_le hAbdd hmem
    linarith
  -- the mixing phase on `[t₁, T)` where `p ≥ p_lo`
  have hGMT : ∀ t ∈ Ico t₁ T, plo ≤ p t → G (p t) = GMT ρ (p t) (v0 t) := fun t ht h =>
    G_eq_GMT hSM hρ hP (ht₁0.trans ht.1) (hd.plo_pos.trans_le h)
      ((hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2.trans_lt hpb1) (hN4t t (Ico_subset_Icc_self ht) h)
      ht.2 fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackMT ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, plo ≤ p t → drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackMT, e0M, hE1 t ht0, hE0 t ht0, hGMT t ht h,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, plo ≤ p t → HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t :=
    fun t ht h => by
      have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht h] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, plo ≤ p t → 0 ≤ s t := by
    intro t ht h
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht h] at h1
    have h2 : 0 < 1 - p t := by
      linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  -- `ṡ = sdotS` off `p*_{BA}`
  have hs_deriv : ∀ t ∈ Ico t₁ T, plo ≤ p t → p t ≠ PA →
      HasDerivWithinAt s (sdotS ρ (p t) (s t)) (Ici t) t := by
    intro t ht h hne
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hpt1 : p t < 1 := (hmaps t ⟨ht0, ht.2.le⟩).2.trans_lt hpb1
    have hq : RegPt ρ (p t) := ⟨(hd.plo_pos.trans_le h).le, hpt1, hne⟩
    have hZ : 0 < Zq ρ (p t) := by
      have := hd.N4 _ ⟨h, (hmaps t ⟨ht0, ht.2.le⟩).2⟩; rwa [ZqT_eq hne] at this
    have hne_ev : ∀ᶠ u in 𝓝[Ici t] t, p u ≠ PA := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hc : ContinuousWithinAt p (Ici t) t :=
          (hB.cont t (mem_Ici.2 ht0)).mono (Ici_subset_Ici.2 ht0)
        filter_upwards [hc.eventually (gt_mem_nhds hlt)] with u hu using hu.ne
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (hgt.trans_le (hmono t u ht0 hu)).ne'
    have hpdL : HasDerivWithinAt p ((1 - p t) * slackM ρ (p t) (v0 t)) (Ici t) t := by
      have := hpd t ht h; rwa [show s t = slackM ρ (p t) (v0 t) from slackMT_eq hne] at this
    have hsl := slack_deriv hSM hρ hq hZ (p := p) (v0 := v0) ?_ hpdL ?_ ?_
    · have h2 := hsl.congr_of_eventuallyEq (f₁ := s) (by
        filter_upwards [hne_ev] with u hu using slackMT_eq hu) (slackMT_eq hne)
      rwa [show slackM ρ (p t) (v0 t) = s t from (slackMT_eq hne).symm] at h2
    · filter_upwards [Ico_mem_nhdsGE ht.2, hne_ev] with u hu hu'
      have hu0 : 0 ≤ u := ht0.trans hu.1
      have hub := hmaps u ⟨hu0, hu.2.le⟩
      have hZu : Zq ρ (p u) ≠ 0 := by
        have := hd.N4 _ ⟨h.trans (hmono t u ht0 hu.1), hub.2⟩
        rw [ZqT_eq hu'] at this; exact this.ne'
      exact slackM_eq hZu (hba _ hub).ne'
    · have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGMT t ht h, hv1eq t htT, GMT_eq hne]
      simp only [e0M, V1A]
      ring
    · intro u hu; exact mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
  have hs_cont : ∀ a b, t₁ ≤ a → b ≤ T → plo ≤ p a → ContinuousOn s (Icc a b) := by
    intro a b ha hb hpa
    have hsub : Icc a b ⊆ Icc 0 T := fun t ht => ⟨ht₁0.trans (ha.trans ht.1), ht.2.trans hb⟩
    have cpa : ContinuousOn p (Icc a b) := cp.mono hsub
    have cv0a : ContinuousOn v0 (Icc a b) := hP.v0_cont.mono fun t ht => mem_Ici.2 (hsub ht).1
    have hpX : ∀ t ∈ Icc a b, plo ≤ p t ∧ p t ≤ pb := fun t ht =>
      ⟨hpa.trans (hmono a t (hsub ⟨le_rfl, ht.1.trans ht.2⟩).1 ht.1), (hmaps t (hsub ht)).2⟩
    have cA : ContinuousOn (fun t => E1A ρ (p t)) (Icc a b) :=
      cE1A.comp cpa fun t ht => hmaps19 t (hsub ht)
    have cB : ContinuousOn (fun t => E1B ρ (p t)) (Icc a b) :=
      cE1B.comp cpa fun t ht => hmaps19 t (hsub ht)
    have cS : ContinuousOn (fun t => tslopeA ρ (p t)) (Icc a b) := fun t ht =>
      (tslopeA_contAt hSM hρ (hd.plo_pos.trans_le (hpX t ht).1)
        ((hpX t ht).2.trans_lt hpb1)).comp_continuousWithinAt (cpa t ht)
    have cVA : ContinuousOn (fun t => V1A ρ (p t)) (Icc a b) := continuousOn_const.sub cA
    have cVB : ContinuousOn (fun t => VBarT ρ (p t)) (Icc a b) :=
      cVA.sub ((continuousOn_const.sub cpa).mul cS)
    have cV1B : ContinuousOn (fun t => V1B ρ (p t)) (Icc a b) := continuousOn_const.sub cB
    have hden : ∀ t ∈ Icc a b, VBarT ρ (p t) - V1B ρ (p t) ≠ 0 := fun t ht =>
      (sub_neg.2 (ZqT_pos_iff.1 (hd.N4 _ ⟨(hpX t ht).1, (hpX t ht).2⟩))).ne
    have cG : ContinuousOn (fun t => GMT ρ (p t) (v0 t)) (Icc a b) := by
      have h : ContinuousOn (fun t => 1 / 2 * E1A ρ (p t) ^ 2 -
          (ρ + (V1A ρ (p t) - v0 t)) * V1A ρ (p t) +
          ((V1A ρ (p t) - v0 t) - p t * E1A ρ (p t)) * VBarT ρ (p t)) (Icc a b) :=
        ((continuousOn_const.mul (cA.pow 2)).sub
          ((continuousOn_const.add (cVA.sub cv0a)).mul cVA)).add
          (((cVA.sub cv0a).sub (cpa.mul cA)).mul cVB)
      exact h.div (cVB.sub cV1B) hden
    exact ((cVA.sub cv0a).sub (cpa.mul cA)).sub cG
  -- where `p ≥ p_e` the path is `V⁰_M`
  have hfollow : ∀ ta ∈ Icc t₁ T, pe ≤ p ta → ∀ x ∈ Icc ta T, v0 x = V0M (p x) := by
    intro ta hta hpe
    have hta0 : 0 ≤ ta := ht₁0.trans hta.1
    rcases hd.pe_le.lt_or_eq with hlt | heq
    · -- a curve of positive length: regular, Lean's objects (backward Grönwall)
      have hcurve_ne : ∀ q ∈ Icc pe pb, q ≠ PA := fun q hq h =>
        hd.curve_reg hlt (by rw [h] at hq; exact hq)
      have hN4c : ∀ q ∈ Icc pe pb, VBar ρ q < V1B ρ q := fun q hq => by
        have := hd.N4 q ⟨hploe.le.trans hq.1, hq.2⟩
        rw [ZqT_eq (hcurve_ne q hq)] at this
        exact Zq_pos_iff.1 this
      have hregc : ∀ q ∈ Icc pe pb, RegPt ρ q := fun q hq =>
        ⟨(hd.plo_pos.trans_le (hploe.le.trans hq.1)).le, hq.2.trans_lt hpb1, hcurve_ne q hq⟩
      have hsub0 : Icc pe pb ⊆ Ici 0 := fun y hy =>
        mem_Ici.2 ((hd.plo_pos.trans_le (hploe.le.trans hy.1)).le)
      have hXe : BranchCont ρ (Icc pe pb) :=
        ⟨fun q hq => (hasDeriv_E1A hSM hρ (hregc q hq)).continuousWithinAt.mono hsub0,
          fun q hq => (hasDeriv_E1B hSM hρ (hregc q hq)).continuousWithinAt.mono hsub0,
          fun q hq => (hasDeriv_E0B hSM hρ (hregc q hq)).continuousWithinAt.mono hsub0,
          fun q hq => (hasDeriv_slopeA hSM hρ (hregc q hq)).continuousWithinAt.mono hsub0,
          hN4c⟩
      refine follow_V0M hP hXe hpb1 hta0
        (fun x hx => ⟨hpe.trans (hmono ta x hta0 hx.1), (hmaps x ⟨hta0.trans hx.1, hx.2⟩).2⟩)
        hd.deriv (fun q hq => by rw [← slackMT_eq (hcurve_ne q hq)]; exact hd.slack_pos q hq)
        (fun x hx => hv1eq x ⟨hta.1.trans hx.1, hx.2⟩) (fun x hx => ?_) ?_
      · have hxp : p x ∈ Icc pe pb :=
          ⟨hpe.trans (hmono ta x hta0 hx.1), (hmaps x ⟨hta0.trans hx.1, hx.2.le⟩).2⟩
        rw [hGMT x ⟨hta.1.trans hx.1, hx.2⟩ (hploe.le.trans hxp.1), GMT_eq (hcurve_ne _ hxp)]
      · rw [hv0T, hd.term]
    · -- `p_e = p̄`: the curve is the point `p̄`; `p ≡ p̄` on `[ta, T]` forces `ta = T`
      intro x hx
      have hpc : ∀ y ∈ Icc ta T, p y = pb := fun y hy =>
        le_antisymm (hmaps y ⟨hta0.trans hy.1, hy.2⟩).2
          (heq ▸ hpe.trans (hmono ta y hta0 hy.1))
      rcases hta.2.lt_or_eq with htaT | htaT
      · exfalso
        have hpa : plo ≤ p ta := hploe.le.trans hpe
        have hs0 : ∀ y ∈ Ico ta T, s y = 0 := by
          intro y hy
          have hyI : y ∈ Ico t₁ T := ⟨hta.1.trans hy.1, hy.2⟩
          have hpy : plo ≤ p y := by rw [hpc y (Ico_subset_Icc_self hy)]; exact hplob
          have h0 : HasDerivWithinAt p 0 (Ici y) y :=
            (hasDerivWithinAt_const y _ pb).congr_of_eventuallyEq
              (by filter_upwards [Icc_mem_nhdsGE hy.2] with z hz using
                hpc z ⟨hy.1.trans hz.1, hz.2⟩) (hpc y (Ico_subset_Icc_self hy))
          have heq0 := (uniqueDiffWithinAt_Ici y).eq_deriv _ (hpd y hyI hpy) h0
          have h1 : p y < 1 := by rw [hpc y (Ico_subset_Icc_self hy)]; exact hpb1
          rcases mul_eq_zero.1 heq0 with h | h
          · linarith
          · exact h
        have hcT : ContinuousWithinAt s (Iio T) T :=
          ((hs_cont ta T hta.1 le_rfl hpa) T ⟨htaT.le, le_rfl⟩).mono_of_mem_nhdsWithin
            (mem_of_superset (Ioo_mem_nhdsLT htaT) Ioo_subset_Icc_self)
        have hsT : s T = 0 := tendsto_nhds_unique hcT.tendsto
          (tendsto_const_nhds.congr' (by
            filter_upwards [Ioo_mem_nhdsLT htaT] with y hy using (hs0 y ⟨hy.1.le, hy.2⟩).symm))
        have hpos := hd.slack_pos pb ⟨hd.pe_le, le_rfl⟩
        rw [hd.term] at hpos
        have : s T = slackMT ρ pb (V0S ρ pb) := by
          change slackMT ρ (p T) (v0 T) = _; rw [hv0T]
        linarith
      · have hxT : x = T := le_antisymm hx.2 (htaT ▸ hx.1)
        rw [hxT, hv0T, hd.term]
  have hsig : 0 < sig := (hd.slack_pos pe ⟨le_rfl, hd.pe_le⟩).trans hd.slack_pe
  have ht₁pos : plo ≤ p t₁ → 0 < t₁ := by
    intro h
    refine lt_of_le_of_ne ht₁0 fun h0 => ?_
    rw [← h0, hp00] at h
    linarith [hd.plo_pos]
  rcases le_or_gt pe (p t₁) with hI | hII
  · -- the mixing phase starts on `V⁰_M`: a restart with `G_M > 0`
    have hpos := ht₁pos (hploe.le.trans hI)
    have hv := hfollow t₁ ⟨le_rfl, ht₁T⟩ hI t₁ ⟨le_rfl, ht₁T⟩
    have hmem : p t₁ ∈ Icc pe pb := ⟨hI, (hmaps t₁ ⟨ht₁0, ht₁T⟩).2⟩
    have h1 := hnoRestart hpos (hploe.le.trans hI)
    rw [hv] at h1
    linarith [hGMc _ hmem]
  -- the date `t_e` with `p = p_e`
  obtain ⟨te, hte, hpte⟩ : ∃ te ∈ Icc t₁ T, p te = pe :=
    intermediate_value_Icc ht₁T (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨hII.le, hd.pe_le⟩
  have hv0e := hfollow te hte hpte.ge te ⟨le_rfl, hte.2⟩
  have hse : s te < sig := by
    change slackMT ρ (p te) (v0 te) < sig
    rw [hv0e, hpte]; exact hd.slack_pe
  -- (ii) the level-set barrier: `s ≤ σ` on `[t₁, t_e]` where `p ≥ p_lo`
  have hbar : ∀ t ∈ Icc t₁ te, plo ≤ p t → s t ≤ sig := by
    intro t ht hpt
    by_contra hgt
    push Not at hgt
    have hsc := hs_cont t te ht.1 hte.2 hpt
    set B := Icc t te ∩ s ⁻¹' Ici sig with hBdef
    have hBcl : IsClosed B := hsc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hgt.le⟩
    have hBbdd : BddAbove B := ⟨te, fun u hu => hu.1.2⟩
    set t' := sSup B with ht'def
    have ht'B : t' ∈ B := hBcl.csSup_mem hBne hBbdd
    have ht'te : t' < te := by
      refine lt_of_le_of_ne ht'B.1.2 fun h => ?_
      have := ht'B.2
      rw [h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 hse)
    have hafter : ∀ u ∈ Ioc t' te, s u < sig := by
      intro u hu
      by_contra hle
      push Not at hle
      have := le_csSup hBbdd ⟨⟨ht'B.1.1.trans hu.1.le, hu.2⟩, hle⟩
      linarith [hu.1]
    have ht't : t ≤ t' := ht'B.1.1
    have ht'1 : t₁ ≤ t' := ht.1.trans ht't
    have ht'0 : 0 ≤ t' := ht₁0.trans ht'1
    have hpt' : plo ≤ p t' := hpt.trans (hmono t t' (ht₁0.trans ht.1) ht't)
    have hst' : s t' = sig := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt s (Ioi t') t' :=
        ((hsc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'te.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'te)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'te] with u hu using (hafter u hu).le)
    have ht'T : t' ∈ Ico t₁ T := ⟨ht'1, ht'te.trans_le hte.2⟩
    have hpe' : p t' ≤ pe := by rw [← hpte]; exact hmono t' te ht'0 ht'te.le
    by_cases hpA : p t' = PA
    · -- at `p*_{BA}`: the band
      have hp' := hpd t' ht'T hpt'
      rw [hst', hpA] at hp'
      have hPA1 : PA < 1 := pStarA_lt_one hρ
      have hpgt : ∀ u, t' < u → u ≤ te → PA < p u := by
        intro u hu hute
        by_contra hle
        push Not at hle
        have hconst : ∀ y ∈ Icc t' u, p y = PA := fun y hy =>
          le_antisymm ((hmono y u (ht'0.trans hy.1) hy.2).trans hle)
            (hpA ▸ hmono t' y ht'0 hy.1)
        have h0 : HasDerivWithinAt p 0 (Ici t') t' :=
          (hasDerivWithinAt_const t' _ PA).congr_of_eventuallyEq
            (by filter_upwards [Icc_mem_nhdsGE hu] with y hy using hconst y hy)
            (hconst t' ⟨le_rfl, hu.le⟩)
        have := (uniqueDiffWithinAt_Ici t').eq_deriv _ hp' h0
        have : 0 < (1 - PA) * sig := mul_pos (by linarith) hsig
        linarith
      have hcp' : Tendsto p (𝓝[>] t') (𝓝 PA) := by
        have hsubI : Ioi t' ⊆ Ici 0 := fun y (hy : t' < y) => mem_Ici.2 (ht'0.trans hy.le)
        have := ((hB.cont t' (mem_Ici.2 ht'0)).mono hsubI).tendsto
        rwa [hpA] at this
      have hcs' : Tendsto s (𝓝[>] t') (𝓝 sig) := by
        have := (((hsc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'te.le⟩)
          |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT ht'te)).tendsto
        rwa [hst'] at this
      have hev : ∀ᶠ u in 𝓝[>] t', u < te ∧ p u < PA + η ∧ sig - η < s u := by
        filter_upwards [Ioo_mem_nhdsGT ht'te,
          hcp'.eventually (gt_mem_nhds (by linarith [hd.η_pos] : PA < PA + η)),
          hcs'.eventually (lt_mem_nhds (by linarith [hd.η_pos] : sig - η < sig))]
          with u h1 h2 h3
        exact ⟨h1.2, h2, h3⟩
      obtain ⟨u2, hu2, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
      have hu2' : t' < u2 := hu2
      set w := (t' + u2) / 2 with hwdef
      have hw1 : t' < w := by rw [hwdef]; linarith
      have hw2 : w < u2 := by rw [hwdef]; linarith
      have hwte : w < te := (hsub ⟨hw1, hw2⟩).1
      have hmonos : ∀ y ∈ Ioo t' w, s y ≤ s w := by
        intro y hy
        have hy0 : 0 ≤ y := ht'0.trans hy.1.le
        have hpy : plo ≤ p y := hpt'.trans (hmono t' y ht'0 hy.1.le)
        have := ge_of_rderiv_ge (c := 0) hy.2.le
          (hs_cont y w (ht'1.trans hy.1.le) (hwte.le.trans hte.2) hpy)
          (fun z hz => hs_deriv z ⟨ht'1.trans (hy.1.le.trans hz.1),
            (hz.2.trans hwte).trans_le hte.2⟩ (hpy.trans (hmono y z hy0 hz.1))
            (hpgt z (hy.1.trans_le hz.1) (hz.2.trans hwte).le).ne')
          fun z hz => by
            have hzI : z ∈ Ioo t' u2 := ⟨hy.1.trans_le hz.1, hz.2.trans hw2⟩
            obtain ⟨-, hzp, hzs⟩ := hsub hzI
            have hpz := hpgt z hzI.1 (hz.2.trans hwte).le
            refine (hd.band (p z) ⟨hpy.trans (hmono y z hy0 hz.1), ?_⟩ hpz.ne' ?_ (s z)
              ⟨hzs.le, (hafter z ⟨hzI.1, (hz.2.trans hwte).le⟩).le⟩).le
            · rw [← hpte]; exact hmono z te (hy0.trans hz.1) (hz.2.trans hwte).le
            · rw [abs_of_pos (by linarith)]; linarith
        linarith
      have hle := le_of_right_values hw1
        ((hs_cont t' w ht'1 (hwte.le.trans hte.2) hpt') t' ⟨le_rfl, hw1.le⟩) hmonos
      have := hafter w ⟨hw1, hwte.le⟩
      linarith
    · have hd' := hs_deriv t' ht'T hpt' hpA
      rw [hst'] at hd'
      have hlev := hd.level (p t') ⟨hpt', hpe'⟩ hpA
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hlev).and
        (Ioc_mem_nhdsGT ht'te)).exists
      have := hafter u hu2
      linarith
  rcases le_or_gt plo (p t₁) with hIIa | hIIb
  · -- the mixing phase starts inside the strip: a restart with `G_M > 0`
    have hpos := ht₁pos hIIa
    have hs0 := hs_nonneg t₁ ⟨le_rfl, ht₁T'⟩ hIIa
    have hs1 := hbar t₁ ⟨le_rfl, hte.1⟩ hIIa
    have hq : p t₁ ∈ Icc 0 pb := hmaps t₁ ⟨ht₁0, ht₁T⟩
    have hZ := hd.N4 (p t₁) ⟨hIIa, hq.2⟩
    have hG : 0 < GMT ρ (p t₁) (v0 t₁) := by
      rw [GMT_eq_cone hZ.ne' (hba _ hq).ne']
      exact hd.GM_strip (p t₁) ⟨hIIa, hII.le⟩ (s t₁) ⟨hs0, hs1⟩
    linarith [hnoRestart hpos hIIa]
  -- the path crosses `[p_lo, p_c2]` while mixing: (iii)
  obtain ⟨tlo, htlo, hptlo⟩ : ∃ tlo ∈ Icc t₁ te, p tlo = plo :=
    intermediate_value_Icc hte.1 (cp.mono (Icc_subset_Icc ht₁0 hte.2))
      ⟨hIIb.le, by rw [hpte]; exact hploe.le⟩
  obtain ⟨tc, htc, hptc⟩ : ∃ tc ∈ Icc tlo te, p tc = pc2 :=
    intermediate_value_Icc htlo.2 (cp.mono (Icc_subset_Icc (ht₁0.trans htlo.1) hte.2))
      ⟨by rw [hptlo]; exact hd.plo_lt.le, by rw [hpte]; exact hd.pc2_lt.le⟩
  have htcte : tc < te := lt_of_le_of_ne htc.2 fun h => by
    rw [h, hpte] at hptc; linarith [hd.pc2_lt]
  have htlo0 : 0 ≤ tlo := ht₁0.trans htlo.1
  have hin : ∀ t ∈ Icc tlo tc, t ∈ Ico t₁ T ∧ plo ≤ p t ∧ p t ≤ pc2 := fun t ht =>
    ⟨⟨htlo.1.trans ht.1, (ht.2.trans_lt htcte).trans_le hte.2⟩,
      hptlo ▸ hmono tlo t htlo0 ht.1, hptc ▸ hmono t tc (htlo0.trans ht.1) ht.2⟩
  have hsS : ∀ t ∈ Icc tlo tc, 0 ≤ s t ∧ s t ≤ sig := fun t ht =>
    ⟨hs_nonneg t (hin t ht).1 (hin t ht).2.1,
      hbar t ⟨(hin t ht).1.1, ht.2.trans htcte.le⟩ (hin t ht).2.1⟩
  have hf := mono_split (f := fun t => s t ^ 2 - 2 * κ * p t)
    (f' := fun t => 2 * s t * sdotS ρ (p t) (s t) - 2 * κ * ((1 - p t) * s t)) (p := p)
    (P := PA) htc.1
    (((hs_cont tlo tc htlo.1 (htcte.le.trans hte.2) hptlo.ge).pow 2).sub
      (continuousOn_const.mul (cp.mono (Icc_subset_Icc htlo0 (htcte.le.trans hte.2)))))
    (cp.mono (Icc_subset_Icc htlo0 (htcte.le.trans hte.2)))
    (fun t ht hne => by
      have hti := hin t (Ico_subset_Icc_self ht)
      obtain ⟨hs0, hs1⟩ := hsS t (Ico_subset_Icc_self ht)
      refine ⟨(((hs_deriv t hti.1 hti.2.1 hne).pow 2).sub
        ((hpd t hti.1 hti.2.1).const_mul (2 * κ))).congr_deriv (by push_cast; ring), ?_⟩
      have hr := hd.rate (p t) ⟨hti.2.1, hti.2.2⟩ hne (s t) ⟨hs0, hs1⟩
      have hp0' : 0 ≤ p t := hd.plo_pos.le.trans hti.2.1
      have h1 : κ * (1 - p t) ≤ κ := by nlinarith [hd.κ_pos]
      have h2 : 0 ≤ s t * (sdotS ρ (p t) (s t) - κ * (1 - p t)) :=
        mul_nonneg hs0 (by linarith)
      linarith)
    (fun y hy z hz hyz hpy hpz => by
      rcases hyz.lt_or_eq with hlt | heq
      · have hyI := hin y hy
        have hconst : ∀ x ∈ Icc y z, p x = PA := fun x hx =>
          le_antisymm (hpz ▸ hmono x z (htlo0.trans (hy.1.trans hx.1)) hx.2)
            (hpy ▸ hmono y x (htlo0.trans hy.1) hx.1)
        have h0 : HasDerivWithinAt p 0 (Ici y) y :=
          (hasDerivWithinAt_const y _ PA).congr_of_eventuallyEq
            (by filter_upwards [Icc_mem_nhdsGE hlt] with x hx using hconst x hx)
            (hconst y ⟨le_rfl, hlt.le⟩)
        have heq := (uniqueDiffWithinAt_Ici y).eq_deriv _ (hpd y hyI.1 hyI.2.1) h0
        have hPA1 : PA < 1 := pStarA_lt_one hρ
        have hsy : s y = 0 := by
          rw [hpy] at heq
          rcases mul_eq_zero.1 heq with h | h
          · linarith
          · exact h
        simp only [hsy, hpy, hpz]
        nlinarith [sq_nonneg (s z)]
      · rw [heq])
  simp only [hptlo, hptc] at hf
  have htc' := hsS tc ⟨htc.1, le_rfl⟩
  have htlo' := hsS tlo ⟨le_rfl, htc.1⟩
  have hstc : s tc = sig := by
    refine le_antisymm htc'.2 ?_
    nlinarith [hd.κ_ge, sq_nonneg (s tlo)]
  -- (ii) at `p = p_c2`: `s` exceeds `σ` right after `t_c2`
  have htcT : tc ∈ Ico t₁ T := (hin tc ⟨htc.1, le_rfl⟩).1
  have hpcne : p tc ≠ PA := by rw [hptc]; exact hd.pc2_ne
  have hd' := hs_deriv tc htcT (by rw [hptc]; exact hd.plo_lt.le) hpcne
  rw [hstc] at hd'
  have hlev := hd.level (p tc) ⟨by rw [hptc]; exact hd.plo_lt.le, by rw [hptc]; exact hd.pc2_lt.le⟩
    hpcne
  obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hlev).and
    (Ioc_mem_nhdsGT htcte)).exists
  have hpu : plo ≤ p u := by
    rw [← hptlo]; exact hmono tlo u htlo0 (htc.1.trans hu2.1.le)
  have := hbar u ⟨htcT.1.trans hu2.1.le, hu2.2⟩ hpu
  linarith

/-- **The earlier `StripCert` (junctions below `p*_{BA}`) implies `StripCert3`**: take
`η = (p*_{BA} − p_e)/2` (the band is then empty), and `GM_strip` in the `(q, S)` form by
`GM_eq_cone`. -/
theorem StripCert.toV3 {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (h : StripCert ρ) : StripCert3 ρ := by
  obtain ⟨hDS, hz⟩ := h
  refine ⟨hDS, fun pb hpb hD => ?_⟩
  obtain ⟨hpbA, pe, sig, plo, pc2, κ, V0M, hd⟩ := hz pb hpb hD
  have hploe : plo < pe := hd.plo_lt.trans hd.pc2_lt
  have hpeA : pe < pStarA ρ := hd.pe_le.trans_lt hpbA
  have hpb1 : pb < 1 := hpbA.trans (pStarA_lt_one hρ)
  have hne : ∀ q, q ≤ pb → q ≠ pStarA ρ := fun q hq h => by rw [h] at hq; linarith
  refine ⟨pe, sig, plo, pc2, κ, (pStarA ρ - pe) / 2, V0M, ?_⟩
  exact
    { plo_pos := hd.plo_pos, plo_lt := hd.plo_lt, pc2_lt := hd.pc2_lt, pe_le := hd.pe_le
      κ_pos := hd.κ_pos, κ_ge := hd.κ_ge, η_pos := by linarith
      curve_reg := fun _ h => by linarith [h.2]
      pc2_ne := hne pc2 (hd.pc2_lt.le.trans hd.pe_le)
      term := hd.term, deriv := hd.deriv
      slack_pos := fun q hq => by rw [slackMT_eq (hne q hq.2)]; exact hd.slack_pos q hq
      slack_pe := by rw [slackMT_eq (hne pe hd.pe_le)]; exact hd.slack_pe
      N4 := fun q hq => by
        rw [ZqT_eq (hne q hq.2)]; exact Zq_pos_iff.2 (hd.N4 q hq)
      level := fun q hq _ => hd.level q hq
      band := fun q hq _ hη => by
        exfalso
        rw [abs_of_neg (by linarith [hq.2])] at hη
        linarith [hq.2]
      rate := fun q hq _ => hd.rate q hq
      GM_curve := by
        rcases hd.GM_curve with h | ⟨h1, h2⟩
        · exact Or.inl fun q hq => by rw [GMT_eq (hne q hq.2)]; exact h q hq
        · exact Or.inr ⟨h1, by rw [tslopeA_eq (hne pb le_rfl)]; exact h2⟩
      GM_strip := fun q hq S hS => by
        have hqb : q ≤ pb := hq.2.trans hd.pe_le
        have hq0 : 0 ≤ q := hd.plo_pos.le.trans hq.1
        have hZ : 0 < Zq ρ q := Zq_pos_iff.2 (hd.N4 q ⟨hq.1, hqb⟩)
        have hba : E1B ρ q - E1A ρ q ≠ 0 :=
          (sub_pos.2 (xA_bounds hSM hρ hq0 (hqb.trans_lt hpb1)).1).ne'
        have hd0 : dsdv ρ q ≠ 0 := div_ne_zero hba hZ.ne'
        set v := v0s ρ q + S / dsdv ρ q
        have hsv : slackM ρ q v = S := by
          rw [slackM_eq hZ.ne' hba]; simp only [v]; field_simp; ring
        have h1 := hd.GM_strip q hq v (hsv ▸ hS.1) (hsv ▸ hS.2)
        have hZT : ZqT ρ q ≠ 0 := by rw [ZqT_eq (hne q hqb)]; exact hZ.ne'
        rw [← GMT_eq (hne q hqb), GMT_eq_cone hZT hba, slackMT_eq (hne q hqb), hsv] at h1
        exact h1 }

end

end RevealingRR.N7b
