import RevealingRR.RootBoxPair
import RevealingRR.RootBoxWFace
import RevealingRR.N7bRhoX

/-!
# The pair tube on the paper's branches: everything except the repulsion and the limit gap

`Tube.wface_branch` (model-free) applied to the symmetric branch `(E¹_S, E⁰_S)` on `[0, p*_S)`
(Problem 1 `prob:ODEsyme`, Proposition 2 `prop:uniqeq`) and the lower asymmetric branch
`(E^{1,A}_A, E^{1,B}_A, E^{0,B}_A)` on `[0, p*_{BA})` (Problem S1 `prob:ODE1pe`, Proposition 4 `prop:uniqeq1p`) at
two research difficulties `ρ₁ < ρ₂`: all branch facts are discharged here from proved lemmas
* derivatives `F/F^p` (`Regularity.hRegS_of_SM`, `N7b.sym_branch`; `N7b.hasDeriv_E1A`,
  `hasDeriv_E1B`, `hasDeriv_E0B` at regular beliefs),
* `F^p > 0` on the lower branches (`Symmetric.prop_eincdec` at the prior;
  `Regularity.lower_Fp_pos`),
* the limits at the critical beliefs (`N7b.sym_branch`, Lemma D.3 `lem:SalltoSS`;
  `D4ii.xA_coord_contOn`, Lemma SE.2 `lem:convSS1p`),

so that `wfaceS`, `wfaceA` keep only the two inputs that need the extended systems or closed forms:
the boundary repulsion `hbd` (from the clock-1 `C¹` tube of `N7bT.symSE` /
`N7bT.symAE` and polynomial inequalities) and the limit gap `hlim` (from closed
forms). `ddAtZeroS`, `ddAtZeroA` turn them, for all pairs of a window, into `DDAtZero`, the input of
`hN1Pair_of_DD`, `hN3Pair_of_DD` (`RootBoxPair.lean` §5; N1, N3, Lemma F.1 `nlem:singleCrossing`).
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

noncomputable section

/-! ## 1. The branches as vectors -/

/-- The symmetric branch `(E¹_S(p), E⁰_S(p))`. -/
def stS (ρ p : ℝ) : Fin 2 → ℝ := ![E1S ρ p, E0S ρ p]

/-- Its slopes `(F¹/F^p, F⁰/F^p)` (`slopeS`, `N7b.slope0S`). -/
def slS (ρ p : ℝ) : Fin 2 → ℝ := ![slopeS ρ p, N7b.slope0S ρ p]

/-- The symmetric effort field `(F¹, F⁰)` (Problem 1 `prob:ODEsyme`, equations (32)–(33)
`eq:ODEsyme-eq1`, `eq:ODEsyme-eq2`). -/
def FS (ρ : ℝ) (e : Fin 2 → ℝ) (q : ℝ) : Fin 2 → ℝ :=
  ![Symmetric.F1 ρ (e 0) (e 1) q, Symmetric.F0 ρ (e 0) (e 1) q]

/-- The symmetric belief field `F^p` (equation (34) `eq:ODEsyme-eq3`). -/
def FpS (ρ : ℝ) (e : Fin 2 → ℝ) (q : ℝ) : ℝ := Symmetric.Fp ρ (e 0) (e 1) q

/-- The symmetric critical efforts `(e¹_*, e⁰_*)` (Lemma D.1 `lem:uniqueSSpp`). -/
def critSv (ρ : ℝ) : Fin 2 → ℝ := ![(critS ρ).1, (critS ρ).2.1]

/-- The asymmetric branch `(E^{1,A}_A(p), E^{1,B}_A(p), E^{0,B}_A(p))`. -/
def stA (ρ p : ℝ) : Fin 3 → ℝ := ![E1A ρ p, E1B ρ p, E0B ρ p]

/-- Its slopes `F/F^p` (`slopeA`, `N7b.slopeB`, `N7b.slope0B`). -/
def slA (ρ p : ℝ) : Fin 3 → ℝ := ![slopeA ρ p, N7b.slopeB ρ p, N7b.slope0B ρ p]

/-- The asymmetric effort field `(F^{1,A}, F^{1,B}, F^{0,B})` (Problem S1 `prob:ODE1pe`). -/
def FA (ρ : ℝ) (e : Fin 3 → ℝ) (q : ℝ) : Fin 3 → ℝ :=
  ![Asymmetric.F1A ρ (e 0) (e 1) (e 2) q, Asymmetric.F1B ρ (e 0) (e 1) (e 2) q,
    Asymmetric.F0B ρ (e 0) (e 1) (e 2) q]

/-- The asymmetric belief field `F^p`. -/
def FpA (ρ : ℝ) (e : Fin 3 → ℝ) (q : ℝ) : ℝ := Asymmetric.Fp ρ (e 0) (e 1) (e 2) q

/-- The asymmetric critical efforts (Lemma E.1 `lem:uniqueSS1p`). -/
def critAv (ρ : ℝ) : Fin 3 → ℝ := ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1]

/-! ## 2. Branch facts -/

variable {ρ : ℝ}

/-- The symmetric branch has right derivatives `slS` on `[0, p*_S)` (Proposition 2 `prop:uniqeq`; `hRegS_of_SM`,
`N7b.sym_branch`). -/
theorem stS_deriv (hρ : 0 < ρ) : ∀ q ∈ Ico 0 (pStarS ρ), ∀ i,
    HasDerivWithinAt (fun r => stS ρ r i) (slS ρ q i) (Ici 0) q := by
  intro q hq i
  fin_cases i
  · exact Regularity.hRegS_of_SM oneDimStableManifoldStatement ρ hρ q hq
  · exact (N7b.sym_branch oneDimStableManifoldStatement hρ).1 q hq

/-- The slopes are `F/F^p` at the branch. -/
theorem slS_eq (ρ q : ℝ) (i : Fin 2) : slS ρ q i = FS ρ (stS ρ q) q i / FpS ρ (stS ρ q) q := by
  fin_cases i <;> rfl

/-- `F^p > 0` on the symmetric branch `[0, p*_S)` (Proposition 3 `prop:eincdec` at the prior). -/
theorem FpS_pos (hρ : 0 < ρ) : ∀ q ∈ Ico 0 (pStarS ρ), 0 < FpS ρ (stS ρ q) q := by
  intro q hq
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hc, he1, -, -, -, -, hps1⟩ := critS_spec hρ
  have hs := solS_spec hSM hρ hq
  obtain ⟨-, -, -, -, -, -, hpd⟩ :=
    Symmetric.prop_eincdec hSM hρ hc he1 (pStarS_pos hρ).le hps1 hq.1 hq.2 hs
  have h0 := (hpd 0 le_rfl).1
  rw [hs.init] at h0
  simpa [FpS, stS, E1S, E0S, hq.2.ne] using h0

/-- The symmetric branch tends to the critical efforts at `p*_S` (Lemma D.3 `lem:SalltoSS`). -/
theorem stS_tendsto (hρ : 0 < ρ) :
    ∀ i, Tendsto (fun r => stS ρ r i) (𝓝[<] pStarS ρ) (𝓝 (critSv ρ i)) := by
  intro i
  obtain ⟨-, h1, h0⟩ := N7b.sym_branch oneDimStableManifoldStatement hρ
  fin_cases i
  · exact h1
  · exact h0

/-- The lower asymmetric branch has right derivatives `slA` on `[0, p*_{BA})` (Proposition 4 `prop:uniqeq1p`). -/
theorem stA_deriv (hρ : 0 < ρ) : ∀ q ∈ Ico 0 (pStarA ρ), ∀ i,
    HasDerivWithinAt (fun r => stA ρ r i) (slA ρ q i) (Ici 0) q := by
  intro q hq i
  have hSM := oneDimStableManifoldStatement
  have hreg := N7b.RegPt.of_lower hρ hq
  fin_cases i
  · exact N7b.hasDeriv_E1A hSM hρ hreg
  · exact N7b.hasDeriv_E1B hSM hρ hreg
  · exact N7b.hasDeriv_E0B hSM hρ hreg

/-- The slopes are `F/F^p` at the branch. -/
theorem slA_eq (ρ q : ℝ) (i : Fin 3) : slA ρ q i = FA ρ (stA ρ q) q i / FpA ρ (stA ρ q) q := by
  fin_cases i <;> rfl

/-- `F^p > 0` on the lower asymmetric branch (`Regularity.lower_Fp_pos`). -/
theorem FpA_pos (hρ : 0 < ρ) : ∀ q ∈ Ico 0 (pStarA ρ), 0 < FpA ρ (stA ρ q) q :=
  Regularity.lower_Fp_pos oneDimStableManifoldStatement hρ

/-- The lower asymmetric branch tends to the critical efforts at `p*_{BA}` (Lemma SE.2 `lem:convSS1p`; continuity
`D4ii.xA_coord_contOn`). -/
theorem stA_tendsto (hρ : 0 < ρ) :
    ∀ i, Tendsto (fun r => stA ρ r i) (𝓝[<] pStarA ρ) (𝓝 (critAv ρ i)) := by
  intro i
  have hA := pStarA_pos hρ
  have hc : ∀ j : Fin 4, Tendsto (fun r => xA ρ r j) (𝓝[<] pStarA ρ) (𝓝 (xA ρ (pStarA ρ) j)) := by
    intro j
    have h := D4ii.xA_coord_contOn oneDimStableManifoldStatement hρ j (pStarA_lt_one hρ)
      (pStarA ρ) ⟨hA.le, le_rfl⟩
    rw [← nhdsWithin_Ioo_eq_nhdsLT hA]
    exact h.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hx := D4ii.xA_crit ρ
  fin_cases i
  · simpa [stA, critAv, E1A, hx] using hc 0
  · simpa [stA, critAv, E1B, hx] using hc 1
  · simpa [stA, critAv, E0B, hx] using hc 2

/-! ## 3. The `w` face on the paper's branches -/

/-- **The `w` face of the symmetric pair tube** (Problem 1 `prob:ODEsyme`, Proposition 2 `prop:uniqeq`): for
`0 < ρ₁ < ρ₂`, `h = ρ₂ − ρ₁`, a centre `Zw` with derivative `Zw'`, the repulsion `hbd` on the
sphere of radius `θ` and the limit gap `hlim`, the difference quotient
`(E_S(ρ₂, v p*_S(ρ₂)) − E_S(ρ₁, v p*_S(ρ₁)))/h` lies within `θ` of `Zw(v)` for every
`v ∈ [0, 1)`. -/
theorem wfaceS {ρ₁ ρ₂ θ : ℝ} {Zw Zw' : ℝ → Fin 2 → ℝ} (hρ₁ : 0 < ρ₁) (hlt : ρ₁ < ρ₂)
    (hZ : ∀ v i, HasDerivAt (fun x => Zw x i) (Zw' v i) v)
    (hbd : ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
      0 < FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) →
      ∑ i, (w i - Zw v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw v i) *
        ((pStarS ρ₂ * (FS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) i /
          FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂)) -
          pStarS ρ₁ * slS ρ₁ (v * pStarS ρ₁) i) / (ρ₂ - ρ₁) - Zw' v i))
    (hlim : ∑ i, ((critSv ρ₂ i - critSv ρ₁ i) / (ρ₂ - ρ₁) - Zw 1 i) ^ 2 < θ ^ 2) :
    ∀ v ∈ Ico (0 : ℝ) 1, ∑ i, ((stS ρ₂ (v * pStarS ρ₂) i - stS ρ₁ (v * pStarS ρ₁) i) /
      (ρ₂ - ρ₁) - Zw v i) ^ 2 < θ ^ 2 := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hlt
  exact wface_branch (F := FS ρ₂) (Fp := FpS ρ₂) (sub_pos.2 hlt) (pStarS_pos hρ₁)
    (pStarS_pos hρ₂) hZ (stS_deriv hρ₁)
    (fun q hq i => by simpa [slS_eq] using stS_deriv hρ₂ q hq i) (FpS_pos hρ₂)
    (stS_tendsto hρ₁) (stS_tendsto hρ₂) hbd hlim

/-- **The `w` face of the asymmetric pair tube** (Problem S1 `prob:ODE1pe`, Proposition 4 `prop:uniqeq1p`): as
`wfaceS` for the lower asymmetric branch. -/
theorem wfaceA {ρ₁ ρ₂ θ : ℝ} {Zw Zw' : ℝ → Fin 3 → ℝ} (hρ₁ : 0 < ρ₁) (hlt : ρ₁ < ρ₂)
    (hZ : ∀ v i, HasDerivAt (fun x => Zw x i) (Zw' v i) v)
    (hbd : ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 3 → ℝ,
      0 < FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) →
      ∑ i, (w i - Zw v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw v i) *
        ((pStarA ρ₂ * (FA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) i /
          FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂)) -
          pStarA ρ₁ * slA ρ₁ (v * pStarA ρ₁) i) / (ρ₂ - ρ₁) - Zw' v i))
    (hlim : ∑ i, ((critAv ρ₂ i - critAv ρ₁ i) / (ρ₂ - ρ₁) - Zw 1 i) ^ 2 < θ ^ 2) :
    ∀ v ∈ Ico (0 : ℝ) 1, ∑ i, ((stA ρ₂ (v * pStarA ρ₂) i - stA ρ₁ (v * pStarA ρ₁) i) /
      (ρ₂ - ρ₁) - Zw v i) ^ 2 < θ ^ 2 := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hlt
  exact wface_branch (F := FA ρ₂) (Fp := FpA ρ₂) (sub_pos.2 hlt) (pStarA_pos hρ₁)
    (pStarA_pos hρ₂) hZ (stA_deriv hρ₁)
    (fun q hq i => by simpa [slA_eq] using stA_deriv hρ₂ q hq i) (FpA_pos hρ₂)
    (stA_tendsto hρ₁) (stA_tendsto hρ₂) hbd hlim

/-! ## 4. All pairs of a window: `DDAtZero` -/

/-- A sum of squares below `θ²` bounds every term (`0 ≤ θ`). -/
theorem abs_le_of_sum_sq_lt {m : ℕ} {x : Fin m → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : ∑ i, x i ^ 2 < θ ^ 2) (i : Fin m) : |x i| ≤ θ := by
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
    Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  exact (abs_lt_of_sq_lt_sq (hi.trans_lt h) hθ).le

/-- **The symmetric `w` face for all pairs of `[a, b]` gives `DDAtZero eS0`**:
`wfaceS` at `v = 0` for every pair `ρ₁ < ρ₂`, with the centre `Zw ρ₁ h` (`h = ρ₂ − ρ₁`). -/
theorem ddAtZeroS {a b θ : ℝ} {Zw Zw' : ℝ → ℝ → ℝ → Fin 2 → ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hZ : ∀ ρ₁ h v i, HasDerivAt (fun x => Zw ρ₁ h x i) (Zw' ρ₁ h v i) v)
    (hbd : ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ → ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
      0 < FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) →
      ∑ i, (w i - Zw ρ₁ (ρ₂ - ρ₁) v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw ρ₁ (ρ₂ - ρ₁) v i) *
        ((pStarS ρ₂ * (FS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) i /
          FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂)) -
          pStarS ρ₁ * slS ρ₁ (v * pStarS ρ₁) i) / (ρ₂ - ρ₁) - Zw' ρ₁ (ρ₂ - ρ₁) v i))
    (hlim : ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
      ∑ i, ((critSv ρ₂ i - critSv ρ₁ i) / (ρ₂ - ρ₁) - Zw ρ₁ (ρ₂ - ρ₁) 1 i) ^ 2 < θ ^ 2) :
    DDAtZero eS0 a b (fun ρ₁ h => Zw ρ₁ h 0) θ := by
  intro ρ₁ h1 ρ₂ h2 hlt i
  have h := wfaceS (ha.trans_le h1.1) hlt (hZ ρ₁ (ρ₂ - ρ₁)) (hbd ρ₁ h1 ρ₂ h2 hlt)
    (hlim ρ₁ h1 ρ₂ h2 hlt) 0 ⟨le_rfl, one_pos⟩
  simpa [stS, eS0] using abs_le_of_sum_sq_lt hθ h i

/-- **The asymmetric `w` face for all pairs of `[a, b]` gives `DDAtZero eA0`**:
`wfaceA` at `v = 0`. -/
theorem ddAtZeroA {a b θ : ℝ} {Zw Zw' : ℝ → ℝ → ℝ → Fin 3 → ℝ} (ha : 0 < a) (hθ : 0 ≤ θ)
    (hZ : ∀ ρ₁ h v i, HasDerivAt (fun x => Zw ρ₁ h x i) (Zw' ρ₁ h v i) v)
    (hbd : ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ → ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 3 → ℝ,
      0 < FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) →
      ∑ i, (w i - Zw ρ₁ (ρ₂ - ρ₁) v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw ρ₁ (ρ₂ - ρ₁) v i) *
        ((pStarA ρ₂ * (FA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) i /
          FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂)) -
          pStarA ρ₁ * slA ρ₁ (v * pStarA ρ₁) i) / (ρ₂ - ρ₁) - Zw' ρ₁ (ρ₂ - ρ₁) v i))
    (hlim : ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
      ∑ i, ((critAv ρ₂ i - critAv ρ₁ i) / (ρ₂ - ρ₁) - Zw ρ₁ (ρ₂ - ρ₁) 1 i) ^ 2 < θ ^ 2) :
    DDAtZero eA0 a b (fun ρ₁ h => Zw ρ₁ h 0) θ := by
  intro ρ₁ h1 ρ₂ h2 hlt i
  have h := wfaceA (ha.trans_le h1.1) hlt (hZ ρ₁ (ρ₂ - ρ₁)) (hbd ρ₁ h1 ρ₂ h2 hlt)
    (hlim ρ₁ h1 ρ₂ h2 hlt) 0 ⟨le_rfl, one_pos⟩
  simpa [stA, eA0] using abs_le_of_sum_sq_lt hθ h i

end

end RevealingRR.RootBox
