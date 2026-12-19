import RevealingRR.N7bTubeInterface
import RevealingRR.TubeAtZero

/-!
# N7(b), piece E1-S: the C¹ tube of the symmetric branch (state and slopes)

The extended symmetric system (Problem 1 `prob:ODEsyme`, equations (32)–(34)
`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`, with the slope
coordinates of the `ρ_x` window of Proposition 8 `nprop:alleq`) is
`ė = F(e, p)`, `Ṡ = D_eF·S + ∂_pF − S λ(S)`, `ṗ = F^p(e, p)`, `λ(S) = D_eF^p·S + ∂_pF^p`,
`e = (e¹, e⁰)`, `S = (S¹, S⁰)`. Along a solution with `F^p ≠ 0` the quotient `S = F/F^p` solves
the slope equation (quotient rule, `hasDerivWithinAt_slope`); along the equilibrium path of Proposition 2
(`prop:uniqeq`) with prior `p̂ < p*_S` it converges to the stable eigenvector ratios
(`Symmetric.SymSM.tendsto_vf_ratio`, Lemma D.4 `lem:nunu`), which are a zero of the slope field
with `λ < 0` (`crit_of_eig`). The generic tube lemma (`Tube.path_in_tube`) then keeps the whole
extended path in the tube, in particular its starting point
`(E¹_S(p̂), E⁰_S(p̂), slopeS(p̂), slope0S(p̂))`.

Main results:
* `midpoint_symSE`, `pdSound_symSE`, `critZero_symSE`: the three algebraic inputs of
  `Tube.boundary_of`, `Tube.critInTube_of` (Gershgorin soundness for every size,
  `quadLB_of_gersh`);
* `critQSE_crit`: the closed form `CritQSE` of the `crit` field (a polynomial implication in
  `(q, S¹, S⁰)` with `e = (E1(q), q E1(q))`, `ρ = ρ_S(q)`); `critQSEnu_crit` the
  same from a univariate form in the stable eigenvalue `ν` (`CritQSEnu`);
* **`e1S : E1SStatement`**: `C1PriorStatementS` from `TubeIneqs symSE`.
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234

noncomputable section

/-! ## 1. The extended symmetric system -/

/-- The extended symmetric state on `[0, p*_S)`: `(E¹_S, E⁰_S, slopeS, slope0S)`, slopes `F/F^p`. -/
def stS4 (ρ p : ℝ) : Fin 4 → ℝ := ![E1S ρ p, E0S ρ p, slopeS ρ p, N7b.slope0S ρ p]

/-- `λ(e, S, p) = D_eF^p · S + ∂_pF^p` for the symmetric system (`F^p = (1 − p)(e⁰ − p e¹)`,
Problem 1 `prob:ODEsyme`, equation (34) `eq:ODEsyme-eq3`). -/
def lamS (p e1 e0 S1 S0 : ℝ) : ℝ := -p * (1 - p) * S1 + (1 - p) * S0 - (e0 - p * e1) - (1 - p) * e1

/-- **The slope field** `Ṡ = D_eF · S + ∂_pF − S λ` of the extended symmetric system, no division.
Its zeros with `λ < 0` at the critical point are the stable eigenvector ratios
`(μ¹/μ_p, μ⁰/μ_p)` (`crit_of_eig`). -/
def slopeFieldS (ρ p e1 e0 S1 S0 : ℝ) : Fin 2 → ℝ :=
  ![(e1 + ρ - p + 2 * p * e1) * S1 - e1 * (1 - e1) - S1 * lamS p e1 e0 S1 S0,
    (-e1 + p * e0) * S1 + (e0 + ρ + p * e1) * S0 + e1 * e0 - S0 * lamS p e1 e0 S1 S0]

/-- `D_x h` for `h = F_ext − z F^p`, `x = (e¹, e⁰, S¹, S⁰)` (verified: `midpoint_symSE`). -/
def DhSE (ρ : ℝ) (e : Fin 4 → ℝ) (p : ℝ) (z : Fin 4 → ℝ) : Fin 4 → Fin 4 → ℝ :=
  let e1 := e 0; let e0 := e 1; let S1 := e 2; let S0 := e 3
  let A11 := e1 + ρ - p + 2 * p * e1
  let lam := lamS p e1 e0 S1 S0
  let g0 := -p * (1 - p); let g1 := (1 - p)
  !![A11 - z 0 * g0, -(z 0 * g1), 0, 0;
    (-e1 + p * e0) - z 1 * g0, (e0 + ρ + p * e1) - z 1 * g1, 0, 0;
    (2 * S1 - 1 + 2 * e1) - z 2 * g0, S1 - z 2 * g1, A11 - lam + p * (1 - p) * S1, -(1 - p) * S1;
    (-S1 + e0 + (1 - p) * S0) - z 3 * g0, (p * S1 + 2 * S0 + e1) - z 3 * g1,
      (-e1 + p * e0) + p * (1 - p) * S0, (e0 + ρ + p * e1) - lam - (1 - p) * S0]

/-- **The extended symmetric system** as a `TubeSystem 4`. `crit` = the symmetric
critical point (as `symS.crit`, Lemma D.1 `lem:uniqueSSpp`) together with "`S` is a zero of the
slope field with `λ < 0`" (the stable eigenvector ratios, Lemma D.2 `lem:uniquenu`). -/
def symSE : TubeSystem 4 where
  Fe ρ e p := ![Symmetric.F1 ρ (e 0) (e 1) p, Symmetric.F0 ρ (e 0) (e 1) p,
    slopeFieldS ρ p (e 0) (e 1) (e 2) (e 3) 0, slopeFieldS ρ p (e 0) (e 1) (e 2) (e 3) 1]
  Fp ρ e p := Symmetric.Fp ρ (e 0) (e 1) p
  J ρ e p z := fun i j => (DhSE ρ e p z i j + DhSE ρ e p z j i) / 2
  pdTest M μ := GershTest M μ
  crit ρ e p := Symmetric.IsCritical ρ (e 0) (e 1) p ∧ 0 < e 0 ∧ e 0 < 1 ∧ 0 < e 1 ∧ e 1 < e 0 ∧
    0 < p ∧ p < 1 ∧ slopeFieldS ρ p (e 0) (e 1) (e 2) (e 3) 0 = 0 ∧
    slopeFieldS ρ p (e 0) (e 1) (e 2) (e 3) 1 = 0 ∧ lamS p (e 0) (e 1) (e 2) (e 3) < 0

/-- **The C¹ tube conclusion for the symmetric branch**: `p*_S ≤ p_max` and the
extended symmetric branch lies in the closed cube of radius `θ′` on `[0, p*_S)`. -/
def C1PriorStatementS (J : Set ℝ) (c : TubeCenter 4) (pmax θ' : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, 0 < ρ → pStarS ρ ≤ pmax ρ ∧
    ∀ p ∈ Ico 0 (pStarS ρ), ∀ i, |stS4 ρ p i - c.Z p ρ i| ≤ θ' ρ

/-- **E1-S**: `C1PriorStatementS` from `TubeIneqs symSE` (the analogue of
`F234.priorInTubeS` for the extended system). Proved below: `e1S`. -/
def E1SStatement : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter 4) (pmax θ₀ μ θ' R : ℝ → ℝ), c.IsDeriv →
    TubeIneqs symSE J c pmax θ₀ μ θ' R → C1PriorStatementS J c pmax θ'

/-! ## 2. Gershgorin's row test is sound for every size -/

/-- **Gershgorin's row test is sound** for a symmetric `m × m` matrix ((H2′);
generalises `Tube.quadLB_of_gersh2`, `quadLB_of_gersh3`): `2 dᵢ Mᵢⱼ dⱼ ≥ −|Mᵢⱼ|(dᵢ² + dⱼ²)` and the
symmetry of `M` give `dᵀMd ≥ Σᵢ (Mᵢᵢ − Σ_{j≠i} |Mᵢⱼ|) dᵢ²`. -/
theorem quadLB_of_gersh {m : ℕ} {M : Fin m → Fin m → ℝ} {μ : ℝ} (hs : ∀ i j, M i j = M j i)
    (h : GershTest M μ) : QuadLB M μ := by
  intro d
  set A : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, |M i j| with hA
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, |M i j| * d j ^ 2 =
      ∑ i, ∑ j ∈ Finset.univ.erase i, |M i j| * d i ^ 2 := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  have hrow : ∀ i, M i i * d i ^ 2 - (∑ j ∈ Finset.univ.erase i, |M i j| * d i ^ 2) / 2 -
      (∑ j ∈ Finset.univ.erase i, |M i j| * d j ^ 2) / 2 ≤ ∑ j, d i * M i j * d j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hle : -((∑ j ∈ Finset.univ.erase i, |M i j| * d i ^ 2) / 2 +
        (∑ j ∈ Finset.univ.erase i, |M i j| * d j ^ 2) / 2) ≤
        ∑ j ∈ Finset.univ.erase i, d i * M i j * d j := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := pair_lb (M i j) (d i) (d j)
      linarith
    have hii : d i * M i i * d i = M i i * d i ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hswap] at hsum
  have hA2 : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| * d i ^ 2 = A i * d i ^ 2 := fun i => by
    rw [hA, Finset.sum_mul]
  simp only [hA2] at hsum
  have hgi : ∀ i, μ * d i ^ 2 ≤ M i i * d i ^ 2 - A i * d i ^ 2 := fun i => by
    have := h i
    nlinarith [sq_nonneg (d i)]
  have hg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgi i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hg
  unfold quadForm
  linarith

/-! ## 3. The algebraic inputs of the tube lemma for `symSE` -/

/-- **Exact midpoint identity for the extended symmetric system** (`DhSE` is exactly `D_x h`, `h`
quadratic in `x`). -/
theorem midpoint_symSE : MidpointProp symSE := by
  intro ρ p e d zp
  simp only [TubeSystem.h, symSE, quadForm, DhSE, Fin.sum_univ_four, Pi.add_apply,
    Symmetric.F1, Symmetric.F0, Symmetric.Fp, slopeFieldS, lamS, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- `symSE.J` is symmetric. -/
theorem J_symm_SE (ρ p : ℝ) (e z : Fin 4 → ℝ) (i j : Fin 4) :
    symSE.J ρ e p z i j = symSE.J ρ e p z j i := by
  simp only [symSE, add_comm]

/-- The extended symmetric system's test (Gershgorin, `4 × 4`) is sound. -/
theorem pdSound_symSE : PDSoundProp symSE := fun ρ p _ e zp h =>
  quadLB_of_gersh (J_symm_SE ρ p e zp) h

/-- The extended critical point is a zero of the extended field (Lemma D.1 `lem:uniqueSSpp`
and the slope-field equations in `symSE.crit`). -/
theorem critZero_symSE : CritZeroProp symSE := by
  intro ρ e p h
  obtain ⟨⟨h1, h0, hp⟩, -, -, -, -, -, -, hs1, hs0, -⟩ := h
  refine ⟨fun i => ?_, hp⟩
  fin_cases i
  · exact h1
  · exact h0
  · exact hs1
  · exact hs0

/-- **Boundary repulsion, extended symmetric system**. -/
theorem boundary_symSE : BoundaryStatement symSE := boundary_of midpoint_symSE pdSound_symSE

/-- **Lemma C replaced, extended symmetric system**: the extended critical
point is in the open tube. -/
theorem critInTube_symSE : CritInTubeStatement symSE :=
  critInTube_of midpoint_symSE pdSound_symSE critZero_symSE fun _ _ _ h => h.2.2.2.2.2.1.le

/-! ## 4. The slopes along a solution: quotient rule and eigenvector limit -/

section Path

variable {ρ : ℝ} {e1 e0 p : ℝ → ℝ} {s : Set ℝ} {t d1 d0 dp : ℝ}

/-- Time derivative of `F^p_S` (equation (34), `eq:ODEsyme-eq3`) along a differentiable path. -/
theorem hasDerivWithinAt_Fp_comp (h1 : HasDerivWithinAt e1 d1 s t)
    (h0 : HasDerivWithinAt e0 d0 s t) (hp : HasDerivWithinAt p dp s t) :
    HasDerivWithinAt (fun u => Symmetric.Fp ρ (e1 u) (e0 u) (p u))
      (-dp * (e0 t - p t * e1 t) + (1 - p t) * (d0 - (dp * e1 t + p t * d1))) s t := by
  have := ((hasDerivWithinAt_const t s (1 : ℝ)).sub hp).mul (h0.sub (hp.mul h1))
  convert this using 1
  · funext u; simp [Symmetric.Fp]
  · simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- **The quotient rule for the slopes** (Problem 1 `prob:ODEsyme`): along a
solution of (32)–(34) with `F^p ≠ 0`, `S = (F¹/F^p, F⁰/F^p)` solves `Ṡ = slopeFieldS`. -/
theorem hasDerivWithinAt_slope
    (h1 : HasDerivWithinAt e1 (Symmetric.F1 ρ (e1 t) (e0 t) (p t)) s t)
    (h0 : HasDerivWithinAt e0 (Symmetric.F0 ρ (e1 t) (e0 t) (p t)) s t)
    (hp : HasDerivWithinAt p (Symmetric.Fp ρ (e1 t) (e0 t) (p t)) s t)
    (hne : Symmetric.Fp ρ (e1 t) (e0 t) (p t) ≠ 0) :
    HasDerivWithinAt
        (fun u => Symmetric.F1 ρ (e1 u) (e0 u) (p u) / Symmetric.Fp ρ (e1 u) (e0 u) (p u))
        (slopeFieldS ρ (p t) (e1 t) (e0 t)
          (Symmetric.F1 ρ (e1 t) (e0 t) (p t) / Symmetric.Fp ρ (e1 t) (e0 t) (p t))
          (Symmetric.F0 ρ (e1 t) (e0 t) (p t) / Symmetric.Fp ρ (e1 t) (e0 t) (p t)) 0) s t ∧
      HasDerivWithinAt
        (fun u => Symmetric.F0 ρ (e1 u) (e0 u) (p u) / Symmetric.Fp ρ (e1 u) (e0 u) (p u))
        (slopeFieldS ρ (p t) (e1 t) (e0 t)
          (Symmetric.F1 ρ (e1 t) (e0 t) (p t) / Symmetric.Fp ρ (e1 t) (e0 t) (p t))
          (Symmetric.F0 ρ (e1 t) (e0 t) (p t) / Symmetric.Fp ρ (e1 t) (e0 t) (p t)) 1) s t := by
  have hF1 := Symmetric.hasDerivWithinAt_F1_comp (r := ρ) (e0 := e0) h1 hp
  have hF0 := Symmetric.hasDerivWithinAt_F0_comp (r := ρ) h1 h0 hp
  have hFp := hasDerivWithinAt_Fp_comp (ρ := ρ) h1 h0 hp
  refine ⟨(hF1.div hFp hne).congr_deriv ?_, (hF0.div hFp hne).congr_deriv ?_⟩
  · simp only [slopeFieldS, lamS, Matrix.cons_val_zero]
    field_simp
    ring
  · simp only [slopeFieldS, lamS, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
    ring

end Path

/-- **The stable eigenvector ratios are the extended critical point** (Lemma D.2 `lem:uniquenu`,
Lemma D.4 `lem:nunu`): for the stable eigenvector `μ` of the Jacobian at the
symmetric critical point (eigenvalue `λ < 0`, `μ_p ≠ 0`), `S = (μ¹/μ_p, μ⁰/μ_p)` is a zero of the
slope field with `lamS(S) = λ < 0`. -/
theorem crit_of_eig {ρ e1s e0s ps : ℝ} (C : Symmetric.SymSM ρ e1s e0s ps)
    (hcs : Symmetric.IsCritical ρ e1s e0s ps ∧ 0 < e1s ∧ e1s < 1 ∧ 0 < e0s ∧ e0s < e1s ∧
      0 < ps ∧ ps < 1) :
    symSE.crit ρ ![e1s, e0s, C.μ 0 / C.μ 2, C.μ 1 / C.μ 2] ps := by
  have hμ := C.hμp
  have r0 := congrFun C.heig 0
  have r1 := congrFun C.heig 1
  have r2 := congrFun C.heig 2
  simp only [Matrix.mulVec, dotProduct, Symmetric.jac, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_three,
    Matrix.cons_val_one, zero_mul, add_zero, Matrix.cons_val, neg_mul, Pi.smul_apply,
    smul_eq_mul] at r0 r1 r2
  have hlam : lamS ps e1s e0s (C.μ 0 / C.μ 2) (C.μ 1 / C.μ 2) = C.lam := by
    unfold lamS
    field_simp
    linear_combination r2
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hcs
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val, slopeFieldS]
    rw [hlam]
    field_simp
    linear_combination r0
  · simp only [Matrix.cons_val, slopeFieldS]
    rw [hlam]
    field_simp
    linear_combination r1
  · simp only [Matrix.cons_val]
    rw [hlam]
    exact C.hlam

/-! ## 5. The extended branch lies in the tube (piece E1-S) -/

/-- **The extended symmetric branch at a prior below `p*_S` lies in the open tube** (Proposition 2
`prop:uniqeq`, Lemma D.3 `lem:SalltoSS`, Proposition 3 `prop:eincdec` for `F^p > 0`, Lemma D.4
`lem:nunu` for the slope limits): along `solS ρ p̂` the extended path
`(e¹, e⁰, F¹/F^p, F⁰/F^p)` solves the extended system, converges to the extended critical point
`crit_of_eig`, and has `p` increasing, so `Tube.path_in_tube` applies; at `t = 0` it is
`stS4 ρ p̂`. -/
theorem lowerSE_in_tube {J : Set ℝ} {c : TubeCenter 4} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symSE J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) {ph : ℝ} (hph : ph ∈ Ico 0 (pStarS ρ)) :
    sqDist (stS4 ρ ph) (c.Z ph ρ) < θ' ρ ^ 2 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  set e1 := (solS ρ ph).1 with he1d
  set e0 := (solS ρ ph).2.1 with he0d
  set p := (solS ρ ph).2.2 with hpdef
  have h : Symmetric.Prob1Sol ρ ph e1 e0 p := solS_spec hSM hρ hph
  have hcs := critS_spec hρ
  obtain ⟨hcr, he1, -, -, -, hps0, hps1⟩ := id hcs
  obtain ⟨he1l, he0l, hpl, hmono⟩ := Symmetric.lem_SalltoSS hρ h hcr he1 hps0.le hps1
  obtain ⟨-, -, -, -, -, -, hpd⟩ :=
    Symmetric.prop_eincdec hSM hρ hcr he1 hps0.le hps1 hph.1 hph.2 h
  obtain ⟨C⟩ := Symmetric.symSM_of_statement hSM hρ hcr he1 hps0.le hps1
  set E : ℝ → Fin 4 → ℝ := fun u =>
    ![e1 u, e0 u, Symmetric.F1 ρ (e1 u) (e0 u) (p u) / Symmetric.Fp ρ (e1 u) (e0 u) (p u),
      Symmetric.F0 ρ (e1 u) (e0 u) (p u) / Symmetric.Fp ρ (e1 u) (e0 u) (p u)] with hE
  -- the extended path solves the extended system (quotient rule, `F^p > 0`)
  have hder : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun u => E u i) (symSE.Fe ρ (E t) (p t) i) (Ici 0) t := by
    intro t ht i
    obtain ⟨hs1, hs0⟩ :=
      hasDerivWithinAt_slope (h.d1 t ht) (h.d0 t ht) (h.dp t ht) (hpd t ht).1.ne'
    fin_cases i
    · exact h.d1 t ht
    · exact h.d0 t ht
    · exact hs1
    · exact hs0
  -- the slopes converge to the stable eigenvector ratios (tangency, Lemma D.4 `lem:nunu`)
  have hY := fun t (ht : 0 ≤ t) => h.vec_deriv (r := ρ) ht
  have hlim := h.tendsto_vec hρ hcr he1 hps0.le hps1
  have hne : ∀ᶠ t in atTop, Symmetric.Prob1Sol.X e1 e0 p t ≠
      Symmetric.vec3 (critS ρ).1 (critS ρ).2.1 (critS ρ).2.2 := by
    filter_upwards [eventually_ge_atTop 0] with t ht heq
    have := (hpd t ht).1
    have h2 : Symmetric.Fp ρ (e1 t) (e0 t) (p t) =
        Symmetric.vf ρ (Symmetric.Prob1Sol.X e1 e0 p t) 2 := rfl
    rw [h2, heq, Symmetric.vf_crit hcr] at this
    exact lt_irrefl _ this
  have r1 := C.tendsto_vf_ratio 0 2 C.hμp hY hlim hne
  have r0 := C.tendsto_vf_ratio 1 2 C.hμp hY hlim hne
  have hEl : ∀ i, Tendsto (fun t => E t i) atTop
      (𝓝 (![(critS ρ).1, (critS ρ).2.1, C.μ 0 / C.μ 2, C.μ 1 / C.μ 2] i)) := by
    intro i
    fin_cases i
    · exact he1l
    · exact he0l
    · exact r1
    · exact r0
  have hpath := path_in_tube (S := symSE) tubeLemma boundary_symSE critInTube_symSE hc hT hρJ
    (fun i => fun t ht => (hder t ht i).continuousWithinAt) h.cont_p
    (fun t ht i => (hder t ht i).mono (Ici_subset_Ici.2 ht))
    (fun t ht => (h.dp t ht).mono (Ici_subset_Ici.2 ht))
    (fun t ht => (h.cons t ht).2.2.2.2.1) (hmono hph.2).monotoneOn hEl hpl
    (crit_of_eig C hcs) 0 le_rfl
  have hp0 : p 0 = ph := h.init
  have hst : stS4 ρ ph = E 0 := by
    have hne' : ph ≠ pStarS ρ := hph.2.ne
    funext i
    fin_cases i <;>
      simp [stS4, hE, E1S, E0S, slopeS, N7b.slope0S, hne', hp0, he1d, he0d]
  rw [hst]
  rwa [hp0] at hpath

/-- **Piece E1-S** (Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`, Lemma D.4
`lem:nunu`; used for `N7b.RhoXCert`, Proposition 8 `nprop:alleq`): every certified extended symmetric
tube contains `(E¹_S, E⁰_S, slopeS, slope0S)` on `[0, p*_S)` in its closed cube, and
`p*_S ≤ p_max` (the extended critical point `crit_of_eig` satisfies the `crit` field). -/
theorem e1S : E1SStatement := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ
  have hθ := (hT.consts ρ hρJ).1
  refine ⟨?_, fun p hp i => ?_⟩
  · have hcs := critS_spec hρ
    obtain ⟨hcr, he1, -, -, -, hps0, hps1⟩ := id hcs
    obtain ⟨C⟩ := Symmetric.symSM_of_statement RevealingRR.oneDimStableManifoldStatement hρ hcr
      he1 hps0.le hps1
    exact (hT.crit ρ hρJ _ _ (crit_of_eig C hcs)).1
  · have h := abs_lt_of_sqDist_lt hθ.le (lowerSE_in_tube hc hT hρJ hρ hp) i
    exact abs_le.2 ⟨h.1.le, h.2.le⟩

/-! ## 6. The `crit` field in closed form (what the certificate checks) -/

/-- **(H3′) for the extended symmetric system, closed form in `(q, S¹, S⁰)`** (as in
`Tube.CritQS`): at `q ∈ (0, 1)`, `ρ = ρ_S(q)`, `e = (E1(q), q E1(q))`, every zero
`(S¹, S⁰)` of the slope field with `λ < 0` is within `R` of the centre, and `q ≤ p_max`. A
polynomial implication in `(q, S¹, S⁰)` after clearing the denominator of `E1`, `ρ_S`. -/
def CritQSE (J : Set ℝ) (c : TubeCenter 4) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, rhoSq q ∈ J → ∀ S1 S0 : ℝ,
    slopeFieldS (rhoSq q) q (E1q q) (q * E1q q) S1 S0 0 = 0 →
    slopeFieldS (rhoSq q) q (E1q q) (q * E1q q) S1 S0 1 = 0 →
    lamS q (E1q q) (q * E1q q) S1 S0 < 0 →
      q ≤ pmax (rhoSq q) ∧
        sqDist ![E1q q, q * E1q q, S1, S0] (c.Z q (rhoSq q)) ≤ R (rhoSq q) ^ 2

/-- **`CritQSE` gives the `crit` field of `TubeIneqs symSE`** (Lemma D.1 `lem:uniqueSSpp` via
`Tube.critS_q`: every symmetric critical point is the closed-form point at `q = p*`). -/
theorem critQSE_crit {J : Set ℝ} {c : TubeCenter 4} {pmax R : ℝ → ℝ} (hq : CritQSE J c pmax R) :
    ∀ ρ ∈ J, ∀ (e : Fin 4 → ℝ) (p : ℝ), symSE.crit ρ e p →
      p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) ≤ R ρ ^ 2 := by
  intro ρ hρ e p hcrit
  obtain ⟨hC, he0, he0', -, -, hp, hp1, hs1, hs0, hl⟩ := hcrit
  obtain ⟨h1, h2, h3⟩ := critS_q hC he0 he0' hp hp1
  subst h3
  have he : ![E1q p, p * E1q p, e 2, e 3] = e := by
    funext i; fin_cases i
    · simp [h2]
    · simp [h1, h2]
    · simp
    · simp
  rw [h1, h2] at hs1 hs0 hl
  have := hq p ⟨hp, hp1⟩ hρ (e 2) (e 3) hs1 hs0 hl
  rwa [he] at this

/-- The stable slope `S¹` as a function of the eigenvalue `ν` (first row of `(J_S − ν)[S; 1] = 0`
at the closed-form critical point, `ρ = ρ_S(q)`). -/
def slope1Nu (q ν : ℝ) : ℝ :=
  E1q q * (1 - E1q q) / (E1q q + rhoSq q - q + 2 * q * E1q q - ν)

/-- The stable slope `S⁰` as a function of `ν` (second row of `(J_S − ν)[S; 1] = 0`). -/
def slope0Nu (q ν : ℝ) : ℝ :=
  -((-E1q q + q * (q * E1q q)) * slope1Nu q ν + E1q q * (q * E1q q)) /
    (q * E1q q + rhoSq q + q * E1q q - ν)

/-- **(H3′) for the extended symmetric system, univariate in the eigenvalue** (Lemma D.2
`lem:uniquenu`: `ν` is the negative root of the characteristic cubic, here written as the rational
equation `ν = λ(S(ν))`): at `q ∈ (0, 1)`, `ρ = ρ_S(q)`, every `ν < 0` with
`ν = lamS(slope1Nu q ν, slope0Nu q ν)` (and the first denominator nonzero) gives a point within `R`
of the centre, and `q ≤ p_max`. -/
def CritQSEnu (J : Set ℝ) (c : TubeCenter 4) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, rhoSq q ∈ J → ∀ ν : ℝ, ν < 0 →
    E1q q + rhoSq q - q + 2 * q * E1q q - ν ≠ 0 →
    ν = lamS q (E1q q) (q * E1q q) (slope1Nu q ν) (slope0Nu q ν) →
      q ≤ pmax (rhoSq q) ∧
        sqDist ![E1q q, q * E1q q, slope1Nu q ν, slope0Nu q ν] (c.Z q (rhoSq q)) ≤
          R (rhoSq q) ^ 2

/-- `CritQSEnu` implies `CritQSE`: a zero `S` of the slope field with `ν = λ(S) < 0` is
`(slope1Nu q ν, slope0Nu q ν)`, because `S¹(A₁₁ − ν) = e¹(1 − e¹) > 0` and
`A₂₂ − ν > 0` (`A₂₂ = e⁰ + ρ + q e¹ = (1 − q⁴)/(2q(1 + q − q²)) > 0`). -/
theorem critQSE_of_nu {J : Set ℝ} {c : TubeCenter 4} {pmax R : ℝ → ℝ}
    (hq : CritQSEnu J c pmax R) : CritQSE J c pmax R := by
  intro q hq01 hρ S1 S0 hs1 hs0 hl
  obtain ⟨hq0, hq1⟩ := hq01
  set ν := lamS q (E1q q) (q * E1q q) S1 S0 with hν
  have hden : 0 < 1 + q - q ^ 2 := by nlinarith
  have hE0 : 0 < E1q q := by unfold E1q; apply div_pos <;> nlinarith
  have hE1 : E1q q < 1 := by unfold E1q; rw [div_lt_one hden]; nlinarith
  have hA22 : 0 < q * E1q q + rhoSq q + q * E1q q := by
    have : q * E1q q + rhoSq q + q * E1q q = (1 - q ^ 4) / (2 * q * (1 + q - q ^ 2)) := by
      unfold E1q rhoSq; field_simp; ring
    rw [this]; apply div_pos
    · nlinarith [pow_pos hq0 2, pow_pos hq0 4, pow_lt_one₀ hq0.le hq1 (by norm_num : 4 ≠ 0)]
    · positivity
  simp only [slopeFieldS, Matrix.cons_val_zero, Matrix.cons_val_one] at hs1 hs0
  rw [← hν] at hs1 hs0
  have hS1 : S1 * (E1q q + rhoSq q - q + 2 * q * E1q q - ν) = E1q q * (1 - E1q q) := by
    linear_combination hs1
  have hpos : 0 < E1q q * (1 - E1q q) := mul_pos hE0 (by linarith)
  have hA11 : E1q q + rhoSq q - q + 2 * q * E1q q - ν ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hS1; linarith
  have hS1' : S1 = slope1Nu q ν := by
    unfold slope1Nu; rw [eq_div_iff hA11]; linear_combination hS1
  have hA22' : q * E1q q + rhoSq q + q * E1q q - ν ≠ 0 := by linarith
  have hS0' : S0 = slope0Nu q ν := by
    unfold slope0Nu; rw [eq_div_iff hA22', ← hS1']; linear_combination hs0
  have := hq q ⟨hq0, hq1⟩ hρ ν hl hA11 (by rw [← hS1', ← hS0'])
  rwa [← hS1', ← hS0'] at this

/-- **`TubeIneqs symSE` from the box inequalities, (H4) and the closed form `CritQSE`**
(as `Tube.TubeBoxIneqs.tubeIneqsS`): what the certificate checks for an extended symmetric tube. -/
theorem tubeIneqsSE_of_box {J : Set ℝ} {c : TubeCenter 4} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (h : TubeBoxIneqs symSE J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQSE J c pmax R) : TubeIneqs symSE J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQSE_crit hq⟩

/-- **E1-S from the certificate's checks**: the box inequalities (H1), (H2′)
of `symSE`, the constants (H4) and the closed form `CritQSE` give `C1PriorStatementS`. -/
theorem c1PriorS_of_box {J : Set ℝ} {c : TubeCenter 4} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (h : TubeBoxIneqs symSE J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQSE J c pmax R) : C1PriorStatementS J c pmax θ' :=
  e1S J c pmax θ₀ μ θ' R hc (tubeIneqsSE_of_box h hk hq)

end

end RevealingRR.N7bT
