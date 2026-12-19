import RevealingRR.N7bC1Tube

/-!
# The `C¹` tubes with a weighted Gershgorin test (pieces E1-S, E1 for any sound test)

A floating-point test shows that the plain Gershgorin row test of `symSE`/`symAE` fails at the root
window `J_N = [0.1113, 0.1114]` of Proposition 8 (`nprop:alleq`; N1, Lemma F.1
`nlem:singleCrossing`), although the symmetric part of the Jacobian is positive definite there: the
row sums of the slope rows are too large. The **weighted row test**
`μ + Σ_{j≠i} |M_ij| d_j/d_i ≤ M_ii` (one positive weight vector `d` per tube) passes everywhere with
room. It is sound for symmetric `M` (`quadLB_of_wgersh`), because
`2|M_ij x_i x_j| ≤ |M_ij| (x_i² d_j/d_i + x_j² d_i/d_j)`.

Nothing else changes: same fields, same centre, same unweighted tube `|x − Z| < θ′`, same `crit`
predicate. So the E1 proofs of `N7bC1TubeS.lean` and `N7bC1Tube.lean` are generalised here over the
test (`symSEt T`, `symAEt T`: the systems with `pdTest := T`, everything else definitionally that of
`symSE`, `symAE`), for every `T` that is sound (`PDSoundProp`). The existing theorems `e1S`, `e1`
are re-derived as instances (`e1S_rederived`, `e1_rederived`); the existing files are unchanged.

Main results:
* `Tube.WGershTest`, `Tube.quadLB_of_wgersh` (weighted Gershgorin, any size, symmetric `M`);
* `symSEw d`, `symAEw d` (the weighted systems) and their soundness `pdSound_symSEw`,
  `pdSound_symAEw` (for `0 < d i`);
* **`e1Sw`**: `C1PriorStatementS` from `TubeIneqs (symSEw d)`; **`e1w`**: `C1PriorStatement` from
  `TubeIneqs (symAEw d)`; their box forms `c1PriorSw_of_box`, `c1PriorAw_of_box` (with the closed
  forms `CritQSE`, `CritQAE`);
* `pStarA_le_pmax_t`: the tube's `crit` field gives `p*_{BA} ≤ p_max`.
-/

namespace RevealingRR.Tube

open Set

/-! ## 1. The weighted Gershgorin row test and its soundness -/

/-- **Weighted Gershgorin row test**: with weights `d` (positive in every
use), `μ + Σ_{j≠i} |M_ij| d_j/d_i ≤ M_ii` for every row. With `d = 1` it is `GershTest`
(`wgersh_one`). Used by the root-box tubes of Proposition 8 `nprop:alleq` (N1, N3,
Lemma F.1 `nlem:singleCrossing`). -/
def WGershTest {m : ℕ} (d : Fin m → ℝ) (M : Fin m → Fin m → ℝ) (μ : ℝ) : Prop :=
  ∀ i, μ + ∑ j ∈ Finset.univ.erase i, |M i j| * (d j / d i) ≤ M i i

/-- Unit weights give the plain row test (the tubes of Proposition 8 `nprop:alleq`). -/
theorem wgersh_one {m : ℕ} (M : Fin m → Fin m → ℝ) (μ : ℝ) :
    WGershTest (fun _ => (1 : ℝ)) M μ ↔ GershTest M μ := by
  simp [WGershTest, GershTest]

/-- The weighted off-diagonal estimate: `2xMy ≥ −|M|(x² b/a + y² a/b)` for `a, b > 0`
(`pair_lb` at `(x b, y a)`, divided by `a b`; root-box tubes of Proposition 8 `nprop:alleq`). -/
theorem pair_lb_w (M x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    -(|M| * (x ^ 2 * (b / a) + y ^ 2 * (a / b))) ≤ 2 * (x * M * y) := by
  have h := pair_lb M (x * b) (y * a)
  have hab : 0 < a * b := mul_pos ha hb
  refine le_of_mul_le_mul_right ?_ hab
  have e1 : -(|M| * (x ^ 2 * (b / a) + y ^ 2 * (a / b))) * (a * b) =
      -(|M| * ((x * b) ^ 2 + (y * a) ^ 2)) := by
    field_simp
  have e2 : 2 * (x * M * y) * (a * b) = 2 * (x * b * M * (y * a)) := by ring
  rw [e1, e2]
  exact h

/-- **The weighted Gershgorin row test is sound** for a symmetric `m × m` matrix and positive
weights (the weighted form of `N7bT.quadLB_of_gersh`): summing
`2 x_i M_ij x_j ≥ −|M_ij| (x_i² d_j/d_i + x_j² d_i/d_j)` over `i ≠ j` and using the symmetry of `M`
gives `xᵀMx ≥ Σᵢ (M_ii − Σ_{j≠i} |M_ij| d_j/d_i) x_i²`. Used for Proposition 8 `nprop:alleq`
(`nlem:singleCrossing`). -/
theorem quadLB_of_wgersh {m : ℕ} {d : Fin m → ℝ} {M : Fin m → Fin m → ℝ} {μ : ℝ}
    (hd : ∀ i, 0 < d i) (hs : ∀ i j, M i j = M j i) (h : WGershTest d M μ) : QuadLB M μ := by
  intro x
  set A : Fin m → ℝ := fun i => ∑ j ∈ Finset.univ.erase i, |M i j| * (d j / d i) with hA
  have hswap : ∑ i, ∑ j ∈ Finset.univ.erase i, |M i j| * (x j ^ 2 * (d i / d j)) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 * (d j / d i)) := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  have hrow : ∀ i, M i i * x i ^ 2 -
      (∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 * (d j / d i))) / 2 -
      (∑ j ∈ Finset.univ.erase i, |M i j| * (x j ^ 2 * (d i / d j))) / 2 ≤
        ∑ j, x i * M i j * x j := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hle : -((∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 * (d j / d i))) / 2 +
        (∑ j ∈ Finset.univ.erase i, |M i j| * (x j ^ 2 * (d i / d j))) / 2) ≤
        ∑ j ∈ Finset.univ.erase i, x i * M i j * x j := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      have := pair_lb_w (M i j) (x i) (x j) (d i) (d j) (hd i) (hd j)
      linarith
    have hii : x i * M i i * x i = M i i * x i ^ 2 := by ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, hswap] at hsum
  have hA2 : ∀ i, ∑ j ∈ Finset.univ.erase i, |M i j| * (x i ^ 2 * (d j / d i)) =
      A i * x i ^ 2 := fun i => by
    rw [hA, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hA2] at hsum
  have hgi : ∀ i, μ * x i ^ 2 ≤ M i i * x i ^ 2 - A i * x i ^ 2 := fun i => by
    have := h i
    nlinarith [sq_nonneg (x i)]
  have hg := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hgi i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hg
  unfold quadForm
  linarith

end RevealingRR.Tube

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234

noncomputable section

/-! ## 2. The extended systems with any test, and with the weighted test -/

/-- The extended symmetric system `symSE` (Problem 1 `prob:ODEsyme` with slopes) with the
positivity test `T` (fields `Fe`, `Fp`, `J`, `crit` are those of `symSE`). -/
def symSEt (T : (Fin 4 → Fin 4 → ℝ) → ℝ → Prop) : TubeSystem 4 := { symSE with pdTest := T }

/-- The extended asymmetric system `symAE` (Problem S1 `prob:ODE1pe` with slopes) with the
positivity test `T`. -/
def symAEt (T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop) : TubeSystem 6 := { symAE with pdTest := T }

/-- **`symSE` with the weighted Gershgorin test** (weights `d`, one
rational vector per tube; root window of N1, Lemma F.1 `nlem:singleCrossing`, Proposition 8
`nprop:alleq`). -/
def symSEw (d : Fin 4 → ℝ) : TubeSystem 4 := symSEt (WGershTest d)

/-- **`symAE` with the weighted Gershgorin test** (root windows of
N1, N3, Lemma F.1 `nlem:singleCrossing`, Proposition 8 `nprop:alleq`). -/
def symAEw (d : Fin 6 → ℝ) : TubeSystem 6 := symAEt (WGershTest d)

/-- `symSEw d` is `symSE` with `pdTest := WGershTest d` (`prob:ODEsyme`). -/
theorem symSEw_eq (d : Fin 4 → ℝ) : symSEw d = { symSE with pdTest := WGershTest d } := rfl

/-- `symAEw d` is `symAE` with `pdTest := WGershTest d` (`prob:ODE1pe`). -/
theorem symAEw_eq (d : Fin 6 → ℝ) : symAEw d = { symAE with pdTest := WGershTest d } := rfl

/-- `symSE` is the instance of `symSEt` with Gershgorin's test (`prob:ODEsyme`). -/
theorem symSE_eq_t : symSE = symSEt fun M μ => GershTest M μ := rfl

/-- `symAE` is the instance of `symAEt` with Gershgorin's test (`prob:ODE1pe`). -/
theorem symAE_eq_t : symAE = symAEt fun M μ => GershTest M μ := rfl

/-- The midpoint identity does not see the test (`midpoint_symSE`; `prob:ODEsyme`). -/
theorem midpoint_symSEt (T : (Fin 4 → Fin 4 → ℝ) → ℝ → Prop) : MidpointProp (symSEt T) :=
  midpoint_symSE

/-- The midpoint identity does not see the test (`midpoint_symAE`; `prob:ODE1pe`). -/
theorem midpoint_symAEt (T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop) : MidpointProp (symAEt T) :=
  midpoint_symAE

/-- The extended critical point is a zero of the field (`critZero_symSE`; Lemma D.1
`lem:uniqueSSpp`). -/
theorem critZero_symSEt (T : (Fin 4 → Fin 4 → ℝ) → ℝ → Prop) : CritZeroProp (symSEt T) :=
  critZero_symSE

/-- The extended critical point is a zero of the field (`critZero_symAE`; Lemma E.1
`lem:uniqueSS1p`). -/
theorem critZero_symAEt (T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop) : CritZeroProp (symAEt T) :=
  critZero_symAE

/-- The weighted test of the extended symmetric system is sound (positive weights; tubes of
Proposition 8 `nprop:alleq`). -/
theorem pdSound_symSEw {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) : PDSoundProp (symSEw d) :=
  fun ρ p _ e zp h => quadLB_of_wgersh hd (J_symm_SE ρ p e zp) h

/-- The weighted test of the extended asymmetric system is sound (positive weights; tubes of
Proposition 8 `nprop:alleq`). -/
theorem pdSound_symAEw {d : Fin 6 → ℝ} (hd : ∀ i, 0 < d i) : PDSoundProp (symAEw d) :=
  fun ρ p _ e zp h => quadLB_of_wgersh hd (J_symm_AE ρ p e zp) h

/-! ## 3. Piece E1-S for any sound test -/

/-- **The extended symmetric branch at a prior below `p*_S` lies in the open tube, any sound
test** (`lowerSE_in_tube` with `symSEt T`; Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`,
Proposition 3 `prop:eincdec`, Lemma D.4 `lem:nunu`). -/
theorem lowerSE_in_tube_t {T : (Fin 4 → Fin 4 → ℝ) → ℝ → Prop} (hP : PDSoundProp (symSEt T))
    {J : Set ℝ} {c : TubeCenter 4} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs (symSEt T) J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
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
  have hder : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun u => E u i) ((symSEt T).Fe ρ (E t) (p t) i) (Ici 0) t := by
    intro t ht i
    obtain ⟨hs1, hs0⟩ :=
      hasDerivWithinAt_slope (h.d1 t ht) (h.d0 t ht) (h.dp t ht) (hpd t ht).1.ne'
    fin_cases i
    · exact h.d1 t ht
    · exact h.d0 t ht
    · exact hs1
    · exact hs0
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
  have hpath := path_in_tube (S := symSEt T) tubeLemma (boundary_of (midpoint_symSEt T) hP)
    (critInTube_of (midpoint_symSEt T) hP (critZero_symSEt T) fun _ _ _ h => h.2.2.2.2.2.1.le)
    hc hT hρJ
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

/-- **Piece E1-S for any sound test** (`e1S` with `symSEt T`; Proposition 2
`prop:uniqeq`, Lemma D.3 `lem:SalltoSS`, Lemma D.4 `lem:nunu`; Proposition 8 `nprop:alleq`). -/
theorem e1S_t {T : (Fin 4 → Fin 4 → ℝ) → ℝ → Prop} (hP : PDSoundProp (symSEt T))
    (J : Set ℝ) (c : TubeCenter 4) (pmax θ₀ μ θ' R : ℝ → ℝ) (hc : c.IsDeriv)
    (hT : TubeIneqs (symSEt T) J c pmax θ₀ μ θ' R) : C1PriorStatementS J c pmax θ' := by
  intro ρ hρJ hρ
  have hθ := (hT.consts ρ hρJ).1
  refine ⟨?_, fun p hp i => ?_⟩
  · have hcs := critS_spec hρ
    obtain ⟨hcr, he1, -, -, -, hps0, hps1⟩ := id hcs
    obtain ⟨C⟩ := Symmetric.symSM_of_statement RevealingRR.oneDimStableManifoldStatement hρ hcr
      he1 hps0.le hps1
    exact (hT.crit ρ hρJ _ _ (crit_of_eig C hcs)).1
  · have h := abs_lt_of_sqDist_lt hθ.le (lowerSE_in_tube_t hP hc hT hρJ hρ hp) i
    exact abs_le.2 ⟨h.1.le, h.2.le⟩

/-- The existing `e1S` (`N7bC1TubeS.lean`) is the instance with Gershgorin's test (Proposition 2
`prop:uniqeq`). -/
theorem e1S_rederived : E1SStatement := e1S_t (T := fun M μ => GershTest M μ) pdSound_symSE

/-- **Piece E1-S, weighted test** (Proposition 2 `prop:uniqeq`, Lemma D.4
`lem:nunu`; Proposition 8 `nprop:alleq`, root window of N1, Lemma F.1 `nlem:singleCrossing`):
`C1PriorStatementS` from `TubeIneqs (symSEw d)` with positive weights. -/
theorem e1Sw {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) (J : Set ℝ) (c : TubeCenter 4)
    (pmax θ₀ μ θ' R : ℝ → ℝ) (hc : c.IsDeriv) (hT : TubeIneqs (symSEw d) J c pmax θ₀ μ θ' R) :
    C1PriorStatementS J c pmax θ' :=
  e1S_t (pdSound_symSEw hd) J c pmax θ₀ μ θ' R hc hT

/-- **`TubeIneqs (symSEw d)` from the box inequalities, (H4) and the closed form `CritQSE`**
(as `tubeIneqsSE_of_box`; the `crit` field does not see the test; Lemma D.1 `lem:uniqueSSpp`). -/
theorem tubeIneqsSEw_of_box {d : Fin 4 → ℝ} {J : Set ℝ} {c : TubeCenter 4}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (h : TubeBoxIneqs (symSEw d) J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQSE J c pmax R) : TubeIneqs (symSEw d) J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQSE_crit hq⟩

/-- **E1-S (weighted) from the certificate's checks**: the box inequalities (H1), (H2′) of
`symSEw d` (weighted row test), the constants (H4) and the closed form `CritQSE` (Proposition 2
`prop:uniqeq`; Proposition 8 `nprop:alleq`). -/
theorem c1PriorSw_of_box {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) {J : Set ℝ} {c : TubeCenter 4}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (hc : c.IsDeriv) (h : TubeBoxIneqs (symSEw d) J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQSE J c pmax R) : C1PriorStatementS J c pmax θ' :=
  e1Sw hd J c pmax θ₀ μ θ' R hc (tubeIneqsSEw_of_box h hk hq)

/-! ## 4. Piece E1 (asymmetric) for any sound test -/

/-- The tube's `crit` field gives `p*_{BA} ≤ p_max` (the extended critical point `crit_of_eigA`
at the stable eigenvector, Lemma SE.8 `lem:nunu1p`). -/
theorem pStarA_le_pmax_t {T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop} {J : Set ℝ} {c : TubeCenter 6}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (hT : TubeIneqs (symAEt T) J c pmax θ₀ μ θ' R) {ρ : ℝ}
    (hρJ : ρ ∈ J) (hρ : 0 < ρ) : pStarA ρ ≤ pmax ρ := by
  have hcs := critA_spec hρ
  obtain ⟨C⟩ := Asymmetric.asymSM_of_statement RevealingRR.oneDimStableManifoldStatement hρ hcs
  exact (hT.crit ρ hρJ _ _ (crit_of_eigA hcs C.hlam C.hμ3 (by simpa using C.heig))).1

/-- **The extended asymmetric branch off `p*_{BA}` lies in the open tube, any sound test**
(`offCritAE_in_tube` with `symAEt T`; Proposition 4 `prop:uniqeq1p`, H0, Lemmas SE.2 `lem:convSS1p`,
SE.8 `lem:nunu1p`). -/
theorem offCritAE_in_tube_t {T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop} (hP : PDSoundProp (symAEt T))
    {J : Set ℝ} {c : TubeCenter 6} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs (symAEt T) J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) {ph : ℝ} (hph0 : 0 ≤ ph) (hphm : ph ≤ pmax ρ) (hph1 : ph < 1)
    (hne : ph ≠ pStarA ρ) :
    sqDist (stA6 ρ ph) (c.Z ph ρ) < θ' ρ ^ 2 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have hx := solA_spec hSM hρ hph0 hph1 hne
  set x := solA ρ ph with hxd
  have hcs := critA_spec hρ
  have hconv := Asymmetric.lem_convSS1p hρ hcs hx
  have hlim := tendsto_pi_nhds.1 hconv.1
  have hFp : ∀ t, 0 ≤ t → Asymmetric.field ρ (x t) 3 ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fun t ht => (Regularity.lower_pdot_pos hSM hρ hph0 hlt hx t ht).ne'
    · exact fun t ht => ((Asymmetric.H0_upper_of_SM hSM hρ hcs hgt hph1).2.2 x hx t ht).2.2.ne
  obtain ⟨C⟩ := Asymmetric.asymSM_of_statement hSM hρ hcs
  have hcrit := crit_of_eigA hcs C.hlam C.hμ3 (by simpa using C.heig)
  have hpmax : (critA ρ).2.2.2 ≤ pmax ρ := (hT.crit ρ hρJ _ _ hcrit).1
  have hY : ∀ t, 0 ≤ t → HasDerivWithinAt x (Asymmetric.field ρ (x t)) (Ici 0) t := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact (hx.sol.hasDerivAt h).hasDerivWithinAt
    · subst h; exact hx.sol.deriv 0 le_rfl
  have hne' : ∀ᶠ t in atTop,
      x t ≠ ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] := by
    filter_upwards [eventually_ge_atTop 0] with t ht heq
    apply hFp t ht
    rw [heq]
    exact hcs.fp
  have hrat : ∀ i, Tendsto (fun t => Asymmetric.field ρ (x t) i / Asymmetric.field ρ (x t) 3)
      atTop (𝓝 (C.μ i / C.μ 3)) := by
    intro i
    have := C.tendsto_ratio (G := fun y => Asymmetric.field ρ y i)
      (H := fun y => Asymmetric.field ρ y 3) (C.hasDerivAt_field_comp i)
      (C.hasDerivAt_field_comp 3) (C.field_comp_zero i) (C.field_comp_zero 3)
      (mul_ne_zero C.hlam.ne C.hμ3) hY hconv.1 hne'
    rwa [mul_div_mul_left _ _ C.hlam.ne] at this
  set E : ℝ → Fin 6 → ℝ := fun u =>
    ![x u 0, x u 1, x u 2,
      Asymmetric.F1A ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3),
      Asymmetric.F1B ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3),
      Asymmetric.F0B ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3)] with hE
  have hder : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun u => E u i) ((symAEt T).Fe ρ (E t) (x t 3) i) (Ici 0) t := by
    intro t ht i
    have d0 : HasDerivWithinAt (fun u => x u 0)
        (Asymmetric.F1A ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 0 ht
    have d1 : HasDerivWithinAt (fun u => x u 1)
        (Asymmetric.F1B ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 1 ht
    have d2 : HasDerivWithinAt (fun u => x u 2)
        (Asymmetric.F0B ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 2 ht
    have d3 : HasDerivWithinAt (fun u => x u 3)
        (Asymmetric.Fp ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 3 ht
    have hF : Asymmetric.Fp ρ (x t 0) (x t 1) (x t 2) (x t 3) ≠ 0 := hFp t ht
    obtain ⟨s0, s1, s2⟩ := hasDerivWithinAt_slopeA3 (a := fun u => x u 0) (b := fun u => x u 1)
      (c := fun u => x u 2) (p := fun u => x u 3) d0 d1 d2 d3 hF
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact s0
    · exact s1
    · exact s2
  have hEl : ∀ i, Tendsto (fun t => E t i) atTop
      (𝓝 (![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1,
        C.μ 0 / C.μ 3, C.μ 1 / C.μ 3, C.μ 2 / C.μ 3] i)) := by
    intro i
    fin_cases i
    · exact hlim 0
    · exact hlim 1
    · exact hlim 2
    · exact hrat 0
    · exact hrat 1
    · exact hrat 2
  have hpath := path_in_tube_of_range (S := symAEt T) (boundary_of (midpoint_symAEt T) hP)
    (critInTube_of (midpoint_symAEt T) hP (critZero_symAEt T) fun _ _ _ h => h.1.p_pos.le)
    hc hT hρJ
    (fun i => fun t ht => (hder t ht i).continuousWithinAt) (hx.sol.coord_cont 3)
    (fun t ht i => (hder t ht i).mono (Ici_subset_Ici.2 ht))
    (fun t ht => hx.sol.coord 3 ht) ?_ hEl (hlim 3) hcrit 0 le_rfl
  · have h3 : x 0 3 = ph := hx.init
    have h3' : solA ρ ph 0 3 = ph := hx.init
    have hst : stA6 ρ ph = E 0 := by
      funext i
      fin_cases i <;>
        simp [stA6, hE, E1A, E1B, E0B, xA, hne, N7b.tslopeA, tslopeB, tslope0B, slopeA,
          N7b.slopeB, N7b.slope0B, h3', hxd]
    rw [hst]
    rwa [h3] at hpath
  · intro t ht
    refine ⟨(hx.adm t ht).p_nonneg, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := (hconv.2.1 hlt).monotoneOn
      have hle : x t 3 ≤ (critA ρ).2.2.2 :=
        ge_of_tendsto (hlim 3) (eventually_atTop.2 ⟨t, fun u hu =>
          hmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu⟩)
      exact hle.trans hpmax
    · have := (hconv.2.2 hgt).antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have h3 : x 0 3 = ph := hx.init
      linarith

/-- **Piece E1 for any sound test** (`e1` with `symAEt T`; Proposition 4
`prop:uniqeq1p`, H0, Lemmas E.1 `lem:uniqueSS1p`, SE.2 `lem:convSS1p`, SE.8 `lem:nunu1p`;
Proposition 8 `nprop:alleq`): through `p*_{BA}` by `trueSlopes_eq` and the critical point in the
open tube. -/
theorem e1_t {T : (Fin 6 → Fin 6 → ℝ) → ℝ → Prop} (hP : PDSoundProp (symAEt T))
    (J : Set ℝ) (c : TubeCenter 6) (pmax θ₀ μ θ' R : ℝ → ℝ) (hc : c.IsDeriv)
    (hT : TubeIneqs (symAEt T) J c pmax θ₀ μ θ' R) : C1PriorStatement J c pmax θ' := by
  intro ρ hρJ hρ p hp hp1 i
  have hθ := (hT.consts ρ hρJ).1
  have hin : sqDist (stA6 ρ p) (c.Z p ρ) < θ' ρ ^ 2 := by
    by_cases hne : p = pStarA ρ
    · obtain ⟨μv, l, hl, hμ3, heig, ha, hb, hc'⟩ := trueSlopes_eq hρ
      have hst : stA6 ρ p = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1,
          μv 0 / μv 3, μv 1 / μv 3, μv 2 / μv 3] := by
        funext i
        fin_cases i <;> simp [stA6, E1A, E1B, E0B, xA, hne, N7b.tslopeA, tslopeB, tslope0B,
          ha, hb, hc']
      rw [hst, hne]
      exact (critInTube_of (midpoint_symAEt T) hP (critZero_symAEt T)
        (fun _ _ _ h => h.1.p_pos.le) J c pmax θ₀ μ θ' R hT ρ hρJ _ _
        (crit_of_eigA (critA_spec hρ) hl hμ3 heig)).2
    · exact offCritAE_in_tube_t hP hc hT hρJ hρ hp.1 hp.2 hp1 hne
  have h := abs_lt_of_sqDist_lt hθ.le hin i
  exact abs_le.2 ⟨h.1.le, h.2.le⟩

/-- The existing `e1` (`N7bC1Tube.lean`) is the instance with Gershgorin's test (Proposition 4
`prop:uniqeq1p`). -/
theorem e1_rederived : E1Statement := e1_t (T := fun M μ => GershTest M μ) pdSound_symAE

/-- **Piece E1, weighted test** (Proposition 4 `prop:uniqeq1p`, Lemma SE.8
`lem:nunu1p`; Proposition 8 `nprop:alleq`, root windows of N1, N3, Lemma F.1 `nlem:singleCrossing`):
`C1PriorStatement` from `TubeIneqs (symAEw d)` with positive weights. -/
theorem e1w {d : Fin 6 → ℝ} (hd : ∀ i, 0 < d i) (J : Set ℝ) (c : TubeCenter 6)
    (pmax θ₀ μ θ' R : ℝ → ℝ) (hc : c.IsDeriv) (hT : TubeIneqs (symAEw d) J c pmax θ₀ μ θ' R) :
    C1PriorStatement J c pmax θ' :=
  e1_t (pdSound_symAEw hd) J c pmax θ₀ μ θ' R hc hT

/-- **`TubeIneqs (symAEw d)` from the box inequalities, (H4) and the closed form `CritQAE`**
(as `tubeIneqsAE_of_box`; Lemma E.1 `lem:uniqueSS1p`). -/
theorem tubeIneqsAEw_of_box {d : Fin 6 → ℝ} {J : Set ℝ} {c : TubeCenter 6}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (h : TubeBoxIneqs (symAEw d) J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQAE J c pmax R) : TubeIneqs (symAEw d) J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQAE_crit hq⟩

/-- **E1 (weighted) from the certificate's checks**: the box inequalities of `symAEw d`, the
constants (H4) and the closed form `CritQAE` (Proposition 4 `prop:uniqeq1p`; Proposition 8 `nprop:alleq`). -/
theorem c1PriorAw_of_box {d : Fin 6 → ℝ} (hd : ∀ i, 0 < d i) {J : Set ℝ} {c : TubeCenter 6}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (hc : c.IsDeriv) (h : TubeBoxIneqs (symAEw d) J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQAE J c pmax R) : C1PriorStatement J c pmax θ' :=
  e1w hd J c pmax θ₀ μ θ' R hc (tubeIneqsAEw_of_box h hk hq)

end

end RevealingRR.N7bT
