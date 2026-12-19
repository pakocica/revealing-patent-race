import RevealingRR.TubeInterface

/-!
# Theorem S, piece B: boundary repulsion and the critical point in the tube

Mathematics: the radial-speed computation of Lemma T′ and the contraction step of Lemma C, which
here replaces Lemma C as a whole.

* §1: the positivity criteria `GershTest`, `Sylv2`, `Sylv3` are sound (`QuadLB`) for symmetric
  `2 × 2` and `3 × 3` matrices.
* §2: generic consequences of `TubeIneqs`: `boundary_of` (boundary repulsion
  `d · h(Z + d) ≥ θ′(μθ′ − θ₀) > 0` on `|d| = θ′`) and `critInTube_of` (a critical point within the
  outer radius `R` is pulled to within `θ₀/μ < θ′`).
* §3: the two systems `symS`, `symA`: midpoint identity, symmetry of `J`, soundness of their
  `pdTest`, `CritZeroProp`; the four interface statements of piece B.
-/

namespace RevealingRR.Tube

open Set Finset

/-! ## 1. Positivity criteria (pointwise) -/

/-- `2xMy ≥ −|M|(x² + y²)`: the off-diagonal estimate behind Gershgorin's test. -/
theorem pair_lb (M x y : ℝ) : -(|M| * (x ^ 2 + y ^ 2)) ≤ 2 * (x * M * y) := by
  nlinarith [mul_nonneg (by linarith [neg_abs_le M] : (0:ℝ) ≤ |M| + M) (sq_nonneg (x + y)),
    mul_nonneg (by linarith [le_abs_self M] : (0:ℝ) ≤ |M| - M) (sq_nonneg (x - y))]

/-- Gershgorin's row test is sound for a symmetric `2 × 2` matrix. -/
theorem quadLB_of_gersh2 {M : Fin 2 → Fin 2 → ℝ} {μ : ℝ} (hs : M 1 0 = M 0 1)
    (h : GershTest M μ) : QuadLB M μ := by
  intro d
  have h0 := h 0
  have h1 := h 1
  simp only [Fin.isValue, Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_two,
    add_sub_cancel_left, add_sub_cancel_right] at h0 h1
  rw [hs] at h1
  simp only [quadForm, Fin.sum_univ_two]
  rw [hs]
  have p01 := pair_lb (M 0 1) (d 0) (d 1)
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (d 0)),
    mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (d 1))]

/-- Sylvester's criterion (`M − μI`, leading minors) is sound for a symmetric `2 × 2` matrix:
`a·T = (a d₀ + b d₁)² + (a d − b²) d₁²` for `T = dᵀ(M − μI)d`. -/
theorem quadLB_of_sylv2 {M : Fin 2 → Fin 2 → ℝ} {μ : ℝ} (hs : M 1 0 = M 0 1)
    (h : Sylv2 M μ) : QuadLB M μ := by
  intro d
  obtain ⟨h1, h2⟩ := h
  simp only [quadForm, Fin.sum_univ_two]
  rw [hs]
  have key : (M 0 0 - μ) * ((M 0 0 - μ) * d 0 ^ 2 + 2 * M 0 1 * d 0 * d 1 + (M 1 1 - μ) * d 1 ^ 2)
      = ((M 0 0 - μ) * d 0 + M 0 1 * d 1) ^ 2
        + ((M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2) * d 1 ^ 2 := by ring
  have hT : 0 ≤ (M 0 0 - μ) * d 0 ^ 2 + 2 * M 0 1 * d 0 * d 1 + (M 1 1 - μ) * d 1 ^ 2 := by
    refine (mul_nonneg_iff_of_pos_left h1).1 ?_
    rw [key]
    exact add_nonneg (sq_nonneg _) (mul_nonneg h2.le (sq_nonneg _))
  nlinarith [hT]

/-- Gershgorin's row test is sound for a symmetric `3 × 3` matrix. -/
theorem quadLB_of_gersh3 {M : Fin 3 → Fin 3 → ℝ} {μ : ℝ} (hs : ∀ i j, M i j = M j i)
    (h : GershTest M μ) : QuadLB M μ := by
  intro d
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Fin.isValue, Finset.mem_univ, Finset.sum_erase_eq_sub, Fin.sum_univ_three,
    add_sub_cancel_right] at h0 h1 h2
  rw [hs 1 0] at h1
  rw [hs 2 0, hs 2 1] at h2
  simp only [quadForm, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  have p01 := pair_lb (M 0 1) (d 0) (d 1)
  have p02 := pair_lb (M 0 2) (d 0) (d 2)
  have p12 := pair_lb (M 1 2) (d 1) (d 2)
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sq_nonneg (d 0)),
    mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (d 1)),
    mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (d 2))]

/-- Sylvester's criterion (`M − μI`, leading minors) is sound for a symmetric `3 × 3` matrix:
with `T = dᵀ(M − μI)d`, `a = M₀₀ − μ`, `m₂` the `2 × 2` minor,
`a·m₂·T = m₂(a d₀ + b d₁ + c d₂)² + (m₂ d₁ + (a e − b c) d₂)² + a·det3·d₂²`. -/
theorem quadLB_of_sylv3 {M : Fin 3 → Fin 3 → ℝ} {μ : ℝ} (hs : ∀ i j, M i j = M j i)
    (h : Sylv3 M μ) : QuadLB M μ := by
  intro d
  obtain ⟨h1, h2, h3⟩ := h
  simp only [quadForm, Fin.sum_univ_three]
  rw [hs 1 0, hs 2 0, hs 2 1]
  set a := M 0 0 - μ with ha
  set b := M 0 1
  set c := M 0 2
  set dd := M 1 1 - μ with hdd
  set e := M 1 2
  set f := M 2 2 - μ with hf
  set m₂ := a * dd - b ^ 2 with hm₂
  set T := a * d 0 ^ 2 + dd * d 1 ^ 2 + f * d 2 ^ 2 + 2 * b * d 0 * d 1 + 2 * c * d 0 * d 2
    + 2 * e * d 1 * d 2 with hT
  have key : a * m₂ * T = m₂ * (a * d 0 + b * d 1 + c * d 2) ^ 2
      + (m₂ * d 1 + (a * e - b * c) * d 2) ^ 2 + a * det3 a b c dd e f * d 2 ^ 2 := by
    simp only [hT, hm₂, det3]; ring
  have hT0 : 0 ≤ T := by
    refine (mul_nonneg_iff_of_pos_left (mul_pos h1 h2)).1 ?_
    rw [key]
    exact add_nonneg (add_nonneg (mul_nonneg h2.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg (mul_nonneg h1.le h3.le) (sq_nonneg _))
  have hM00 : M 0 0 = a + μ := by rw [ha]; ring
  have hM11 : M 1 1 = dd + μ := by rw [hdd]; ring
  have hM22 : M 2 2 = f + μ := by rw [hf]; ring
  rw [hM00, hM11, hM22]
  nlinarith [hT0]

/-! ## 2. Generic consequences of the tube inequalities -/

/-- A single coordinate of a squared distance: `(x_i − y_i)² ≤ |x − y|²`. -/
theorem sq_le_sqDist {m : ℕ} (x y : Fin m → ℝ) (i : Fin m) : (x i - y i) ^ 2 ≤ sqDist x y :=
  Finset.single_le_sum (f := fun j => (x j - y j) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- `|x − y|² ≤ R²`, `R ≥ 0` ⇒ `|x_i − y_i| ≤ R` for every coordinate. -/
theorem abs_le_of_sqDist_le {m : ℕ} {x y : Fin m → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (h : sqDist x y ≤ R ^ 2) (i : Fin m) : |x i - y i| ≤ R :=
  abs_le_of_sq_le_sq ((sq_le_sqDist x y i).trans h) hR

/-- Cauchy–Schwarz for the radial residual term: `(Σ dᵢ rᵢ)² ≤ |d|² |r|²`. -/
theorem dot_sq_le {m : ℕ} (d r : Fin m → ℝ) :
    (∑ i, d i * r i) ^ 2 ≤ (∑ i, d i ^ 2) * ∑ i, r i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The radial speed splits into the residual part and the midpoint quadratic form:
with `d = e − Z`, `d·h(e) = d·h(Z) + dᵀ J(Z + d/2) d` (`MidpointProp`). -/
theorem radial_split {m : ℕ} {S : TubeSystem m} (hM : MidpointProp S) (ρ p : ℝ)
    (e Z zp : Fin m → ℝ) :
    ∑ i, (e i - Z i) * S.h ρ e p zp i =
      ∑ i, (e i - Z i) * S.h ρ Z p zp i +
        quadForm (S.J ρ (fun i => Z i + (e i - Z i) / 2) p zp) (fun i => e i - Z i) := by
  have hZd : Z + (fun i => e i - Z i) = e := by funext i; simp
  have h := hM ρ p Z (fun i => e i - Z i) zp
  rw [hZd] at h
  rw [← h, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- (H2′) + soundness of the test: on the outer cube `|e_i − Z_i| ≤ R` the midpoint form is at
least `μ|e − Z|²` (the cube of half-width `R/2` around `Z` contains the midpoint `Z + d/2`). -/
theorem quad_lb_of_tube {m : ℕ} {S : TubeSystem m} (hP : PDSoundProp S) {J : Set ℝ}
    {c : TubeCenter m} {pmax θ₀ μ θ' R : ℝ → ℝ} (H : TubeIneqs S J c pmax θ₀ μ θ' R) {ρ : ℝ}
    (hρ : ρ ∈ J) {p : ℝ} (hp : p ∈ Icc 0 (pmax ρ)) (e : Fin m → ℝ)
    (hd : ∀ i, |e i - c.Z p ρ i| ≤ R ρ) :
    μ ρ * sqDist e (c.Z p ρ) ≤
      quadForm (S.J ρ (fun i => c.Z p ρ i + (e i - c.Z p ρ i) / 2) p (c.Zp p ρ))
        (fun i => e i - c.Z p ρ i) := by
  have hδ : ∀ i, |(fun i => (e i - c.Z p ρ i) / 2) i| ≤ R ρ / 2 := by
    intro i
    simp only [abs_div, abs_two]
    linarith [hd i]
  have ht := H.repulsion ρ hρ p hp _ hδ
  have hL := hP ρ p (μ ρ) _ (c.Zp p ρ) ht (fun i => e i - c.Z p ρ i)
  exact hL

/-- **Boundary repulsion, generic**: for a system with
the exact midpoint identity and a sound positivity test, (H1), (H2′), (H4) give
`d · h(Z + d) ≥ θ′(μθ′ − θ₀) > 0` on `|d| = θ′`. -/
theorem boundary_of {m : ℕ} {S : TubeSystem m} (hM : MidpointProp S) (hP : PDSoundProp S) :
    BoundaryStatement S := by
  intro J c pmax θ₀ μ θ' R H ρ hρ p hp e he
  obtain ⟨hθ, hθR, hθ₀, hμ⟩ := H.consts ρ hρ
  have hd : ∀ i, |e i - c.Z p ρ i| ≤ R ρ := fun i =>
    (abs_le_of_sqDist_le hθ.le he.le i).trans hθR
  rw [radial_split hM]
  have hq := quad_lb_of_tube hP H hρ hp e hd
  rw [he] at hq
  have hcs := dot_sq_le (fun i => e i - c.Z p ρ i) (S.h ρ (c.Z p ρ) p (c.Zp p ρ))
  have hdd : ∑ i, (fun i => e i - c.Z p ρ i) i ^ 2 = θ' ρ ^ 2 := he
  rw [hdd] at hcs
  have hres := H.residual ρ hρ p hp
  have hcs' : (∑ i, (e i - c.Z p ρ i) * S.h ρ (c.Z p ρ) p (c.Zp p ρ) i) ^ 2 ≤
      (θ' ρ * θ₀ ρ) ^ 2 := by
    calc _ ≤ θ' ρ ^ 2 * ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 := hcs
      _ ≤ θ' ρ ^ 2 * θ₀ ρ ^ 2 := mul_le_mul_of_nonneg_left hres (sq_nonneg _)
      _ = (θ' ρ * θ₀ ρ) ^ 2 := by ring
  have hlow := (abs_le_of_sq_le_sq' hcs' (mul_nonneg hθ.le hθ₀)).1
  nlinarith [mul_pos hθ (sub_pos.2 hμ)]

/-- **Lemma C replaced, generic** (its contraction step):
a critical point (`F = 0`, `p ≥ 0`) within the outer radius `R` of the centre (field `crit`)
satisfies `μ|d|² ≤ dᵀ J(Z + d/2) d = −d·r ≤ θ₀|d|`, hence `|d| ≤ θ₀/μ < θ′`. The extra hypothesis
`hp0` (critical points have `p ≥ 0`) is needed to apply (H1), (H2′) at `p*`. -/
theorem critInTube_of {m : ℕ} {S : TubeSystem m} (hM : MidpointProp S) (hP : PDSoundProp S)
    (hZ : CritZeroProp S) (hp0 : ∀ ρ e p, S.crit ρ e p → 0 ≤ p) : CritInTubeStatement S := by
  intro J c pmax θ₀ μ θ' R H ρ hρ e p hc
  obtain ⟨hpm, hR⟩ := H.crit ρ hρ e p hc
  refine ⟨hpm, ?_⟩
  obtain ⟨hθ, hθR, hθ₀, hμ⟩ := H.consts ρ hρ
  have hp : p ∈ Icc 0 (pmax ρ) := ⟨hp0 ρ e p hc, hpm⟩
  have hd : ∀ i, |e i - c.Z p ρ i| ≤ R ρ := abs_le_of_sqDist_le (hθ.le.trans hθR) hR
  have hsplit := radial_split hM ρ p e (c.Z p ρ) (c.Zp p ρ)
  obtain ⟨hFe, hFp⟩ := hZ ρ e p hc
  have h0 : ∑ i, (e i - c.Z p ρ i) * S.h ρ e p (c.Zp p ρ) i = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [TubeSystem.h, hFe i, hFp]
  rw [h0] at hsplit
  have hq := quad_lb_of_tube hP H hρ hp e hd
  set N := sqDist e (c.Z p ρ) with hN
  set X := ∑ i, (e i - c.Z p ρ i) * S.h ρ (c.Z p ρ) p (c.Zp p ρ) i with hX
  have hcs := dot_sq_le (fun i => e i - c.Z p ρ i) (S.h ρ (c.Z p ρ) p (c.Zp p ρ))
  have hdd : ∑ i, (fun i => e i - c.Z p ρ i) i ^ 2 = N := rfl
  rw [hdd] at hcs
  have hres := H.residual ρ hρ p hp
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hXN : X ^ 2 ≤ N * θ₀ ρ ^ 2 :=
    hcs.trans (mul_le_mul_of_nonneg_left hres hN0)
  have hμ0 : 0 < μ ρ := by
    by_contra hneg
    push Not at hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hθ.le]
  -- `μN ≤ −X`
  have hμN : μ ρ * N ≤ -X := by linarith
  by_contra hcon
  push Not at hcon
  have hNpos : 0 < N := lt_of_lt_of_le (by positivity) hcon
  -- `(μN)² ≤ X² ≤ N θ₀²`, so `μ² N ≤ θ₀² < μ² θ′² ≤ μ² N`.
  have h1 : (μ ρ * N) ^ 2 ≤ N * θ₀ ρ ^ 2 := by
    have : 0 ≤ μ ρ * N := mul_nonneg hμ0.le hN0
    nlinarith
  have h2 : μ ρ ^ 2 * N ≤ θ₀ ρ ^ 2 := by
    have : N * (μ ρ ^ 2 * N) ≤ N * θ₀ ρ ^ 2 := by nlinarith
    exact le_of_mul_le_mul_left this hNpos
  have h3 : θ₀ ρ ^ 2 < (μ ρ * θ' ρ) ^ 2 := by
    have := mul_pos hμ0 hθ
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hcon (sq_nonneg (μ ρ))]

/-! ## 3. The two systems -/

/-- Exact midpoint identity for the symmetric system (Problem 1 `prob:ODEsyme`, equations
(32)–(34) `eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`):
`d·(h(e + d) − h(e)) = dᵀ J(e + d/2) d`. -/
theorem midpoint_symS : MidpointProp symS := by
  intro ρ p e d zp
  simp only [TubeSystem.h, symS, quadForm, Fin.sum_univ_two, Pi.add_apply, Symmetric.F1,
    Symmetric.F0, Symmetric.Fp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- Exact midpoint identity for the asymmetric system (Problem S1 `prob:ODE1pe`). -/
theorem midpoint_symA : MidpointProp symA := by
  intro ρ p e d zp
  simp [TubeSystem.h, symA, quadForm, Fin.sum_univ_three, Asymmetric.F1A,
    Asymmetric.F1B, Asymmetric.F0B, Asymmetric.Fp]
  ring

/-- `symS.J` is symmetric. -/
theorem J_symm_S (ρ p : ℝ) (e z : Fin 2 → ℝ) : symS.J ρ e p z 1 0 = symS.J ρ e p z 0 1 := rfl

/-- `symA.J` is symmetric. -/
theorem J_symm_A (ρ p : ℝ) (e z : Fin 3 → ℝ) (i j : Fin 3) :
    symA.J ρ e p z i j = symA.J ρ e p z j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The symmetric system's test (Gershgorin or `2 × 2` Sylvester) is sound. -/
theorem pdSound_symS : PDSoundProp symS := by
  intro ρ p μ e zp h
  rcases h with h | h
  · exact quadLB_of_gersh2 (J_symm_S ρ p e zp) h
  · exact quadLB_of_sylv2 (J_symm_S ρ p e zp) h

/-- The asymmetric system's test (Gershgorin or `3 × 3` Sylvester) is sound. -/
theorem pdSound_symA : PDSoundProp symA := by
  intro ρ p μ e zp h
  rcases h with h | h
  · exact quadLB_of_gersh3 (J_symm_A ρ p e zp) h
  · exact quadLB_of_sylv3 (J_symm_A ρ p e zp) h

/-- The symmetric critical point (Lemma D.1 `lem:uniqueSSpp`, `Symmetric.IsCritical`) is a zero of
the field. -/
theorem critZero_symS : CritZeroProp symS := by
  intro ρ e p h
  obtain ⟨⟨h1, h0, hp⟩, -⟩ := h
  refine ⟨fun i => ?_, hp⟩
  fin_cases i
  · exact h1
  · exact h0

/-- The asymmetric critical point (Lemma E.1 `lem:uniqueSS1p`, `Asymmetric.IsCrit`) is a zero of
the field. -/
theorem critZero_symA : CritZeroProp symA := by
  intro ρ e p h
  refine ⟨fun i => ?_, h.fp⟩
  fin_cases i
  · exact h.f1A
  · exact h.f1B
  · exact h.f0B

/-- **Boundary repulsion, symmetric system**. -/
theorem boundary_symS : BoundaryStatement symS := boundary_of midpoint_symS pdSound_symS

/-- **Boundary repulsion, asymmetric system**. -/
theorem boundary_symA : BoundaryStatement symA := boundary_of midpoint_symA pdSound_symA

/-- **Lemma C replaced, symmetric system** (critical point of Lemma D.1
`lem:uniqueSSpp`): the critical point is in the open tube. -/
theorem critInTube_symS : CritInTubeStatement symS :=
  critInTube_of midpoint_symS pdSound_symS critZero_symS fun _ _ _ h => h.2.2.2.2.2.1.le

/-- **Lemma C replaced, asymmetric system** (critical point of Lemma E.1
`lem:uniqueSS1p`): the critical point is in the open tube. -/
theorem critInTube_symA : CritInTubeStatement symA :=
  critInTube_of midpoint_symA pdSound_symA critZero_symA fun _ _ _ h => h.p_pos.le

end RevealingRR.Tube
