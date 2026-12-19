import RevealingRR.Symmetric

/-!
# Linearization of the symmetric system at its critical point (Lemmas D.2, D.4)

Appendix D (`sec:priv:proofs`) and the proofs of Lemmas D.2 `lem:uniquenu` and
D.4 `lem:nunu` in Supplementary Appendix SD. Normalization `v = a = 1`, discount rate `r = ρ`.

* `hasFDerivAt_vf`: Mathlib's Fréchet derivative of the vector field (32)–(34)
  (`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`) on `ℝ³ = Fin 3 → ℝ` is the matrix `jac` (an independent computation of the Jacobian).
* `jac_eq_Jpaper`, `det_Jpaper_sub`: at points with `e⁰ = p e¹` (in particular at the critical
  point) `jac` equals the matrix `J` written in the proof of D.2, and `|J − λI|` equals the
  paper's `Q(λ)` (equation (S7) `eq:polynomP`), with the paper's `b₂` and `b₀`. No discrepancy was found.
* `lem_uniquenu` (D.2): the characteristic polynomial of the Jacobian has complex roots
  `{λ₁, λ₂, λ₃}` (with multiplicity) with `λ₁ < 0 < Re λ₂, Re λ₃`.
* `lem_nunu` (D.4): for the negative eigenvalue, any real eigenvector `μ` has `μ^p ≠ 0`,
  `μ¹/μ^p > 0`, `μ⁰/μ^p < 0`; `negEigen_lt` is its first step `λ₁ < −(e¹ − e⁰)`.

Nothing is taken as given here: the critical point enters through `IsCritical` with
`e¹ > 0`, `p ∈ [0,1)`, which by Lemma D.1 `lem:uniqueSSpp` (`lem_uniqueSSpp`) pins it down.
-/

open Set Filter Topology

noncomputable section

namespace RevealingRR.Symmetric

/-! ## Linearization: the Jacobian, Lemma D.2 (`lem:uniquenu`), Lemma D.4 (`lem:nunu`) -/

section Linearization

open Polynomial

/-- The vector field `(F¹_S, F⁰_S, F^p_S)` of (32)–(34)
(`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`) on `ℝ³ = Fin 3 → ℝ`, coordinates ordered `(e¹, e⁰, p)` as in the paper. -/
def vf (r : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![F1 r (x 0) (x 1) (x 2), F0 r (x 0) (x 1) (x 2), Fp r (x 0) (x 1) (x 2)]

/-- The Jacobian of `vf` at an arbitrary point `(e¹, e⁰, p)` (certified by `hasFDerivAt_vf`). -/
def jac (r e1 e0 p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r + e1 - p + 2 * p * e1, 0, -(e1 * (1 - e1));
     -e1 + p * e0, r + e0 + p * e1, e0 * e1;
     -(p * (1 - p)), 1 - p, -e0 - e1 + 2 * p * e1]

/-- **Independent check of the Jacobian.** Mathlib's Fréchet derivative of the vector field
(32)–(34) (`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`) at `x` is the matrix `jac`. -/
theorem hasFDerivAt_vf (r : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (vf r) (LinearMap.toContinuousLinearMap
      (Matrix.toLin' (jac r (x 0) (x 1) (x 2)))) x := by
  rw [hasFDerivAt_pi']
  have h0 : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (ContinuousLinearMap.proj 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 0 x
  have h1 : HasFDerivAt (fun y : Fin 3 → ℝ => y 1) (ContinuousLinearMap.proj 1) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 1 x
  have h2 : HasFDerivAt (fun y : Fin 3 → ℝ => y 2) (ContinuousLinearMap.proj 2) x :=
    hasFDerivAt_apply (𝕜 := ℝ) 2 x
  have hc : ∀ c : ℝ, HasFDerivAt (fun _ : Fin 3 → ℝ => c) (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x :=
    fun c => hasFDerivAt_const c x
  intro i
  fin_cases i
  · have := ((h0.pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hc r).add (h2.mul h0)).mul ((hc 1).sub h0))
    convert this using 1
    · funext v; simp [vf, F1]
    · ext v
      simp [jac, dotProduct, Fin.sum_univ_three]
      ring
  · have := (((h1.pow 2).const_mul (1 / 2 : ℝ)).sub ((h0.pow 2).const_mul (1 / 2 : ℝ))).add
      (((hc r).add (h2.mul h0)).mul h1)
    convert this using 1
    · funext v; simp [vf, F0]
    · ext v
      simp [jac, dotProduct, Fin.sum_univ_three]
      ring
  · have := ((hc 1).sub h2).mul (h1.sub (h2.mul h0))
    convert this using 1
    · funext v; simp [vf, Fp]
    · ext v
      simp [jac, dotProduct, Fin.sum_univ_three]
      ring

/-- The Jacobian `J` as written in the proof of Lemma D.2 (`lem:uniquenu`), with
`w = r + 2e⁰`, `h = e¹ − e⁰`, `v¹ = 1 − e¹`:
`J = [[w + e¹ − p, 0, −v¹e¹], [−e¹ + pe⁰, w, e⁰e¹], [−p(1−p), 1 − p, −h]]`. -/
def Jpaper (r e1 e0 p : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![(r + 2 * e0) + e1 - p, 0, -((1 - e1) * e1);
     -e1 + p * e0, r + 2 * e0, e0 * e1;
     -(p * (1 - p)), 1 - p, -(e1 - e0)]

/-- The characteristic polynomial `Q(λ) = |J − λI|` in the form of equation (S7)
(`eq:polynomP`). -/
def Qpaper (r e1 e0 p l : ℝ) : ℝ :=
  ((r + 2 * e0) + e1 - p - l) * (((r + 2 * e0) - l) * (-(e1 - e0) - l) - e0 * (e1 - e0)) +
    (1 - e1) * (e1 - e0) * (e1 - p * ((r + 2 * e0) + e0 - l))

/-- `b₂` of the proof of D.2: `b₂ = 2w + e¹ − p − h = 2r + 5e⁰ − p`. -/
def qb2 (r e0 p : ℝ) : ℝ := 2 * r + 5 * e0 - p

/-- `b₁` of the proof of D.2 (not written out in the paper). -/
def qb1 (r e1 e0 p : ℝ) : ℝ :=
  ((r + 2 * e0) + e1 - p) * ((r + 2 * e0) - (e1 - e0)) - ((r + 2 * e0) + e0) * (e1 - e0) -
    (1 - e1) * (e1 - e0) * p

/-- `b₀ = Q(0) = h (−(r + e⁰ + e¹)(r + 3e⁰) + e¹v¹)`, as in the proof of D.2. -/
def qb0 (r e1 e0 : ℝ) : ℝ := (e1 - e0) * (-(r + e0 + e1) * (r + 3 * e0) + e1 * (1 - e1))

variable {r e1 e0 p : ℝ}

/-- **The paper's Jacobian is correct.** At points with `e⁰ = p e¹` (in particular at the
critical point) Mathlib's Jacobian `jac` equals the matrix `J` of the proof of D.2. -/
theorem jac_eq_Jpaper (hg : e0 = p * e1) : jac r e1 e0 p = Jpaper r e1 e0 p := by
  subst hg
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac, Jpaper] <;> ring

/-- **Equation (S7) `eq:polynomP` is correct**: for `e⁰ = p e¹`, `|J − λI| = Q(λ)`, and
`Q(λ) = −λ³ + b₂λ² − b₁λ + b₀` with `b₂ = 2r + 5e⁰ − p` and
`b₀ = h (−(r + e⁰ + e¹)(r + 3e⁰) + e¹v¹)`. -/
theorem det_Jpaper_sub (hg : e0 = p * e1) (l : ℝ) :
    (Jpaper r e1 e0 p - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = Qpaper r e1 e0 p l ∧
      Qpaper r e1 e0 p l = -l ^ 3 + qb2 r e0 p * l ^ 2 - qb1 r e1 e0 p * l + qb0 r e1 e0 := by
  subst hg
  constructor
  · rw [Matrix.det_fin_three]
    simp [Jpaper, Qpaper]
    ring
  · simp only [Qpaper, qb2, qb1, qb0]
    ring

/-- The characteristic polynomial of the Jacobian at a point with `e⁰ = p e¹`:
`χ_J(X) = X³ − b₂X² + b₁X − b₀ = −Q(X)`. -/
theorem charpoly_jac (hg : e0 = p * e1) :
    (jac r e1 e0 p).charpoly =
      X ^ 3 - C (qb2 r e0 p) * X ^ 2 + C (qb1 r e1 e0 p) * X - C (qb0 r e1 e0) := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  subst hg
  simp [jac, qb2, qb1, qb0]
  ring

/-- `det (J − λI) = −(λ³ − b₂λ² + b₁λ − b₀)` for Mathlib's Jacobian at `e⁰ = p e¹`. -/
theorem det_jac_sub (hg : e0 = p * e1) (l : ℝ) :
    (jac r e1 e0 p - l • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det =
      -(l ^ 3 - qb2 r e0 p * l ^ 2 + qb1 r e1 e0 p * l - qb0 r e1 e0) := by
  rw [jac_eq_Jpaper hg, (det_Jpaper_sub hg l).1, (det_Jpaper_sub hg l).2]
  ring

/-- Signs of the coefficients at the critical point (proof of D.2): `b₂ > 2r + 3e⁰ > 0`
and `b₀ < 0`. -/
theorem qb_signs (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : 2 * r + 3 * e0 < qb2 r e0 p ∧ qb0 r e1 e0 < 0 := by
  obtain ⟨hg, -, -⟩ := h.eqs hp1
  obtain ⟨-, he0, he01, hp⟩ := h.region hr he1 hp0 hp1
  obtain ⟨⟨hi, -⟩, hii, -⟩ := lem_ppSSineq hr h he1 hp0 hp1
  constructor
  · -- `p = e⁰/e¹ < 2e⁰` since `e¹ > 1/2`
    have : p < 2 * e0 := by rw [hg]; nlinarith
    simp only [qb2]; linarith
  · simp only [qb0]
    have hin : -(r + e0 + e1) * (r + 3 * e0) + e1 * (1 - e1) < -(1 / 2) * (r + 3 * e0) + e0 := by
      nlinarith
    have : -(r + e0 + e1) * (r + 3 * e0) + e1 * (1 - e1) < 0 := by linarith
    exact mul_neg_of_pos_of_neg (by linarith) this

theorem re_pos_of_quad_root {β γ : ℝ} (hβ : β < 0) (hγ : 0 < γ) {z : ℂ}
    (hz : z ^ 2 + β * z + γ = 0) : 0 < z.re := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero, Complex.zero_im] at hre him
  by_cases h : z.im = 0
  · rw [h] at hre
    by_contra hc
    have : z.re ≤ 0 := not_lt.mp hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos this this, mul_nonneg_of_nonpos_of_nonpos hβ.le this]
  · have : 2 * z.re + β = 0 := by
      have : z.im * (2 * z.re + β) = 0 := by linear_combination him
      exact (mul_eq_zero.mp this).resolve_left h
    linarith

/-- The real cubic `x³ − b₂x² + b₁x − b₀` with `b₂ > 0 > b₀`: around a negative root `λ₁`, for
`x ≤ 0` the cubic is positive exactly when `x > λ₁`. -/
theorem cubic_neg_root_sign {b2 b1 b0 l1 x : ℝ} (hb2 : 0 < b2) (hb0 : b0 < 0) (hl1 : l1 < 0)
    (hroot : l1 ^ 3 - b2 * l1 ^ 2 + b1 * l1 - b0 = 0) (hx : x ≤ 0) :
    0 < x ^ 3 - b2 * x ^ 2 + b1 * x - b0 ↔ l1 < x := by
  have hγ : 0 < l1 ^ 2 - b2 * l1 + b1 := by
    have : l1 * (l1 ^ 2 - b2 * l1 + b1) = b0 := by linear_combination hroot
    by_contra hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hl1.le (not_lt.mp hc)]
  have hq : 0 < x ^ 2 + (l1 - b2) * x + (l1 ^ 2 - b2 * l1 + b1) := by
    nlinarith [sq_nonneg x, mul_nonneg_of_nonpos_of_nonpos (by linarith : l1 - b2 ≤ 0) hx]
  have hf : x ^ 3 - b2 * x ^ 2 + b1 * x - b0 =
      (x - l1) * (x ^ 2 + (l1 - b2) * x + (l1 ^ 2 - b2 * l1 + b1)) := by
    linear_combination hroot
  rw [hf]
  constructor
  · intro h; by_contra hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : x - l1 ≤ 0) hq.le]
  · intro h; exact mul_pos (by linarith) hq

/-- The real cubic `x³ − b₂x² + b₁x − b₀` with `b₂ > 0 > b₀` has one negative root `λ₁`, and its
other two complex roots have positive real parts (the argument of the proof of Lemma D.2 `lem:uniquenu`,
via Vieta). -/
theorem cubic_eigen {b2 b1 b0 : ℝ} (hb2 : 0 < b2) (hb0 : b0 < 0) :
    ∃ l1 : ℝ, l1 < 0 ∧ l1 ^ 3 - b2 * l1 ^ 2 + b1 * l1 - b0 = 0 ∧
      ∃ l2 l3 : ℂ, 0 < l2.re ∧ 0 < l3.re ∧
      ((X ^ 3 - C b2 * X ^ 2 + C b1 * X - C b0 : ℝ[X]).map (algebraMap ℝ ℂ)).roots =
        {(l1 : ℂ), l2, l3} := by
  set f : ℝ → ℝ := fun x => x ^ 3 - b2 * x ^ 2 + b1 * x - b0 with hf
  set M : ℝ := 1 + b2 + |b1| + |b0| with hM
  have hM1 : 1 ≤ M := by have := abs_nonneg b1; have := abs_nonneg b0; linarith
  have hfM : f (-M) < 0 := by
    simp only [hf]
    have h1 : -b1 * M ≤ |b1| * M := mul_le_mul_of_nonneg_right (neg_le_abs b1) (by linarith)
    have h2 : -b0 ≤ |b0| := neg_le_abs b0
    have h3 : M * (|b1| + |b0|) < M ^ 3 := by
      have : |b1| + |b0| < M := by linarith
      have hMM : M ≤ M ^ 2 := by nlinarith
      calc M * (|b1| + |b0|) < M * M := mul_lt_mul_of_pos_left this (by linarith)
        _ ≤ M * M ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        _ = M ^ 3 := by ring
    nlinarith [abs_nonneg b0, mul_nonneg (abs_nonneg b0) (by linarith : (0:ℝ) ≤ M - 1),
      mul_nonneg hb2.le (sq_nonneg M)]
  have hf0 : 0 < f 0 := by simp only [hf]; linarith
  have hcont : ContinuousOn f (Set.Icc (-M) 0) := by simp only [hf]; fun_prop
  obtain ⟨l1, ⟨hl1a, hl1b⟩, hl1⟩ :=
    intermediate_value_Icc (by linarith : -M ≤ 0) hcont ⟨hfM.le, hf0.le⟩
  have hl1neg : l1 < 0 := by
    rcases hl1b.lt_or_eq with h | h
    · exact h
    · rw [h] at hl1; linarith
  have hroot : l1 ^ 3 - b2 * l1 ^ 2 + b1 * l1 - b0 = 0 := hl1
  refine ⟨l1, hl1neg, hroot, ?_⟩
  set β : ℝ := l1 - b2 with hβ
  set γ : ℝ := l1 ^ 2 - b2 * l1 + b1 with hγ
  have hβneg : β < 0 := by linarith
  have hγpos : 0 < γ := by
    have : l1 * γ = b0 := by rw [hγ]; linear_combination hroot
    by_contra hc
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hl1neg.le (not_lt.mp hc)]
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((β : ℂ) ^ 2 - 4 * γ) two_pos
  set l2 : ℂ := (-β + s) / 2 with hl2
  set l3 : ℂ := (-β - s) / 2 with hl3
  have hq2 : l2 ^ 2 + β * l2 + γ = 0 := by rw [hl2]; linear_combination hs / 4
  have hq3 : l3 ^ 2 + β * l3 + γ = 0 := by rw [hl3]; linear_combination hs / 4
  refine ⟨l2, l3, re_pos_of_quad_root hβneg hγpos hq2, re_pos_of_quad_root hβneg hγpos hq3, ?_⟩
  have hrootC : (l1 : ℂ) ^ 3 - b2 * l1 ^ 2 + b1 * l1 - b0 = 0 := by exact_mod_cast hroot
  have hpoly : ((X ^ 3 - C b2 * X ^ 2 + C b1 * X - C b0 : ℝ[X]).map (algebraMap ℝ ℂ)) =
      (Multiset.map (fun a => X - C a) ({(l1 : ℂ), l2, l3} : Multiset ℂ)).prod := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      map_X, map_C, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
      Multiset.prod_singleton, Complex.coe_algebraMap]
    rw [hl2, hl3]
    push_cast [hβ, hγ] at hs ⊢
    linear_combination hrootC + (z - l1) / 4 * hs
  rw [hpoly, roots_multiset_prod_X_sub_C]

/-- **Lemma D.2 (`lem:uniquenu`).** At the critical point (any critical point with `e¹ > 0`,
`p ∈ [0,1)`; by Lemma D.1 `lem:uniqueSSpp` it is unique), the Jacobian of (32)–(34)
(`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`) has one negative eigenvalue
`λ₁` and two eigenvalues with positive real part: the complex roots of its characteristic
polynomial, with multiplicity, are `{λ₁, λ₂, λ₃}`, `λ₁ < 0 < Re λ₂, Re λ₃`. The Jacobian is
Mathlib's (`hasFDerivAt_vf`). -/
theorem lem_uniquenu (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    ∃ l1 : ℝ, l1 < 0 ∧ ∃ l2 l3 : ℂ, 0 < l2.re ∧ 0 < l3.re ∧
      ((jac r e1 e0 p).charpoly.map (algebraMap ℝ ℂ)).roots = {(l1 : ℂ), l2, l3} := by
  obtain ⟨hg, -, -⟩ := h.eqs hp1
  obtain ⟨-, he0, -, -⟩ := h.region hr he1 hp0 hp1
  obtain ⟨hb2, hb0⟩ := qb_signs hr h he1 hp0 hp1
  rw [charpoly_jac hg]
  obtain ⟨l1, hl1, -, l2, l3, h2, h3, hroots⟩ :=
    cubic_eigen (b2 := qb2 r e0 p) (b1 := qb1 r e1 e0 p) (by linarith) hb0
  exact ⟨l1, hl1, l2, l3, h2, h3, hroots⟩

/-- First step of the proof of Lemma D.4 `lem:nunu`: the negative eigenvalue satisfies
`λ₁ < −h = −(e¹ − e⁰)`. Here `λ₁ < 0` is any real eigenvalue (a root of `det (J − λI)`). -/
theorem negEigen_lt (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) {l1 : ℝ} (hl1 : l1 < 0)
    (hdet : (jac r e1 e0 p - l1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0) :
    l1 < -(e1 - e0) := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  obtain ⟨hlt1, he0, he01, hp⟩ := h.region hr he1 hp0 hp1
  obtain ⟨⟨hi, -⟩, hii, -⟩ := lem_ppSSineq hr h he1 hp0 hp1
  obtain ⟨hb2, hb0⟩ := qb_signs hr h he1 hp0 hp1
  rw [det_jac_sub hg] at hdet
  have hroot : l1 ^ 3 - qb2 r e0 p * l1 ^ 2 + qb1 r e1 e0 p * l1 - qb0 r e1 e0 = 0 := by
    linarith
  -- `Q(−h) < 0`, i.e. the cubic is positive at `−h`
  have hQ : Qpaper r e1 e0 p (-(e1 - e0)) < 0 := by
    have hform : Qpaper r e1 e0 p (-(e1 - e0)) = (e1 - e0) *
        (-(r + e0 + 2 * e1 - p) * e0 + (1 - e1) * (e1 - p * (r + 2 * e0 + e1))) := by
      simp only [Qpaper]; ring
    have hL : e1 - p * (2 * r + 2 * e0 + e1) < 0 := by
      have : e1 * (e1 - p * (2 * r + 2 * e0 + e1)) = e0 * (e0 - e1) := by
        rw [hg] at hB ⊢; linear_combination hB
      have : e1 * (e1 - p * (2 * r + 2 * e0 + e1)) < 0 := by
        rw [this]; exact mul_neg_of_pos_of_neg he0 (by linarith)
      by_contra hc; nlinarith
    have h1 : r * p * (1 - e1) < (r + e0 + 2 * e1 - p) * e0 := by
      have : p * (1 - e1) < e0 := by rw [hg]; nlinarith
      nlinarith
    have hK : -(r + e0 + 2 * e1 - p) * e0 + (1 - e1) * (e1 - p * (r + 2 * e0 + e1)) < 0 := by
      nlinarith
    rw [hform]
    exact mul_neg_of_pos_of_neg (by linarith) hK
  have hP : 0 < (-(e1 - e0)) ^ 3 - qb2 r e0 p * (-(e1 - e0)) ^ 2 + qb1 r e1 e0 p * (-(e1 - e0)) -
      qb0 r e1 e0 := by
    have := (det_Jpaper_sub (r := r) hg (-(e1 - e0))).2
    linarith
  exact (cubic_neg_root_sign (by linarith) hb0 hl1 hroot (by linarith)).1 hP

/-- **Lemma D.4 (`lem:nunu`).** Let `μ = (μ¹, μ⁰, μ^p) ≠ 0` be an eigenvector of the Jacobian at
the critical point for a negative eigenvalue `λ₁` (by Lemma D.2 `lem:uniquenu` there is exactly one). Then
`μ^p ≠ 0`, `μ¹/μ^p > 0` and `μ⁰/μ^p < 0`. -/
theorem lem_nunu (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) {l1 : ℝ} (hl1 : l1 < 0) {μ : Fin 3 → ℝ} (hμ : μ ≠ 0)
    (heig : (jac r e1 e0 p).mulVec μ = l1 • μ) :
    μ 2 ≠ 0 ∧ 0 < μ 0 / μ 2 ∧ μ 1 / μ 2 < 0 := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  obtain ⟨hlt1, he0, he01, hp⟩ := h.region hr he1 hp0 hp1
  obtain ⟨⟨hi, -⟩, hii, -⟩ := lem_ppSSineq hr h he1 hp0 hp1
  have hdet : (jac r e1 e0 p - l1 • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨μ, hμ, ?_⟩
    rw [Matrix.sub_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have hlh := negEigen_lt hr h he1 hp0 hp1 hl1 hdet
  have r0 := congrFun heig 0
  have r1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, jac, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_three, Matrix.cons_val_one,
    zero_mul, add_zero, Matrix.cons_val, neg_mul, Pi.smul_apply, smul_eq_mul] at r0 r1
  -- row 0: `(w + e¹ − p − λ₁) μ¹ = v¹ e¹ μ^p`, with `w = r + 2e⁰ = r + 2pe¹`
  set A := r + e1 - p + 2 * p * e1 - l1 with hAdef
  have hApos : 0 < A := by rw [hAdef]; nlinarith
  have hW : 0 < r + e0 + p * e1 - l1 := by nlinarith
  have row0 : A * μ 0 = e1 * (1 - e1) * μ 2 := by rw [hAdef]; linear_combination r0
  have row1 : (r + e0 + p * e1 - l1) * μ 1 = (e1 - p * e0) * μ 0 - e0 * e1 * μ 2 := by
    linear_combination r1
  have hμ2 : μ 2 ≠ 0 := by
    intro h2
    have h0 : μ 0 = 0 := by
      rw [h2, mul_zero] at row0
      exact (mul_eq_zero.mp row0).resolve_left hApos.ne'
    have h1' : μ 1 = 0 := by
      rw [h0, h2] at row1; simp at row1
      exact (row1.resolve_left hW.ne')
    apply hμ
    funext i; fin_cases i <;> simp [h0, h1', h2]
  refine ⟨hμ2, ?_, ?_⟩
  · have : μ 0 / μ 2 = e1 * (1 - e1) / A := by
      field_simp; linear_combination row0
    rw [this]; exact div_pos (mul_pos he1 (by linarith)) hApos
  · set m0 := μ 0 / μ 2 with hm0
    set m1 := μ 1 / μ 2 with hm1
    have e0' : A * m0 = e1 * (1 - e1) := by rw [hm0]; field_simp; linear_combination row0
    have e1' : (r + e0 + p * e1 - l1) * m1 = (e1 - p * e0) * m0 - e0 * e1 := by
      rw [hm0, hm1]; field_simp; linear_combination row1
    -- `(1/e¹)(w + e¹ − p − λ₁)(w − λ₁) μ⁰/μ^p = e¹v¹ − e⁰(r + e⁰ + e¹ − λ₁) < 0`
    have hkey : A * ((r + e0 + p * e1 - l1) * m1) =
        e1 * (e1 * (1 - e1) - e0 * (r + e0 + e1 - l1)) := by
      rw [e1', mul_sub, ← mul_assoc, mul_comm A, mul_assoc, e0']
      rw [hAdef, hg]; ring
    have hneg : e1 * (1 - e1) - e0 * (r + e0 + e1 - l1) < 0 := by nlinarith
    by_contra hc
    have : 0 ≤ A * ((r + e0 + p * e1 - l1) * m1) :=
      mul_nonneg hApos.le (mul_nonneg hW.le (not_lt.mp hc))
    rw [hkey] at this
    nlinarith

end Linearization



end RevealingRR.Symmetric

end
