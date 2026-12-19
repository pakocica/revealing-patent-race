import RevealingRR.SMDichotomy

/-!
# Linear part of the stable-manifold theorem: the dichotomy from the eigenvalue hypotheses

Generic file: nothing here refers to the paper.

`OneDimDichotomy.ofCharpoly` builds the interface
`OneDimDichotomy L lam μ` (`SMDichotomy.lean`) for `L = toLin' A` from the hypotheses of
`OneDimStableManifoldStatement` (`StableManifold.lean`): the complex roots of `A.charpoly` are
`lam :: S` with `lam < 0`, every `z ∈ S` has `0 < Re z`, and `A μ = lam μ`, `μ ≠ 0`. This is the
splitting `ℝⁿ = E^s ⊕ E^u` of a hyperbolic critical point with one-dimensional stable subspace
(Teschl, *Ordinary Differential Equations and Dynamical Systems*, §9.2; Perko, *Differential
Equations and Dynamical Systems*, §2.7), with exponential decay of the backward flow on `E^u`.

## Construction

* `q := A.charpoly /ₘ (X - lam)`. The root `lam` is simple (`rootMultiplicity_charpoly_eq_one`:
  its count in `lam :: S` is `1`, as `Re lam < 0 < Re z`), so `q(lam) ≠ 0`, and over `ℂ`,
  `q = ∏_{z ∈ S} (X - z)` (cancel `X - lam` in the splitting of the monic `A.charpoly`).
* Cayley–Hamilton: `(A - lam) q(A) = 0`, so `range q(A) ⊆ ker (A - lam) = span μ` (the eigenspace
  is one-dimensional: geometric ≤ algebraic multiplicity, `LinearMap.finrank_eigenspace_le`).
  With `μ i ≠ 0`, `ℓ v := (q(A) v)_i / (q(lam) μ_i)` satisfies `ℓ μ = 1`, `ℓ ∘ A = lam ℓ`, and
  `ℓ v = 0 → q(A) v = 0`.
* Decay (`decay_complex`), with no matrix exponential in the estimate. Let `B` be `A` read over
  `ℂ` and fix `0 < β < Re z` for all `z ∈ S` (`exists_pos_lt_re`). Claim, for every multiset `S'`
  with `β < Re z` on `S'`: there is `C` such that every solution of `u' = -B u` with
  `∏_{z ∈ S'} (B - z) u(t) = 0` for all `t` satisfies `‖u t‖ ≤ C e^{-βt} ‖u 0‖` for `t ≥ 0`.
  (The side condition is asked at every `t`, not only at `t = 0`, so no uniqueness theorem for
  ODEs is needed.) Induction on `S'`. For `S' = 0` the condition says `u = 0`. For
  `S' = z :: S''`, `w := (B - z) u` is again a solution, annihilated by `∏_{S''} (B - z)`, so
  `‖w t‖ ≤ D e^{-βt}` with `D = C'' ‖B - z‖ ‖u 0‖` by induction. Since `u' = -z u - w`, the curve
  `v t := e^{z t} u t` has `v' = -e^{z t} w`, so `‖v'(t)‖ ≤ D e^{(Re z - β) t}`; comparison with
  the boundary function `‖u 0‖ + D e^{(Re z - β) t} / (Re z - β)`
  (`image_norm_le_of_norm_deriv_right_le_deriv_boundary`) gives
  `‖u t‖ ≤ (‖u 0‖ + D / (Re z - β)) e^{-βt}` (`norm_le_of_hasDerivAt_neg_smul_sub`).
* Real to complex: for `ℓ v = 0`, `x t := exp(-t L) v` solves `x' = -A x`
  (`hasDerivAt_exp_smul_const'`), `q(A) x t = exp(-t L) q(A) v = 0` (`q(A)` commutes with `L`),
  and the coordinatewise complexification of `x` satisfies the hypotheses above for `S' = S`
  (`q.map = ∏_{z ∈ S} (X - z)`); the sup norm does not change under complexification.
-/

noncomputable section

open Polynomial Matrix

namespace RevealingRR

namespace SMLinear

/-- `∏_{z ∈ S} (X - z)`. -/
def rootsPoly (S : Multiset ℂ) : ℂ[X] := (S.map fun z => X - C z).prod

lemma rootsPoly_cons (z : ℂ) (S : Multiset ℂ) :
    rootsPoly (z ::ₘ S) = rootsPoly S * (X - C z) := by
  simp [rootsPoly, mul_comm]

/-- Differentiating a curve through a matrix. -/
lemma hasDerivAt_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {u : ℝ → Fin n → ℂ}
    {u' : Fin n → ℂ} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => M *ᵥ u s) (M *ᵥ u') t := by
  rw [hasDerivAt_pi] at hu ⊢
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ => (hu j).const_mul (M i j)

/-- A matrix acts boundedly on `Fin n → ℂ` (sup norm). -/
lemma exists_mulVec_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ x, ‖M *ᵥ x‖ ≤ c * ‖x‖ :=
  ⟨‖LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)‖, norm_nonneg _,
    fun x => (LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)).le_opNorm x⟩

/-- Scalar variation of constants: if `u' = -z u - w` and `‖w t‖ ≤ D e^{-βt}` with `β < Re z`,
then `‖u t‖ ≤ (‖u 0‖ + D / (Re z - β)) e^{-βt}` for `t ≥ 0`. -/
lemma norm_le_of_hasDerivAt_neg_smul_sub {n : ℕ} {z : ℂ} {β D : ℝ} (hβ : β < z.re) (hD : 0 ≤ D)
    {u w : ℝ → Fin n → ℂ} (hu : ∀ t, HasDerivAt u (-(z • u t) - w t) t)
    (hw : ∀ t, 0 ≤ t → ‖w t‖ ≤ D * Real.exp (-(β * t))) (t : ℝ) (ht : 0 ≤ t) :
    ‖u t‖ ≤ (‖u 0‖ + D / (z.re - β)) * Real.exp (-(β * t)) := by
  set a := z.re - β with ha
  have ha0 : 0 < a := by linarith
  set v : ℝ → Fin n → ℂ := fun s => Complex.exp (z * s) • u s with hv
  have hv' : ∀ s : ℝ, HasDerivAt v (-(Complex.exp (z * s) • w s)) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (z * s)) (Complex.exp (z * s) * z) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp.const_mul z).cexp
    convert h1.smul (hu s) using 1
    module
  have hB : ∀ s, HasDerivAt (fun s => ‖u 0‖ + D / a * Real.exp (a * s))
      (D * Real.exp (a * s)) s := by
    intro s
    have := (((hasDerivAt_id s).const_mul a).exp.const_mul (D / a)).const_add ‖u 0‖
    simp only [id, mul_one] at this
    convert this using 1
    field_simp
  have hmain : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖v s‖ ≤ ‖u 0‖ + D / a * Real.exp (a * s) := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f' := fun s : ℝ => -(Complex.exp (z * s) • w s))
      (fun s _ => (hv' s).continuousAt.continuousWithinAt)
      (fun s _ => (hv' s).hasDerivWithinAt) ?_ hB ?_
    · simp only [hv, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, Real.exp_zero,
        mul_one]
      have : 0 ≤ D / a := div_nonneg hD ha0.le
      linarith
    · intro s hs
      rw [norm_neg, norm_smul, Complex.norm_exp]
      have hre : (z * (s : ℂ)).re = z.re * s := by simp
      rw [hre]
      calc Real.exp (z.re * s) * ‖w s‖ ≤ Real.exp (z.re * s) * (D * Real.exp (-(β * s))) :=
            mul_le_mul_of_nonneg_left (hw s hs.1) (Real.exp_pos _).le
        _ = D * Real.exp (a * s) := by
            rw [mul_left_comm, ← Real.exp_add, ha]; congr 2; ring
  have hvt := hmain t ⟨ht, le_rfl⟩
  have hnv : ‖v t‖ = Real.exp (z.re * t) * ‖u t‖ := by
    simp only [hv, norm_smul, Complex.norm_exp]
    congr 2
    simp
  have hEF : Real.exp (z.re * t) * Real.exp (-(β * t)) = Real.exp (a * t) := by
    rw [← Real.exp_add]; congr 1; rw [ha]; ring
  have hEF1 : 1 ≤ Real.exp (a * t) := Real.one_le_exp (mul_nonneg ha0.le ht)
  have hE : 0 < Real.exp (z.re * t) := Real.exp_pos _
  have key : Real.exp (z.re * t) * ‖u t‖ ≤
      Real.exp (z.re * t) * ((‖u 0‖ + D / a) * Real.exp (-(β * t))) := by
    rw [← hnv]
    refine hvt.trans ?_
    rw [← hEF]
    have h0 : 0 ≤ D / a := div_nonneg hD ha0.le
    rw [← hEF] at hEF1
    nlinarith [norm_nonneg (u 0)]
  exact le_of_mul_le_mul_left key hE

/-- Decay of solutions of `u' = -B u` annihilated by `∏_{z ∈ S} (B - z)`, when `β < Re z` on
`S` (induction on `S`). -/
lemma decay_complex {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (β : ℝ) (S : Multiset ℂ)
    (hS : ∀ z ∈ S, β < z.re) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ → Fin n → ℂ, (∀ t, HasDerivAt u (-(B *ᵥ u t)) t) →
      (∀ t, aeval B (rootsPoly S) *ᵥ u t = 0) →
      ∀ t, 0 ≤ t → ‖u t‖ ≤ K * Real.exp (-(β * t)) * ‖u 0‖ := by
  induction S using Multiset.induction_on with
  | empty =>
    refine ⟨0, le_rfl, fun u _ hP t _ => ?_⟩
    have := hP t
    simp only [rootsPoly, Multiset.map_zero, Multiset.prod_zero, map_one, Matrix.one_mulVec]
      at this
    simp [this]
  | cons z S ih =>
    obtain ⟨K, hK, hKu⟩ := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
    have hz := hS z (Multiset.mem_cons_self z S)
    have hza : 0 < z.re - β := by linarith
    set M := aeval B (X - C z) with hM
    obtain ⟨c, hc, hMc⟩ := exists_mulVec_bound M
    refine ⟨1 + K * c / (z.re - β), by positivity, fun u hu hP t ht => ?_⟩
    have hMB : M * B = B * M := by
      have := ((Polynomial.commute_X (X - C z)).map (aeval B)).eq
      simpa only [aeval_X] using this.symm
    have hw : ∀ s, HasDerivAt (fun s => M *ᵥ u s) (-(B *ᵥ (M *ᵥ u s))) s := by
      intro s
      have := hasDerivAt_mulVec M (hu s)
      rwa [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hMB, ← Matrix.mulVec_mulVec] at this
    have hwP : ∀ s, aeval B (rootsPoly S) *ᵥ (M *ᵥ u s) = 0 := by
      intro s
      rw [Matrix.mulVec_mulVec, hM, ← map_mul, ← rootsPoly_cons]
      exact hP s
    have hwb : ∀ s, 0 ≤ s → ‖M *ᵥ u s‖ ≤ K * c * ‖u 0‖ * Real.exp (-(β * s)) := by
      intro s hs
      have h1 := hKu _ hw hwP s hs
      have h2 := hMc (u 0)
      calc _ ≤ K * Real.exp (-(β * s)) * ‖M *ᵥ u 0‖ := h1
        _ ≤ K * Real.exp (-(β * s)) * (c * ‖u 0‖) := by gcongr
        _ = _ := by ring
    have hu' : ∀ s, HasDerivAt u (-(z • u s) - M *ᵥ u s) s := by
      intro s
      convert hu s using 1
      simp only [hM, map_sub, aeval_X, aeval_C, Matrix.sub_mulVec,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
      abel
    have := norm_le_of_hasDerivAt_neg_smul_sub hz (by positivity) hu' hwb t ht
    calc ‖u t‖ ≤ _ := this
      _ = _ := by ring

/-- A positive decay rate below all the real parts. -/
lemma exists_pos_lt_re (S : Multiset ℂ) (hS : ∀ z ∈ S, 0 < z.re) :
    ∃ β : ℝ, 0 < β ∧ ∀ z ∈ S, β < z.re := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons z S ih =>
    obtain ⟨β, hβ, hβS⟩ := ih fun w hw => hS w (Multiset.mem_cons_of_mem hw)
    have hz := hS z (Multiset.mem_cons_self z S)
    refine ⟨min β (z.re / 2), lt_min hβ (by linarith), fun w hw => ?_⟩
    rcases Multiset.mem_cons.1 hw with rfl | hw
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (hβS w hw)

/-- Complexifying a real vector does not change its sup norm. -/
lemma norm_ofReal_comp {n : ℕ} (y : Fin n → ℝ) :
    ‖(fun i => (y i : ℂ))‖ = ‖y‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [Complex.norm_real]; exact norm_le_pi_norm y i
  · have := norm_le_pi_norm (fun i => (y i : ℂ)) i
    rwa [Complex.norm_real] at this

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ} {S : Multiset ℂ}

/-- `lam` is a simple root of `A.charpoly`. -/
lemma rootMultiplicity_charpoly_eq_one
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S) (hlam : lam < 0)
    (hS : ∀ z ∈ S, 0 < z.re) : A.charpoly.rootMultiplicity lam = 1 := by
  have hnot : (lam : ℂ) ∉ S := fun h => by
    have := hS _ h
    simp only [Complex.ofReal_re] at this
    linarith
  rw [Polynomial.eq_rootMultiplicity_map (algebraMap ℝ ℂ).injective, ← Polynomial.count_roots,
    Complex.coe_algebraMap, hroots, Multiset.count_cons_self, Multiset.count_eq_zero.2 hnot]

/-- `A.charpoly = (X - lam) q`, with `q := A.charpoly /ₘ (X - lam)`. -/
lemma mul_divByMonic_charpoly (h : A.charpoly.rootMultiplicity lam = 1) :
    (X - C lam) * (A.charpoly /ₘ (X - C lam)) = A.charpoly := by
  rw [mul_divByMonic_eq_iff_isRoot, ← rootMultiplicity_pos A.charpoly_monic.ne_zero, h]
  exact one_pos

/-- `q(lam) ≠ 0`, as `lam` is a simple root. -/
lemma eval_divByMonic_charpoly_ne_zero (h : A.charpoly.rootMultiplicity lam = 1) :
    (A.charpoly /ₘ (X - C lam)).eval lam ≠ 0 := by
  intro h0
  have hne : (X - C lam) * (A.charpoly /ₘ (X - C lam)) ≠ 0 := by
    rw [mul_divByMonic_charpoly h]; exact A.charpoly_monic.ne_zero
  have hq : A.charpoly /ₘ (X - C lam) ≠ 0 := right_ne_zero_of_mul hne
  have h1 := rootMultiplicity_mul (x := lam) hne
  rw [mul_divByMonic_charpoly h, h, rootMultiplicity_X_sub_C_self] at h1
  have h2 := (rootMultiplicity_pos hq).2 h0
  omega

/-- Over `ℂ`, `q = ∏_{z ∈ S} (X - z)`. -/
lemma map_divByMonic_charpoly
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S)
    (h : A.charpoly.rootMultiplicity lam = 1) :
    (A.charpoly /ₘ (X - C lam)).map (algebraMap ℝ ℂ) = rootsPoly S := by
  have hmon : (A.charpoly.map (algebraMap ℝ ℂ)).Monic := A.charpoly_monic.map _
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hmon
    IsAlgClosed.card_roots_eq_natDegree
  rw [hroots, Multiset.map_cons, Multiset.prod_cons] at hsplit
  have h2 := congrArg (Polynomial.map (algebraMap ℝ ℂ)) (mul_divByMonic_charpoly h)
  rw [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, Complex.coe_algebraMap, ← hsplit] at h2
  exact mul_left_cancel₀ (X_sub_C_ne_zero _) h2

/-- Cayley–Hamilton: `A q(A) = lam q(A)`. -/
lemma toLin'_aeval_divByMonic (h : A.charpoly.rootMultiplicity lam = 1) (y : Fin n → ℝ) :
    Matrix.toLin' A (aeval (Matrix.toLin' A) (A.charpoly /ₘ (X - C lam)) y) =
      lam • aeval (Matrix.toLin' A) (A.charpoly /ₘ (X - C lam)) y := by
  have h0 : aeval (Matrix.toLin' A) A.charpoly = 0 := by
    rw [← Matrix.charpoly_toLin']; exact LinearMap.aeval_self_charpoly _
  rw [← mul_divByMonic_charpoly h, map_mul, map_sub, aeval_X, aeval_C] at h0
  have := LinearMap.congr_fun h0 y
  simp only [Module.End.mul_apply, LinearMap.sub_apply, Module.algebraMap_end_apply,
    LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

/-- The eigenspace of a simple eigenvalue is spanned by any eigenvector. -/
lemma exists_eq_smul_of_eigen (h : A.charpoly.rootMultiplicity lam = 1) {μ : Fin n → ℝ}
    (hμ : μ ≠ 0) (heig : A.mulVec μ = lam • μ) {x : Fin n → ℝ}
    (hx : Matrix.toLin' A x = lam • x) : ∃ d : ℝ, x = d • μ := by
  have hle := LinearMap.finrank_eigenspace_le (Matrix.toLin' A) lam
  rw [Matrix.charpoly_toLin', h] at hle
  obtain ⟨v₀, hv₀⟩ := finrank_le_one_iff.1 hle
  have hμW : μ ∈ Module.End.eigenspace (Matrix.toLin' A) lam := by
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, heig]
  have hxW : x ∈ Module.End.eigenspace (Matrix.toLin' A) lam := Module.End.mem_eigenspace_iff.2 hx
  obtain ⟨c₁, hc₁⟩ := hv₀ ⟨μ, hμW⟩
  obtain ⟨c₂, hc₂⟩ := hv₀ ⟨x, hxW⟩
  have e₁ : c₁ • (v₀ : Fin n → ℝ) = μ := congrArg Subtype.val hc₁
  have e₂ : c₂ • (v₀ : Fin n → ℝ) = x := congrArg Subtype.val hc₂
  have hc₁0 : c₁ ≠ 0 := by
    rintro rfl; rw [zero_smul] at e₁; exact hμ e₁.symm
  refine ⟨c₂ / c₁, ?_⟩
  rw [← e₁, ← e₂, smul_smul, div_mul_cancel₀ _ hc₁0]

/-- Polynomials in `toLin' A` act as the matrix polynomials in `A`. -/
lemma aeval_toLin'_apply (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ[X]) (y : Fin n → ℝ) :
    aeval (Matrix.toLin' A) p y = aeval A p *ᵥ y := by
  rw [← Matrix.toLin'_apply]
  exact LinearMap.congr_fun (aeval_algHom_apply Matrix.toLinAlgEquiv' A p) y

/-- `p(f)` commutes with `f`. -/
lemma aeval_apply_comm (f : Module.End ℝ (Fin n → ℝ)) (p : ℝ[X]) (y : Fin n → ℝ) :
    aeval f p (f y) = f (aeval f p y) := by
  have := LinearMap.congr_fun ((Polynomial.commute_X p).map (aeval f)).eq y
  simpa only [aeval_X, Module.End.mul_apply] using this.symm

/-- Complexification commutes with the action of a real matrix. -/
lemma ofReal_mulVec (A : Matrix (Fin n) (Fin n) ℝ) (y : Fin n → ℝ) :
    (fun i => (((A *ᵥ y) i : ℝ) : ℂ)) = A.map (algebraMap ℝ ℂ) *ᵥ (fun i => (y i : ℂ)) := by
  funext i
  exact RingHom.map_mulVec (algebraMap ℝ ℂ) A y i

/-- Real decay: if `q(A) v = 0` then `‖exp(-t L) v‖ ≤ K e^{-βt} ‖v‖` for `t ≥ 0`. -/
lemma decay_real
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S)
    (h : A.charpoly.rootMultiplicity lam = 1) {β : ℝ} (hβ : ∀ z ∈ S, β < z.re) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : Fin n → ℝ,
      aeval (Matrix.toLin' A) (A.charpoly /ₘ (X - C lam)) v = 0 → ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((-t) • LinearMap.toContinuousLinearMap (Matrix.toLin' A)) v‖ ≤
        K * Real.exp (-(β * t)) * ‖v‖ := by
  set q := A.charpoly /ₘ (X - C lam) with hq
  set L := LinearMap.toContinuousLinearMap (Matrix.toLin' A) with hL
  set B := A.map (algebraMap ℝ ℂ) with hB
  obtain ⟨K, hK, hKu⟩ := decay_complex B β S hβ
  refine ⟨max K 1, lt_max_of_lt_right one_pos, fun v hv t ht => ?_⟩
  set x : ℝ → Fin n → ℝ := fun s => NormedSpace.exp ((-s) • L) v with hx
  have hxd : ∀ s, HasDerivAt x (-(A *ᵥ x s)) s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const' L (-s)).scomp s (hasDerivAt_neg s)
    have h2 := (ContinuousLinearMap.apply ℝ (Fin n → ℝ) v).hasFDerivAt.comp_hasDerivAt s h1
    refine h2.congr_deriv ?_
    simp only [ContinuousLinearMap.apply_apply, neg_one_smul, neg_apply,
      mul_apply_eq_comp, hL, LinearMap.coe_toContinuousLinearMap',
      Matrix.toLin'_apply, hx]
  have hQ : ∀ s, aeval (Matrix.toLin' A) q (x s) = 0 := by
    intro s
    have hc : Commute (LinearMap.toContinuousLinearMap (aeval (Matrix.toLin' A) q)) L :=
      ContinuousLinearMap.ext fun y => by
        simp only [hL, mul_apply_eq_comp, LinearMap.coe_toContinuousLinearMap']
        exact aeval_apply_comm _ _ _
    have := congrArg (fun T => T v) ((hc.smul_right (-s)).exp_right).eq
    simpa [hx, hv] using this
  set u : ℝ → Fin n → ℂ := fun s i => ((x s i : ℝ) : ℂ) with hu
  have hud : ∀ s, HasDerivAt u (-(B *ᵥ u s)) s := by
    intro s
    have : HasDerivAt u (fun i => (((-(A *ᵥ x s)) i : ℝ) : ℂ)) s :=
      hasDerivAt_pi.2 fun i => (hasDerivAt_pi.1 (hxd s) i).ofReal_comp
    convert this using 1
    rw [hB, ← ofReal_mulVec]
    funext i
    simp
  have hP : ∀ s, aeval B (rootsPoly S) *ᵥ u s = 0 := by
    intro s
    rw [← map_divByMonic_charpoly hroots h, aeval_map_algebraMap]
    have hBq : aeval B q = (aeval A q).map (algebraMap ℝ ℂ) :=
      aeval_algHom_apply (Algebra.ofId ℝ ℂ).mapMatrix A q
    have h2 : aeval A q *ᵥ x s = 0 := by rw [← aeval_toLin'_apply]; exact hQ s
    rw [hBq, hu, ← ofReal_mulVec, h2]
    funext i
    simp
  have hu0 : ‖u 0‖ = ‖v‖ := by
    rw [hu, norm_ofReal_comp]
    simp [hx]
  have hut : ‖u t‖ = ‖x t‖ := norm_ofReal_comp _
  have hfin := hKu u hud hP t ht
  rw [hut, hu0] at hfin
  refine hfin.trans ?_
  gcongr
  exact le_max_left _ _

end SMLinear

open SMLinear in
/-- The linear data `OneDimDichotomy` for `L = toLin' A` when the complex roots of `A.charpoly`
are `lam :: S` with `lam < 0 < Re z` for `z ∈ S`, and `A μ = lam μ`, `μ ≠ 0`. -/
theorem OneDimDichotomy.ofCharpoly {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {lam : ℝ}
    {μ : Fin n → ℝ} {S : Multiset ℂ}
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S) (hlam : lam < 0)
    (hS : ∀ z ∈ S, 0 < z.re) (hμ : μ ≠ 0) (heig : A.mulVec μ = lam • μ) :
    Nonempty (OneDimDichotomy (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) lam μ) := by
  have h1 := rootMultiplicity_charpoly_eq_one hroots hlam hS
  obtain ⟨β, hβ, hβS⟩ := exists_pos_lt_re S hS
  obtain ⟨K, hK, hdecay⟩ := decay_real hroots h1 hβS
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by simpa using Function.ne_iff.1 hμ
  set q := A.charpoly /ₘ (X - C lam) with hq
  set Q := aeval (Matrix.toLin' A) q with hQ
  have hc : q.eval lam * μ i ≠ 0 := mul_ne_zero (eval_divByMonic_charpoly_ne_zero h1) hi
  let ℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap ((q.eval lam * μ i)⁻¹ • (LinearMap.proj i ∘ₗ Q))
  have hℓ : ∀ v, ℓ v = (q.eval lam * μ i)⁻¹ * Q v i := fun v => rfl
  have hQμ : Q μ = q.eval lam • μ := by
    refine Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.2 ⟨?_, hμ⟩)
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, heig]
  refine ⟨⟨ℓ, ?_, ?_, β, K, hβ, hK, ?_⟩⟩
  · rw [hℓ, hQμ, Pi.smul_apply, smul_eq_mul]
    exact inv_mul_cancel₀ hc
  · intro v
    rw [hℓ, hℓ, LinearMap.coe_toContinuousLinearMap', hQ, aeval_apply_comm,
      toLin'_aeval_divByMonic h1 v, Pi.smul_apply, smul_eq_mul]
    ring
  · intro v hv t ht
    refine hdecay v ?_ t ht
    obtain ⟨d, hd⟩ := exists_eq_smul_of_eigen h1 hμ heig (toLin'_aeval_divByMonic h1 v)
    have hd' : Q v = d • μ := hd
    rw [hℓ, hd', Pi.smul_apply, smul_eq_mul] at hv
    have hd0 : d = 0 := by
      rcases mul_eq_zero.1 hv with h | h
      · exact absurd (inv_eq_zero.1 h) hc
      · exact (mul_eq_zero.1 h).resolve_right hi
    rw [hd', hd0, zero_smul]

end RevealingRR

end
