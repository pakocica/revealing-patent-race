import RevealingRR.Common

/-!
# The local stable-manifold theorem (statement) and generic ODE facts

Generic file: nothing here refers to the paper.

## The stable-manifold theorem as a named statement

`OneDimStableManifoldStatement` is the local stable-manifold theorem for a `C¹` vector field `f`
on `ℝⁿ = Fin n → ℝ` at a critical point `x₀` whose Jacobian `A` has one real eigenvalue `λ < 0`
(eigenvector `μ`), simple, while all other eigenvalues (complex roots of the characteristic
polynomial, with multiplicity) have positive real part. It is a `def … : Prop`, **not** an axiom.
Results that need it take `(hSM : OneDimStableManifoldStatement)` as a hypothesis. The statement is
proved in `SMProof.lean` (`oneDimStableManifoldStatement`), which discharges all of them at once;
`Unconditional.lean` states the results without it.

It is a true theorem. The critical point is hyperbolic, with stable subspace `E^s = span μ`
(`λ` is simple) and `A`-invariant complement `E^u` (the sum of the generalized eigenspaces of
the eigenvalues with positive real part). The stable-manifold theorem (Teschl, *Ordinary
Differential Equations and Dynamical Systems*, AMS 2012, §9.2; Perko, *Differential Equations
and Dynamical Systems*, 3rd ed., §2.7; Hirsch–Smale–Devaney, *Differential Equations, Dynamical
Systems, and an Introduction to Chaos*, Ch. 8) gives a neighbourhood `U` of `x₀` and a `C¹`
map `h : E^s → E^u` with `h(0) = 0`, `Dh(0) = 0`, such that the *local* stable set
`W_U = {x ∈ U : φ_t(x) ∈ U for all t ≥ 0, φ_t(x) → x₀}` is the graph `{x₀ + aμ + h(aμ)}` over a
neighbourhood of `0` in `E^s`. (The global stable set intersected with `U` need not be a graph:
a homoclinic orbit can re-enter `U`; this is why clause 3 below says "eventually".) Put
`γ(a) = x₀ + aμ + h(aμ)` and let `ℓ` be the coordinate of `E^s` along `E^u` (`ℓ μ = 1`, `ℓ = 0`
on `E^u`). Then:

* `γ(0) = x₀`, `γ'(0) = μ` (tangency), and `ℓ(γ(a) − x₀) = a`
  (the curve is a graph over the stable coordinate; in particular `γ` is injective);
* forward orbits starting on the curve exist for all `t ≥ 0` and converge to `x₀`, and stay on
  the curve for `δ` small (the restricted flow `ȧ = ℓ f(γ(a)) = λa + o(a)` moves `a` towards `0`,
  so the orbit cannot leave the part of the graph inside `U`; this is Perko's `φ_t(S) ⊂ S`);
* a solution converging to `x₀` lies in `U` for large `t`, hence on the curve.

Clauses 2 and 3 use the *same* `δ`. This is slightly stronger than the textbook statement and
holds after shrinking `δ`: the restricted scalar flow `ȧ = λa + o(a)` has `a ȧ < 0` for small
`|a| ≠ 0`, so `(−δ, δ)` is forward invariant for the curve coordinate, and clause 3 only gets
easier as `δ` shrinks.

The textbook theorem also says that `γ` is `C¹` on `(−δ, δ)`. The statement omits this:
no result used it, and without it the proof needs only a Lipschitz curve that is differentiable at
`0`, which avoids the hardest part of the textbook proof. Dropping a conclusion only weakens the
statement, so it is still a true theorem.

What is **not** in the statement: that the stable manifold is a graph over a particular
coordinate (for the paper, the belief `p`), and any global (backward) extension of the curve.
The paper-specific files derive what they need from tangency, `μ_p ≠ 0`, and ODE facts.

## Generic ODE facts proved here

* `ode_unique_right`, `ode_unique_left`: uniqueness forward and backward in time for a `C¹`
  autonomous field on a finite-dimensional space (Mathlib's `ODE_solution_unique_of_mem_Icc_*`
  with Lipschitz bounds on balls).
* `exists_global_flow`: a `C¹` vector field with compact support has a solution on all of `ℝ`
  through every point (Mathlib's Picard–Lindelöf on `[−T, T]`, glued by uniqueness).
* `eq_zero_of_tendsto_atTop` (from `deriv_tendsto_zero` of `Common.lean`),
  `eq_zero_of_tendsto_atBot`: if `z → L` and `ż → c` then `c = 0` (the step "`ṗ → 0`" at a limit).
* `tendsto_div_of_hasDerivAt`: a ratio of two functions vanishing at `0` tends to the ratio of
  their derivatives (`h(a)/k(a) → c/d`).
* `StableCurve`: the data of the statement at one critical point (`StableCurve.of_statement`) and
  its generic consequences (tangency ratios along the curve and along convergent solutions). It is
  shared by the symmetric (`SymSM`) and the asymmetric (`AsymSM`) systems.
-/

open Set Filter Topology Metric

noncomputable section

namespace RevealingRR

/-! ## The statement -/

/-- **Local stable-manifold theorem, one-dimensional stable direction** (statement only).

Let `f : ℝⁿ → ℝⁿ` be `C¹`, `f x₀ = 0`, with Jacobian `A` at `x₀`, and suppose the complex roots of
the characteristic polynomial of `A` are `λ` together with a multiset `S` of roots with positive
real part, where `λ < 0` is real (so `λ` is simple); let `μ ≠ 0` with `A μ = λ μ`. Then there are
`δ > 0`, a curve `γ` and a linear functional `ℓ` such that

1. `γ 0 = x₀`, `γ' 0 = μ`, and `ℓ (γ a − x₀) = a` for `|a| < δ`;
2. for `|a| < δ` the forward solution from `γ a` exists for all `t ≥ 0`, stays on
   `γ '' (−δ, δ)` and converges to `x₀`;
3. every solution on `[0, ∞)` that converges to `x₀` lies on `γ '' (−δ, δ)` for all large `t`.

Solutions are taken with a right derivative at `t = 0` and two-sided derivatives at `t > 0`.
See the module docstring for why this is a true theorem, with references. -/
def OneDimStableManifoldStatement : Prop :=
  ∀ (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ) (x₀ : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (μ : Fin n → ℝ) (S : Multiset ℂ),
    ContDiff ℝ 1 f → f x₀ = 0 →
    HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) x₀ →
    (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S → lam < 0 →
    (∀ z ∈ S, 0 < z.re) → μ ≠ 0 → A.mulVec μ = lam • μ →
    ∃ δ > (0 : ℝ), ∃ (γ : ℝ → Fin n → ℝ) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ),
      γ 0 = x₀ ∧ HasDerivAt γ μ 0 ∧
      (∀ a ∈ Ioo (-δ) δ, ℓ (γ a - x₀) = a) ∧
      (∀ a ∈ Ioo (-δ) δ, ∃ x : ℝ → Fin n → ℝ, x 0 = γ a ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
        (∀ t, 0 ≤ t → x t ∈ γ '' Ioo (-δ) δ) ∧ Tendsto x atTop (𝓝 x₀)) ∧
      (∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) →
        Tendsto x atTop (𝓝 x₀) → ∀ᶠ t in atTop, x t ∈ γ '' Ioo (-δ) δ)

/-! ## Uniqueness of solutions of `C¹` autonomous equations -/

section Unique

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E}

/-- A `C¹` map is Lipschitz on every closed ball. -/
theorem exists_lipschitzOnWith_closedBall (hf : ContDiff ℝ 1 f) (R : ℝ) :
    ∃ K, LipschitzOnWith K f (closedBall 0 R) :=
  hf.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_closedBall 0 R)
    (isCompact_closedBall 0 R)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Two continuous paths on a compact interval lie in a common closed ball. -/
theorem exists_closedBall_of_continuousOn {x y : ℝ → E} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hy : ContinuousOn y (Icc a b)) :
    ∃ R, ∀ t ∈ Icc a b, x t ∈ closedBall (0 : E) R ∧ y t ∈ closedBall (0 : E) R := by
  obtain ⟨R1, hR1⟩ := ((isCompact_Icc.image_of_continuousOn hx).isBounded).subset_closedBall 0
  obtain ⟨R2, hR2⟩ := ((isCompact_Icc.image_of_continuousOn hy).isBounded).subset_closedBall 0
  refine ⟨max R1 R2, fun t ht => ⟨?_, ?_⟩⟩
  · exact closedBall_subset_closedBall (le_max_left _ _) (hR1 (mem_image_of_mem x ht))
  · exact closedBall_subset_closedBall (le_max_right _ _) (hR2 (mem_image_of_mem y ht))

/-- **Forward uniqueness** for `ẋ = f(x)`, `f` of class `C¹`: two solutions on `[a, b]` (right
derivatives) that agree at `a` agree on `[a, b]`. -/
theorem ode_unique_right (hf : ContDiff ℝ 1 f) {x y : ℝ → E} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ico a b, HasDerivWithinAt x (f (x t)) (Ici t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ico a b, HasDerivWithinAt y (f (y t)) (Ici t) t)
    (ha : x a = y a) : EqOn x y (Icc a b) := by
  obtain ⟨R, hR⟩ := exists_closedBall_of_continuousOn hx hy
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf R
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => f) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) hx hx' (fun t ht => (hR t (Ico_subset_Icc_self ht)).1) hy hy'
    (fun t ht => (hR t (Ico_subset_Icc_self ht)).2) ha

/-- **Backward uniqueness** for `ẋ = f(x)`, `f` of class `C¹`: two solutions on `[a, b]` (left
derivatives) that agree at `b` agree on `[a, b]`. -/
theorem ode_unique_left (hf : ContDiff ℝ 1 f) {x y : ℝ → E} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (hx' : ∀ t ∈ Ioc a b, HasDerivWithinAt x (f (x t)) (Iic t) t)
    (hy : ContinuousOn y (Icc a b)) (hy' : ∀ t ∈ Ioc a b, HasDerivWithinAt y (f (y t)) (Iic t) t)
    (hb : x b = y b) : EqOn x y (Icc a b) := by
  obtain ⟨R, hR⟩ := exists_closedBall_of_continuousOn hx hy
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall hf R
  exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => f) (s := fun _ => closedBall 0 R)
    (fun _ _ => hK) hx hx' (fun t ht => (hR t (Ioc_subset_Icc_self ht)).1) hy hy'
    (fun t ht => (hR t (Ioc_subset_Icc_self ht)).2) hb

end Unique

/-! ## Global solutions for compactly supported fields -/

section GlobalFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → E}

/-- Picard–Lindelöf on `[−T, T]` for a bounded, globally Lipschitz autonomous field. -/
theorem exists_flow_Icc {K L : NNReal} (hK : LipschitzWith K f) (hL : ∀ x, ‖f x‖ ≤ L)
    (x₀ : E) (T : NNReal) :
    ∃ α : ℝ → E, α 0 = x₀ ∧
      ∀ t ∈ Icc (-(T : ℝ)) T, HasDerivWithinAt α (f (α t)) (Icc (-(T : ℝ)) T) t := by
  have h0 : (0 : ℝ) ∈ Icc (-(T : ℝ)) T := ⟨by simp, T.2⟩
  have hPL : IsPicardLindelof (fun _ => f) (tmin := -(T : ℝ)) (tmax := T) ⟨0, h0⟩ x₀ (L * T) 0 L
      K := by
    refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuousOn_const,
      fun _ _ x _ => hL x, ?_⟩
    simp
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- **Global existence** for `ẋ = f(x)` with `f` of class `C¹` and compactly supported: through
every point there is a solution defined on all of `ℝ`. -/
theorem exists_global_flow (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (x₀ : E) :
    ∃ x : ℝ → E, x 0 = x₀ ∧ ∀ t, HasDerivAt x (f (x t)) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hfc hf one_ne_zero
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  set L : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hL : ∀ x, ‖f x‖ ≤ L := fun x => le_trans (hC x) (le_max_left _ _)
  have hex := fun n : ℕ => exists_flow_Icc hK hL x₀ (n : NNReal)
  choose α hα0 hα using hex
  -- interior points of `[−n, n]`: two-sided derivatives
  have hαd : ∀ n : ℕ, ∀ t ∈ Ioo (-(n : ℝ)) n, HasDerivAt (α n) (f (α n t)) t := by
    intro n t ht
    have := hα n t (by simpa using Ioo_subset_Icc_self ht)
    simp only [NNReal.coe_natCast] at this
    exact this.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hαc : ∀ n : ℕ, ContinuousOn (α n) (Icc (-(n : ℝ)) n) := by
    intro n t ht
    have := (hα n t (by simpa using ht)).continuousWithinAt
    simpa using this
  -- the local solutions agree on common intervals
  have hagree : ∀ m n : ℕ, m ≤ n → 1 ≤ m → EqOn (α m) (α n) (Icc (-(m : ℝ)) m) := by
    intro m n hmn hm
    have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => f) (s := fun _ => univ) (K := K)
      (fun _ _ => hK.lipschitzOnWith) (t₀ := 0) ⟨by linarith, by linarith⟩ (hαc m)
      (fun t ht => hαd m t ht) (fun _ _ => trivial)
      ((hαc n).mono (Icc_subset_Icc (by linarith) hmn'))
      (fun t ht => hαd n t ⟨by linarith [ht.1], by linarith [ht.2]⟩) (fun _ _ => trivial)
      (by rw [hα0, hα0])
  set N : ℝ → ℕ := fun t => ⌈|t|⌉₊ + 1
  refine ⟨fun t => α (N t) t, by simp [N, hα0], fun t => ?_⟩
  set M : ℕ := ⌈|t|⌉₊ + 2
  have hM : |t| + 1 ≤ M := by
    have := Nat.le_ceil |t|
    simp only [M]; push_cast; linarith
  have hev : (fun s => α (N s) s) =ᶠ[𝓝 t] α M := by
    have hball : Ioo (-(|t| + 1)) (|t| + 1) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [neg_abs_le t]) (by linarith [le_abs_self t])
    filter_upwards [hball] with s hs
    have hs' : |s| < |t| + 1 := abs_lt.2 ⟨by linarith [hs.1], hs.2⟩
    have hNs : N s ≤ M := by
      simp only [N, M]
      have : ⌈|s|⌉₊ ≤ ⌈|t|⌉₊ + 1 := by
        rw [Nat.ceil_le]; push_cast
        linarith [Nat.le_ceil |t|]
      omega
    have hsN : s ∈ Icc (-(N s : ℝ)) (N s) := by
      have h1 := Nat.le_ceil |s|
      have h2 : (N s : ℝ) = ⌈|s|⌉₊ + 1 := by simp [N]
      exact ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
    exact hagree (N s) M hNs (by simp [N]) hsN
  have htM : t ∈ Ioo (-(M : ℝ)) M := ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hd := hαd M t htM
  convert hd.congr_of_eventuallyEq hev using 2
  exact hev.eq_of_nhds

end GlobalFlow

/-! ## Limits of derivatives along convergent paths -/

/-- If `z → L` and `ż → c` as `t → ∞`, then `c = 0`. -/
theorem eq_zero_of_tendsto_atTop {z z' : ℝ → ℝ} {L c T : ℝ}
    (hd : ∀ t, T < t → HasDerivAt z (z' t) t) (hz : Tendsto z atTop (𝓝 L))
    (hz' : Tendsto z' atTop (𝓝 c)) : c = 0 :=
  deriv_tendsto_zero (a := T + 1)
    (fun t ht => (hd t (by linarith [mem_Ici.1 ht])).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (by linarith)).hasDerivWithinAt) hz hz'

/-- If `z → L` and `ż → c` as `t → −∞`, then `c = 0`. -/
theorem eq_zero_of_tendsto_atBot {z z' : ℝ → ℝ} {L c T : ℝ}
    (hd : ∀ t, t < T → HasDerivAt z (z' t) t) (hz : Tendsto z atBot (𝓝 L))
    (hz' : Tendsto z' atBot (𝓝 c)) : c = 0 := by
  have h := eq_zero_of_tendsto_atTop (z := fun t => z (-t)) (z' := fun t => -z' (-t)) (L := L)
    (c := -c) (T := -T) (fun t ht => by
      have := (hd (-t) (by linarith)).comp t (hasDerivAt_neg t)
      simpa [mul_comm, Function.comp_def] using this)
    (hz.comp tendsto_neg_atTop_atBot) ((hz'.comp tendsto_neg_atTop_atBot).neg)
  linarith

/-! ## Ratios of functions vanishing at `0` -/

/-- If `h 0 = k 0 = 0`, `h' 0 = c` and `k' 0 = d ≠ 0`, then `h a / k a → c / d` as `a → 0`,
`a ≠ 0`. -/
theorem tendsto_div_of_hasDerivAt {h k : ℝ → ℝ} {c d : ℝ} (hh : HasDerivAt h c 0)
    (hk : HasDerivAt k d 0) (h0 : h 0 = 0) (k0 : k 0 = 0) (hd : d ≠ 0) :
    Tendsto (fun a => h a / k a) (𝓝[≠] 0) (𝓝 (c / d)) := by
  have th := hh.tendsto_slope_zero
  have tk := hk.tendsto_slope_zero
  simp only [zero_add, h0, k0, sub_zero, smul_eq_mul] at th tk
  refine (th.div tk hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : a ≠ 0)
  rw [Pi.div_apply, mul_div_mul_left _ _ (inv_ne_zero ha)]

/-! ## The data of the statement at one critical point -/

/-- What `OneDimStableManifoldStatement` provides at a critical point `x₀` of `f` with Jacobian
`A` and stable eigenpair `(λ, μ)`: the curve `γ` with coordinate `ℓ`, forward orbits on the curve,
and attraction of every convergent solution, together with the hypotheses the statement was
applied to. `Symmetric.SymSM` (Problem 1 `prob:ODEsyme`) and `Asymmetric.AsymSM` (Problem S1
`prob:ODE1pe`) extend it with the problem-specific signs of `μ`. -/
structure StableCurve (n : ℕ) (f : (Fin n → ℝ) → Fin n → ℝ) (x₀ : Fin n → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) where
  δ : ℝ
  γ : ℝ → Fin n → ℝ
  ℓ : (Fin n → ℝ) →L[ℝ] ℝ
  lam : ℝ
  μ : Fin n → ℝ
  hδ : 0 < δ
  hγ0 : γ 0 = x₀
  hγd : HasDerivAt γ μ 0
  hℓ : ∀ a ∈ Ioo (-δ) δ, ℓ (γ a - x₀) = a
  fwd : ∀ a ∈ Ioo (-δ) δ, ∃ x : ℝ → Fin n → ℝ, x 0 = γ a ∧
    (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
    (∀ t, 0 ≤ t → x t ∈ γ '' Ioo (-δ) δ) ∧ Tendsto x atTop (𝓝 x₀)
  attract : ∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) →
    Tendsto x atTop (𝓝 x₀) → ∀ᶠ t in atTop, x t ∈ γ '' Ioo (-δ) δ
  hf0 : f x₀ = 0
  hF : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) x₀
  hlam : lam < 0
  hμ : μ ≠ 0
  heig : A.mulVec μ = lam • μ

namespace StableCurve

variable {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- `OneDimStableManifoldStatement`, applied at `x₀`, gives the data, with the given `λ`, `μ`. -/
theorem of_statement (hSM : OneDimStableManifoldStatement) {lam : ℝ} {μ : Fin n → ℝ}
    {S : Multiset ℂ} (hf : ContDiff ℝ 1 f) (hf0 : f x₀ = 0)
    (hF : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) x₀)
    (hroots : (A.charpoly.map (algebraMap ℝ ℂ)).roots = (lam : ℂ) ::ₘ S) (hlam : lam < 0)
    (hS : ∀ z ∈ S, 0 < z.re) (hμ : μ ≠ 0) (heig : A.mulVec μ = lam • μ) :
    ∃ C : StableCurve n f x₀ A, C.lam = lam ∧ C.μ = μ := by
  obtain ⟨δ, hδ, γ, ℓ, hγ0, hγd, hℓ, hfwd, hatt⟩ :=
    hSM n f x₀ A lam μ S hf hf0 hF hroots hlam hS hμ heig
  exact ⟨⟨δ, γ, ℓ, lam, μ, hδ, hγ0, hγd, hℓ, hfwd, hatt, hf0, hF, hlam, hμ, heig⟩, rfl, rfl⟩

variable (C : StableCurve n f x₀ A)

/-- A point of the curve is `γ` at its coordinate `ℓ(y − x₀)`. -/
theorem mem_curve {y : Fin n → ℝ} (h : y ∈ C.γ '' Ioo (-C.δ) C.δ) :
    C.ℓ (y - x₀) ∈ Ioo (-C.δ) C.δ ∧ y = C.γ (C.ℓ (y - x₀)) := by
  obtain ⟨b, hb, rfl⟩ := h
  rw [C.hℓ b hb]
  exact ⟨hb, rfl⟩

/-- Along the curve, the `i`-th component of the field has derivative `λ μ_i` at `0`. -/
theorem hasDerivAt_field_comp (i : Fin n) :
    HasDerivAt (fun a => f (C.γ a) i) (C.lam * C.μ i) 0 := by
  have hF : HasFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) (C.γ 0) := by
    rw [C.hγ0]; exact C.hF
  have h1 := hF.comp_hasDerivAt (0 : ℝ) C.hγd
  have hv : (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) C.μ = C.lam • C.μ := by
    simp [Matrix.toLin'_apply, C.heig]
  rw [hv] at h1
  have := hasDerivAt_pi.1 h1 i
  simpa [Function.comp_def] using this

theorem field_comp_zero (i : Fin n) : f (C.γ 0) i = 0 := by
  rw [C.hγ0, C.hf0]; rfl

theorem hasDerivAt_coord_comp (i : Fin n) :
    HasDerivAt (fun a => C.γ a i - x₀ i) (C.μ i) 0 :=
  (hasDerivAt_pi.1 C.hγd i).sub_const _

theorem coord_comp_zero (i : Fin n) : C.γ 0 i - x₀ i = 0 := by
  rw [C.hγ0, sub_self]

/-- **Tangency along the curve:** `F^i / F^j → μ_i / μ_j` as the curve parameter tends to `0`. -/
theorem tendsto_field_ratio_curve (i j : Fin n) (hj : C.μ j ≠ 0) :
    Tendsto (fun a => f (C.γ a) i / f (C.γ a) j) (𝓝[≠] 0) (𝓝 (C.μ i / C.μ j)) := by
  have := tendsto_div_of_hasDerivAt (C.hasDerivAt_field_comp i) (C.hasDerivAt_field_comp j)
    (C.field_comp_zero i) (C.field_comp_zero j) (mul_ne_zero C.hlam.ne hj)
  rwa [mul_div_mul_left _ _ C.hlam.ne] at this

/-- The curve coordinate of a function converging to `x₀` tends to `0`. -/
theorem tendsto_coord {x : ℝ → Fin n → ℝ} (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun t => C.ℓ (x t - x₀)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun t => x t - x₀) atTop (𝓝 0) := by
    simpa using hx.sub_const x₀
  have := (C.ℓ.continuous.tendsto 0).comp h0
  rw [map_zero] at this
  exact this

variable {Y : ℝ → Fin n → ℝ}

/-- A solution converging to `x₀` lies on the curve for large `t`, with parameter `ℓ(Y − x₀)`. -/
theorem eventually_onCurve (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (f (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 x₀)) :
    ∀ᶠ t in atTop, C.ℓ (Y t - x₀) ∈ Ioo (-C.δ) C.δ ∧ Y t = C.γ (C.ℓ (Y t - x₀)) := by
  filter_upwards [C.attract Y hY hlim] with t ht
  exact C.mem_curve ht

/-- The curve parameter of a solution converging to `x₀` (and eventually different from `x₀`)
tends to `0` from either side. -/
theorem tendsto_param (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (f (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 x₀)) (hne : ∀ᶠ t in atTop, Y t ≠ x₀) :
    Tendsto (fun t => C.ℓ (Y t - x₀)) atTop (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨C.tendsto_coord hlim, ?_⟩
  filter_upwards [C.eventually_onCurve hY hlim, hne] with t ht hn
  refine fun h0' => hn ?_
  have h0'' : C.ℓ (Y t - x₀) = 0 := h0'
  rw [ht.2, h0'', C.hγ0]

/-- **Tangency, quantitatively.** For functions `G`, `H` of the state that vanish at `x₀` and
whose compositions with the curve have derivatives `g`, `h ≠ 0` at `0`, the ratio
`G(Y_t)/H(Y_t) → g/h` along every solution converging to `x₀` without reaching it. -/
theorem tendsto_ratio {G H : (Fin n → ℝ) → ℝ} {g h : ℝ}
    (hG : HasDerivAt (fun a => G (C.γ a)) g 0) (hH : HasDerivAt (fun a => H (C.γ a)) h 0)
    (hG0 : G (C.γ 0) = 0) (hH0 : H (C.γ 0) = 0) (hh : h ≠ 0)
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (f (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 x₀)) (hne : ∀ᶠ t in atTop, Y t ≠ x₀) :
    Tendsto (fun t => G (Y t) / H (Y t)) atTop (𝓝 (g / h)) := by
  have := (tendsto_div_of_hasDerivAt hG hH hG0 hH0 hh).comp (C.tendsto_param hY hlim hne)
  refine this.congr' ?_
  filter_upwards [C.eventually_onCurve hY hlim] with t ht
  simp only [Function.comp_apply]
  rw [← ht.2]

end StableCurve

end RevealingRR

end
