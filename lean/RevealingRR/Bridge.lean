import RevealingRR.AsymmetricLimit
import RevealingRR.StableManifold

/-!
# Bridge: the stable-manifold theorem gives the asymmetric stable branches

Props. 4, 5 (`prop_uniqeq1p`, `prop_1peff`) and H0 (`H0_upper`) assume the problem-specific local
hypothesis `AsymStableBranch r σ` (`AsymmetricDynamicsProp4.lean`). This file derives it, for both
sides `σ = 1` (lower half-branch) and `σ = −1` (upper half-branch), from the generic
`OneDimStableManifoldStatement` (`StableManifold.lean`) — the same single hypothesis `hSM` as
Props. 2 and 3. No cut-off is needed: the asymmetric vector field is polynomial, hence globally `C¹`
(`contDiff_field`).

* `JA_roots`: Lemma SE.1 `lem:uniquenu1p` in the form the statement asks for: the complex roots of
  the characteristic polynomial of `J_A` are `λ₁ ::ₘ S` with `λ₁ < 0` and `Re z > 0` on `S` (the
  simplicity of `λ₁` comes from `Q_A'(λ₁) < 0`), plus a real eigenvector.
* `asymSM_of_statement`: the statement applied to `field r` at the critical point of
  Lemma E.1 `lem:uniqueSS1p`, with the Jacobian `hasFDerivAt_field_crit` and `μ^{p,B} ≠ 0` from
  Lemma SE.8 `lem:nunu1p`.
* `AsymSM` extends the generic `StableCurve` (`StableManifold.lean`, shared with the symmetric
  `SymSM`) by `μ^{p,B} ≠ 0`.
* `AsymSM.exists_branch`: every field of `IsAsymStableBranch` from the curve `γ`:
  - solution, convergence: a forward orbit of the statement; admissibility: the constraints hold
    strictly at the critical point, and the orbit is shifted in time until it stays close to it;
  - `σ ṗ > 0` and the slope limits `F^i/F^p → μ_i/μ^{p,B}`: tangency `γ'(0) = μ` (the field along
    the curve has derivative `λ μ` at `0`) with `μ^{p,B} ≠ 0`, on the side `σ μ^{p,B} a < 0` of the
    curve coordinate `a = ℓ(x − x_*)`; the coordinate keeps its sign along the orbit because the
    orbit never reaches the critical point (backward uniqueness);
  - local uniqueness: the attraction clause puts any solution converging from the side
    `σ (p − p^B_*) < 0` on the curve, with coordinate of the same sign (tangency again), and the
    intermediate value theorem finds the same coordinate on the branch.
* `asymStableBranch_of_SM`, `asymStableBranch_both`; Propositions 4 `prop:uniqeq1p`, 5 `prop:1peff`,
  6 `prop:e1Ae1B` and H0 with `hSM` as the only input (proved in `SMProof.lean`;
  `Unconditional.lean`): `prop_uniqeq1p_of_SM`, `prop_1peff_of_SM`, `prop_e1Ae1B_of_SM`,
  `H0_upper_of_SM`, `H0_limit_of_SM`.
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

/-! ### The eigen-data of `lem:uniquenu1p` in the form of `OneDimStableManifoldStatement` -/

/-- `det(J − l I)` as a function of `l` is the characteristic polynomial (`4 × 4`, even size). -/
theorem det_sub_eq_eval_charpoly (M : Matrix (Fin 4) (Fin 4) ℝ) (l : ℝ) :
    (M - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = M.charpoly.eval l := by
  rw [Matrix.eval_charpoly]
  have : Matrix.scalar (Fin 4) l - M = -(M - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)) := by
    rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
  rw [this, Matrix.det_neg]
  norm_num

theorem JA_map (r a b c q : ℝ) :
    (JA r a b c q).map (algebraMap ℝ ℂ) = JA (r : ℂ) (a : ℂ) (b : ℂ) (c : ℂ) (q : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [JA]

/-- **Lemma SE.1 `lem:uniquenu1p` in the form required by the stable-manifold statement.** The
complex roots of the characteristic polynomial of `J_A` are `λ₁ < 0` (simple) and a multiset of
roots with positive real part; `λ₁` has a real eigenvector. -/
theorem JA_roots {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) :
    ∃ l₁ : ℝ, l₁ < 0 ∧ ∃ S : Multiset ℂ,
      ((JA r a b c q).charpoly.map (algebraMap ℝ ℂ)).roots = (l₁ : ℂ) ::ₘ S ∧
      (∀ z ∈ S, 0 < z.re) ∧
      ∃ μ : Fin 4 → ℝ, μ ≠ 0 ∧ (JA r a b c q).mulVec μ = l₁ • μ := by
  obtain ⟨l₁, hl1, hev, -, hC, q', hder, hq'⟩ := lem_uniquenu1p hr h
  set A := JA r a b c q with hA
  set P := A.charpoly.map (algebraMap ℝ ℂ) with hP
  -- eigenvector
  obtain ⟨μ, hμ⟩ := hev.exists_hasEigenvector
  have hμ0 : μ ≠ 0 := hμ.2
  have hμv : A.mulVec μ = l₁ • μ := by
    have := hμ.apply_eq_smul
    rwa [Matrix.toLin'_apply] at this
  -- `P` is monic, nonzero
  have hPmon : P.Monic := (Matrix.charpoly_monic A).map _
  have hP0 : P ≠ 0 := hPmon.ne_zero
  -- `λ₁` is a root of `P`
  have hroot : P.IsRoot (l₁ : ℂ) := by
    have h1 : A.charpoly.eval l₁ = 0 := by
      rw [← det_sub_eq_eval_charpoly]
      rw [← hasEigenvalue_iff_det]; exact hev
    rw [Polynomial.IsRoot, hP, Polynomial.eval_map_algebraMap,
      show (l₁ : ℂ) = algebraMap ℝ ℂ l₁ from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, h1, map_zero]
  -- `λ₁` is simple
  have hderiv : A.charpoly.derivative.eval l₁ = q' := by
    have h2 := Polynomial.hasDerivAt A.charpoly l₁
    have h3 : (fun l : ℝ => (A - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det) =
        fun l => A.charpoly.eval l := funext (det_sub_eq_eval_charpoly A)
    rw [h3] at hder
    exact h2.unique hder
  have hsimple : P.roots.count (l₁ : ℂ) ≤ 1 := by
    rw [Polynomial.count_roots]
    by_contra hcon
    push Not at hcon
    have := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hP0).1 hcon).2
    rw [Polynomial.IsRoot, hP, Polynomial.derivative_map, Polynomial.eval_map_algebraMap,
      show (l₁ : ℂ) = algebraMap ℝ ℂ l₁ from rfl,
      Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, hderiv] at this
    have : q' = 0 := (algebraMap ℝ ℂ).injective (by rw [this, map_zero])
    linarith
  have hmem : (l₁ : ℂ) ∈ P.roots := (Polynomial.mem_roots hP0).2 hroot
  refine ⟨l₁, hl1, P.roots.erase (l₁ : ℂ), (Multiset.cons_erase hmem).symm, fun z hz => ?_,
    μ, hμ0, hμv⟩
  have hzne : z ≠ (l₁ : ℂ) := by
    rintro rfl
    have h1 := Multiset.count_erase_self (l₁ : ℂ) P.roots
    have h2 : 0 < (P.roots.erase (l₁ : ℂ)).count (l₁ : ℂ) := Multiset.count_pos.2 hz
    omega
  have hzr : P.IsRoot z := (Polynomial.mem_roots hP0).1 (Multiset.mem_of_mem_erase hz)
  have hzev : Module.End.HasEigenvalue
      (Matrix.toLin' (JA (r : ℂ) (a : ℂ) (b : ℂ) (c : ℂ) (q : ℂ))) z := by
    rw [hasEigenvalue_iff_det, ← JA_map]
    have : (A.map (algebraMap ℝ ℂ)).charpoly.eval z = 0 := by
      rw [Matrix.charpoly_map]; exact hzr
    rw [Matrix.eval_charpoly] at this
    have e : Matrix.scalar (Fin 4) z - A.map (algebraMap ℝ ℂ) =
        -(A.map (algebraMap ℝ ℂ) - z • (1 : Matrix (Fin 4) (Fin 4) ℂ)) := by
      rw [neg_sub, Matrix.smul_one_eq_diagonal]; rfl
    rw [e, Matrix.det_neg] at this
    simpa using this
  rcases hC z hzev with h | h
  · exact absurd h hzne
  · exact h

/-! ### Local facts at the critical point -/

/-- The critical point is a zero of the vector field. -/
theorem field_crit {r a b c q : ℝ} (h : IsCrit r a b c q) : field r ![a, b, c, q] = 0 := by
  funext i
  fin_cases i <;> simp [field, h.f1A, h.f1B, h.f0B, h.fp]

/-- The constraints of Problem `prob:ODE1pe` hold strictly at the critical point, hence near it. -/
theorem eventually_admissible {r a b c q : ℝ} (h : IsCrit r a b c q) :
    ∀ᶠ y in 𝓝 (![a, b, c, q] : Fin 4 → ℝ), Admissible y := by
  have P : ∀ i : Fin 4, ContinuousAt (fun y : Fin 4 → ℝ => y i) ![a, b, c, q] :=
    fun i => (continuous_apply i).continuousAt
  have K : ∀ k : ℝ, ContinuousAt (fun _ : Fin 4 → ℝ => k) ![a, b, c, q] :=
    fun k => continuousAt_const
  filter_upwards [(K 0).eventually_lt (P 0) (by simpa using h.e1A_pos),
    (P 0).eventually_lt (K 1) (by simpa using h.e1A_lt),
    (K 0).eventually_lt (P 1) (by simpa using h.e1B_pos),
    (P 1).eventually_lt (K 1) (by simpa using h.e1B_lt),
    (K 0).eventually_lt (P 2) (by simpa using h.e0B_pos),
    (P 2).eventually_lt ((K 1).sub (P 1)) (by simpa using h.e0B_lt_one_sub),
    (K 0).eventually_lt (P 3) (by simpa using h.p_pos),
    (P 3).eventually_lt (K 1) (by simpa using h.p_lt)] with y h1 h2 h3 h4 h5 h6 h7 h8
  exact ⟨h1, h2, h3, h4, h5, h6, h7.le, h8⟩

/-! ### The stable-manifold data at the asymmetric critical point -/

/-- What `OneDimStableManifoldStatement` provides at the critical point `xs` of
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` (the generic `StableCurve`), together with `μ^{p,B} ≠ 0` from
Lemma SE.8 `lem:nunu1p`. -/
structure AsymSM (r : ℝ) (xs : Fin 4 → ℝ) extends
    StableCurve 4 (field r) xs (JA r (xs 0) (xs 1) (xs 2) (xs 3)) where
  hμ3 : μ 3 ≠ 0

/-- **The stable-manifold theorem at the asymmetric critical point.** From
`OneDimStableManifoldStatement`, the Jacobian (`hasFDerivAt_field_crit`), Lemma SE.1
`lem:uniquenu1p` (via `JA_roots`) and Lemma SE.8 `lem:nunu1p` (`μ^{p,B} ≠ 0`). -/
theorem asymSM_of_statement (hSM : OneDimStableManifoldStatement) {r a b c q : ℝ} (hr : 0 < r)
    (h : IsCrit r a b c q) : Nonempty (AsymSM r ![a, b, c, q]) := by
  obtain ⟨l₁, hl1, S, hroots, hS, μ, hμ, hev⟩ := JA_roots hr h
  obtain ⟨hμ3, -⟩ := lem_nunu1p hr h hl1 hμ hev
  obtain ⟨C, -, hCμ⟩ := StableCurve.of_statement (A := JA r a b c q) hSM (contDiff_field r)
    (field_crit h) (hasFDerivAt_field_crit h) hroots hl1 hS hμ hev
  subst hCμ
  exact ⟨{ C with hμ3 := hμ3 }⟩

namespace AsymSM

variable {r : ℝ} {xs : Fin 4 → ℝ} (C : AsymSM r xs)

theorem hasDerivAt_lin : HasDerivAt (fun a : ℝ => C.μ 3 * a) (C.μ 3) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (C.μ 3)

/-- Near the critical point on the curve, `F^p / (μ^{p,B} a) → λ < 0` (`ṗ` has the sign opposite
to `μ^{p,B} a`). -/
theorem eventually_pdot : ∀ᶠ a in 𝓝[≠] (0 : ℝ), field r (C.γ a) 3 / (C.μ 3 * a) < 0 := by
  have := tendsto_div_of_hasDerivAt (C.hasDerivAt_field_comp 3) C.hasDerivAt_lin
    (C.field_comp_zero 3) (by simp) C.hμ3
  rw [mul_div_assoc, div_self C.hμ3, mul_one] at this
  exact this.eventually_lt_const C.hlam

/-- Near the critical point on the curve, `(p − p^B_*)/(μ^{p,B} a) → 1 > 0`. -/
theorem eventually_side :
    ∀ᶠ a in 𝓝[≠] (0 : ℝ), 0 < (C.γ a 3 - xs 3) / (C.μ 3 * a) := by
  have hd : HasDerivAt (fun a => C.γ a 3 - xs 3) (C.μ 3) 0 :=
    (hasDerivAt_pi.1 C.hγd 3).sub_const _
  have := tendsto_div_of_hasDerivAt hd C.hasDerivAt_lin (by simp [C.hγ0]) (by simp) C.hμ3
  rw [div_self C.hμ3] at this
  exact this.eventually_const_lt one_pos

include C in
/-- **The bridge.** On either side `σ ≠ 0` (`σ = 1`: lower half, `σ = −1`: upper half), a
trajectory on the local stable manifold, started close enough to `xs`, is a stable branch in the
sense of `IsAsymStableBranch`. -/
theorem exists_branch {σ : ℝ} (hσ : σ ≠ 0) (hadm : ∀ᶠ y in 𝓝 xs, Admissible y) :
    ∃ γ, IsAsymStableBranch r σ xs γ := by
  have hδ := C.hδ
  obtain ⟨m, hm⟩ : ∃ m, m = σ * C.μ 3 := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by rw [hm]; exact mul_ne_zero hσ C.hμ3
  -- a starting parameter on the side `m a < 0`
  obtain ⟨a₀, ha₀, hma₀⟩ : ∃ a₀ ∈ Ioo (-C.δ) C.δ, m * a₀ < 0 := by
    rcases hm0.lt_or_gt with h | h
    · exact ⟨C.δ / 2, ⟨by linarith, by linarith⟩, mul_neg_of_neg_of_pos h (by linarith)⟩
    · exact ⟨-(C.δ / 2), ⟨by linarith, by linarith⟩, mul_neg_of_pos_of_neg h (by linarith)⟩
  obtain ⟨x, hx0, hx', hxon, hxlim⟩ := C.fwd a₀ ha₀
  have hxsol : IsSolFrom r x 0 :=
    ⟨fun t ht => (hx' t ht).continuousWithinAt,
      fun t ht => (hx' t ht).mono (Ici_subset_Ici.2 ht)⟩
  -- the curve coordinate along `x`
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, ∀ t, s t = C.ℓ (x t - xs) := ⟨_, fun _ => rfl⟩
  have hson : ∀ t, 0 ≤ t → s t ∈ Ioo (-C.δ) C.δ ∧ x t = C.γ (s t) := by
    intro t ht; rw [hs]; exact C.mem_curve (hxon t ht)
  have hs0 : s 0 = a₀ := by rw [hs, hx0]; exact C.hℓ a₀ ha₀
  have hscont : ContinuousOn s (Ici 0) := by
    have : s = fun t => C.ℓ (x t - xs) := funext hs
    rw [this]
    exact C.ℓ.continuous.comp_continuousOn (hxsol.cont.sub continuousOn_const)
  have hsne : ∀ t, 0 ≤ t → s t ≠ 0 := by
    intro t ht h0
    have hxt : x t = xs := by rw [(hson t ht).2, h0, C.hγ0]
    have h1 := hxsol.eqOn (isSolFrom_const C.hf0 0) ht hxt (mem_Ici.2 le_rfl)
    have h2 : s 0 = 0 := by rw [hs, h1, sub_self, map_zero]
    rw [hs0] at h2
    rw [h2, mul_zero] at hma₀
    exact lt_irrefl _ hma₀
  have hsign : ∀ t, 0 ≤ t → m * s t < 0 := by
    intro t ht
    by_contra hcon
    push Not at hcon
    have hg : ContinuousOn (fun u => m * s u) (Icc 0 t) :=
      (continuousOn_const.mul hscont).mono Icc_subset_Ici_self
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc ht hg
      ⟨by rw [hs0]; exact hma₀.le, hcon⟩
    exact hsne u hu.1 ((mul_eq_zero.1 hu0).resolve_left hm0)
  have hslim : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_atTop.2 ⟨0, fun t ht => hsne t ht⟩⟩
    have : s = fun t => C.ℓ (x t - xs) := funext hs
    rw [this]; exact C.tendsto_coord hxlim
  -- a time after which `x` is admissible and `σ ṗ > 0`
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hslim.eventually C.eventually_pdot).and (hxlim.eventually hadm))
  obtain ⟨T', hT'⟩ : ∃ T', T' = max T 0 := ⟨_, rfl⟩
  have hTT : T ≤ T' := hT' ▸ le_max_left _ _
  have hT0 : 0 ≤ T' := hT' ▸ le_max_right _ _
  have hshift : Tendsto (fun t : ℝ => t + T') atTop atTop := tendsto_atTop_add_const_right _ T'
    tendsto_id
  refine ⟨fun t => x (t + T'), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hxsol.shift T').mono (by linarith)
  · intro t ht
    exact (hT (t + T') (by linarith)).2
  · intro t ht
    have hu : 0 ≤ t + T' := by linarith
    have h1 := (hT (t + T') (by linarith)).1
    have hne : C.μ 3 * s (t + T') ≠ 0 := mul_ne_zero C.hμ3 (hsne _ hu)
    have e : σ * field r (x (t + T')) 3 =
        (m * s (t + T')) * (field r (C.γ (s (t + T'))) 3 / (C.μ 3 * s (t + T'))) := by
      have key : (C.μ 3 * s (t + T')) * (field r (x (t + T')) 3 / (C.μ 3 * s (t + T'))) =
          field r (x (t + T')) 3 := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hne
      rw [← (hson _ hu).2, hm, show σ * C.μ 3 * s (t + T') *
        (field r (x (t + T')) 3 / (C.μ 3 * s (t + T'))) = σ * ((C.μ 3 * s (t + T')) *
        (field r (x (t + T')) 3 / (C.μ 3 * s (t + T')))) by ring, key]
    rw [e]
    exact mul_pos_of_neg_of_neg (hsign _ hu) h1
  · exact hxlim.comp hshift
  · refine ⟨C.lam, C.hlam, C.μ, C.hμ, C.heig, ?_, ?_⟩ <;>
    · refine ((C.tendsto_field_ratio_curve _ 3 C.hμ3).comp (hslim.comp hshift)).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [Function.comp_apply]
      rw [← (hson _ (by linarith)).2]
  · -- local uniqueness
    intro y hy hylim hyside
    have hy' : ∀ t, 0 ≤ t → HasDerivWithinAt y (field r (y t)) (Ici 0) t := by
      intro t ht
      rcases ht.lt_or_eq with h | h
      · exact (hy.hasDerivAt h).hasDerivWithinAt
      · subst h; exact hy.deriv 0 le_rfl
    obtain ⟨b, hb⟩ : ∃ b : ℝ → ℝ, ∀ t, b t = C.ℓ (y t - xs) := ⟨_, fun _ => rfl⟩
    have hbon : ∀ᶠ t in atTop, b t ∈ Ioo (-C.δ) C.δ ∧ y t = C.γ (b t) := by
      filter_upwards [C.attract y hy' hylim] with t ht
      rw [hb]; exact C.mem_curve ht
    have hbne : ∀ᶠ t in atTop, b t ≠ 0 := by
      filter_upwards [hbon, eventually_ge_atTop 0] with t ht ht0 hb0
      have h1 := hyside t ht0
      rw [ht.2, hb0, C.hγ0, sub_self, mul_zero] at h1
      exact lt_irrefl _ h1
    have hb0 : Tendsto b atTop (𝓝 0) := by
      have : b = fun t => C.ℓ (y t - xs) := funext hb
      rw [this]; exact C.tendsto_coord hylim
    have hblim : Tendsto b atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hb0, hbne⟩
    -- the reference parameter `s T'` of `γ 0`
    have hsT := hsign T' hT0
    have hsT0 := hsne T' hT0
    have hsmall : ∀ᶠ t in atTop, |b t| < |s T'| := by
      have := (Metric.tendsto_nhds.1 hb0) _ (abs_pos.2 hsT0)
      filter_upwards [this] with t ht
      rwa [Real.dist_0_eq_abs] at ht
    obtain ⟨t₁, ⟨hb1, hy1⟩, hside1, hsm1, hne1, ht10⟩ :=
      (hbon.and ((hblim.eventually C.eventually_side).and (hsmall.and
        (hbne.and (eventually_ge_atTop 0))))).exists
    -- `b t₁` lies on the same side as `s T'`
    have hmb : m * b t₁ < 0 := by
      by_contra hcon
      push Not at hcon
      have h1 := hyside t₁ ht10
      have hne : C.μ 3 * b t₁ ≠ 0 := mul_ne_zero C.hμ3 hne1
      have e : σ * (y t₁ 3 - xs 3) =
          (m * b t₁) * ((C.γ (b t₁) 3 - xs 3) / (C.μ 3 * b t₁)) := by
        have key : (C.μ 3 * b t₁) * ((C.γ (b t₁) 3 - xs 3) / (C.μ 3 * b t₁)) =
            C.γ (b t₁) 3 - xs 3 := by rw [mul_div_assoc']; exact mul_div_cancel_left₀ _ hne
        rw [hy1, hm, show σ * C.μ 3 * b t₁ * ((C.γ (b t₁) 3 - xs 3) / (C.μ 3 * b t₁)) =
          σ * ((C.μ 3 * b t₁) * ((C.γ (b t₁) 3 - xs 3) / (C.μ 3 * b t₁))) by ring, key]
      rw [e] at h1
      exact absurd h1 (not_lt.2 (mul_nonneg hcon hside1.le))
    -- a later time where the branch coordinate is smaller than `|b t₁|`
    have hsmall' : ∀ᶠ t in atTop, |s t| < |b t₁| := by
      have := (Metric.tendsto_nhds.1 (tendsto_nhdsWithin_iff.1 hslim).1) _ (abs_pos.2 hne1)
      filter_upwards [this] with t ht
      rwa [Real.dist_0_eq_abs] at ht
    obtain ⟨T'', hT''1, hT''2⟩ := (hsmall'.and (eventually_ge_atTop T')).exists
    have hsT'' := hsign T'' (hT0.trans hT''2)
    have hmem : b t₁ ∈ uIcc (s T') (s T'') := by
      rw [mem_uIcc]
      rcases hm0.lt_or_gt with h | h
      · have n1 : 0 < s T' := by nlinarith
        have n2 : 0 < s T'' := by nlinarith
        have n3 : 0 < b t₁ := by nlinarith
        rw [abs_of_pos n1, abs_of_pos n3] at hsm1
        rw [abs_of_pos n2, abs_of_pos n3] at hT''1
        right; constructor <;> linarith
      · have n1 : s T' < 0 := by nlinarith
        have n2 : s T'' < 0 := by nlinarith
        have n3 : b t₁ < 0 := by nlinarith
        rw [abs_of_neg n1, abs_of_neg n3] at hsm1
        rw [abs_of_neg n2, abs_of_neg n3] at hT''1
        left; constructor <;> linarith
    have hcont : ContinuousOn s (uIcc T' T'') := by
      rw [uIcc_of_le hT''2]
      exact hscont.mono fun u hu => mem_Ici.2 (hT0.trans hu.1)
    obtain ⟨u, hu, hsu⟩ := intermediate_value_uIcc hcont hmem
    rw [uIcc_of_le hT''2] at hu
    refine ⟨t₁, ht10, u - T', by linarith [hu.1], ?_⟩
    rw [sub_add_cancel, (hson u (hT0.trans hu.1)).2, hsu, hy1]

end AsymSM

/-! ### The bridge and its consequences -/

/-- **Bridge: the stable-manifold theorem gives both stable half-branches.** For every `r > 0`
and every side `σ ≠ 0`, `OneDimStableManifoldStatement` implies `AsymStableBranch r σ`. Every field
of `IsAsymStableBranch` is derived: the solution property, convergence and (after a time shift)
admissibility from the statement's forward orbits; `σ ṗ > 0` and the slope limits from tangency
`γ'(0) = μ` with `μ^{p,B} ≠ 0` (`lem:nunu1p`); local uniqueness from the statement's attraction
clause and the intermediate value theorem along the curve. -/
theorem asymStableBranch_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {σ : ℝ} (hσ : σ ≠ 0) : AsymStableBranch r σ := by
  obtain ⟨⟨a, b, c, q⟩, h, -⟩ := lem_uniqueSS1p hr
  obtain ⟨C⟩ := asymSM_of_statement hSM hr h
  obtain ⟨γ, hγ⟩ := C.exists_branch hσ (eventually_admissible h)
  exact ⟨_, γ, hγ⟩

/-- Both halves of the local stable manifold (`σ = 1` for Props. 4 and 5, `σ = −1` for H0). -/
theorem asymStableBranch_both (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r) :
    AsymStableBranch r 1 ∧ AsymStableBranch r (-1) :=
  ⟨asymStableBranch_of_SM hSM hr one_ne_zero, asymStableBranch_of_SM hSM hr (by norm_num)⟩

/-- **Proposition 4 `prop:uniqeq1p`**, with the stable-manifold theorem `hSM` as the only
input (as for Propositions 2 and 3; `hSM` is proved in `SMProof.lean`). -/
theorem prop_uniqeq1p_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q) :
    (∃ x, IsProblemSol r ph x) ∧
      ∀ x x', IsProblemSol r ph x → IsProblemSol r ph x' → EqOn x x' (Ici 0) :=
  prop_uniqeq1p hr (asymStableBranch_both hSM hr).1 hcrit hph0 hph

/-- **Proposition 5 `prop:1peff`**, with `hSM` as the only input. -/
theorem prop_1peff_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q)
    {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) :
    (∀ t, 0 ≤ t → 0 < field r (x t) 0 ∧ 0 < field r (x t) 1) ∧
      StrictMonoOn (fun t => x t 0) (Ici 0) ∧ StrictMonoOn (fun t => x t 1) (Ici 0) :=
  prop_1peff hr (asymStableBranch_both hSM hr).1 hcrit hph0 hph hx

/-- **Proposition 6 `prop:e1Ae1B`**, with `hSM` as the only input: for
`p̂ ∈ [0, p^B_*)` the equilibrium `x` of Proposition 4 `prop:uniqeq1p` exists and is unique, and
along it `e^{1,A}_t < e^{1,B}_t`, `v^{1,A}_t > v^{1,B}_t`, and `v^{1,A/B}_t < v^{1,B}_t` for every bounded
solution `v^{1,A/B}` of equation (35) `eq:vAB` (`prop_e1Ae1B_sol`). -/
theorem prop_e1Ae1B_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q) :
    ∃ x, IsProblemSol r ph x ∧ (∀ x', IsProblemSol r ph x' → EqOn x' x (Ici 0)) ∧
      (∀ t, 0 ≤ t → x t 0 < x t 1 ∧ 1 - x t 1 < 1 - x t 0) ∧
      ∀ vAB : ℝ → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt vAB
        (-(x t 0 - 1 / 2 * x t 0 ^ 2 - (r + x t 0 + x t 1) * vAB t)) (Ici 0) t) →
      (∃ M, ∀ t, 0 ≤ t → |vAB t| ≤ M) → ∀ t, 0 ≤ t → vAB t < 1 - x t 1 := by
  obtain ⟨⟨x, hx⟩, huniq⟩ := prop_uniqeq1p_of_SM hSM hr hcrit hph0 hph
  exact ⟨x, hx, fun x' hx' => huniq x' x hx' hx, prop_e1Ae1B_sol hr hx⟩

/-- **H0**, with `hSM` as the only input. -/
theorem H0_upper_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph : q < ph) (hph1 : ph < 1) :
    (∃ x, IsProblemSol r ph x) ∧
      (∀ x x', IsProblemSol r ph x → IsProblemSol r ph x' → EqOn x x' (Ici 0)) ∧
      ∀ x, IsProblemSol r ph x → ∀ t, 0 ≤ t →
        field r (x t) 0 < 0 ∧ field r (x t) 1 < 0 ∧ field r (x t) 3 < 0 :=
  H0_upper hr (asymStableBranch_both hSM hr).2 hcrit hph hph1

/-- **H0, limit as `p̂ → 1`** (`H0_limit`), with `hSM` as the only input: the equilibrium
efforts tend to `(e^{11}_C, e^{11}_C, c₊)`, so `V^{1,A}_A(1⁻) = v^{11}_C`. -/
theorem H0_limit_of_SM (hSM : OneDimStableManifoldStatement) {r : ℝ} (hr : 0 < r)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ph, q < ph → 1 - δ < ph → ph < 1 → ∀ x, IsProblemSol r ph x →
      |x 0 0 - zStar r| < ε ∧ |x 0 1 - zStar r| < ε ∧
        |x 0 2 - zroot r (zStar r) (zStar r)| < ε :=
  H0_limit hr (asymStableBranch_both hSM hr).2 hcrit hε

end

end RevealingRR.Asymmetric
