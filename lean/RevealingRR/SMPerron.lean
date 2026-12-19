import RevealingRR.SMDichotomy
import RevealingRR.StableManifold

/-!
# The stable-manifold theorem from an exponential dichotomy (Lyapunov–Perron)

Generic file: nothing here refers to the paper.

`stableCurve_of_dichotomy` proves the conclusion of `OneDimStableManifoldStatement`
(`StableManifold.lean`) at a critical point `x₀` of a `C¹` field `f` on `ℝⁿ`, from the linear data
`OneDimDichotomy L lam μ` (`SMDichotomy.lean`) of the linearization `L = Df(x₀)`. `SMLinear.lean`
builds that data from the eigenvalue hypotheses of the statement.

## Method (Lyapunov–Perron)

Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS 2012, §9.2; Perko,
*Differential Equations and Dynamical Systems*, 3rd ed., §2.7. Write `x = x₀ + y`, so that
`ẏ = L y + g(y)` with `g(y) = f(x₀ + y) − L y`; `g(0) = 0` and, by strict differentiability of `f`
at `x₀`, `g` is `ε`-Lipschitz on a ball of radius `r(ε)` (`exists_small_lip`). Let `Φ t = exp(tL)`
(`flow`) and `Q v = v − ℓ(v) μ` (`Qp`, the projection onto the unstable subspace `ker ℓ`). The
Lyapunov–Perron operator is
`(T_a y)(t) = e^{λt} a μ + (∫₀ᵗ e^{λ(t−s)} ℓ(g(y s)) ds) μ − ∫_{s>t} Φ(t−s) Q g(y s) ds`
(`perron`; the last term is written as `Φ t (∫_{s>0} … − ∫₀ᵗ …)`, so its derivative is the
fundamental theorem of calculus for continuous integrands). Every `T_a y` solves
`ż = L z + g(y)` (`hasDerivAt_perron`). The dichotomy estimate
`‖Φ(−τ) Q v‖ ≤ K e^{−βτ} ‖Q‖ ‖v‖` (`τ ≥ 0`) gives `‖T_a y‖ ≤ |a| ‖μ‖ + C₁ sup ‖g ∘ y‖` with
`C₁ = ‖ℓ‖ ‖μ‖ / |λ| + K ‖Q‖ / β` (`norm_perron_le`). For `C₁ ε ≤ 1/2` and `|a| ≤ δ₁ = r / (2‖μ‖)`,
`T_a` is a `1/2`-contraction of the closed `r`-ball of `ℝ →ᵇ ℝⁿ` (bounded continuous functions,
read on `[0, ∞)` through `t ↦ max t 0`); its fixed point `Data.ys a` (Banach) has
`‖ys a‖ ≤ 2 ‖μ‖ |a|`. The curve is `γ a = x₀ + ys a 0`:

* `ℓ(γ a − x₀) = a`, and `‖γ a − x₀ − a μ‖ ≤ (K ‖Q‖ / β) sup ‖g ∘ ys a‖ = o(a)`, so `γ' 0 = μ`;
* a solution staying in the `r`-ball around `x₀` is a fixed point, hence lies on the curve
  (`Data.eq_of_bounded`): its difference `d` with `T_a` solves `ḋ = L d`, is bounded and starts in
  `ker ℓ`, so `Φ(−t) d(t) = d(0)` and the decay estimate force `d = 0` (`liouville`). This gives
  the attraction clause, and, applied to time shifts, that orbits from the curve stay on it;
* along the curve the coordinate `α = ℓ(y)` solves `α̇ = λα + ℓ(g(y))` with
  `|ℓ(g(y))| ≤ |λ| |α| / 2`, so `e^{−λt} α²` is nonincreasing and `α(t)² ≤ e^{λt} α(0)²`
  (`Data.forward`): the orbit stays on `γ '' (−δ, δ)` and converges to `x₀`.
-/

open Set Filter Topology Metric MeasureTheory BoundedContinuousFunction

noncomputable section

namespace RevealingRR

namespace SMPerron

set_option hygiene false in
local notation "𝔼" => (Fin n → ℝ)

variable {n : ℕ}

/-! ## The linear flow -/

/-- The linear flow `Φ t = exp (t L)`. -/
def flow (L : 𝔼 →L[ℝ] 𝔼) (t : ℝ) : 𝔼 →L[ℝ] 𝔼 := NormedSpace.exp (t • L)

variable {L : 𝔼 →L[ℝ] 𝔼}

theorem flow_zero : flow L 0 = 1 := by simp [flow]

theorem mem_eball_exp (x : 𝔼 →L[ℝ] 𝔼) :
    x ∈ Metric.eball (0 : _) (NormedSpace.expSeries ℝ (𝔼 →L[ℝ] 𝔼)).radius := by
  rw [NormedSpace.expSeries_radius_eq_top]; simp

/-- The flow property `Φ (s + t) = Φ s Φ t`. -/
theorem flow_add (s t : ℝ) : flow L (s + t) = flow L s * flow L t := by
  simp only [flow, add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl L).smul_left s).smul_right t) (mem_eball_exp _) (mem_eball_exp _)

theorem flow_flow_neg_apply (t : ℝ) (v : 𝔼) : flow L t (flow L (-t) v) = v := by
  change (flow L t * flow L (-t)) v = v
  rw [← flow_add, add_neg_cancel, flow_zero]; rfl

theorem flow_neg_flow_apply (t : ℝ) (v : 𝔼) : flow L (-t) (flow L t v) = v := by
  change (flow L (-t) * flow L t) v = v
  rw [← flow_add, neg_add_cancel, flow_zero]; rfl

theorem hasDerivAt_flow (t : ℝ) : HasDerivAt (flow L) (L * flow L t) t :=
  hasDerivAt_exp_smul_const' L t

theorem hasDerivAt_flow_neg (t : ℝ) :
    HasDerivAt (fun s => flow L (-s)) (-(flow L (-t) * L)) t := by
  have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) L (-t)).scomp t (hasDerivAt_neg t)
  convert this using 1
  · rfl
  · rw [neg_one_smul]; rfl

theorem continuous_flow : Continuous (flow L) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_flow t).continuousAt

variable {lam : ℝ} {μ : 𝔼} (D : OneDimDichotomy L lam μ)

/-- The projection onto the unstable subspace `ker ℓ` along `μ`. -/
def Qp : 𝔼 →L[ℝ] 𝔼 := ContinuousLinearMap.id ℝ 𝔼 - D.ℓ.smulRight μ

theorem Qp_apply (v : 𝔼) : Qp D v = v - D.ℓ v • μ := by simp [Qp]

theorem ℓ_Qp (v : 𝔼) : D.ℓ (Qp D v) = 0 := by
  rw [Qp_apply, map_sub, map_smul, D.ℓ_μ, smul_eq_mul, mul_one, sub_self]

theorem hasDerivAt_flow_apply (v : 𝔼) (t : ℝ) :
    HasDerivAt (fun s => flow L s v) (L (flow L t v)) t := by
  simpa using (hasDerivAt_flow t).clm_apply (hasDerivAt_const t v)

/-- `ℓ (Φ t v) = e^{λt} ℓ v`. -/
theorem ℓ_flow (t : ℝ) (v : 𝔼) : D.ℓ (flow L t v) = Real.exp (lam * t) * D.ℓ v := by
  have hd : ∀ s, HasDerivAt (fun s => Real.exp (-(lam * s)) * D.ℓ (flow L s v)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun s => Real.exp (-(lam * s))) (Real.exp (-(lam * s)) * (-lam)) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).neg.exp
    have h2 := D.ℓ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_flow_apply (L := L) v s)
    exact (h1.mul h2).congr_deriv (by simp only [Function.comp_apply, D.ℓ_comp]; ring)
  have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, flow_zero] at hc
  change _ = D.ℓ v at hc
  rw [← hc, ← mul_assoc, ← Real.exp_add]
  simp

theorem ℓ_flow_Qp (t : ℝ) (v : 𝔼) : D.ℓ (flow L t (Qp D v)) = 0 := by
  rw [ℓ_flow, ℓ_Qp, mul_zero]

/-- The dichotomy estimate on the unstable part. -/
theorem norm_flow_Qp_le {τ : ℝ} (hτ : 0 ≤ τ) (v : 𝔼) :
    ‖flow L (-τ) (Qp D v)‖ ≤ D.K * Real.exp (-(D.β * τ)) * (‖Qp D‖ * ‖v‖) :=
  (D.decay _ (ℓ_Qp D v) τ hτ).trans
    (mul_le_mul_of_nonneg_left ((Qp D).le_opNorm v) (mul_nonneg D.K_pos.le (Real.exp_pos _).le))

theorem tendsto_K_exp (R : ℝ) :
    Tendsto (fun t => D.K * Real.exp (-(D.β * t)) * R) atTop (𝓝 0) := by
  have h : Tendsto (fun t => -(D.β * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop D.β_pos tendsto_id)
  simpa using ((Real.tendsto_exp_atBot.comp h).const_mul D.K).mul_const R

/-- A solution of `ḋ = L d` that is bounded on `[0, ∞)` and starts in `ker ℓ` vanishes. -/
theorem liouville {d : ℝ → 𝔼} (hd : ∀ t, 0 ≤ t → HasDerivWithinAt d (L (d t)) (Ici 0) t)
    {R : ℝ} (hR : ∀ t, 0 ≤ t → ‖d t‖ ≤ R) (h0 : D.ℓ (d 0) = 0) : ∀ t, 0 ≤ t → d t = 0 := by
  have hder : ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => flow L (-s) (d s)) 0 (Ici 0) s := by
    intro s hs
    have h1 := ((hasDerivAt_flow_neg (L := L) s).hasDerivWithinAt (s := Ici 0)).clm_apply (hd s hs)
    convert h1 using 1
    simp
  have he : ∀ t, 0 ≤ t → flow L (-t) (d t) = d 0 := by
    intro t ht
    have hcont : ContinuousOn (fun s => flow L (-s) (d s)) (Icc 0 t) := fun s hs =>
      (hder s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    have key := constant_of_has_deriv_right_zero hcont
      (fun s hs => (hder s hs.1).mono (Ici_subset_Ici.2 hs.1)) t ⟨ht, le_rfl⟩
    simpa [flow_zero] using key
  have hℓ : ∀ t, 0 ≤ t → D.ℓ (d t) = 0 := by
    intro t ht
    rw [← flow_flow_neg_apply (L := L) t (d t), ℓ_flow, he t ht, h0, mul_zero]
  have hb : ∀ t, 0 ≤ t → ‖d 0‖ ≤ D.K * Real.exp (-(D.β * t)) * R := by
    intro t ht
    rw [← he t ht]
    exact (D.decay _ (hℓ t ht) t ht).trans
      (mul_le_mul_of_nonneg_left (hR t ht) (mul_nonneg D.K_pos.le (Real.exp_pos _).le))
  have hd0 : d 0 = 0 := by
    have := ge_of_tendsto (tendsto_K_exp D R) (eventually_atTop.2 ⟨0, hb⟩)
    exact norm_le_zero_iff.1 this
  intro t ht
  rw [← flow_flow_neg_apply (L := L) t (d t), he t ht, hd0, map_zero]

/-! ## The Lyapunov–Perron operator (linear part) -/

/-- `∫_{s>0} Φ(-s) Q h(s) ds`. -/
def Wp (h : ℝ → 𝔼) : 𝔼 := ∫ s in Ioi 0, flow L (-s) (Qp D (h s))

/-- Stable coordinate `e^{λt} ∫_0^t e^{-λs} ℓ h(s) ds`. -/
def pS (h : ℝ → 𝔼) (t : ℝ) : ℝ :=
  Real.exp (lam * t) * ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * D.ℓ (h s)

/-- Unstable part `Φ t (∫_{s>t} Φ(-s) Q h(s) ds)`. -/
def pU (h : ℝ → 𝔼) (t : ℝ) : 𝔼 :=
  flow L t (Wp D h - ∫ s in (0 : ℝ)..t, flow L (-s) (Qp D (h s)))

/-- The Lyapunov–Perron expression with stable coordinate `a` and inhomogeneity `h`. -/
def perron (a : ℝ) (h : ℝ → 𝔼) (t : ℝ) : 𝔼 :=
  (Real.exp (lam * t) * a + pS D h t) • μ - pU D h t

/-- The constant of the Lyapunov–Perron estimate. -/
def C₁ : ℝ := ‖D.ℓ‖ * ‖μ‖ / (-lam) + D.K * ‖Qp D‖ / D.β

variable {D} {h k : ℝ → 𝔼} {M : ℝ}

theorem continuous_flowQp (hh : Continuous h) :
    Continuous (fun s => flow L (-s) (Qp D (h s))) :=
  (continuous_flow.comp continuous_neg).clm_apply ((Qp D).continuous.comp hh)

theorem integrableOn_flowQp (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) :
    IntegrableOn (fun s => flow L (-s) (Qp D (h s))) (Ioi 0) := by
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 D.β_pos).const_mul (D.K * (‖Qp D‖ * M)))
    (continuous_flowQp hh).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
  calc ‖flow L (-s) (Qp D (h s))‖ ≤ D.K * Real.exp (-(D.β * s)) * (‖Qp D‖ * ‖h s‖) :=
        norm_flow_Qp_le D (le_of_lt hs) _
    _ ≤ D.K * Real.exp (-(D.β * s)) * (‖Qp D‖ * M) := by
        gcongr
        · exact mul_nonneg D.K_pos.le (Real.exp_pos _).le
        · exact hM s (le_of_lt hs)
    _ = D.K * (‖Qp D‖ * M) * Real.exp (-D.β * s) := by ring_nf

theorem hasDerivAt_pS (hh : Continuous h) (t : ℝ) :
    HasDerivAt (pS D h) (lam * pS D h t + D.ℓ (h t)) t := by
  have h1 : HasDerivAt (fun t => Real.exp (lam * t)) (Real.exp (lam * t) * lam) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).exp
  have hc : Continuous fun s => Real.exp (-(lam * s)) * D.ℓ (h s) := by fun_prop
  have h2 := (hc.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine (h1.mul h2).congr_deriv ?_
  simp only [pS]
  rw [Real.exp_neg]
  field_simp

theorem hasDerivAt_pU (hh : Continuous h) (t : ℝ) :
    HasDerivAt (pU D h) (L (pU D h t) - Qp D (h t)) t := by
  have h2 := ((continuous_flowQp (D := D) hh).integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub
    (Wp D h)
  refine ((hasDerivAt_flow (L := L) t).clm_apply h2).congr_deriv ?_
  rw [map_neg, flow_flow_neg_apply, sub_eq_add_neg]
  rfl

/-- `perron D a h` solves `ż = L z + h(t)`. -/
theorem hasDerivAt_perron (heig : L μ = lam • μ) (hh : Continuous h) (a t : ℝ) :
    HasDerivAt (perron D a h) (L (perron D a h t) + h t) t := by
  have h1 : HasDerivAt (fun t => Real.exp (lam * t) * a) (Real.exp (lam * t) * lam * a) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).exp.mul_const a
  refine (((h1.add (hasDerivAt_pS hh t)).smul_const μ).sub (hasDerivAt_pU hh t)).congr_deriv ?_
  simp only [perron, map_sub, map_smul, heig, Qp_apply, smul_smul]
  module

theorem abs_pS_le (hlam : lam < 0) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t) : |pS D h t| ≤ ‖D.ℓ‖ * M / (-lam) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 le_rfl)
  have hl : 0 < -lam := by linarith
  set c := ‖D.ℓ‖ * M with hc_def
  have hc0 : 0 ≤ c := by positivity
  have hint : ∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * c =
      c * (Real.exp (-(lam * t)) - 1) / (-lam) := by
    have hd : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s => c * Real.exp (-(lam * s)) / (-lam))
        (Real.exp (-(lam * x)) * c) x := by
      intro x _
      have := (((hasDerivAt_id x).const_mul lam).neg.exp.const_mul c).div_const (-lam)
      refine this.congr_deriv ?_
      have hl0 : lam ≠ 0 := hlam.ne
      simp only [Pi.neg_apply, id, mul_one]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s => Real.exp (-(lam * s)) * c).intervalIntegrable _ _)]
    simp
    ring
  have hle : |∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * D.ℓ (h s)| ≤
      c * (Real.exp (-(lam * t)) - 1) / (-lam) := by
    rw [← hint, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le ht (Eventually.of_forall fun s hs => ?_)
      ((by fun_prop : Continuous fun s => Real.exp (-(lam * s)) * c).intervalIntegrable _ _)
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((D.ℓ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM s hs.1.le) (norm_nonneg _))) (Real.exp_pos _).le
  rw [pS, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (lam * t) * |∫ s in (0 : ℝ)..t, Real.exp (-(lam * s)) * D.ℓ (h s)|
      ≤ Real.exp (lam * t) * (c * (Real.exp (-(lam * t)) - 1) / (-lam)) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = c * (1 - Real.exp (lam * t)) / (-lam) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ c / (-lam) := by
        apply div_le_div_of_nonneg_right _ hl.le
        nlinarith [Real.exp_pos (lam * t)]

theorem Wp_sub_eq (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Wp D h - ∫ s in (0 : ℝ)..t, flow L (-s) (Qp D (h s)) =
      ∫ s in Ioi t, flow L (-s) (Qp D (h s)) := by
  rw [Wp, ← intervalIntegral.integral_Ioi_sub_Ioi (integrableOn_flowQp hh hM) ht, sub_sub_cancel]

theorem norm_pU_le (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    ‖pU D h t‖ ≤ D.K * ‖Qp D‖ * M / D.β := by
  have hI := (integrableOn_flowQp (D := D) hh hM).mono_set (Ioi_subset_Ioi ht)
  rw [pU, Wp_sub_eq hh hM ht, ← ContinuousLinearMap.integral_comp_comm _ hI]
  have hb : ∀ s ∈ Ioi t, ‖flow L t (flow L (-s) (Qp D (h s)))‖ ≤
      D.K * ‖Qp D‖ * M * Real.exp (D.β * t) * Real.exp (-D.β * s) := by
    intro s hs
    have hst : 0 ≤ s - t := by linarith [mem_Ioi.1 hs]
    have e1 : flow L t (flow L (-s) (Qp D (h s))) = flow L (-(s - t)) (Qp D (h s)) := by
      change (flow L t * flow L (-s)) _ = _
      rw [← flow_add]; ring_nf
    have e2 : Real.exp (-(D.β * (s - t))) = Real.exp (D.β * t) * Real.exp (-D.β * s) := by
      rw [← Real.exp_add]; ring_nf
    rw [e1]
    calc ‖flow L (-(s - t)) (Qp D (h s))‖
        ≤ D.K * Real.exp (-(D.β * (s - t))) * (‖Qp D‖ * ‖h s‖) := norm_flow_Qp_le D hst _
      _ ≤ D.K * Real.exp (-(D.β * (s - t))) * (‖Qp D‖ * M) := by
        gcongr
        · exact mul_nonneg D.K_pos.le (Real.exp_pos _).le
        · exact hM s (by linarith [mem_Ioi.1 hs])
      _ = _ := by rw [e2]; ring
  have hβ : -D.β < 0 := neg_lt_zero.2 D.β_pos
  calc ‖∫ s in Ioi t, flow L t (flow L (-s) (Qp D (h s)))‖
      ≤ ∫ s in Ioi t, D.K * ‖Qp D‖ * M * Real.exp (D.β * t) * Real.exp (-D.β * s) :=
        norm_integral_le_of_norm_le
          ((exp_neg_integrableOn_Ioi t D.β_pos).const_mul (D.K * ‖Qp D‖ * M * Real.exp (D.β * t)))
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hb))
    _ = D.K * ‖Qp D‖ * M / D.β := by
        have e : Real.exp (D.β * t) * Real.exp (-D.β * t) = 1 := by
          rw [← Real.exp_add]; simp
        rw [integral_const_mul, integral_exp_mul_Ioi hβ, mul_div_assoc', mul_neg, neg_div_neg_eq,
          mul_assoc _ (Real.exp _), e, mul_one]

/-- The Lyapunov–Perron estimate on `[0, ∞)`. -/
theorem norm_perron_le (hlam : lam < 0) (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M)
    (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : ‖perron D a h t‖ ≤ |a| * ‖μ‖ + C₁ D * M := by
  have he : Real.exp (lam * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have habs : |Real.exp (lam * t) * a + pS D h t| ≤ |a| + ‖D.ℓ‖ * M / (-lam) := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (abs_pS_le hlam hM ht))
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    nlinarith [abs_nonneg a]
  calc ‖perron D a h t‖ ≤ ‖(Real.exp (lam * t) * a + pS D h t) • μ‖ + ‖pU D h t‖ :=
        norm_sub_le _ _
    _ = |Real.exp (lam * t) * a + pS D h t| * ‖μ‖ + ‖pU D h t‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ (|a| + ‖D.ℓ‖ * M / (-lam)) * ‖μ‖ + D.K * ‖Qp D‖ * M / D.β := by
        gcongr
        exact norm_pU_le hh hM ht
    _ = |a| * ‖μ‖ + C₁ D * M := by rw [C₁]; ring

theorem pS_sub (hh : Continuous h) (hk : Continuous k) (t : ℝ) :
    pS D h t - pS D k t = pS D (fun s => h s - k s) t := by
  simp only [pS, ← mul_sub]
  rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [mul_sub]

theorem Wp_sub (hh : Continuous h) (hk : Continuous k) (hMh : ∀ s, 0 ≤ s → ‖h s‖ ≤ M)
    (hMk : ∀ s, 0 ≤ s → ‖k s‖ ≤ M) :
    Wp D h - Wp D k = Wp D (fun s => h s - k s) := by
  simp only [Wp]
  rw [← integral_sub (integrableOn_flowQp hh hMh) (integrableOn_flowQp hk hMk)]
  simp

theorem pU_sub (hh : Continuous h) (hk : Continuous k) (hMh : ∀ s, 0 ≤ s → ‖h s‖ ≤ M)
    (hMk : ∀ s, 0 ≤ s → ‖k s‖ ≤ M) (t : ℝ) :
    pU D h t - pU D k t = pU D (fun s => h s - k s) t := by
  have hi : ∫ s in (0 : ℝ)..t, flow L (-s) (Qp D (h s - k s)) =
      (∫ s in (0 : ℝ)..t, flow L (-s) (Qp D (h s))) -
        ∫ s in (0 : ℝ)..t, flow L (-s) (Qp D (k s)) := by
    rw [← intervalIntegral.integral_sub ((continuous_flowQp hh).intervalIntegrable _ _)
      ((continuous_flowQp hk).intervalIntegrable _ _)]
    simp only [map_sub]
  simp only [pU, ← Wp_sub hh hk hMh hMk, hi, ← map_sub]
  congr 1
  abel

theorem perron_sub (hh : Continuous h) (hk : Continuous k) (hMh : ∀ s, 0 ≤ s → ‖h s‖ ≤ M)
    (hMk : ∀ s, 0 ≤ s → ‖k s‖ ≤ M) (a b t : ℝ) :
    perron D a h t - perron D b k t = perron D (a - b) (fun s => h s - k s) t := by
  simp only [perron, ← pS_sub hh hk, ← pU_sub hh hk hMh hMk]
  module

theorem perron_zero (a : ℝ) (h : ℝ → 𝔼) : perron D a h 0 = a • μ - Wp D h := by
  simp [perron, pS, pU, flow_zero]

theorem ℓ_Wp (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) : D.ℓ (Wp D h) = 0 := by
  rw [Wp, ← ContinuousLinearMap.integral_comp_comm _ (integrableOn_flowQp hh hM)]
  simp [ℓ_flow_Qp]

theorem norm_Wp_le (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) :
    ‖Wp D h‖ ≤ D.K * ‖Qp D‖ * M / D.β := by
  have := norm_pU_le (D := D) hh hM le_rfl
  simpa [pU, flow_zero] using this

theorem ℓ_perron_zero (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) (a : ℝ) :
    D.ℓ (perron D a h 0) = a := by
  rw [perron_zero, map_sub, map_smul, D.ℓ_μ, ℓ_Wp hh hM]; simp

theorem norm_perron_zero_sub_le (hh : Continuous h) (hM : ∀ s, 0 ≤ s → ‖h s‖ ≤ M) (a : ℝ) :
    ‖perron D a h 0 - a • μ‖ ≤ D.K * ‖Qp D‖ * M / D.β := by
  rw [perron_zero, sub_sub_cancel_left, norm_neg]
  exact norm_Wp_le hh hM

/-! ## The nonlinear part -/

/-- The nonlinear part `g y = f (x₀ + y) - L y` is `ε`-Lipschitz near `0`, for every `ε > 0`. -/
theorem exists_small_lip {f : 𝔼 → 𝔼} {x₀ : 𝔼} (hf : ContDiff ℝ 1 f) (hF : HasFDerivAt f L x₀)
    {ε : ℝ} (hε : 0 < ε) : ∃ r > 0, ∀ y z : 𝔼, ‖y‖ ≤ r → ‖z‖ ≤ r →
      ‖(f (x₀ + y) - L y) - (f (x₀ + z) - L z)‖ ≤ ε * ‖y - z‖ := by
  have hs : HasStrictFDerivAt f L x₀ := by
    have := (hf.contDiffAt (x := x₀)).hasStrictFDerivAt one_ne_zero
    rwa [hF.fderiv] at this
  have hg : HasStrictFDerivAt (fun y => f (x₀ + y) - L y) (0 : 𝔼 →L[ℝ] 𝔼) 0 := by
    have h1 : HasStrictFDerivAt (fun y : 𝔼 => f (x₀ + y)) L 0 := by
      have hs' : HasStrictFDerivAt f L (x₀ + id 0) := by simpa using hs
      have := hs'.comp (0 : 𝔼) ((hasStrictFDerivAt_id (0 : 𝔼)).const_add x₀)
      simpa using this
    simpa using h1.sub L.hasStrictFDerivAt
  obtain ⟨s, hs0, hlip⟩ := hg.exists_lipschitzOnWith_of_nnnorm_lt ⟨ε, hε.le⟩
    (by rw [nnnorm_zero]; exact NNReal.coe_pos.1 hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hs0
  refine ⟨r / 2, by positivity, fun y z hy hz => ?_⟩
  have hy' : y ∈ s := hball (mem_ball_zero_iff.2 (by linarith))
  have hz' : z ∈ s := hball (mem_ball_zero_iff.2 (by linarith))
  have := hlip.dist_le_mul y hy' z hz'
  rw [dist_eq_norm, dist_eq_norm] at this
  exact this

/-! ## The contraction -/

variable (D) in
/-- The data of the contraction argument: the nonlinear part `g` and the constants. -/
structure Data where
  g : 𝔼 → 𝔼
  ε : ℝ
  r : ℝ
  ε_pos : 0 < ε
  r_pos : 0 < r
  lam_neg : lam < 0
  eig : L μ = lam • μ
  g_cont : Continuous g
  g_zero : g 0 = 0
  g_lip : ∀ y z, ‖y‖ ≤ r → ‖z‖ ≤ r → ‖g y - g z‖ ≤ ε * ‖y - z‖
  g_small : ∀ e > 0, ∃ ρ > 0, ∀ y, ‖y‖ ≤ ρ → ‖g y‖ ≤ e * ‖y‖
  small : C₁ D * ε ≤ 1 / 2
  small' : 2 * ‖D.ℓ‖ * ‖μ‖ * ε ≤ -lam / 2

/-- A time shift of a solution on `[0, ∞)` is a solution on `[0, ∞)`. -/
theorem shift_sol {f : 𝔼 → 𝔼} {x : ℝ → 𝔼}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    ∀ s, 0 ≤ s → HasDerivWithinAt (fun s => x (t + s)) (f (x (t + s))) (Ici 0) s := by
  intro s hs
  have h2 : HasDerivWithinAt (fun s => t + s) 1 (Ici 0) s :=
    ((hasDerivAt_id s).const_add t).hasDerivWithinAt
  have := (hx (t + s) (by linarith)).scomp s h2 (fun u hu => by
    simp only [mem_Ici] at hu ⊢; linarith)
  simpa [Function.comp_def] using this

theorem norm_μ_pos (D : OneDimDichotomy L lam μ) : 0 < ‖μ‖ := by
  refine norm_pos_iff.2 fun h => ?_
  have h1 := D.ℓ_μ
  have h2 : D.ℓ μ = 0 := (congrArg D.ℓ h).trans (map_zero _)
  rw [h2] at h1
  exact zero_ne_one h1

namespace Data

variable (P : Data D)

/-- Admissible size of the stable coordinate. -/
def δ₁ : ℝ := P.r / (2 * ‖μ‖)

/-- The stable coordinate clamped to `[-δ₁, δ₁]`. -/
def cl (a : ℝ) : ℝ := max (-P.δ₁) (min a P.δ₁)

/-- The closed `r`-ball of bounded continuous functions. -/
abbrev B : Set (ℝ →ᵇ 𝔼) := closedBall 0 P.r

local instance : CompleteSpace P.B := isClosed_closedBall.completeSpace_coe

local instance : Nonempty P.B := ⟨⟨0, mem_closedBall_self P.r_pos.le⟩⟩

theorem δ₁_pos : 0 < P.δ₁ := div_pos P.r_pos (mul_pos two_pos (norm_μ_pos D))

theorem δ₁_mul : P.δ₁ * ‖μ‖ = P.r / 2 := by
  have := (norm_μ_pos D).ne'
  rw [δ₁]; field_simp

theorem abs_cl_le_δ₁ (a : ℝ) : |P.cl a| ≤ P.δ₁ := by
  have := P.δ₁_pos
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem abs_cl_le (a : ℝ) : |P.cl a| ≤ |a| := by
  have := P.δ₁_pos
  exact abs_le.2 ⟨le_max_of_le_right (le_min (neg_abs_le a) (by linarith [abs_nonneg a])),
    max_le (by linarith [abs_nonneg a]) ((min_le_left _ _).trans (le_abs_self a))⟩

theorem cl_eq {a : ℝ} (ha : |a| ≤ P.δ₁) : P.cl a = a := by
  rw [cl, min_eq_left (abs_le.1 ha).2, max_eq_right (abs_le.1 ha).1]

theorem g_norm_le {y : 𝔼} (hy : ‖y‖ ≤ P.r) : ‖P.g y‖ ≤ P.ε * ‖y‖ := by
  simpa [P.g_zero] using P.g_lip y 0 hy (by simpa using P.r_pos.le)

theorem g_comp_bound {y : ℝ →ᵇ 𝔼} (hy : ‖y‖ ≤ P.r) : ∀ s, 0 ≤ s → ‖P.g (y s)‖ ≤ P.ε * ‖y‖ :=
  fun s _ => (P.g_norm_le ((norm_coe_le_norm y s).trans hy)).trans
    (mul_le_mul_of_nonneg_left (norm_coe_le_norm y s) P.ε_pos.le)

theorem continuous_g_comp (y : ℝ →ᵇ 𝔼) : Continuous fun s => P.g (y s) :=
  P.g_cont.comp y.continuous

theorem perron_comp_bound (a : ℝ) (y : P.B) (t : ℝ) :
    ‖perron D (P.cl a) (fun s => P.g (y.1 s)) (max t 0)‖ ≤ P.r := by
  have hy : ‖y.1‖ ≤ P.r := mem_closedBall_zero_iff.1 y.2
  have hM : ∀ s, 0 ≤ s → ‖P.g (y.1 s)‖ ≤ P.ε * P.r := fun s hs =>
    (P.g_comp_bound hy s hs).trans (mul_le_mul_of_nonneg_left hy P.ε_pos.le)
  refine (norm_perron_le P.lam_neg (P.continuous_g_comp y.1) hM _ (le_max_right t 0)).trans ?_
  have h1 := mul_le_mul_of_nonneg_right (P.abs_cl_le_δ₁ a) (norm_nonneg μ)
  have h2 : C₁ D * (P.ε * P.r) ≤ 1 / 2 * P.r := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right P.small P.r_pos.le
  rw [P.δ₁_mul] at h1
  linarith

theorem continuous_perron_comp (a : ℝ) (y : ℝ →ᵇ 𝔼) :
    Continuous fun t => perron D a (fun s => P.g (y s)) (max t 0) :=
  (continuous_iff_continuousAt.2 fun t =>
    (hasDerivAt_perron P.eig (P.continuous_g_comp y) a t).continuousAt).comp
    (continuous_id.max continuous_const)

/-- The Lyapunov–Perron operator on the `r`-ball. -/
def op (a : ℝ) (y : P.B) : P.B :=
  ⟨ofNormedAddCommGroup _ (P.continuous_perron_comp (P.cl a) y.1) P.r (P.perron_comp_bound a y),
    mem_closedBall_zero_iff.2 (norm_ofNormedAddCommGroup_le _ P.r_pos.le _)⟩

theorem op_contracting (a : ℝ) : ContractingWith 2⁻¹ (P.op a) := by
  refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun y z => ?_⟩
  have hy : ‖y.1‖ ≤ P.r := mem_closedBall_zero_iff.1 y.2
  have hz : ‖z.1‖ ≤ P.r := mem_closedBall_zero_iff.1 z.2
  have hMy : ∀ s, 0 ≤ s → ‖P.g (y.1 s)‖ ≤ P.ε * P.r := fun s hs =>
    (P.g_comp_bound hy s hs).trans (mul_le_mul_of_nonneg_left hy P.ε_pos.le)
  have hMz : ∀ s, 0 ≤ s → ‖P.g (z.1 s)‖ ≤ P.ε * P.r := fun s hs =>
    (P.g_comp_bound hz s hs).trans (mul_le_mul_of_nonneg_left hz P.ε_pos.le)
  have hd : ∀ s, 0 ≤ s → ‖P.g (y.1 s) - P.g (z.1 s)‖ ≤ P.ε * dist y z := by
    intro s _
    rw [Subtype.dist_eq]
    refine (P.g_lip _ _ ((norm_coe_le_norm _ s).trans hy) ((norm_coe_le_norm _ s).trans hz)).trans
      (mul_le_mul_of_nonneg_left ?_ P.ε_pos.le)
    rw [← dist_eq_norm]
    exact dist_coe_le_dist s
  rw [Subtype.dist_eq, NNReal.coe_inv, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun t => ?_
  change dist (perron D (P.cl a) (fun s => P.g (y.1 s)) (max t 0))
    (perron D (P.cl a) (fun s => P.g (z.1 s)) (max t 0)) ≤ _
  rw [dist_eq_norm, perron_sub (P.continuous_g_comp _) (P.continuous_g_comp _) hMy hMz]
  refine (norm_perron_le P.lam_neg ((P.continuous_g_comp _).sub (P.continuous_g_comp _)) hd _
    (le_max_right t 0)).trans ?_
  rw [sub_self, abs_zero, zero_mul, zero_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.small.trans_eq (one_div 2)) dist_nonneg

/-- The fixed point: `x₀ + ys a` is the solution on the stable manifold with coordinate `a`. -/
def ys (a : ℝ) : ℝ →ᵇ 𝔼 := (ContractingWith.fixedPoint (P.op a) (P.op_contracting a)).1

theorem ys_apply (a t : ℝ) :
    P.ys a t = perron D (P.cl a) (fun s => P.g (P.ys a s)) (max t 0) := by
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := P.op a) (hf := P.op_contracting a)
  have h1 := congrArg (fun y : P.B => y.1 t) hfix
  exact h1.symm

theorem ys_eq (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    P.ys a t = perron D (P.cl a) (fun s => P.g (P.ys a s)) t := by
  rw [ys_apply, max_eq_left ht]

theorem norm_ys_le_r (a : ℝ) : ‖P.ys a‖ ≤ P.r :=
  mem_closedBall_zero_iff.1 (ContractingWith.fixedPoint (P.op a) (P.op_contracting a)).2

theorem norm_ys_le (a : ℝ) : ‖P.ys a‖ ≤ 2 * ‖μ‖ * |a| := by
  have hM := P.g_comp_bound (P.norm_ys_le_r a)
  have hb : ‖P.ys a‖ ≤ |P.cl a| * ‖μ‖ + C₁ D * (P.ε * ‖P.ys a‖) :=
    (BoundedContinuousFunction.norm_le_of_nonempty).2 fun t => by
      rw [ys_apply]
      exact norm_perron_le P.lam_neg (P.continuous_g_comp _) hM _ (le_max_right _ _)
  have h1 : C₁ D * (P.ε * ‖P.ys a‖) ≤ 1 / 2 * ‖P.ys a‖ := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right P.small (norm_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right (P.abs_cl_le a) (norm_nonneg μ)
  linarith

/-- Uniqueness of the fixed point. -/
theorem ys_unique (a : ℝ) {w : ℝ →ᵇ 𝔼} (hw : ‖w‖ ≤ P.r) (hw0 : ∀ t, w t = w (max t 0))
    (hwt : ∀ t, 0 ≤ t → w t = perron D (P.cl a) (fun s => P.g (w s)) t) : w = P.ys a := by
  have hfix : Function.IsFixedPt (P.op a) ⟨w, mem_closedBall_zero_iff.2 hw⟩ := by
    apply Subtype.ext
    ext t : 1
    change perron D (P.cl a) (fun s => P.g (w s)) (max t 0) = w t
    rw [hw0 t]
    exact (hwt _ (le_max_right _ _)).symm
  exact congrArg Subtype.val (ContractingWith.fixedPoint_unique (P.op_contracting a) hfix)

theorem hasDerivWithinAt_ys (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (P.ys a) (L (P.ys a t) + P.g (P.ys a t)) (Ici 0) t := by
  have h1 := (hasDerivAt_perron (D := D) P.eig (P.continuous_g_comp (P.ys a)) (P.cl a)
    t).hasDerivWithinAt (s := Ici 0)
  rw [← P.ys_eq a ht] at h1
  exact h1.congr (fun s hs => P.ys_eq a hs) (P.ys_eq a ht)

theorem ℓ_ys_zero (a : ℝ) : D.ℓ (P.ys a 0) = P.cl a := by
  rw [P.ys_eq a le_rfl]
  exact ℓ_perron_zero (P.continuous_g_comp _) (P.g_comp_bound (P.norm_ys_le_r a)) _

theorem ys_zero : P.ys 0 = 0 :=
  norm_le_zero_iff.1 (by simpa using P.norm_ys_le 0)

/-- **Tangency:** `γ' 0 = μ`. -/
theorem hasDerivAt_curve (x₀ : 𝔼) : HasDerivAt (fun a => x₀ + P.ys a 0) μ 0 := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set A := D.K * ‖Qp D‖ / D.β * (2 * ‖μ‖) with hA
  have hA0 : 0 ≤ A := mul_nonneg (div_nonneg (mul_nonneg D.K_pos.le (norm_nonneg _)) D.β_pos.le)
    (by positivity)
  have hμ := norm_μ_pos D
  obtain ⟨ρ, hρ, hgρ⟩ := P.g_small (c / (A + 1)) (by positivity)
  have hδ := P.δ₁_pos
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ (by positivity : 0 < ρ / (2 * ‖μ‖)))]
    with a ha
  rw [mem_ball_zero_iff, Real.norm_eq_abs, lt_min_iff] at ha
  have h1 : |a| ≤ P.δ₁ := ha.1.le
  have h2 : 2 * ‖μ‖ * |a| ≤ ρ := by
    have := ha.2.le
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hys : ∀ s, ‖P.ys a s‖ ≤ 2 * ‖μ‖ * |a| := fun s =>
    (norm_coe_le_norm _ s).trans (P.norm_ys_le a)
  have hM : ∀ s, 0 ≤ s → ‖P.g (P.ys a s)‖ ≤ c / (A + 1) * (2 * ‖μ‖ * |a|) := fun s _ =>
    (hgρ _ ((hys s).trans h2)).trans (mul_le_mul_of_nonneg_left (hys s) (by positivity))
  have key := norm_perron_zero_sub_le (D := D) (P.continuous_g_comp (P.ys a)) hM (P.cl a)
  rw [← P.ys_eq a le_rfl, P.cl_eq h1] at key
  simp only [P.ys_zero, FunLike.coe_zero, Pi.zero_apply, add_zero, sub_zero,
    Real.norm_eq_abs, add_sub_cancel_left]
  calc ‖P.ys a 0 - a • μ‖ ≤ D.K * ‖Qp D‖ * (c / (A + 1) * (2 * ‖μ‖ * |a|)) / D.β := key
    _ = A / (A + 1) * c * |a| := by rw [hA]; field_simp
    _ ≤ 1 * c * |a| := by
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = c * |a| := by ring

variable {f : 𝔼 → 𝔼} {x₀ : 𝔼}

/-- **Bounded solutions lie on the curve.** -/
theorem eq_of_bounded (hg : ∀ y, f (x₀ + y) = L y + P.g y) {z : ℝ → 𝔼}
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (f (z t)) (Ici 0) t)
    (hr : ∀ t, 0 ≤ t → ‖z t - x₀‖ ≤ P.r) (ha : |D.ℓ (z 0 - x₀)| ≤ P.δ₁) :
    z 0 = x₀ + P.ys (D.ℓ (z 0 - x₀)) 0 := by
  set a := D.ℓ (z 0 - x₀) with ha_def
  have hcl : P.cl a = a := P.cl_eq ha
  have hzc : ContinuousOn z (Ici 0) := fun t ht => (hz t ht).continuousWithinAt
  have hwc : Continuous fun t => z (max t 0) - x₀ :=
    (hzc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0).sub
      continuous_const
  set w : ℝ →ᵇ 𝔼 := ofNormedAddCommGroup _ hwc P.r (fun t => hr _ (le_max_right t 0)) with hw_def
  have hw : ‖w‖ ≤ P.r := norm_ofNormedAddCommGroup_le _ P.r_pos.le _
  have hwapp : ∀ t, w t = z (max t 0) - x₀ := fun t => rfl
  have hw0 : ∀ t, w t = w (max t 0) := fun t => by simp [hwapp]
  have hwz : ∀ t, 0 ≤ t → w t = z t - x₀ := fun t ht => by rw [hwapp, max_eq_left ht]
  have hM := P.g_comp_bound hw
  have hgc := P.continuous_g_comp w
  have hd := liouville D (d := fun t => (z t - x₀) - perron D (P.cl a) (fun s => P.g (w s)) t)
    (R := P.r + (|P.cl a| * ‖μ‖ + C₁ D * (P.ε * ‖w‖))) ?_ ?_ ?_
  · have hfix : w = P.ys a := P.ys_unique a hw hw0 fun t ht => by
      rw [hwz t ht]; exact sub_eq_zero.1 (hd t ht)
    rw [← hfix, hwz 0 le_rfl]
    abel
  · intro t ht
    refine (((hz t ht).sub_const x₀).sub
      ((hasDerivAt_perron (D := D) P.eig hgc (P.cl a) t).hasDerivWithinAt)).congr_deriv ?_
    have e : f (z t) = L (z t - x₀) + P.g (z t - x₀) := by
      rw [← hg]; congr 1; abel
    rw [e, hwz t ht]
    simp only [map_sub]
    abel
  · intro t ht
    exact (norm_sub_le _ _).trans (add_le_add (hr t ht)
      (norm_perron_le P.lam_neg hgc hM _ ht))
  · rw [map_sub, ℓ_perron_zero hgc hM, hcl, ← ha_def, sub_self]

/-- The radius of the curve. -/
def δ : ℝ := P.δ₁ / (2 * ‖D.ℓ‖ * ‖μ‖ + 1)

theorem δ_pos : 0 < P.δ := div_pos P.δ₁_pos (by positivity)

/-- **Forward invariance and decay** along the solution from `x₀ + ys a 0`. -/
theorem forward (hg : ∀ y, f (x₀ + y) = L y + P.g y) {a : ℝ} (ha : |a| < P.δ) {t : ℝ}
    (ht : 0 ≤ t) : P.ys a t = P.ys (D.ℓ (P.ys a t)) 0 ∧
      D.ℓ (P.ys a t) ^ 2 ≤ Real.exp (lam * t) * a ^ 2 := by
  have hμ := norm_μ_pos D
  have hNℓ : 0 ≤ ‖D.ℓ‖ := norm_nonneg _
  have hδ : P.δ * (2 * ‖D.ℓ‖ * ‖μ‖ + 1) = P.δ₁ := by
    rw [δ]; field_simp
  have ha1 : (2 * ‖D.ℓ‖ * ‖μ‖ + 1) * |a| ≤ P.δ₁ := by
    rw [← hδ, mul_comm P.δ]
    exact mul_le_mul_of_nonneg_left ha.le (by positivity)
  have hB : 0 ≤ 2 * ‖D.ℓ‖ * ‖μ‖ * |a| := by positivity
  have haδ : |a| ≤ P.δ₁ := by linarith
  have hyr : 2 * ‖μ‖ * |a| ≤ P.r := by nlinarith [P.δ₁_mul]
  have hy : ∀ s, ‖P.ys a s‖ ≤ 2 * ‖μ‖ * |a| := fun s =>
    (norm_coe_le_norm _ s).trans (P.norm_ys_le a)
  have hα : ∀ s, |D.ℓ (P.ys a s)| ≤ P.δ₁ := fun s => by
    rw [← Real.norm_eq_abs]
    refine (D.ℓ.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (hy s) hNℓ).trans ?_)
    nlinarith [abs_nonneg a]
  have hsol : ∀ u, 0 ≤ u → HasDerivWithinAt (fun u => x₀ + P.ys a u) (f (x₀ + P.ys a u))
      (Ici 0) u := fun u hu => by
    have := (P.hasDerivWithinAt_ys a hu).const_add x₀
    rwa [← hg] at this
  have hstep : ∀ s, 0 ≤ s → P.ys a s = P.ys (D.ℓ (P.ys a s)) 0 := by
    intro s hs
    have := P.eq_of_bounded hg (z := fun u => x₀ + P.ys a (s + u)) (shift_sol hsol hs)
      (fun u _ => by simpa using (hy _).trans hyr) (by simpa using hα s)
    simpa using this
  refine ⟨hstep t ht, ?_⟩
  set α : ℝ → ℝ := fun u => D.ℓ (P.ys a u) with hα_def
  have hαd : ∀ u, 0 ≤ u → HasDerivWithinAt α (lam * α u + D.ℓ (P.g (P.ys a u))) (Ici 0) u := by
    intro u hu
    refine (D.ℓ.hasFDerivAt.comp_hasDerivWithinAt u (P.hasDerivWithinAt_ys a hu)).congr_deriv ?_
    rw [map_add, D.ℓ_comp]
  have hgb : ∀ u, 0 ≤ u → |D.ℓ (P.g (P.ys a u))| ≤ -lam / 2 * |α u| := by
    intro u hu
    have h1 : ‖P.ys a u‖ ≤ 2 * ‖μ‖ * |α u| := by
      rw [hstep u hu]; exact (norm_coe_le_norm _ 0).trans (P.norm_ys_le _)
    calc |D.ℓ (P.g (P.ys a u))| ≤ ‖D.ℓ‖ * ‖P.g (P.ys a u)‖ := by
          rw [← Real.norm_eq_abs]; exact D.ℓ.le_opNorm _
      _ ≤ ‖D.ℓ‖ * (P.ε * ‖P.ys a u‖) :=
          mul_le_mul_of_nonneg_left (P.g_norm_le ((hy u).trans hyr)) hNℓ
      _ ≤ ‖D.ℓ‖ * (P.ε * (2 * ‖μ‖ * |α u|)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 P.ε_pos.le) hNℓ
      _ = 2 * ‖D.ℓ‖ * ‖μ‖ * P.ε * |α u| := by ring
      _ ≤ -lam / 2 * |α u| := mul_le_mul_of_nonneg_right P.small' (abs_nonneg _)
  set V : ℝ → ℝ := fun u => Real.exp (-(lam * u)) * α u ^ 2 with hV
  have hVd : ∀ u, 0 ≤ u → HasDerivWithinAt V (Real.exp (-(lam * u)) *
      (lam * α u ^ 2 + 2 * (α u * D.ℓ (P.g (P.ys a u))))) (Ici 0) u := by
    intro u hu
    have h1 : HasDerivAt (fun u => Real.exp (-(lam * u))) (Real.exp (-(lam * u)) * (-lam)) u := by
      simpa using ((hasDerivAt_id u).const_mul lam).neg.exp
    refine (h1.hasDerivWithinAt.mul ((hαd u hu).pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  have hVneg : ∀ u, 0 ≤ u → Real.exp (-(lam * u)) *
      (lam * α u ^ 2 + 2 * (α u * D.ℓ (P.g (P.ys a u)))) ≤ 0 := by
    intro u hu
    have h3 : α u * D.ℓ (P.g (P.ys a u)) ≤ |α u| * |D.ℓ (P.g (P.ys a u))| := by
      rw [← abs_mul]; exact le_abs_self _
    have h4 := mul_le_mul_of_nonneg_left (hgb u hu) (abs_nonneg (α u))
    have h5 : |α u| * |α u| = α u ^ 2 := by rw [abs_mul_abs_self, sq]
    have h6 : |α u| * (-lam / 2 * |α u|) = -lam / 2 * α u ^ 2 := by rw [← h5]; ring
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    linarith
  have hVc : ContinuousOn V (Ici 0) := fun u hu => (hVd u hu).continuousWithinAt
  have hanti : AntitoneOn V (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hVc (fun u hu => ?_) (fun u hu => ?_)
    · rw [interior_Ici] at hu
      exact ((hVd u (le_of_lt hu)).hasDerivAt (Ici_mem_nhds hu)).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Ici] at hu
      rw [((hVd u (le_of_lt hu)).hasDerivAt (Ici_mem_nhds hu)).deriv]
      exact hVneg u hu.le
  have hVt : V t ≤ V 0 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
  have hV0 : V 0 = a ^ 2 := by
    simp only [hV, hα_def, mul_zero, neg_zero, Real.exp_zero, one_mul]
    rw [P.ℓ_ys_zero, P.cl_eq haδ]
  calc α t ^ 2 = Real.exp (lam * t) * V t := by
        simp only [hV]
        rw [← mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (lam * t) * a ^ 2 :=
        mul_le_mul_of_nonneg_left (hVt.trans hV0.le) (Real.exp_pos _).le

end Data

end SMPerron

open SMPerron in
/-- **Local stable-manifold theorem from an exponential dichotomy** (Lyapunov–Perron): the
conclusion of `OneDimStableManifoldStatement` at `x₀`, with `ℓ = D.ℓ` and `γ a = x₀ + ys a 0`.
(`hμ` is not needed: `μ ≠ 0` follows from `D.ℓ μ = 1`.) -/
theorem stableCurve_of_dichotomy {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ} {x₀ : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)} {lam : ℝ} {μ : Fin n → ℝ}
    (hf : ContDiff ℝ 1 f) (hf0 : f x₀ = 0) (hF : HasFDerivAt f L x₀) (hlam : lam < 0)
    (hμ : μ ≠ 0) (heig : L μ = lam • μ) (D : OneDimDichotomy L lam μ) :
    ∃ δ > (0 : ℝ), ∃ (γ : ℝ → Fin n → ℝ) (ℓ : (Fin n → ℝ) →L[ℝ] ℝ),
      γ 0 = x₀ ∧ HasDerivAt γ μ 0 ∧
      (∀ a ∈ Ioo (-δ) δ, ℓ (γ a - x₀) = a) ∧
      (∀ a ∈ Ioo (-δ) δ, ∃ x : ℝ → Fin n → ℝ, x 0 = γ a ∧
        (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) ∧
        (∀ t, 0 ≤ t → x t ∈ γ '' Ioo (-δ) δ) ∧ Tendsto x atTop (𝓝 x₀)) ∧
      (∀ x : ℝ → Fin n → ℝ, (∀ t, 0 ≤ t → HasDerivWithinAt x (f (x t)) (Ici 0) t) →
        Tendsto x atTop (𝓝 x₀) → ∀ᶠ t in atTop, x t ∈ γ '' Ioo (-δ) δ) := by
  have hl : 0 < -lam := by linarith
  -- the constants
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, C₁ D * ε ≤ 1 / 2 ∧ 2 * ‖D.ℓ‖ * ‖μ‖ * ε ≤ -lam / 2 := by
    set B := 2 * ‖D.ℓ‖ * ‖μ‖
    have hB : 0 ≤ B := by positivity
    refine ⟨min (1 / (2 * (|C₁ D| + 1))) (-lam / (2 * (B + 1))), by positivity, ?_, ?_⟩
    · calc C₁ D * _ ≤ |C₁ D| * (1 / (2 * (|C₁ D| + 1))) :=
            mul_le_mul (le_abs_self _) (min_le_left _ _) (by positivity) (abs_nonneg _)
        _ ≤ 1 / 2 := by
            rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [abs_nonneg (C₁ D)]
    · calc B * _ ≤ B * (-lam / (2 * (B + 1))) := mul_le_mul_of_nonneg_left (min_le_right _ _) hB
        _ ≤ -lam / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  obtain ⟨r, hr, hlip⟩ := exists_small_lip hf hF hε
  have hg0 : f (x₀ + 0) - L 0 = 0 := by simp [hf0]
  let P : Data D :=
    { g := fun y => f (x₀ + y) - L y
      ε := ε
      r := r
      ε_pos := hε
      r_pos := hr
      lam_neg := hlam
      eig := heig
      g_cont := (hf.continuous.comp (continuous_const.add continuous_id)).sub L.continuous
      g_zero := hg0
      g_lip := hlip
      g_small := fun e he => by
        obtain ⟨ρ, hρ, h⟩ := exists_small_lip hf hF he
        exact ⟨ρ, hρ, fun y hy => by simpa [hf0] using h y 0 hy (by simpa using hρ.le)⟩
      small := hε1
      small' := hε2 }
  have hg : ∀ y, f (x₀ + y) = L y + P.g y := fun y => by simp [P]
  have hδδ : P.δ ≤ P.δ₁ := div_le_self P.δ₁_pos.le (by nlinarith [norm_nonneg D.ℓ, norm_nonneg μ])
  refine ⟨P.δ, P.δ_pos, fun a => x₀ + P.ys a 0, D.ℓ, by simp [P.ys_zero],
    P.hasDerivAt_curve x₀, ?_, ?_, ?_⟩
  · -- the curve is a graph over the stable coordinate
    intro a ha
    have h1 : |a| ≤ P.δ₁ := (abs_lt.2 ha).le.trans hδδ
    simp only [add_sub_cancel_left]
    rw [P.ℓ_ys_zero, P.cl_eq h1]
  · -- forward invariance and convergence
    intro a ha
    have ha' : |a| < P.δ := abs_lt.2 ha
    have hbd : ∀ t, 0 ≤ t → |D.ℓ (P.ys a t)| ≤ Real.exp (-((-lam / 2) * t)) * |a| := by
      intro t ht
      refine abs_le_of_sq_le_sq ((P.forward hg ha' ht).2.trans_eq ?_) (by positivity)
      rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; ring_nf
    refine ⟨fun t => x₀ + P.ys a t, rfl, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · have := (P.hasDerivWithinAt_ys a ht).const_add x₀
      rwa [← hg] at this
    · refine ⟨D.ℓ (P.ys a t), abs_lt.1 ((hbd t ht).trans_lt ?_), ?_⟩
      · have : Real.exp (-((-lam / 2) * t)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        nlinarith [abs_nonneg a]
      · simp only
        rw [← (P.forward hg ha' ht).1]
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hlim : Tendsto (fun t => 2 * ‖μ‖ * (Real.exp (-((-lam / 2) * t)) * |a|)) atTop
          (𝓝 0) := by
        have h : Tendsto (fun t => -((-lam / 2) * t)) atTop atBot :=
          tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop (by linarith) tendsto_id)
        simpa using ((Real.tendsto_exp_atBot.comp h).mul_const |a|).const_mul (2 * ‖μ‖)
      refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _)
        (eventually_atTop.2 ⟨0, fun t ht => ?_⟩) hlim
      simp only [add_sub_cancel_left]
      rw [(P.forward hg ha' ht).1]
      exact ((norm_coe_le_norm _ 0).trans (P.norm_ys_le _)).trans
        (mul_le_mul_of_nonneg_left (hbd t ht) (by positivity))
  · -- attraction: solutions converging to `x₀` end up on the curve
    intro x hx hlim
    have hρ : 0 < min P.r (P.δ / (‖D.ℓ‖ + 1)) := lt_min hr (div_pos P.δ_pos (by positivity))
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (closedBall_mem_nhds x₀ hρ))
    refine eventually_atTop.2 ⟨max T 0, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
    have hball : ∀ s, 0 ≤ s → ‖x (t + s) - x₀‖ ≤ min P.r (P.δ / (‖D.ℓ‖ + 1)) := fun s hs => by
      have := hT (t + s) (by linarith [le_max_left T 0])
      rwa [dist_eq_norm] at this
    have hℓ : |D.ℓ (x t - x₀)| < P.δ := by
      have h0 := (hball 0 le_rfl).trans (min_le_right _ _)
      rw [add_zero] at h0
      calc |D.ℓ (x t - x₀)| ≤ ‖D.ℓ‖ * ‖x t - x₀‖ := by
            rw [← Real.norm_eq_abs]; exact D.ℓ.le_opNorm _
        _ ≤ ‖D.ℓ‖ * (P.δ / (‖D.ℓ‖ + 1)) := mul_le_mul_of_nonneg_left h0 (norm_nonneg _)
        _ < P.δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [P.δ_pos]
    have := P.eq_of_bounded hg (z := fun s => x (t + s)) (shift_sol hx ht0)
      (fun s hs => (hball s hs).trans (min_le_left _ _)) (by simpa using hℓ.le.trans hδδ)
    simp only [add_zero] at this
    exact ⟨D.ℓ (x t - x₀), abs_lt.1 hℓ, this.symm⟩

end RevealingRR

end
