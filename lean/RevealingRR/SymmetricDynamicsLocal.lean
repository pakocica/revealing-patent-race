import RevealingRR.SymmetricDynamics
import RevealingRR.SymmetricIsocline

/-!
# Near the critical point: Lemmas D.5 `lem:e over time` and SD.7 `lem:e0e1slope` (with `hSM`)

Normalization `v = a = 1`, discount rate `r = ρ`. The stable-manifold theorem is proved in
`SMProof.lean`; `Unconditional.lem_e_over_time` and `Unconditional.lem_e0e1slope` state the
lemmas without it.

* `SymSM`: the data that `OneDimStableManifoldStatement` provides at the critical point of
  equations (32)–(34) `eq:ODEsyme-eq1`–`eq:ODEsyme-eq3` (`symSM_of_statement`; it extends the
  generic `StableCurve` of `StableManifold.lean`): a curve `γ` through `c* = (e¹_*, e⁰_*, p_*)`
  tangent to the stable eigenvector `μ` (Lemma D.4 `lem:nunu`: `μ_p ≠ 0`, `μ¹/μ_p > 0`,
  `μ⁰/μ_p < 0`), the coordinate `ℓ`,
  forward invariance/convergence, and attraction of all convergent solutions.
* Asymptotics (`StableCurve.tendsto_ratio` and corollaries): along any solution that converges to
  `c*` without reaching it, `F¹/F^p → μ¹/μ_p`, `F⁰/F^p → μ⁰/μ_p`, `F^p/(p − p_*) → λ`, and
  `(e⁰ − e⁰_*)/(p − p_*) → μ⁰/μ_p`. These are the paper's uses of tangency:
  "`ė¹ > 0` for `t` large" (D.5) and `(E⁰_S)'(p_*) = μ⁰/μ_p` (SD.7, Claim 1).
* `e1dot_pos` (first half of Lemma D.5 `lem:e over time`), `lem_e0e1slope` (Lemma SD.7 `lem:e0e1slope`), `lem_e_over_time`
  (Lemma D.5 `lem:e over time`).

## How the proofs differ from the paper

* D.5 (`ė¹ > 0`): the paper's "greatest time with `ė¹ = 0`" is `pos_of_eventually_pos`
  (`Common.lean`: the last zero of a function that is eventually positive, where its right
  derivative is negative).
* SD.7: Claim 2 is the existing `e0e1slope_claim2` (`SymmetricIsocline.lean`), applied in the
  belief domain. The Markov functions are built from the trajectory: `E^k = e^k ∘ τ` with `τ` the
  inverse of `t ↦ p_t`; `E⁰` is differentiable at `p_*` with derivative `μ⁰/μ_p` from the left
  by tangency, and is extended linearly to the right of `p_*` (only one-sided information at
  `p_*` is meaningful; `lem_beta` asks for a two-sided derivative). Claim 1 is run in the time
  domain: at the last zero `t` of `ė⁰`, Claim 2 on `(t, ∞)` gives `ė¹ ≤ e⁰_* ṗ` at `t`, so
  `ë⁰ = e¹(e⁰ṗ − ė¹) + p e⁰ ė¹ > 0` there (using `e⁰_t > e⁰_*`), a contradiction. This works also
  at `t = 0`, so `ė⁰ < 0` holds for all `t ≥ 0`, as the paper states; inequality (ii) is obtained
  for `t > 0`.
* Hypotheses: as in the paper, a solution of Problem 1 `prob:ODEsyme` with `ṗ > 0` for all `t ≥ 0`;
  plus `SymSM`.
-/

open Set Filter Topology Metric

noncomputable section

namespace RevealingRR.Symmetric

/-! ## The stable-manifold data at the critical point -/

/-- What the stable-manifold theorem provides at the critical point `c* = (e¹_*, e⁰_*, p_*)` of
(32)–(34) (the generic `StableCurve`), together with the eigenvector signs of
Lemma D.4 `lem:nunu`. -/
structure SymSM (r e1s e0s ps : ℝ) extends
    StableCurve 3 (vf r) (vec3 e1s e0s ps) (jac r e1s e0s ps) where
  hμp : μ 2 ≠ 0
  hμ1 : 0 < μ 0 / μ 2
  hμ0 : μ 1 / μ 2 < 0

/-- **The stable-manifold theorem at the critical point of (32)–(34).** From
`OneDimStableManifoldStatement`, Lemma D.2 `lem:uniquenu` (`lem_uniquenu`) and Lemma D.4 `lem:nunu`
(`lem_nunu`). -/
theorem symSM_of_statement (hSM : OneDimStableManifoldStatement) {r e1s e0s ps : ℝ} (hr : 0 < r)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) :
    Nonempty (SymSM r e1s e0s ps) := by
  obtain ⟨l1, hl1, l2, l3, h2, h3, hroots⟩ := lem_uniquenu hr hcrit he1s hps0 hps1
  set A := jac r e1s e0s ps
  -- `λ₁` is a root of the characteristic polynomial, hence an eigenvalue
  have hmem : (l1 : ℂ) ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots := by
    rw [hroots]; simp
  have hroot := Polynomial.isRoot_of_mem_roots hmem
  rw [Polynomial.IsRoot, Polynomial.eval_map, show (l1 : ℂ) = algebraMap ℝ ℂ l1 from rfl,
    Polynomial.eval₂_at_apply] at hroot
  have hev : A.charpoly.eval l1 = 0 := (algebraMap ℝ ℂ).injective (by rw [hroot, map_zero])
  rw [Matrix.eval_charpoly] at hev
  obtain ⟨μ, hμ, hμv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hev
  have heig : A.mulVec μ = l1 • μ := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hμv
    rw [← hμv]
    simp [Matrix.scalar_apply]
  obtain ⟨hμp, hμ1, hμ0⟩ := lem_nunu hr hcrit he1s hps0 hps1 hl1 hμ heig
  have hF : HasFDerivAt (vf r) (LinearMap.toContinuousLinearMap (Matrix.toLin' A))
      (vec3 e1s e0s ps) := by
    have := hasFDerivAt_vf r (vec3 e1s e0s ps)
    simp only [vec3_0, vec3_1, vec3_2] at this
    exact this
  obtain ⟨C, -, hCμ⟩ := StableCurve.of_statement hSM (S := {l2, l3}) (vf_contDiff r)
    (vf_crit hcrit) hF (by rw [hroots, Multiset.insert_eq_cons]) hl1
    (by intro z hz; simp only [Multiset.insert_eq_cons, Multiset.mem_cons,
      Multiset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption) hμ heig
  subst hCμ
  exact ⟨{ C with hμp := hμp, hμ1 := hμ1, hμ0 := hμ0 }⟩

namespace SymSM

variable {r e1s e0s ps : ℝ} (C : SymSM r e1s e0s ps)

variable {Y : ℝ → Fin 3 → ℝ}

/-- `F^i/F^j → μ_i/μ_j` along solutions converging to `c*`. -/
theorem tendsto_vf_ratio (i j : Fin 3) (hj : C.μ j ≠ 0)
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (vf r (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 (vec3 e1s e0s ps)))
    (hne : ∀ᶠ t in atTop, Y t ≠ vec3 e1s e0s ps) :
    Tendsto (fun t => vf r (Y t) i / vf r (Y t) j) atTop (𝓝 (C.μ i / C.μ j)) := by
  have := C.tendsto_ratio (G := fun x => vf r x i) (H := fun x => vf r x j)
    (C.hasDerivAt_field_comp i) (C.hasDerivAt_field_comp j) (C.field_comp_zero i)
    (C.field_comp_zero j) (mul_ne_zero C.hlam.ne hj) hY hlim hne
  rwa [mul_div_mul_left _ _ C.hlam.ne] at this

/-- `F^p/(p − p_*) → λ` along solutions converging to `c*`. -/
theorem tendsto_Fp_ratio
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (vf r (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 (vec3 e1s e0s ps)))
    (hne : ∀ᶠ t in atTop, Y t ≠ vec3 e1s e0s ps) :
    Tendsto (fun t => vf r (Y t) 2 / (Y t 2 - ps)) atTop (𝓝 C.lam) := by
  have := C.tendsto_ratio (G := fun x => vf r x 2) (H := fun x => x 2 - vec3 e1s e0s ps 2)
    (C.hasDerivAt_field_comp 2) (C.hasDerivAt_coord_comp 2) (C.field_comp_zero 2)
    (C.coord_comp_zero 2) C.hμp hY hlim hne
  rwa [mul_div_assoc, div_self C.hμp, mul_one] at this

/-- `(e⁰ − e⁰_*)/(p − p_*) → μ⁰/μ_p` along solutions converging to `c*`. -/
theorem tendsto_coord_ratio
    (hY : ∀ t, 0 ≤ t → HasDerivWithinAt Y (vf r (Y t)) (Ici 0) t)
    (hlim : Tendsto Y atTop (𝓝 (vec3 e1s e0s ps)))
    (hne : ∀ᶠ t in atTop, Y t ≠ vec3 e1s e0s ps) :
    Tendsto (fun t => (Y t 1 - e0s) / (Y t 2 - ps)) atTop (𝓝 (C.μ 1 / C.μ 2)) :=
  C.tendsto_ratio (G := fun x => x 1 - vec3 e1s e0s ps 1)
    (H := fun x => x 2 - vec3 e1s e0s ps 2) (C.hasDerivAt_coord_comp 1)
    (C.hasDerivAt_coord_comp 2) (C.coord_comp_zero 1) (C.coord_comp_zero 2) C.hμp hY hlim hne

end SymSM

/-! ## Time derivatives of the field along a trajectory -/

section Derivs

variable {r : ℝ} {e1 e0 p : ℝ → ℝ} {s : Set ℝ} {t d1 d0 dp : ℝ}

theorem hasDerivWithinAt_F1_comp (h1 : HasDerivWithinAt e1 d1 s t)
    (hp : HasDerivWithinAt p dp s t) :
    HasDerivWithinAt (fun u => F1 r (e1 u) (e0 u) (p u))
      (e1 t * d1 - (dp * e1 t + p t * d1) * (1 - e1 t) + (r + p t * e1 t) * d1) s t := by
  have := ((h1.pow 2).const_mul (1 / 2 : ℝ)).sub
    (((hasDerivWithinAt_const t s r).add (hp.mul h1)).mul
      ((hasDerivWithinAt_const t s (1 : ℝ)).sub h1))
  convert this using 1
  · funext u; simp [F1]
  · simp; ring

theorem hasDerivWithinAt_F0_comp (h1 : HasDerivWithinAt e1 d1 s t)
    (h0 : HasDerivWithinAt e0 d0 s t) (hp : HasDerivWithinAt p dp s t) :
    HasDerivWithinAt (fun u => F0 r (e1 u) (e0 u) (p u))
      (e0 t * d0 - e1 t * d1 + (dp * e1 t + p t * d1) * e0 t + (r + p t * e1 t) * d0) s t := by
  have := (((h0.pow 2).const_mul (1 / 2 : ℝ)).sub ((h1.pow 2).const_mul (1 / 2 : ℝ))).add
    (((hasDerivWithinAt_const t s r).add (hp.mul h1)).mul h0)
  convert this using 1
  · funext u; simp [F0]
  · simp; ring

end Derivs

/-! ## Signs near the critical point -/

section Signs

variable {r e1s e0s ps ph : ℝ} {e1 e0 p : ℝ → ℝ}

/-- The trajectory of a solution of Problem 1 `prob:ODEsyme` converges to `c*` as a vector. -/
theorem Prob1Sol.tendsto_vec (hr : 0 < r) (h : Prob1Sol r ph e1 e0 p)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) :
    Tendsto (Prob1Sol.X e1 e0 p) atTop (𝓝 (vec3 e1s e0s ps)) := by
  obtain ⟨h1, h0, hp, -⟩ := lem_SalltoSS hr h hcrit he1s hps0 hps1
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h0
  · exact hp

/-- **Tangency gives the signs for large `t`.** For a solution of Problem 1 `prob:ODEsyme` with
`ṗ > 0`: eventually `ė¹ > 0` (proof of Lemma D.5 `lem:e over time`: "`μ¹/μ_p > 0` implies `ė¹ > 0`
for `t` large") and `ė⁰ < 0` (Lemma SD.7 `lem:e0e1slope`, Claim 1: `(E⁰_S)'(p_*) = μ⁰/μ_p < 0`). -/
theorem eventually_signs (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    ∀ᶠ t in atTop, 0 < F1 r (e1 t) (e0 t) (p t) ∧ F0 r (e1 t) (e0 t) (p t) < 0 := by
  have hlim := h.tendsto_vec hr hcrit he1s hps0 hps1
  have hY := fun t (ht : 0 ≤ t) => h.vec_deriv (r := r) ht
  have hne : ∀ᶠ t in atTop, Prob1Sol.X e1 e0 p t ≠ vec3 e1s e0s ps := by
    filter_upwards [eventually_ge_atTop 0] with t ht heq
    have := hpdot t ht
    have h2 : Fp r (e1 t) (e0 t) (p t) = vf r (Prob1Sol.X e1 e0 p t) 2 := rfl
    rw [h2, heq, vf_crit hcrit] at this
    exact lt_irrefl _ this
  have r1 := C.tendsto_vf_ratio 0 2 C.hμp hY hlim hne
  have r0 := C.tendsto_vf_ratio 1 2 C.hμp hY hlim hne
  filter_upwards [r1.eventually (lt_mem_nhds C.hμ1), r0.eventually (gt_mem_nhds C.hμ0),
    eventually_ge_atTop 0] with t h1 h0 ht
  have hF := hpdot t ht
  change 0 < F1 r (e1 t) (e0 t) (p t) / Fp r (e1 t) (e0 t) (p t) at h1
  change F0 r (e1 t) (e0 t) (p t) / Fp r (e1 t) (e0 t) (p t) < 0 at h0
  exact ⟨(div_pos_iff_of_pos_right hF).1 h1, (div_neg_iff.1 h0).elim (fun h => by linarith [h.2])
    (fun h => h.1)⟩

/-- **Lemma D.5 (`lem:e over time`), first part: `ė¹ > 0`.** For a solution of
Problem 1 `prob:ODEsyme` with `ṗ > 0` for all `t ≥ 0`, `ė¹_t > 0` for all `t ≥ 0`. -/
theorem e1dot_pos (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    ∀ t, 0 ≤ t → 0 < F1 r (e1 t) (e0 t) (p t) := by
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => F1 r (e1 u) (e0 u) (p u))
      (e1 t * F1 r (e1 t) (e0 t) (p t) - (Fp r (e1 t) (e0 t) (p t) * e1 t +
        p t * F1 r (e1 t) (e0 t) (p t)) * (1 - e1 t) +
        (r + p t * e1 t) * F1 r (e1 t) (e0 t) (p t)) (Ici 0) t :=
    fun t ht => hasDerivWithinAt_F1_comp (e0 := e0) (h.d1 t ht) (h.dp t ht)
  refine pos_of_eventually_pos (fun t ht => (hd t ht).continuousWithinAt)
    (fun t ht => (hd t ht).mono (Ici_subset_Ici.2 ht))
    ((eventually_signs hr hcrit he1s hps0 hps1 C h hpdot).mono fun t ht => ht.1) ?_
  intro t ht hz _
  rw [hz]
  have := h.cons t ht
  have hF := hpdot t ht
  nlinarith [mul_pos (mul_pos hF this.1) (by linarith [this.2.1] : (0 : ℝ) < 1 - e1 t)]

end Signs

/-! ## The inverse of the belief path -/

section BeliefInverse

variable {p : ℝ → ℝ} {ph ps : ℝ}

/-- Hypotheses on a belief path: continuous on `[0, ∞)`, strictly increasing, `p₀ = p̂`,
`p_t → p_*`. -/
structure IncPath (p : ℝ → ℝ) (ph ps : ℝ) : Prop where
  cont : ContinuousOn p (Ici 0)
  mono : StrictMonoOn p (Ici 0)
  init : p 0 = ph
  lim : Tendsto p atTop (𝓝 ps)

namespace IncPath

variable (hP : IncPath p ph ps)
include hP

theorem lt_lim {t : ℝ} (ht : 0 ≤ t) : p t < ps :=
  lt_of_lt_of_le (hP.mono (mem_Ici.2 ht) (mem_Ici.2 (by linarith)) (lt_add_one t))
    (ge_of_tendsto hP.lim (eventually_atTop.2 ⟨t + 1, fun u hu =>
      hP.mono.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hu⟩))

theorem ph_lt : ph < ps := by rw [← hP.init]; exact hP.lt_lim le_rfl

theorem surj {q : ℝ} (hq : q ∈ Ico ph ps) : ∃ t ∈ Ici (0 : ℝ), p t = q := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hP.lim.eventually (lt_mem_nhds hq.2))
  have hT0 : 0 ≤ max T 0 := le_max_right _ _
  obtain ⟨c, hc, hpc⟩ := intermediate_value_Icc hT0 (hP.cont.mono Icc_subset_Ici_self)
    ⟨by rw [hP.init]; exact hq.1, (hT _ (le_max_left _ _)).le⟩
  exact ⟨c, hc.1, hpc⟩

/-- The inverse `τ = p⁻¹ : [p̂, p_*) → [0, ∞)`. -/
def tau (p : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn p (Ici 0)

theorem tau_spec {q : ℝ} (hq : q ∈ Ico ph ps) : 0 ≤ tau p q ∧ p (tau p q) = q :=
  ⟨Function.invFunOn_mem (hP.surj hq), Function.invFunOn_eq (hP.surj hq)⟩

theorem tau_p {t : ℝ} (ht : 0 ≤ t) : tau p (p t) = t :=
  hP.mono.injOn.leftInvOn_invFunOn (mem_Ici.2 ht)

theorem tau_pos {q : ℝ} (hq : q ∈ Ioo ph ps) : 0 < tau p q := by
  obtain ⟨h0, h1⟩ := hP.tau_spec ⟨hq.1.le, hq.2⟩
  rcases h0.lt_or_eq with h | h
  · exact h
  · exfalso; rw [← h, hP.init] at h1; linarith [hq.1]

theorem tau_monotoneOn : MonotoneOn (tau p) (Ico ph ps) := by
  intro q1 hq1 q2 hq2 hle
  by_contra hlt
  push Not at hlt
  obtain ⟨a1, b1⟩ := hP.tau_spec hq1
  obtain ⟨a2, b2⟩ := hP.tau_spec hq2
  have := hP.mono (mem_Ici.2 a2) (mem_Ici.2 a1) hlt
  rw [b1, b2] at this
  linarith

theorem tau_continuousAt {q : ℝ} (hq : q ∈ Ioo ph ps) : ContinuousAt (tau p) q := by
  refine continuousAt_of_monotoneOn_of_image_mem_nhds
    (hP.tau_monotoneOn.mono Ioo_subset_Ico_self) (Ioo_mem_nhds hq.1 hq.2) ?_
  refine mem_of_superset (Ioi_mem_nhds (hP.tau_pos hq)) fun t (ht : 0 < t) => ?_
  refine ⟨p t, ⟨?_, hP.lt_lim ht.le⟩, hP.tau_p ht.le⟩
  rw [← hP.init]; exact hP.mono (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht

theorem tau_hasDerivAt {q v : ℝ} (hq : q ∈ Ioo ph ps) (hd : HasDerivAt p v (tau p q))
    (hv : v ≠ 0) : HasDerivAt (tau p) v⁻¹ q := by
  refine HasDerivAt.of_local_left_inverse (hP.tau_continuousAt hq) hd hv ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with y hy
  exact (hP.tau_spec ⟨hy.1.le, hy.2⟩).2

theorem tau_tendsto : Tendsto (tau p) (𝓝[<] ps) atTop := by
  refine tendsto_atTop.2 fun M => ?_
  set M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  filter_upwards [Ioo_mem_nhdsLT (max_lt (hP.lt_lim hM') hP.ph_lt)] with q hq
  have hq' : q ∈ Ico ph ps := ⟨le_of_lt (lt_of_le_of_lt (le_max_right _ _) hq.1), hq.2⟩
  obtain ⟨a, b⟩ := hP.tau_spec hq'
  by_contra hlt
  push Not at hlt
  have := hP.mono (mem_Ici.2 a) (mem_Ici.2 hM') (lt_of_lt_of_le hlt (le_max_left _ _))
  rw [b] at this
  linarith [le_max_left (p M') ph, hq.1]

end IncPath

end BeliefInverse

/-! ## Lemma SD.7 (`lem:e0e1slope`) -/

section D7

variable {r e1s e0s ps ph : ℝ} {e1 e0 p : ℝ → ℝ}

/-- A solution of Problem 1 `prob:ODEsyme` with `ṗ > 0` has a strictly increasing belief converging
to `p_*`. -/
theorem Prob1Sol.incPath (hr : 0 < r) (h : Prob1Sol r ph e1 e0 p)
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) : IncPath p ph ps := by
  refine ⟨h.cont_p, ?_, h.init, (lem_SalltoSS hr h hcrit he1s hps0 hps1).2.2.1⟩
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) h.cont_p
    (f' := fun t => Fp r (e1 t) (e0 t) (p t)) (fun t ht => ?_) (fun t ht => ?_)
  · rw [interior_Ici] at ht
    exact (h.hasDerivAt_p ht).hasDerivWithinAt
  · rw [interior_Ici] at ht
    exact hpdot t (le_of_lt ht)

/-- **Lemma SD.7 `lem:e0e1slope`, Claim 2, in time form.** Let `(e¹, e⁰, p)` solve Problem 1 `prob:ODEsyme`
with `ṗ > 0`, and let `s > 0`. If `ė⁰ ≤ 0` on `[s, ∞)` (inequality (i)), then `ė¹ < e⁰_* ṗ` on
`[s, ∞)` (inequality (ii)). Proof: `e0e1slope_claim2` (Lemmas SD.5 `lem:alpha`, SD.6 `lem:beta` and
the algebra of Claim 2) applied to the Markov functions `E^k = e^k ∘ τ` on `[p_s, p_*]`; the derivative of `E⁰` at `p_*`
is `μ⁰/μ_p` (tangency, `SymSM.tendsto_coord_ratio`). -/
theorem claim2_time (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) {s : ℝ} (hs : 0 < s)
    (hi : ∀ t, s ≤ t → F0 r (e1 t) (e0 t) (p t) ≤ 0) :
    ∀ t, s ≤ t → F1 r (e1 t) (e0 t) (p t) < e0s * Fp r (e1 t) (e0 t) (p t) := by
  have hP := h.incPath hr hcrit he1s hps0 hps1 hpdot
  obtain ⟨he1lim, he0lim, -, -⟩ := lem_SalltoSS hr h hcrit he1s hps0 hps1
  set τ := IncPath.tau p
  set m0 := C.μ 1 / C.μ 2
  set Ft : ℝ → (ℝ → ℝ → ℝ → ℝ) → ℝ := fun q F => F (e1 (τ q)) (e0 (τ q)) (p (τ q))
  set E1 : ℝ → ℝ := fun q => if q < ps then e1 (τ q) else e1s
  set E0 : ℝ → ℝ := fun q => if q < ps then e0 (τ q) else e0s + m0 * (q - ps)
  set dE1 : ℝ → ℝ := fun q => Ft q (F1 r) / Ft q (Fp r)
  set dE0 : ℝ → ℝ := fun q => if q < ps then Ft q (F0 r) / Ft q (Fp r) else m0
  set pt := p s
  have hph : ph < pt := by rw [← hP.init]; exact hP.mono (mem_Ici.2 le_rfl) (mem_Ici.2 hs.le) hs
  have hpt : pt < ps := hP.lt_lim hs.le
  have hpt0 : 0 ≤ pt := (h.cons s hs.le).2.2.2.2.1
  -- points of `[p_s, p_*)` are beliefs at times `≥ s > 0`
  have hmem : ∀ q ∈ Ico pt ps, q ∈ Ioo ph ps := fun q hq => ⟨lt_of_lt_of_le hph hq.1, hq.2⟩
  have hτ : ∀ q ∈ Ico pt ps, s ≤ τ q ∧ p (τ q) = q := by
    intro q hq
    obtain ⟨a, b⟩ := hP.tau_spec ⟨(hmem q hq).1.le, hq.2⟩
    refine ⟨?_, b⟩
    by_contra hlt
    push Not at hlt
    have := hP.mono (mem_Ici.2 a) (mem_Ici.2 hs.le) hlt
    rw [b] at this
    exact absurd hq.1 (not_le.2 this)
  have hFpos : ∀ q ∈ Ico pt ps, 0 < Ft q (Fp r) := fun q hq =>
    hpdot _ (le_trans hs.le (hτ q hq).1)
  have hE1q : ∀ q ∈ Ico pt ps, E1 q = e1 (τ q) := fun q hq => ite_eq_left hq.2
  have hE0q : ∀ q ∈ Ico pt ps, E0 q = e0 (τ q) := fun q hq => ite_eq_left hq.2
  have hτd : ∀ q ∈ Ico pt ps, HasDerivAt τ (Ft q (Fp r))⁻¹ q := fun q hq =>
    hP.tau_hasDerivAt (hmem q hq) (h.hasDerivAt_p (lt_of_lt_of_le hs (hτ q hq).1))
      (hFpos q hq).ne'
  -- derivatives of `E¹`, `E⁰` on `[p_s, p_*)`
  have hev : ∀ q ∈ Ico pt ps, ∀ f : ℝ → ℝ, ∀ c : ℝ → ℝ,
      (fun x => if x < ps then f (τ x) else c x) =ᶠ[𝓝 q] fun x => f (τ x) := by
    intro q hq f c
    filter_upwards [Iio_mem_nhds hq.2] with x hx
    exact ite_eq_left hx
  have hE1d : ∀ q ∈ Ico pt ps, HasDerivAt E1 (dE1 q) q := by
    intro q hq
    have := (h.hasDerivAt_e1 (lt_of_lt_of_le hs (hτ q hq).1)).comp q (hτd q hq)
    refine (this.congr_of_eventuallyEq (hev q hq e1 (fun _ => e1s))).congr_deriv ?_
    simp only [dE1, Ft, div_eq_mul_inv]
  have hE0d' : ∀ q ∈ Ico pt ps, HasDerivAt E0 (dE0 q) q := by
    intro q hq
    have := (h.hasDerivAt_e0 (lt_of_lt_of_le hs (hτ q hq).1)).comp q (hτd q hq)
    refine (this.congr_of_eventuallyEq (hev q hq e0 (fun x => e0s + m0 * (x - ps)))).congr_deriv ?_
    simp only [dE0, Ft, ite_eq_left hq.2, div_eq_mul_inv]
  -- the derivative of `E⁰` at `p_*`: `μ⁰/μ_p` from the left (tangency), linear to the right
  have hE0s : E0 ps = e0s := by simp [E0]
  have hE0dps : HasDerivAt E0 (dE0 ps) ps := by
    have hd : dE0 ps = m0 := by simp [dE0]
    rw [hd, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := ps)]
    refine HasDerivWithinAt.union ?_ ?_
    · rw [hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right]
      have hY := fun t (ht : 0 ≤ t) => h.vec_deriv (r := r) ht
      have hlim := h.tendsto_vec hr hcrit he1s hps0 hps1
      have hne : ∀ᶠ t in atTop, Prob1Sol.X e1 e0 p t ≠ vec3 e1s e0s ps := by
        filter_upwards [eventually_ge_atTop 0] with t ht heq
        have := hP.lt_lim ht
        have h2 := congrFun heq 2
        simp only [Prob1Sol.X, vec3_2] at h2
        linarith
      have hR := (C.tendsto_coord_ratio hY hlim hne).comp hP.tau_tendsto
      refine hR.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hP.ph_lt] with q hq
      have hspec := (hP.tau_spec ⟨hq.1.le, hq.2⟩).2
      simp only [Function.comp_apply, Prob1Sol.X, vec3_1, vec3_2, slope_def_field, hE0s]
      rw [hspec]
      simp only [E0, ite_eq_left hq.2]
      rfl
    · have hlin : HasDerivAt (fun x => e0s + m0 * (x - ps)) m0 ps := by
        simpa using ((hasDerivAt_id ps).sub_const ps).const_mul m0 |>.const_add e0s
      refine hlin.hasDerivWithinAt.congr (fun x hx => ?_) ?_
      · simp only [E0, ite_eq_right (not_lt.2 (mem_Ici.1 hx))]
      · simp only [E0, lt_irrefl, ite_false]
  -- continuity of `E¹` on `[p_s, p_*]`
  have hE1c : ContinuousOn E1 (Icc pt ps) := by
    intro q hq
    rcases hq.2.lt_or_eq with hlt | heq
    · exact (hE1d q ⟨hq.1, hlt⟩).continuousAt.continuousWithinAt
    · have hq' : q = ps := heq
      rw [hq']
      have hcw : ContinuousWithinAt E1 (Iic ps) ps := by
        rw [← continuousWithinAt_Iio_iff_Iic]
        have : E1 ps = e1s := by simp [E1]
        rw [ContinuousWithinAt, this]
        refine (he1lim.comp hP.tau_tendsto).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x (hx : x < ps)
        simp only [Function.comp_apply, E1, ite_eq_left hx]
        rfl
      exact hcw.mono (fun x hx => mem_Iic.2 hx.2)
  have key := e0e1slope_claim2 hr hcrit he1s hpt0 hpt hps1 (E1 := E1) (E0 := E0) (dE1 := dE1)
    (dE0 := dE0) hE1c
    (fun q hq => by rw [hE1q q hq]; exact (h.cons _ (le_trans hs.le (hτ q hq).1)).1)
    (fun q hq => (hE1d q hq).hasDerivWithinAt)
    (fun q hq => by
      rcases hq.2.lt_or_eq with hlt | heq
      · exact hE0d' q ⟨hq.1, hlt⟩
      · rw [heq]; exact hE0dps)
    (fun q hq => by
      rw [hE1q q hq, hE0q q hq]
      have e : p (τ q) = q := (hτ q hq).2
      have := hFpos q hq
      simp only [Ft, e] at this
      exact this)
    (fun q hq => by
      rw [hE1q q hq, hE0q q hq]
      have e : p (τ q) = q := (hτ q hq).2
      have : dE1 q * Ft q (Fp r) = Ft q (F1 r) := div_mul_cancel₀ _ (hFpos q hq).ne'
      simp only [Ft, e] at this
      exact this)
    (by simp [E1]) hE0s
    (fun q hq => by
      rcases hq.2.lt_or_eq with hlt | heq
      · simp only [dE0, ite_eq_left hlt]
        exact div_nonpos_of_nonpos_of_nonneg (hi _ (hτ q ⟨hq.1, hlt⟩).1)
          (hFpos q ⟨hq.1, hlt⟩).le
      · rw [heq]; simp only [dE0, lt_irrefl, ite_false]; exact C.hμ0.le)
  intro t ht
  have hq : p t ∈ Ico pt ps :=
    ⟨hP.mono.monotoneOn (mem_Ici.2 hs.le) (mem_Ici.2 (le_trans hs.le ht)) ht,
      hP.lt_lim (le_trans hs.le ht)⟩
  have := key (p t) hq
  have ht' : τ (p t) = t := hP.tau_p (le_trans hs.le ht)
  simp only [dE1, Ft, ht'] at this
  have hF := hpdot t (le_trans hs.le ht)
  rwa [div_lt_iff₀ hF] at this

/-- **Lemma SD.7 (`lem:e0e1slope`).** Let `(e¹, e⁰, p)` solve Problem 1 `prob:ODEsyme` with
`ṗ_t > 0` for all `t ≥ 0`. Then (i) `ė⁰_t < 0` for all `t ≥ 0`, and (ii) `ė¹_t < e⁰_* ṗ_t` for all
`t > 0`. (The paper also assumes `p̂ < p_*` and uniqueness of the solution; neither is needed.) -/
theorem lem_e0e1slope (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    (∀ t, 0 ≤ t → F0 r (e1 t) (e0 t) (p t) < 0) ∧
      (∀ t, 0 < t → F1 r (e1 t) (e0 t) (p t) < e0s * Fp r (e1 t) (e0 t) (p t)) := by
  obtain ⟨-, he0lim, -, -⟩ := lem_SalltoSS hr h hcrit he1s hps0 hps1
  have he1dot := e1dot_pos hr hcrit he1s hps0 hps1 C h hpdot
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => -F0 r (e1 u) (e0 u) (p u))
      (-(e0 t * F0 r (e1 t) (e0 t) (p t) - e1 t * F1 r (e1 t) (e0 t) (p t) +
        (Fp r (e1 t) (e0 t) (p t) * e1 t + p t * F1 r (e1 t) (e0 t) (p t)) * e0 t +
        (r + p t * e1 t) * F0 r (e1 t) (e0 t) (p t))) (Ici 0) t :=
    fun t ht => (hasDerivWithinAt_F0_comp (h.d1 t ht) (h.d0 t ht) (h.dp t ht)).neg
  have hi : ∀ t, 0 ≤ t → 0 < -F0 r (e1 t) (e0 t) (p t) := by
    refine pos_of_eventually_pos (fun t ht => (hd t ht).continuousWithinAt)
      (fun t ht => (hd t ht).mono (Ici_subset_Ici.2 ht))
      ((eventually_signs hr hcrit he1s hps0 hps1 C h hpdot).mono fun t ht => by linarith [ht.2])
      ?_
    intro t ht hz hpos
    have hF0 : F0 r (e1 t) (e0 t) (p t) = 0 := by linarith
    -- Claim 2 on `(t, ∞)`
    have hii : ∀ u, t < u → F1 r (e1 u) (e0 u) (p u) < e0s * Fp r (e1 u) (e0 u) (p u) :=
      fun u hu => claim2_time hr hcrit he1s hps0 hps1 C h hpdot (s := u) (by linarith)
        (fun v hv => by linarith [hpos v (by linarith)]) u le_rfl
    -- hence `ė¹ ≤ e⁰_* ṗ` at `t`, by right-continuity
    have hii_t : F1 r (e1 t) (e0 t) (p t) ≤ e0s * Fp r (e1 t) (e0 t) (p t) := by
      have c1 := (h.d1 t ht).continuousWithinAt
      have c0 := (h.d0 t ht).continuousWithinAt
      have cp := (h.dp t ht).continuousWithinAt
      have hc : ContinuousWithinAt (fun u => e0s * Fp r (e1 u) (e0 u) (p u) -
          F1 r (e1 u) (e0 u) (p u)) (Ici 0) t := by
        simp only [Fp, F1]
        exact (continuousWithinAt_const.mul ((continuousWithinAt_const.sub cp).mul
          (c0.sub (cp.mul c1)))).sub (((c1.pow 2).const_smul (1 / 2 : ℝ)).sub
          ((continuousWithinAt_const.add (cp.mul c1)).mul (continuousWithinAt_const.sub c1)))
      have := ge_of_tendsto (hc.mono (fun u (hu : u ∈ Ioi t) => mem_Ici.2 (by
          linarith [mem_Ioi.1 hu])))
        (eventually_nhdsWithin_of_forall fun u (hu : u ∈ Ioi t) => (sub_pos.2 (hii u hu)).le)
      linarith
    -- `e⁰_t > e⁰_*`: `e⁰` decreases strictly after `t` and tends to `e⁰_*`
    have he0gt : e0s < e0 t := by
      have hanti : StrictAntiOn e0 (Ici t) := by
        refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici t)
          (h.cont_e0.mono (Ici_subset_Ici.2 ht)) (f' := fun u => F0 r (e1 u) (e0 u) (p u))
          (fun u hu => ?_) (fun u hu => ?_)
        · rw [interior_Ici] at hu
          exact (h.hasDerivAt_e0 (lt_of_le_of_lt ht hu)).hasDerivWithinAt
        · rw [interior_Ici] at hu
          linarith [hpos u hu]
      have h1 : e0 (t + 1) < e0 t := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 (by linarith))
        (by linarith)
      have h2 : e0s ≤ e0 (t + 1) := le_of_tendsto he0lim (eventually_atTop.2 ⟨t + 1, fun u hu =>
        hanti.antitoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hu⟩)
      linarith
    obtain ⟨c1, -, c0, -, cp0, -⟩ := h.cons t ht
    have hF1 := he1dot t ht
    have hFp := hpdot t ht
    set a1 := F1 r (e1 t) (e0 t) (p t)
    set ap := Fp r (e1 t) (e0 t) (p t)
    rw [hF0]
    have k1 : 0 < e1 t * (e0 t * ap - a1) := mul_pos c1 (by nlinarith)
    have k2 : 0 ≤ p t * e0 t * a1 := mul_nonneg (mul_nonneg cp0 c0.le) hF1.le
    nlinarith
  refine ⟨fun t ht => by linarith [hi t ht], fun t ht => ?_⟩
  exact claim2_time hr hcrit he1s hps0 hps1 C h hpdot ht
    (fun u hu => by linarith [hi u (by linarith)]) t le_rfl

/-- **Lemma D.5 (`lem:e over time`).** Let `(e¹, e⁰, p)` solve Problem 1 `prob:ODEsyme` with
`ṗ_t > 0` for all `t ≥ 0`. Then `ė¹_t > 0` and `ė⁰_t < 0` for all `t ≥ 0`. -/
theorem lem_e_over_time (hr : 0 < r) (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s)
    (hps0 : 0 ≤ ps) (hps1 : ps < 1) (C : SymSM r e1s e0s ps) (h : Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ t, 0 ≤ t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    (∀ t, 0 ≤ t → 0 < F1 r (e1 t) (e0 t) (p t)) ∧ (∀ t, 0 ≤ t → F0 r (e1 t) (e0 t) (p t) < 0) :=
  ⟨e1dot_pos hr hcrit he1s hps0 hps1 C h hpdot,
    (lem_e0e1slope hr hcrit he1s hps0 hps1 C h hpdot).1⟩

end D7

end RevealingRR.Symmetric

end
