import RevealingRR.AsymmetricDynamics

/-!
# One firm known to have a breakthrough: Props. 4 and 5 (conditional on the stable branch)

Supplementary Appendix SE `SA:I`. Proposition 4 `prop:uniqeq1p` (existence and uniqueness of the
equilibrium for `p̂ < p^B_*`) and Proposition 5 `prop:1peff` (the efforts `e^{1,A}` and
`e^{1,B}` increase), conditional on a *local* hypothesis about the stable manifold of the critical
point (`IsAsymStableBranch`). That hypothesis follows from the stable-manifold theorem
(`Bridge.lean`), which is proved (`SMProof.lean`); `Unconditional.prop_uniqeq1p` and
`Unconditional.prop_1peff` state the two propositions without it. The global part of the paper's
proof — the backward continuation of the branch down to every `p̂ ≥ 0` — is proved here, not
assumed.

## The hypothesis and what it is for
`IsAsymStableBranch r σ xs γ` says that `γ` is a half-branch of the local stable manifold of the
critical point `xs` on the side `σ (p − p^B_*) < 0` (`σ = 1`: the lower branch, used for Prop. 4;
`σ = −1`: the upper branch, used for H0):
* `γ` solves the system on `[0, ∞)`, stays in the constraint set, `σ ṗ > 0`, and `γ → xs`;
* tangency: along `γ`, `ė^{1,A}/ṗ → μ^{1,A}/μ^{p,B}` and `ė^{1,B}/ṗ → μ^{1,B}/μ^{p,B}` for an
  eigenvector `μ` of `J_A` with a negative eigenvalue (i.e. the branch, written as a graph
  `p ↦ E(p)`, is `C¹` at `p^B_*` with `E'(p^B_*) = μ/μ^{p,B}`);
* local uniqueness: a solution converging to `xs` from the side `σ (p − p^B_*) < 0` meets `γ`.

All of this is *local*. It is what the `C¹` stable-manifold theorem at the hyperbolic critical
point gives (Lemmas SE.1 `lem:uniquenu1p` and SE.8 `lem:nunu1p`: one simple negative eigenvalue
and `μ^{p,B} ≠ 0`, so the local stable manifold is a `C¹` curve tangent to `μ` and a graph over `p`,
whose two halves are single trajectories; `γ` parametrizes one half, started close to `xs`). The
global statement — that the half-branch continues backwards in time, inside the constraint set and
with `σ ṗ > 0`, until the belief reaches `p̂` — is **not** assumed: it is `exists_ext_reaching`
(the `p_L` argument of the paper, made rigorous).

## Results
* `uniform_local_solution`: Picard–Lindelöf with a uniform time step on the unit ball.
* `IsBranchExt`: backward continuations of the lower branch, and their properties: Lemma SE.4
  `lem:e1ABinc` (`IsBranchExt.e1_pos`), `E^{1,A} ≤ e^{1,A}_*` (`e1_le`), Lemma SE.3 (i) `lem:EAB`
  (`phiB_le`), and the uniform bound `e^{0,B} − p e^{1,B} ≥ m > 0` (`D_ge`) obtained from Lemma
  SE.5 `lem:e0Bdec` (`lem_e0Bdec_core`). The last one replaces the paper's `p_L` limit argument:
  the belief decreases at a uniform rate along the backward continuation, so it reaches `p̂` in
  finite time.
* `exists_ext_reaching`: the backward continuation reaches every `p̂ ∈ [0, p^B_*)`.
* `prop_uniqeq1p` (Proposition 4) and `prop_1peff` (Proposition 5).
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

/-! ### The stable-branch hypothesis -/

/-- **Stable-branch hypothesis** (local; supplied by the `C¹` stable-manifold theorem, see the
module docstring). `γ` is a trajectory on the half `σ (p − p^B_*) < 0` of the local stable manifold
of the critical point `xs`: it solves `eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` on `[0, ∞)`, satisfies the
constraints of Problem `prob:ODE1pe` with `σ ṗ > 0`, converges to `xs` tangentially to the stable
eigenvector `μ` (the ratios `ė^{1,A}/ṗ`, `ė^{1,B}/ṗ` converge to `μ^{1,A}/μ^{p,B}`,
`μ^{1,B}/μ^{p,B}`), and every solution converging to `xs` from that side meets it. -/
structure IsAsymStableBranch (r σ : ℝ) (xs : Fin 4 → ℝ) (γ : ℝ → Fin 4 → ℝ) : Prop where
  sol : IsSolFrom r γ 0
  adm : ∀ t, 0 ≤ t → Admissible (γ t)
  pdot : ∀ t, 0 ≤ t → 0 < σ * field r (γ t) 3
  tendsto : Tendsto γ atTop (𝓝 xs)
  tangent : ∃ l : ℝ, l < 0 ∧ ∃ μ : Fin 4 → ℝ, μ ≠ 0 ∧
    (JA r (xs 0) (xs 1) (xs 2) (xs 3)).mulVec μ = l • μ ∧
    Tendsto (fun t => field r (γ t) 0 / field r (γ t) 3) atTop (𝓝 (μ 0 / μ 3)) ∧
    Tendsto (fun t => field r (γ t) 1 / field r (γ t) 3) atTop (𝓝 (μ 1 / μ 3))
  local_unique : ∀ y : ℝ → Fin 4 → ℝ, IsSolFrom r y 0 → Tendsto y atTop (𝓝 xs) →
    (∀ t, 0 ≤ t → σ * (y t 3 - xs 3) < 0) → ∃ t₁, 0 ≤ t₁ ∧ ∃ s, 0 ≤ s ∧ y t₁ = γ s

/-- `AsymStableBranch r σ`: a stable branch exists on the side `σ` (the hypothesis of Props. 4, 5
for `σ = 1`). -/
def AsymStableBranch (r σ : ℝ) : Prop := ∃ xs γ, IsAsymStableBranch r σ xs γ

namespace IsAsymStableBranch

variable {r σ : ℝ} {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}

/-- The limit `xs` of the branch is the critical point of `lem:uniqueSS1p` (by Lemma
SE.10 `lem:alltoSS1p`); so it need not be part of the hypothesis. -/
theorem isCrit (hB : IsAsymStableBranch r σ xs γ) (hr : 0 < r) :
    IsCrit r (xs 0) (xs 1) (xs 2) (xs 3) := by
  obtain ⟨⟨a, b, c, q⟩, hc, -⟩ := lem_uniqueSS1p hr
  have hlim := lem_alltoSS1p hr hc hB.sol hB.adm ((tendsto_pi_nhds.1 hB.tendsto) 3)
  rw [tendsto_nhds_unique hB.tendsto hlim]
  exact hc

/-- Along the branch, `σ ė^{1,A} > 0` and `σ ė^{1,B} > 0` eventually (tangency and `lem:nunu1p`). -/
theorem ev_pos (hr : 0 < r) (hB : IsAsymStableBranch r σ xs γ) :
    ∀ᶠ t in atTop, 0 < σ * field r (γ t) 0 ∧ 0 < σ * field r (γ t) 1 := by
  obtain ⟨l, hl, μ, hμ, hev, hA, hB'⟩ := hB.tangent
  obtain ⟨-, h0, h1, -⟩ := lem_nunu1p (l := l) hr (hB.isCrit hr) hl hμ hev
  exact eventually_pos_of_tangent h0 h1 hA hB'
    (eventually_atTop.2 ⟨0, fun t ht => hB.pdot t ht⟩)

end IsAsymStableBranch

/-! ### Picard–Lindelöf with a uniform step, and gluing -/

/-- **Uniform local existence** (Mathlib's Picard–Lindelöf, `IsPicardLindelof`): there is `T > 0`
such that from every point of the closed unit ball (which contains the constraint set) and every
initial time `τ`, a solution exists on `[τ − T, τ + T]`. -/
theorem uniform_local_solution (r : ℝ) : ∃ T > 0, ∀ (τ : ℝ) (x₀ : Fin 4 → ℝ),
    x₀ ∈ Metric.closedBall (0 : Fin 4 → ℝ) 1 → ∃ α : ℝ → Fin 4 → ℝ, α τ = x₀ ∧
      ∀ t ∈ Icc (τ - T) (τ + T), HasDerivWithinAt α (field r (α t)) (Icc (τ - T) (τ + T)) t := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_field r 2
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin 4 → ℝ) 2).exists_bound_of_continuousOn
    (continuous_field r).continuousOn
  set L : NNReal := ⟨max C 0 + 1, by positivity⟩
  have hLv : (L : ℝ) = max C 0 + 1 := rfl
  have hL : (0 : ℝ) < L := by rw [hLv]; positivity
  refine ⟨1 / L, by positivity, fun τ x₀ hx₀ => ?_⟩
  have hτ : τ ∈ Icc (τ - 1 / (L : ℝ)) (τ + 1 / L) := ⟨by
    have : 0 < 1 / (L : ℝ) := by positivity
    linarith, by have : 0 < 1 / (L : ℝ) := by positivity
                 linarith⟩
  have hPL : IsPicardLindelof (fun _ => field r) (⟨τ, hτ⟩ : Icc (τ - 1 / (L : ℝ)) (τ + 1 / L))
      (0 : Fin 4 → ℝ) 2 1 L K := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      have := hC x (by simpa using hx)
      rw [hLv]
      linarith [le_max_left C 0]
    · simpa using hK
    · simp only [sub_sub_cancel, add_sub_cancel_left, max_self, NNReal.coe_ofNat, NNReal.coe_one]
      field_simp
      norm_num
  obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt (by simpa using hx₀)
  exact ⟨α, hα0, hα⟩

/-- **Gluing.** A local solution `α` on `[τ − T, τ + T]` and a solution `y` on `[τ, ∞)` with
`α τ = y τ` combine into a solution on `[τ − T, ∞)`. -/
theorem IsSolFrom.glue {r τ T : ℝ} {α y : ℝ → Fin 4 → ℝ} (hT : 0 < T)
    (hα : ∀ t ∈ Icc (τ - T) (τ + T), HasDerivWithinAt α (field r (α t)) (Icc (τ - T) (τ + T)) t)
    (hy : IsSolFrom r y τ) (heq : α τ = y τ) :
    IsSolFrom r (fun t => if t < τ then α t else y t) (τ - T) := by
  set w : ℝ → Fin 4 → ℝ := fun t => if t < τ then α t else y t with hw
  have hwα : ∀ t ∈ Icc (τ - T) τ, w t = α t := by
    intro t ht
    rcases ht.2.lt_or_eq with h | h
    · simp [hw, h]
    · simp [hw, h, heq]
  have hwy : IsSolFrom r w τ := hy.congr fun t ht => by simp [hw, not_lt.2 (mem_Ici.1 ht)]
  have hαc : ContinuousOn α (Icc (τ - T) (τ + T)) := fun t ht => (hα t ht).continuousWithinAt
  constructor
  · have h1 : ContinuousOn w (Icc (τ - T) τ) :=
      (hαc.mono (Icc_subset_Icc le_rfl (by linarith))).congr hwα
    have h2 : ContinuousOn w (Ici τ) := hwy.cont
    have := h1.union_of_isClosed h2 isClosed_Icc isClosed_Ici
    refine this.mono fun t ht => ?_
    rcases le_or_gt t τ with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (mem_Ici.2 h.le)
  · intro t ht
    rcases lt_or_ge t τ with h | h
    · have hd := (hα t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨ht, by linarith⟩ : Icc (τ - T) (τ + T) ∈ 𝓝[≥] t)
      rw [show w t = α t from hwα t ⟨ht, h.le⟩]
      refine hd.congr_of_eventuallyEq ?_ (hwα t ⟨ht, h.le⟩)
      filter_upwards [Ico_mem_nhdsGE h] with u hu using hwα u ⟨by linarith [hu.1], hu.2.le⟩
    · exact hwy.deriv t h

/-! ### Monotonicity from right derivatives -/

theorem monotoneOn_of_rderiv_nonneg {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hpos : ∀ t, a ≤ t → 0 ≤ f' t) :
    MonotoneOn f (Ici a) := by
  intro s hs t ht hst
  have := ge_of_rderiv_ge (c := 0) hst (hc.mono fun u hu => mem_Ici.2 (le_trans hs hu.1))
    (fun u hu => hd u (le_trans hs hu.1)) (fun u hu => hpos u (le_trans hs hu.1))
  linarith

theorem strictMonoOn_of_rderiv_pos {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hpos : ∀ t, a ≤ t → 0 < f' t) :
    StrictMonoOn f (Ici a) := by
  have hm := monotoneOn_of_rderiv_nonneg hc hd fun t ht => (hpos t ht).le
  intro s hs t ht hst
  obtain ⟨u, hu, hsu⟩ := ((eventually_lt_of_rderiv_pos (hd s hs) (hpos s hs)).and
    (Ioo_mem_nhdsGT hst)).exists
  exact hu.trans_le (hm (mem_Ici.2 (le_trans (mem_Ici.1 hs) hsu.1.le)) ht hsu.2.le)

/-- If `f` is right-continuous at `s` and `c ≤ f` on `(s, b)`, then `c ≤ f s`. -/
theorem ge_of_right {f : ℝ → ℝ} {s c b : ℝ} (hsb : s < b) (hf : ContinuousWithinAt f (Ioi s) s)
    (h : ∀ t ∈ Ioo s b, c ≤ f t) : c ≤ f s :=
  ge_of_tendsto hf.tendsto (eventually_nhdsWithin_iff.2 (by
    filter_upwards [Iio_mem_nhds hsb] with t htb hts using h t ⟨hts, htb⟩))

/-- If `f` is right-continuous at `s` and `f ≤ c` on `(s, b)`, then `f s ≤ c`. -/
theorem le_of_right {f : ℝ → ℝ} {s c b : ℝ} (hsb : s < b) (hf : ContinuousWithinAt f (Ioi s) s)
    (h : ∀ t ∈ Ioo s b, f t ≤ c) : f s ≤ c :=
  le_of_tendsto hf.tendsto (eventually_nhdsWithin_iff.2 (by
    filter_upwards [Iio_mem_nhds hsb] with t htb hts using h t ⟨hts, htb⟩))

/-! ### Backward continuations of the lower branch -/

/-- `y` continues the branch `γ` backwards to the time `s₀ ≤ 0`: it solves the system on
`[s₀, ∞)`, equals `γ` on `[0, ∞)`, and satisfies the constraints of Problem `prob:ODE1pe` with
`ṗ > 0` on `[s₀, ∞)`. -/
structure IsBranchExt (r : ℝ) (γ y : ℝ → Fin 4 → ℝ) (s₀ : ℝ) : Prop where
  le : s₀ ≤ 0
  sol : IsSolFrom r y s₀
  eq : ∀ t, 0 ≤ t → y t = γ t
  adm : ∀ t, s₀ ≤ t → Admissible (y t)
  pdot : ∀ t, s₀ ≤ t → 0 < field r (y t) 3

/-- `D = e^{0,B} − p e^{1,B}`, so that `ṗ = (1 − p) D`. -/
def Dfun (y : Fin 4 → ℝ) : ℝ := y 2 - y 3 * y 1

theorem field_three_eq (r : ℝ) (y : Fin 4 → ℝ) : field r y 3 = (1 - y 3) * Dfun y := rfl

theorem Dfun_pos {r : ℝ} {y : Fin 4 → ℝ} (h : Admissible y) (hp : 0 < field r y 3) :
    0 < Dfun y := by
  rw [field_three_eq] at hp
  exact pos_of_mul_pos_right hp (by linarith [h.p_lt])

namespace IsBranchExt

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

theorem self (hB : IsAsymStableBranch r 1 xs γ) : IsBranchExt r γ γ 0 :=
  ⟨le_rfl, hB.sol, fun _ _ => rfl, hB.adm, fun t ht => by simpa using hB.pdot t ht⟩

theorem restrict (h : IsBranchExt r γ y s₀) {s : ℝ} (hs : s₀ ≤ s) (hs0 : s ≤ 0) :
    IsBranchExt r γ y s :=
  ⟨hs0, h.sol.mono hs, h.eq, fun t ht => h.adm t (hs.trans ht),
    fun t ht => h.pdot t (hs.trans ht)⟩

theorem tendsto (hB : IsAsymStableBranch r 1 xs γ) (h : IsBranchExt r γ y s₀) :
    Tendsto y atTop (𝓝 xs) :=
  hB.tendsto.congr' (eventually_atTop.2 ⟨0, fun t ht => (h.eq t ht).symm⟩)

/-- **Lemma SE.4 `lem:e1ABinc` on a backward continuation:** `ė^{1,A}, ė^{1,B} > 0` on
`[s₀, ∞)`. -/
theorem e1_pos (hr : 0 < r) (hB : IsAsymStableBranch r 1 xs γ) (h : IsBranchExt r γ y s₀) :
    ∀ t, s₀ ≤ t → 0 < field r (y t) 0 ∧ 0 < field r (y t) 1 := by
  have hev : ∀ᶠ t in atTop, 0 < 1 * field r (y t) 0 ∧ 0 < 1 * field r (y t) 1 := by
    filter_upwards [hB.ev_pos hr, eventually_ge_atTop 0] with t h1 h2
    rw [h.eq t h2]; exact h1
  have := lem_e1ABinc (σ := 1) h.sol (fun t ht => ⟨(h.adm t ht).e1A_lt, (h.adm t ht).e1B_pos,
    (h.adm t ht).e1B_lt, (h.adm t ht).p_nonneg⟩) (fun t ht => by simpa using h.pdot t ht) hev
  intro t ht
  simpa using this t ht

theorem p_mono (h : IsBranchExt r γ y s₀) : StrictMonoOn (fun t => y t 3) (Ici s₀) :=
  strictMonoOn_of_rderiv_pos (h.sol.coord_cont 3) (fun _ ht => h.sol.coord 3 ht) h.pdot

/-- `E^{1,A} ≤ e^{1,A}_*` and `E^{1,B} ≤ e^{1,B}_*` along a backward continuation. -/
theorem e1_le (hr : 0 < r) (hB : IsAsymStableBranch r 1 xs γ) (h : IsBranchExt r γ y s₀) :
    ∀ t, s₀ ≤ t → y t 0 ≤ xs 0 ∧ y t 1 ≤ xs 1 := by
  have hpos := h.e1_pos hr hB
  have hlim := tendsto_pi_nhds.1 (h.tendsto hB)
  intro t ht
  exact ⟨MonotoneOn.le_of_tendsto' (monotoneOn_of_rderiv_nonneg (h.sol.coord_cont 0)
      (fun u hu => h.sol.coord 0 hu) fun u hu => (hpos u hu).1.le) (hlim 0) ht,
    MonotoneOn.le_of_tendsto' (monotoneOn_of_rderiv_nonneg (h.sol.coord_cont 1)
      (fun u hu => h.sol.coord 1 hu) fun u hu => (hpos u hu).2.le) (hlim 1) ht⟩

/-- **Lemma SE.3 (i) `lem:EAB` on a backward continuation:** `φ^{1,B}(p) ≤ E^{1,B}(p)`. -/
theorem phiB_le (hr : 0 < r) (h : IsBranchExt r γ y s₀) :
    ∀ t, s₀ ≤ t → phiB r (y t 3) ≤ y t 1 := by
  intro t ht
  have hm := h.p_mono
  have := lem_EAB_i hr (t₀ := t) (p := fun u => y u 3) (h.adm t ht).p_nonneg (h.adm t ht).p_lt.le
    ((h.sol.coord_cont 0).mono (Ici_subset_Ici.2 ht))
    ((h.sol.coord_cont 1).mono (Ici_subset_Ici.2 ht))
    (fun u hu => h.sol.chi_A (ht.trans hu)) (fun u hu => h.sol.chi_B (ht.trans hu))
    (fun u hu => ⟨(h.adm u (ht.trans hu)).e1A_pos.le, (h.adm u (ht.trans hu)).e1A_lt⟩)
    (fun u hu => ⟨(h.adm u (ht.trans hu)).e1B_pos.le, (h.adm u (ht.trans hu)).e1B_lt⟩)
    (fun u hu => hm.monotoneOn (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu)
  exact (this t le_rfl).2

end IsBranchExt

namespace IsAsymStableBranch

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}

/-- The lower branch starts strictly below the critical belief. -/
theorem p0_lt (hB : IsAsymStableBranch r 1 xs γ) : γ 0 3 < xs 3 := by
  have h := IsBranchExt.self hB
  obtain ⟨u, hu, hu0⟩ := ((eventually_lt_of_rderiv_pos (h.sol.coord 3 le_rfl)
    (h.pdot 0 le_rfl)).and self_mem_nhdsWithin).exists
  have hle := MonotoneOn.le_of_tendsto' h.p_mono.monotoneOn
    ((tendsto_pi_nhds.1 hB.tendsto) 3) (le_of_lt hu0)
  exact hu.trans_le hle

/-- The constants of the uniform bound: `δ = p^B_* − p_γ(0)`, `ε` of Lemma `lem:e0Bdec`, and
`m = min(D_γ(0), ε)`. -/
def mConst (r : ℝ) (xs : Fin 4 → ℝ) (γ : ℝ → Fin 4 → ℝ) : ℝ :=
  min (Dfun (γ 0)) (epsE6 r (xs 3) (xs 3 - γ 0 3))

theorem mConst_pos (hr : 0 < r) (hB : IsAsymStableBranch r 1 xs γ) : 0 < mConst r xs γ := by
  have hc := (hB.isCrit hr)
  refine lt_min (Dfun_pos (hB.adm 0 le_rfl) (by simpa using hB.pdot 0 le_rfl)) ?_
  have hδ : 0 < xs 3 - γ 0 3 := by linarith [hB.p0_lt]
  have := (phiB_zero hr).2
  have : 0 < 1 - xs 3 ^ 2 := by nlinarith [hc.p_pos, hc.p_lt]
  unfold epsE6
  have := hc.p_pos
  positivity

end IsAsymStableBranch

namespace IsBranchExt

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

/-- **Uniform bound from Lemma SE.5 `lem:e0Bdec`.** Along a backward continuation,
`e^{0,B} − p e^{1,B} ≥ m > 0` on `[s₀, 0]`. Whenever `D = e^{0,B} − p e^{1,B}` is below `ε`, SE.5
gives `ė^{0,B} < 0` and hence `Ḋ = ė^{0,B} − ṗ e^{1,B} − p ė^{1,B} < 0`; so `D` cannot have come up
to `D(0)` from a smaller value. This is the quantitative form of the argument of Lemma
SE.6 `lem:constraints1p` and replaces the paper's `p_L` limit argument. -/
theorem D_ge (hr : 0 < r) (hB : IsAsymStableBranch r 1 xs γ) (h : IsBranchExt r γ y s₀) :
    ∀ t ∈ Icc s₀ 0, IsAsymStableBranch.mConst r xs γ ≤ Dfun (y t) := by
  have hc := (hB.isCrit hr)
  set m := IsAsymStableBranch.mConst r xs γ
  set δ := xs 3 - γ 0 3
  have hδ : 0 < δ := by simp only [δ]; linarith [hB.p0_lt]
  have hy0 : y 0 = γ 0 := h.eq 0 le_rfl
  have hDcont : ContinuousOn (fun t => Dfun (y t)) (Ici s₀) :=
    (h.sol.coord_cont 2).sub ((h.sol.coord_cont 3).mul (h.sol.coord_cont 1))
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have hm0 : m ≤ Dfun (y 0) := by rw [hy0]; exact min_le_left _ _
  obtain ⟨τ, hτ, hDτ, hgt⟩ := last_upcrossing ht₁.2
    (hDcont.mono fun u hu => mem_Ici.2 (ht₁.1.trans hu.1)) le_rfl (hlt.trans_le hm0)
  have hτ0 : s₀ ≤ τ := ht₁.1.trans hτ.1
  -- right derivative of `D` at `τ`
  have hd : HasDerivWithinAt (fun t => Dfun (y t))
      (field r (y τ) 2 - (field r (y τ) 3 * y τ 1 + y τ 3 * field r (y τ) 1)) (Ici τ) τ :=
    (h.sol.coord 2 hτ0).sub ((h.sol.coord 3 hτ0).mul (h.sol.coord 1 hτ0))
  have hnn := rderiv_nonneg hd (by
    filter_upwards [Ioc_mem_nhdsGT hτ.2] with u hu
    rw [hDτ]; exact (hgt u hu).le)
  -- Lemma SE.5 `lem:e0Bdec` at `y τ`
  have ha := h.adm τ hτ0
  have hp_le : y τ 3 ≤ xs 3 - δ := by
    have := h.p_mono.monotoneOn (mem_Ici.2 hτ0) (mem_Ici.2 h.le) hτ.2.le
    simp only [δ, sub_sub_cancel]; rw [← hy0]; exact this
  have hDpos := Dfun_pos ha (h.pdot τ hτ0)
  have hε : |y τ 2 - y τ 3 * y τ 1| ≤ epsE6 r (xs 3) δ := by
    rw [show y τ 2 - y τ 3 * y τ 1 = Dfun (y τ) from rfl, abs_of_pos hDpos]
    have : Dfun (y τ) < m := by rw [hDτ]; exact hlt
    exact this.le.trans (min_le_right _ _)
  have h6 := lem_e0Bdec_core hr hc hδ ha.p_nonneg hp_le ha.e1A_pos.le
    (h.e1_le hr hB τ hτ0).1 (h.phiB_le hr τ hτ0) ha.e1B_lt ha.e0B_pos.le
    (by linarith [ha.e0B_lt, ha.e1B_pos]) hε
  have hF := h.e1_pos hr hB τ hτ0
  have hpd := h.pdot τ hτ0
  have : field r (y τ) 2 - (field r (y τ) 3 * y τ 1 + y τ 3 * field r (y τ) 1) < 0 := by
    simp only [field_two, F0B]
    have := mul_pos hpd ha.e1B_pos
    have := mul_nonneg ha.p_nonneg hF.2.le
    linarith
  linarith

end IsBranchExt

namespace IsBranchExt

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

/-- **One step of backward continuation.** A continuation to `s₀` with `p(s₀) > 0` continues to some
`s' < s₀`: Picard–Lindelöf at `y s₀` (`uniform_local_solution`), and the constraints with `ṗ > 0`
are open conditions. -/
theorem extend (h : IsBranchExt r γ y s₀) (hp : 0 < y s₀ 3) :
    ∃ s' < s₀, ∃ y', IsBranchExt r γ y' s' := by
  obtain ⟨T, hT, hloc⟩ := uniform_local_solution r
  obtain ⟨α, hα0, hα⟩ := hloc s₀ (y s₀) (h.adm s₀ le_rfl).mem_closedBall
  set w : ℝ → Fin 4 → ℝ := fun t => if t < s₀ then α t else y t with hw_def
  have hw : IsSolFrom r w (s₀ - T) := IsSolFrom.glue hT hα h.sol hα0
  have hwy : ∀ t, s₀ ≤ t → w t = y t := fun t ht => by simp [hw_def, not_lt.2 ht]
  have hwc : ContinuousAt w s₀ := (hw.hasDerivAt (by linarith)).continuousAt
  have hci : ∀ i : Fin 4, ContinuousAt (fun t => w t i) s₀ := fun i =>
    (continuous_apply i).continuousAt.comp hwc
  have hcf : ContinuousAt (fun t => field r (w t) 3) s₀ :=
    ((continuous_apply 3).comp (continuous_field r)).continuousAt.comp hwc
  have ha := h.adm s₀ le_rfl
  have hws : w s₀ = y s₀ := hwy s₀ le_rfl
  have hev : ∀ᶠ t in 𝓝 s₀, Admissible (w t) ∧ 0 < field r (w t) 3 := by
    have e1 := continuousAt_const.eventually_lt (hci 0) (show (0:ℝ) < w s₀ 0 by
      rw [hws]; exact ha.e1A_pos)
    have e2 := (hci 0).eventually_lt continuousAt_const (show w s₀ 0 < 1 by
      rw [hws]; exact ha.e1A_lt)
    have e3 := continuousAt_const.eventually_lt (hci 1) (show (0:ℝ) < w s₀ 1 by
      rw [hws]; exact ha.e1B_pos)
    have e4 := (hci 1).eventually_lt continuousAt_const (show w s₀ 1 < 1 by
      rw [hws]; exact ha.e1B_lt)
    have e5 := continuousAt_const.eventually_lt (hci 2) (show (0:ℝ) < w s₀ 2 by
      rw [hws]; exact ha.e0B_pos)
    have e6 := (hci 2).eventually_lt (continuousAt_const.sub (hci 1))
      (show w s₀ 2 < 1 - w s₀ 1 by rw [hws]; exact ha.e0B_lt)
    have e7 := continuousAt_const.eventually_lt (hci 3) (show (0:ℝ) < w s₀ 3 by rw [hws]; exact hp)
    have e8 := (hci 3).eventually_lt continuousAt_const (show w s₀ 3 < 1 by
      rw [hws]; exact ha.p_lt)
    have e9 := continuousAt_const.eventually_lt hcf (show (0:ℝ) < field r (w s₀) 3 by
      rw [hws]; exact h.pdot s₀ le_rfl)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7.le, h8⟩, h9⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set s' := max (s₀ - η / 2) (s₀ - T / 2)
  have hs' : s' < s₀ := max_lt (by linarith) (by linarith)
  refine ⟨s', hs', w, hs'.le.trans h.le, hw.mono (le_max_of_le_right (by linarith)),
    fun t ht => by rw [hwy t (h.le.trans ht)]; exact h.eq t ht, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t s₀ with h' | h'
    · refine (hball ?_).1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (s₀ - η / 2) (s₀ - T / 2)]
    · rw [hwy t h']; exact h.adm t h'
  · rcases lt_or_ge t s₀ with h' | h'
    · refine (hball ?_).2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (s₀ - η / 2) (s₀ - T / 2)]
    · rw [hwy t h']; exact h.pdot t h'

/-- The belief moves at a uniform positive rate on the part `[s₀, 0]` of a continuation. -/
theorem pdot_ge (hr : 0 < r) (hB : IsAsymStableBranch r 1 xs γ) (h : IsBranchExt r γ y s₀) :
    ∀ t ∈ Icc s₀ 0, (1 - γ 0 3) * IsAsymStableBranch.mConst r xs γ ≤ field r (y t) 3 := by
  intro t ht
  rw [field_three_eq]
  have hp : y t 3 ≤ γ 0 3 := by
    have := h.p_mono.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 h.le) ht.2
    rwa [h.eq 0 le_rfl] at this
  have hD := h.D_ge hr hB t ht
  have hγ1 := (hB.adm 0 le_rfl).p_lt
  exact mul_le_mul (by linarith) hD (hB.mConst_pos hr).le (by linarith)

end IsBranchExt

/-- **Backward continuation reaches every belief** (the global part of the proof of Prop. 4; the
paper's "`p_L = 0`"). For every `p̂ ≥ 0` the lower branch continues backwards, inside the constraint
set and with `ṗ > 0`, to a time where `p ≤ p̂`.

Proof: let `s_*` be the infimum of the times to which the branch continues while `p > p̂`. The
belief moves at the uniform rate `(1 − p_γ(0)) m > 0` (`pdot_ge`, from Lemma SE.5), so `s_* > −∞`.
The continuations to times `> s_*` agree (uniqueness) and extend past `s_*` by a uniform
Picard–Lindelöf step; at `s_*` the constraints and `ṗ > 0` persist (the vector field points
outwards on the boundary, Lemma SE.4 and the bound `D ≥ m`), so the branch continues to `s_*` and,
by `extend`, beyond it — a contradiction. -/
theorem exists_ext_reaching {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r 1 xs γ) {ph : ℝ} (hph : 0 ≤ ph) :
    ∃ s₀ y, IsBranchExt r γ y s₀ ∧ y s₀ 3 ≤ ph := by
  by_contra H
  push Not at H
  set A : Set ℝ := {s | ∃ y, IsBranchExt r γ y s} with hA_def
  have h0A : (0 : ℝ) ∈ A := ⟨γ, IsBranchExt.self hB⟩
  have hne : A.Nonempty := ⟨0, h0A⟩
  set m := IsAsymStableBranch.mConst r xs γ
  have hm := hB.mConst_pos hr
  have hγ1 := (hB.adm 0 le_rfl).p_lt
  set κ := (1 - γ 0 3) * m
  have hκ : 0 < κ := mul_pos (by linarith) hm
  have hbdd : BddBelow A := by
    refine ⟨-(γ 0 3 - ph) / κ, fun s ⟨y, hy⟩ => ?_⟩
    have key := ge_of_rderiv_ge (f := fun t => y t 3) (c := κ) hy.le
      ((hy.sol.coord_cont 3).mono Icc_subset_Ici_self) (fun t ht => hy.sol.coord 3 ht.1)
      (fun t ht => hy.pdot_ge hr hB t ⟨ht.1, ht.2.le⟩)
    have h1 := H s y hy
    simp only [hy.eq 0 le_rfl] at key
    rw [div_le_iff₀ hκ]
    nlinarith
  set sI := sInf A
  have hsI_le : ∀ s ∈ A, sI ≤ s := fun s hs => csInf_le hbdd hs
  have hsI0 : sI ≤ 0 := hsI_le 0 h0A
  have hmem : sI ∈ A := by
    rcases eq_or_lt_of_le hsI0 with h | h
    · rw [h]; exact h0A
    obtain ⟨T, hT, hloc⟩ := uniform_local_solution r
    obtain ⟨s₁, ⟨y₁, hy₁⟩, hs₁⟩ := exists_lt_of_csInf_lt hne (show sI < sI + T / 2 by linarith)
    obtain ⟨α, hα0, hα⟩ := hloc s₁ (y₁ s₁) (hy₁.adm s₁ le_rfl).mem_closedBall
    set w : ℝ → Fin 4 → ℝ := fun t => if t < s₁ then α t else y₁ t with hw_def
    have hw : IsSolFrom r w (s₁ - T) := IsSolFrom.glue hT hα hy₁.sol hα0
    have hwT : s₁ - T < sI := by linarith
    have hwγ : ∀ t, 0 ≤ t → w t = γ t := fun t ht => by
      simp only [hw_def, not_lt.2 (hy₁.le.trans ht), ite_false]; exact hy₁.eq t ht
    have hext : ∀ t, sI < t → t ≤ 0 → IsBranchExt r γ w t := by
      intro t ht ht0
      obtain ⟨s₂, ⟨y₂, hy₂⟩, hs₂⟩ := exists_lt_of_csInf_lt hne ht
      have hb0 : max (s₁ - T) s₂ ≤ 0 := max_le (by linarith [hy₁.le]) hy₂.le
      have heq := hw.eqOn_max hy₂.sol hb0 (by rw [hwγ 0 le_rfl, hy₂.eq 0 le_rfl])
      have htb : max (s₁ - T) s₂ ≤ t := max_le (by linarith) hs₂.le
      refine ⟨ht0, hw.mono (by linarith), hwγ, fun u hu => ?_, fun u hu => ?_⟩
      · rw [heq (mem_Ici.2 (htb.trans hu))]; exact hy₂.adm u (hs₂.le.trans hu)
      · rw [heq (mem_Ici.2 (htb.trans hu))]; exact hy₂.pdot u (hs₂.le.trans hu)
    -- closure at `sI`
    have hwc : ContinuousAt w sI := (hw.hasDerivAt hwT).continuousAt
    have hci : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g →
        ContinuousWithinAt (fun t => g (w t)) (Ioi sI) sI :=
      fun g hg => (hg.continuousAt.comp hwc).continuousWithinAt
    have hfacts : ∀ t ∈ Ioo sI 0, Admissible (w t) ∧ 0 < field r (w t) 0 ∧
        0 < field r (w t) 1 ∧ w t 0 ≤ xs 0 ∧ w t 1 ≤ xs 1 ∧ m ≤ Dfun (w t) ∧
        w t 3 ≤ γ 0 3 ∧ ph < w t 3 := by
      intro t ht
      have he := hext t ht.1 ht.2.le
      have hp := he.p_mono.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 he.le) ht.2.le
      rw [hwγ 0 le_rfl] at hp
      exact ⟨he.adm t le_rfl, (he.e1_pos hr hB t le_rfl).1, (he.e1_pos hr hB t le_rfl).2,
        (he.e1_le hr hB t le_rfl).1, (he.e1_le hr hB t le_rfl).2,
        he.D_ge hr hB t ⟨le_rfl, ht.2.le⟩, hp, H t w he⟩
    have cont_i : ∀ i : Fin 4, Continuous fun z : Fin 4 → ℝ => z i := fun i => continuous_apply i
    have cA0 := ge_of_right h (hci _ (cont_i 0)) fun t ht => (hfacts t ht).1.e1A_pos.le
    have cB0 := ge_of_right h (hci _ (cont_i 1)) fun t ht => (hfacts t ht).1.e1B_pos.le
    have cFA : 0 ≤ field r (w sI) 0 := ge_of_right (f := fun t => field r (w t) 0) h
      (hci _ ((cont_i 0).comp (continuous_field r)))
      fun t ht => (hfacts t ht).2.1.le
    have cFB : 0 ≤ field r (w sI) 1 := ge_of_right (f := fun t => field r (w t) 1) h
      (hci _ ((cont_i 1).comp (continuous_field r)))
      fun t ht => (hfacts t ht).2.2.1.le
    have cAle := le_of_right h (hci _ (cont_i 0)) fun t ht => (hfacts t ht).2.2.2.1
    have cBle := le_of_right h (hci _ (cont_i 1)) fun t ht => (hfacts t ht).2.2.2.2.1
    have cD := ge_of_right h (hci Dfun ((cont_i 2).sub ((cont_i 3).mul (cont_i 1))))
      fun t ht => (hfacts t ht).2.2.2.2.2.1
    have cp1 := le_of_right h (hci _ (cont_i 3)) fun t ht => (hfacts t ht).2.2.2.2.2.2.1
    have cp0 := ge_of_right h (hci _ (cont_i 3)) fun t ht => (hfacts t ht).2.2.2.2.2.2.2.le
    have cS : w sI 2 + w sI 1 ≤ 1 := le_of_right (f := fun t => w t 2 + w t 1) h
      (hci _ ((cont_i 2).add (cont_i 1)))
      fun t ht => (show w t 2 + w t 1 ≤ 1 by linarith [(hfacts t ht).1.e0B_lt])
    have hcr := (hB.isCrit hr)
    have hpI : 0 ≤ w sI 3 := hph.trans cp0
    have hA1 : w sI 0 < 1 := cAle.trans_lt hcr.e1A_lt
    have hB1 : w sI 1 < 1 := cBle.trans_lt hcr.e1B_lt
    have hApos : 0 < w sI 0 := by
      rcases cA0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        simp only [field_zero, F1A, ← h'] at cFA
        nlinarith [mul_nonneg hpI cB0]
    have hBpos : 0 < w sI 1 := by
      rcases cB0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        simp only [field_one, F1B, ← h'] at cFB
        nlinarith
    have hCpos : 0 < w sI 2 := by
      have : Dfun (w sI) = w sI 2 - w sI 3 * w sI 1 := rfl
      nlinarith [mul_nonneg hpI hBpos.le]
    have hS : w sI 2 < 1 - w sI 1 := by
      rcases cS.lt_or_eq with h' | h'
      · linarith
      · exfalso
        have hsgn := (lem_constraints1p_signs (r := r) (e1A := w sI 0) (e1B := w sI 1)
          (e0B := w sI 2) (p := w sI 3)).2.2.2 h' hB1.ne
        have hd : HasDerivWithinAt (fun t => w t 2 + w t 1)
            (field r (w sI) 2 + field r (w sI) 1) (Ici sI) sI :=
          (hw.coord 2 hwT.le).add (hw.coord 1 hwT.le)
        have := rderiv_nonpos hd (by
          filter_upwards [Ioo_mem_nhdsGT h] with t ht
          rw [h']; linarith [(hfacts t ht).1.e0B_lt])
        simp only [field_one, field_two] at this
        linarith
    have hadm : Admissible (w sI) :=
      ⟨hApos, hA1, hBpos, hB1, hCpos, hS, hpI, cp1.trans_lt hγ1⟩
    have hpd : 0 < field r (w sI) 3 := by
      rw [field_three_eq]
      exact mul_pos (by linarith [cp1]) (hm.trans_le cD)
    refine ⟨w, hsI0, hw.mono hwT.le, hwγ, fun u hu => ?_, fun u hu => ?_⟩
    · rcases hu.lt_or_eq with h' | h'
      · exact (hext (min u 0) (lt_min h' h) (min_le_right _ _)).adm u (min_le_left _ _)
      · rw [← h']; exact hadm
    · rcases hu.lt_or_eq with h' | h'
      · exact (hext (min u 0) (lt_min h' h) (min_le_right _ _)).pdot u (min_le_left _ _)
      · rw [← h']; exact hpd
  obtain ⟨w, hw⟩ := hmem
  have hp := H sI w hw
  obtain ⟨s', hs', y', hy'⟩ := hw.extend (by linarith)
  have := hsI_le s' ⟨y', hy'⟩
  linarith

/-! ### Propositions 4 `prop:uniqeq1p` and 5 `prop:1peff` -/

/-- Markov strategies exist as soon as the belief is injective in time. -/
theorem markov_of_injOn {x : ℝ → Fin 4 → ℝ} (hinj : InjOn (fun t => x t 3) (Ici 0)) :
    ∃ E1A E1B E0B : ℝ → ℝ, ∀ t, 0 ≤ t →
      x t 0 = E1A (x t 3) ∧ x t 1 = E1B (x t 3) ∧ x t 2 = E0B (x t 3) := by
  set g := Function.invFunOn (fun t => x t 3) (Ici 0)
  refine ⟨fun v => x (g v) 0, fun v => x (g v) 1, fun v => x (g v) 2, fun t ht => ?_⟩
  have hg : g (x t 3) = t := hinj.leftInvOn_invFunOn (mem_Ici.2 ht)
  simp only [hg, and_self]

/-- A continuation, started at any time `σ ≥ s₀`, solves Problem S1 `prob:ODE1pe`. -/
theorem IsBranchExt.problemSol {r : ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}
    (h : IsBranchExt r γ y s₀) {σ : ℝ} (hσ : s₀ ≤ σ) :
    IsProblemSol r (y σ 3) (fun t => y (t + σ)) := by
  have hmono := h.p_mono
  refine ⟨(h.sol.shift σ).mono (by linarith), by simp, fun t ht => h.adm (t + σ) (by linarith),
    markov_of_injOn fun t ht u hu htu => ?_⟩
  have := hmono.injOn (mem_Ici.2 (by linarith [mem_Ici.1 ht] : s₀ ≤ t + σ))
    (mem_Ici.2 (by linarith [mem_Ici.1 hu] : s₀ ≤ u + σ)) htu
  linarith

/-- The equilibrium path of Prop. 4: a continuation `y` of the branch to `s₀` and a time `σ ≥ s₀`
with `p(σ) = p̂` (and `p(s₀) ≤ p̂`). -/
theorem exists_branch_time {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r 1 xs γ) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < xs 3) :
    ∃ s₀ y σ, IsBranchExt r γ y s₀ ∧ s₀ ≤ σ ∧ y σ 3 = ph ∧ y s₀ 3 ≤ ph := by
  obtain ⟨s₀, y, hy, hys⟩ := exists_ext_reaching hr hB hph0
  have hlim := (tendsto_pi_nhds.1 (hy.tendsto hB)) 3
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds hph))
  set T' := max T s₀
  have hIVT := intermediate_value_Icc (le_max_right T s₀ : s₀ ≤ T')
    ((hy.sol.coord_cont 3).mono Icc_subset_Ici_self)
  obtain ⟨σ, hσ, hσp⟩ := hIVT ⟨hys, (hT T' (le_max_left _ _)).le⟩
  exact ⟨s₀, y, σ, hy, hσ.1, hσp, hys⟩

/-- **Every solution of Problem `prob:ODE1pe` with `p̂ < p^B_*` is the branch** (the uniqueness
half of Prop. 4). It converges to the critical point with increasing belief (Lemma SE.2
`lem:convSS1p`), so by local uniqueness it meets the branch; uniqueness of solutions and strict
monotonicity of the belief then pin down the time shift. -/
theorem eqOn_branch {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r 1 xs γ) {ph : ℝ} (hph : ph < xs 3) {s₀ σ : ℝ}
    {y : ℝ → Fin 4 → ℝ} (hy : IsBranchExt r γ y s₀) (hσ : s₀ ≤ σ) (hyσ : y σ 3 = ph)
    (hys : y s₀ 3 ≤ ph) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) :
    EqOn x (fun t => y (t + σ)) (Ici 0) := by
  have hcrit := (hB.isCrit hr)
  obtain ⟨hlim, hinc, -⟩ := lem_convSS1p hr hcrit hx
  have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by
    funext i; fin_cases i <;> rfl
  rw [hxs] at hlim
  have hmono := hinc hph
  have hpq : ∀ t, 0 ≤ t → 1 * (x t 3 - xs 3) < 0 := by
    intro t ht
    have h1 := hmono (mem_Ici.2 ht) (mem_Ici.2 (by linarith : (0:ℝ) ≤ t + 1)) (by linarith)
    have h2 := MonotoneOn.le_of_tendsto' hmono.monotoneOn ((tendsto_pi_nhds.1 hlim) 3)
      (by linarith : (0:ℝ) ≤ t + 1)
    simp only at h1 h2
    linarith
  obtain ⟨t₁, ht₁, s, hs, heq⟩ := hB.local_unique x hx.sol hlim hpq
  rw [← hy.eq s hs] at heq
  set c := s - t₁
  have hyc : IsSolFrom r (fun t => y (t + c)) (s₀ - c) := hy.sol.shift c
  have hct : y (t₁ + c) = y s := by simp only [c, add_sub_cancel]
  rcases le_or_gt (s₀ - c) 0 with h | h
  · have hE := hx.sol.eqOn (hyc.mono h) ht₁ (by rw [heq, hct])
    have h0 : y c 3 = ph := by
      have := congrFun (hE (mem_Ici.2 le_rfl)) 3
      simp only [zero_add] at this
      rw [← this, hx.init]
    have hcσ : c = σ := hy.p_mono.injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 hσ)
      (by simp only [h0, hyσ])
    rw [← hcσ]; exact hE
  · exfalso
    have hE' := (hx.sol.mono h.le).eqOn hyc (by linarith [hy.le] : s₀ - c ≤ t₁)
      (by rw [heq, hct])
    have h1 := congrFun (hE' (mem_Ici.2 le_rfl)) 3
    simp only [sub_add_cancel] at h1
    have h2 := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
    simp only [hx.init] at h2
    linarith

/-- **Proposition 4 `prop:uniqeq1p`.** In the asymmetric game (firm `A`'s breakthrough
public, firm `B`'s state private), if the initial belief `p̂ ∈ [0, p^B_*)` is below the critical
belief, the equilibrium — a solution of Problem S1 `prob:ODE1pe` — exists and is unique (on
`[0, ∞)`).

Hypothesis: `AsymStableBranch r 1`, the *local* stable-manifold input (a lower branch of the local
stable manifold, `IsAsymStableBranch`). Everything global is proved: the backward continuation of
the branch to `p̂` (`exists_ext_reaching`, using Lemmas SE.3–SE.6), and uniqueness (Lemma SE.2 with
Mathlib's ODE uniqueness). The identification of equilibria with solutions of Problem
`prob:ODE1pe` is the paper's reduction (values ↔ efforts, `efforts_of_values`). -/
theorem prop_uniqeq1p {r : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r 1) {a b c q : ℝ}
    (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q) :
    (∃ x, IsProblemSol r ph x) ∧
      ∀ x x', IsProblemSol r ph x → IsProblemSol r ph x' → EqOn x x' (Ici 0) := by
  obtain ⟨xs, γ, hB⟩ := hSB
  have hq : xs 3 = q := (IsCrit.unique hr (hB.isCrit hr) hcrit).2.2.2
  rw [← hq] at hph
  obtain ⟨s₀, y, σ, hy, hσ, hyσ, hys⟩ := exists_branch_time hr hB hph0 hph
  refine ⟨⟨_, hyσ ▸ hy.problemSol hσ⟩, fun x x' hx hx' => ?_⟩
  have e1 := eqOn_branch hr hB hph hy hσ hyσ hys hx
  have e2 := eqOn_branch hr hB hph hy hσ hyσ hys hx'
  exact fun t ht => (e1 ht).trans (e2 ht).symm

/-- **Proposition 5 `prop:1peff`.** In the equilibrium of Proposition 4, firm `A`'s effort
`e^{1,A}_t` and firm `B`'s effort after a breakthrough `e^{1,B}_t` are strictly increasing over time
(indeed `ė^{1,A}_t, ė^{1,B}_t > 0` for all `t ≥ 0`). Hypotheses as in `prop_uniqeq1p`; the proof is
Lemma SE.4 `lem:e1ABinc` on the equilibrium path. (The footnote's claims about `e^{0,B}` are
proved in `Prop5Footnote.lean`; without hypotheses: `Unconditional.prop_1peff_footnote_inLean`.) -/
theorem prop_1peff {r : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r 1) {a b c q : ℝ}
    (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol r ph x) :
    (∀ t, 0 ≤ t → 0 < field r (x t) 0 ∧ 0 < field r (x t) 1) ∧
      StrictMonoOn (fun t => x t 0) (Ici 0) ∧ StrictMonoOn (fun t => x t 1) (Ici 0) := by
  obtain ⟨xs, γ, hB⟩ := hSB
  have hq : xs 3 = q := (IsCrit.unique hr (hB.isCrit hr) hcrit).2.2.2
  rw [← hq] at hph
  obtain ⟨s₀, y, σ, hy, hσ, hyσ, hys⟩ := exists_branch_time hr hB hph0 hph
  have hE := eqOn_branch hr hB hph hy hσ hyσ hys hx
  have hpos : ∀ t, 0 ≤ t → 0 < field r (x t) 0 ∧ 0 < field r (x t) 1 := fun t ht => by
    rw [hE (mem_Ici.2 ht)]; exact hy.e1_pos hr hB (t + σ) (by linarith)
  exact ⟨hpos, strictMonoOn_of_rderiv_pos (hx.sol.coord_cont 0) (fun t ht => hx.sol.coord 0 ht)
      (fun t ht => (hpos t ht).1),
    strictMonoOn_of_rderiv_pos (hx.sol.coord_cont 1) (fun t ht => hx.sol.coord 1 ht)
      (fun t ht => (hpos t ht).2)⟩

end

end RevealingRR.Asymmetric
