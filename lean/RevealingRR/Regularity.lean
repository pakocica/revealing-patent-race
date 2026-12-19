import RevealingRR.MainTheorem

/-!
# Regularity of the value functions in the belief (`hRegS`, `hRegA`, `hRegC` of `prop_alleq`)

The three analytic regularity hypotheses of `MainTheorem.prop_alleq` / `prop_alleq_pure` are
proved here from the stable-manifold theorem `hSM`, with exactly the statements used there:

* `hRegS_of_SM`: `E¹_S` has the right derivative `F¹/F^p` (`slopeS`) on `[0, p*_S)`;
* `hRegA_of_SM`: `E^{1,A}_A` has the right derivative `F^{1,A}/F^p` (`slopeA`) on `[0, p*_{BA})`;
* `hRegC_of_SM`: `E^{1,A}_A` is continuous on `[0, p*_S]` (across `p*_{BA}`).

Proof: along the solution of Problem 1 `prob:ODEsyme` (resp. Problem S1 `prob:ODE1pe`) with prior
`0` the belief is strictly increasing with `ṗ > 0` (Propositions 2 `prop:uniqeq` and 4
`prop:uniqeq1p` under `hSM`); by time-shift invariance and uniqueness the
efforts at belief `p_t` are the efforts at time `t`, so `E = e ∘ τ` with `τ = p⁻¹`, and the
one-sided inverse function rule gives `E' = ė/ṗ`. Continuity across `p*_{BA}`: both branches
converge to the critical point (`lem_convSS1p`), the lower branch from the left, the H0 upper
branch (through a prior in `(p*_S, 1)`, belief strictly decreasing) from the right.

The certificate reductions are in `RegularityReductions.lean`.
-/

namespace RevealingRR.Regularity

open Set Filter Topology RevealingRR.MainTheorem

noncomputable section

/-! ## The one-sided inverse function rule -/

/-- One-sided inverse function rule: if `f (g x) = x` near `a` within `s`, `g` maps `𝓝[s] a` to
`𝓝[t] (g a)`, and `f` has derivative `f' ≠ 0` at `g a` within `t`, then `g` has derivative `f'⁻¹`
at `a` within `s`. -/
theorem hasDerivWithinAt_of_local_left_inverse {f g : ℝ → ℝ} {f' a : ℝ} {s t : Set ℝ}
    (hg : Tendsto g (𝓝[s] a) (𝓝[t] (g a))) (hf : HasDerivWithinAt f f' t (g a)) (hf' : f' ≠ 0)
    (ha : a ∈ s) (hfg : ∀ᶠ x in 𝓝[s] a, f (g x) = x) : HasDerivWithinAt g f'⁻¹ s a :=
  HasFDerivWithinAt.of_local_left_inverse
    (f' := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 f' hf')) hg hf ha hfg

end

end RevealingRR.Regularity

/-! ## Functions of the belief along a strictly increasing path -/

namespace RevealingRR.Symmetric.IncPath

open Set Filter Topology RevealingRR.Regularity

variable {p : ℝ → ℝ} {ph ps : ℝ} (hP : IncPath p ph ps)
include hP

/-- The inverse `τ = p⁻¹` is continuous on `[p̂, p_*)` (within; one-sided at `p̂`). -/
theorem tau_tendsto_within {q : ℝ} (hq : q ∈ Ico ph ps) :
    Tendsto (IncPath.tau p) (𝓝[Ico ph ps] q) (𝓝 (IncPath.tau p q)) := by
  have hspec : ∀ y ∈ Ico ph ps, 0 ≤ IncPath.tau p y ∧ p (IncPath.tau p y) = y :=
    fun y hy => hP.tau_spec hy
  obtain ⟨h0, h1⟩ := hspec q hq
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · rcases lt_or_ge a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact ha0.trans_le (hspec y hy).1
    · have hpa : p a < q := by
        rw [← h1]; exact hP.mono (mem_Ici.2 ha0) (mem_Ici.2 h0) ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hpa)]
        with y hy hy'
      by_contra hle
      push Not at hle
      have := hP.mono.monotoneOn (mem_Ici.2 (hspec y hy).1) (mem_Ici.2 ha0) hle
      rw [(hspec y hy).2] at this
      exact absurd (mem_Ioi.1 hy') (not_lt.2 this)
  · have hb0 : 0 ≤ b := h0.trans hb.le
    have hpb : q < p b := by
      rw [← h1]; exact hP.mono (mem_Ici.2 h0) (mem_Ici.2 hb0) hb
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hpb)]
      with y hy hy'
    by_contra hle
    push Not at hle
    have := hP.mono.monotoneOn (mem_Ici.2 hb0) (mem_Ici.2 (hspec y hy).1) hle
    rw [(hspec y hy).2] at this
    exact absurd (mem_Iio.1 hy') (not_lt.2 this)

/-- **Change of variable `dF/dp = ḟ/ṗ`.** If `F (p_t) = f_t` for `t ≥ 0`, `f` and `p` have right
derivatives `df`, `dp` on `[0, ∞)` with `dp ≠ 0`, then `F` has the right derivative
`df(τ q) / dp(τ q)` at every `q ∈ [p̂, p_*)` (two-sided for `q > p̂`). -/
theorem hasDerivWithinAt_comp_tau {f F df dp : ℝ → ℝ}
    (hf : ∀ t, 0 ≤ t → HasDerivWithinAt f (df t) (Ici 0) t)
    (hpd : ∀ t, 0 ≤ t → HasDerivWithinAt p (dp t) (Ici 0) t) (hdp : ∀ t, 0 ≤ t → dp t ≠ 0)
    (hF : ∀ t, 0 ≤ t → F (p t) = f t) {q : ℝ} (hq : q ∈ Ico ph ps) :
    HasDerivWithinAt F (df (IncPath.tau p q) / dp (IncPath.tau p q)) (Ici ph) q := by
  set τ := IncPath.tau p
  have hspec : ∀ y ∈ Ico ph ps, 0 ≤ τ y ∧ p (τ y) = y := fun y hy => hP.tau_spec hy
  have hmaps : MapsTo τ (Ico ph ps) (Ici 0) := fun y hy => (hspec y hy).1
  have hg : Tendsto τ (𝓝[Ico ph ps] q) (𝓝[Ici 0] (τ q)) :=
    tendsto_nhdsWithin_iff.2 ⟨hP.tau_tendsto_within hq, eventually_mem_nhdsWithin.mono hmaps⟩
  have hτ : HasDerivWithinAt τ (dp (τ q))⁻¹ (Ico ph ps) q :=
    hasDerivWithinAt_of_local_left_inverse hg (hpd _ (hspec q hq).1) (hdp _ (hspec q hq).1) hq
      (eventually_mem_nhdsWithin.mono fun y hy => (hspec y hy).2)
  have hc : HasDerivWithinAt (f ∘ τ) (df (τ q) * (dp (τ q))⁻¹) (Ico ph ps) q :=
    (hf _ (hspec q hq).1).comp q hτ hmaps
  have hc' : HasDerivWithinAt F (df (τ q) / dp (τ q)) (Ico ph ps) q := by
    rw [div_eq_mul_inv]
    refine hc.congr_of_mem (fun y hy => ?_) hq
    simp only [Function.comp]
    rw [← hF _ (hspec y hy).1, (hspec y hy).2]
  rw [← Ici_inter_Iio] at hc'
  exact (hasDerivWithinAt_inter (Iio_mem_nhds hq.2)).1 hc'

/-- If `F (p_t) = f_t` and `f` is continuous on `[0, ∞)`, then `F` is continuous on `(p̂, p_*)`. -/
theorem continuousAt_of_comp {f F : ℝ → ℝ} (hf : ContinuousOn f (Ici 0))
    (hF : ∀ t, 0 ≤ t → F (p t) = f t) {q : ℝ} (hq : q ∈ Ioo ph ps) : ContinuousAt F q := by
  have h1 : ContinuousAt (f ∘ IncPath.tau p) q :=
    (hf.continuousAt (Ici_mem_nhds (hP.tau_pos hq))).comp (hP.tau_continuousAt hq)
  refine h1.congr ?_
  filter_upwards [Ioo_mem_nhds hq.1 hq.2] with y hy
  obtain ⟨a, b⟩ := hP.tau_spec ⟨hy.1.le, hy.2⟩
  simp only [Function.comp]
  rw [← hF _ a, b]

/-- If `F (p_t) = f_t` and `f_t → L`, then `F(q) → L` as `q ↑ p_*`. -/
theorem tendsto_left_of_comp {f F : ℝ → ℝ} {L : ℝ} (hf : Tendsto f atTop (𝓝 L))
    (hF : ∀ t, 0 ≤ t → F (p t) = f t) : Tendsto F (𝓝[<] ps) (𝓝 L) := by
  refine (hf.comp hP.tau_tendsto).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hP.ph_lt] with y hy
  obtain ⟨a, b⟩ := hP.tau_spec ⟨hy.1.le, hy.2⟩
  simp only [Function.comp]
  rw [← hF _ a, b]

end RevealingRR.Symmetric.IncPath

namespace RevealingRR.Regularity

open Set Filter Topology RevealingRR.MainTheorem

noncomputable section

/-! ## `hRegS`: the symmetric branch -/

/-- **`hRegS`** (regularity of `E¹_S`, used by `D_shape`): for every `ρ > 0`, `E¹_S` has the right
derivative `slopeS = F¹/F^p` at every `p ∈ [0, p*_S)`. From Proposition 2 `prop:uniqeq`
(`solS_spec`, `solS_unique`) and `ṗ > 0` (`prop_eincdec`) under `hSM`, via `E¹_S = e¹ ∘ τ` along
the path with prior `0`. -/
theorem hRegS_of_SM (hSM : OneDimStableManifoldStatement) :
    ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ), HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p := by
  intro ρ hρ q hq
  obtain ⟨hc, he1, -, -, -, -, hps1⟩ := critS_spec hρ
  have hps0 := pStarS_pos hρ
  set e1 := (solS ρ 0).1
  set e0 := (solS ρ 0).2.1
  set p := (solS ρ 0).2.2
  have hs : Symmetric.Prob1Sol ρ 0 e1 e0 p := solS_spec hSM hρ ⟨le_rfl, hps0⟩
  obtain ⟨-, -, -, -, -, -, hpd⟩ :=
    Symmetric.prop_eincdec hSM hρ hc he1 hps0.le hps1 le_rfl hps0 hs
  have hpdot : ∀ t, 0 ≤ t → 0 < Symmetric.Fp ρ (e1 t) (e0 t) (p t) := fun t ht => (hpd t ht).1
  have hP : Symmetric.IncPath p 0 (pStarS ρ) := hs.incPath hρ hc he1 hps0.le hps1 hpdot
  have hE : ∀ t, 0 ≤ t → E1S ρ (p t) = e1 t ∧ E0S ρ (p t) = e0 t := by
    intro t ht
    have hpt : p t ∈ Ico 0 (pStarS ρ) := ⟨(hs.cons t ht).2.2.2.2.1, hP.lt_lim ht⟩
    obtain ⟨a, b, -⟩ := solS_unique hSM hρ hpt (hs.shift ht) le_rfl
    simp only [zero_add] at a b
    simp only [E1S, E0S, hpt.2.ne, ↓reduceIte]
    exact ⟨a.symm, b.symm⟩
  have hd := hP.hasDerivWithinAt_comp_tau (F := E1S ρ)
    (df := fun t => Symmetric.F1 ρ (e1 t) (e0 t) (p t))
    (dp := fun t => Symmetric.Fp ρ (e1 t) (e0 t) (p t)) hs.d1 hs.dp
    (fun t ht => (hpdot t ht).ne') (fun t ht => (hE t ht).1) hq
  obtain ⟨h0, h1⟩ := hP.tau_spec hq
  generalize Symmetric.IncPath.tau p q = t at hd h0 h1
  subst h1
  refine hd.congr_deriv ?_
  simp only [slopeS, (hE t h0).1, (hE t h0).2]

/-! ## `hRegA`, `hRegC`: the asymmetric branches -/

/-- Time shift of a solution of Problem S1 `prob:ODE1pe`. -/
theorem isProblemSol_shift {r ph : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol r ph x)
    {s : ℝ} (hs : 0 ≤ s) : Asymmetric.IsProblemSol r (x s 3) (fun t => x (t + s)) := by
  obtain ⟨E1, E2, E3, hE⟩ := hx.markov
  exact ⟨(hx.sol.shift s).mono (by linarith), by simp, fun t ht => hx.adm (t + s) (by linarith),
    ⟨E1, E2, E3, fun t ht => hE (t + s) (by linarith)⟩⟩

/-- Right derivatives of the coordinates of a solution on `[0, ∞)`, within `[0, ∞)`. -/
theorem coord_deriv {r : ℝ} {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsSolFrom r x 0) (i : Fin 4)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s i) (Asymmetric.field r (x t) i) (Ici 0) t := by
  rcases ht.eq_or_lt with h | h
  · subst h; exact hx.coord i le_rfl
  · exact (hasDerivAt_pi.1 (hx.hasDerivAt h) i).hasDerivWithinAt

variable {ρ : ℝ}

/-- Along a solution of Problem S1 `prob:ODE1pe` (under `hSM`), the state at time `t` is `xA` at
the belief `p_t`, as long as `p_t ≠ p*_{BA}` (time shift + uniqueness, Proposition 4
`prop:uniqeq1p` / H0). -/
theorem xA_path (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) {ph : ℝ}
    {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol ρ ph x) {t : ℝ} (ht : 0 ≤ t)
    (hne : x t 3 ≠ pStarA ρ) : xA ρ (x t 3) = x t := by
  have hadm := hx.adm t ht
  have hu := solA_unique hSM hρ hadm.p_nonneg hadm.p_lt hne (isProblemSol_shift hx ht)
  have := hu (mem_Ici.2 le_rfl)
  simp only [zero_add] at this
  simp only [xA, hne, ↓reduceIte]
  exact this.symm

/-- `ṗ > 0` along the solution of Problem S1 `prob:ODE1pe` with prior `p̂ < p*_{BA}` (Proposition 4
`prop:uniqeq1p`: it is the lower
branch, `IsBranchExt.pdot`). -/
theorem lower_pdot_pos (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) {ph : ℝ}
    (hph0 : 0 ≤ ph) (hph : ph < pStarA ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : Asymmetric.IsProblemSol ρ ph x) : ∀ t, 0 ≤ t → 0 < Asymmetric.field ρ (x t) 3 := by
  obtain ⟨xs, γ, hB⟩ := (Asymmetric.asymStableBranch_both hSM hρ).1
  have hq : xs 3 = pStarA ρ :=
    (Asymmetric.IsCrit.unique hρ (hB.isCrit hρ) (critA_spec hρ)).2.2.2
  rw [← hq] at hph
  obtain ⟨s₀, y, σ, hy, hσ, hyσ, hys⟩ := Asymmetric.exists_branch_time hρ hB hph0 hph
  have hE := Asymmetric.eqOn_branch hρ hB hph hy hσ hyσ hys hx
  intro t ht
  rw [hE (mem_Ici.2 ht)]
  exact hy.pdot (t + σ) (by linarith)

/-- The lower asymmetric path (prior `0`) is a strictly increasing belief path to `p*_{BA}`. -/
theorem lower_incPath (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) :
    Asymmetric.IsProblemSol ρ 0 (solA ρ 0) ∧
      Symmetric.IncPath (fun t => solA ρ 0 t 3) 0 (pStarA ρ) ∧
      Tendsto (fun t => solA ρ 0 t 0) atTop (𝓝 (critA ρ).1) := by
  have hA := pStarA_pos hρ
  have hx := solA_spec hSM hρ le_rfl zero_lt_one hA.ne
  obtain ⟨hlim, hinc, -⟩ := Asymmetric.lem_convSS1p hρ (critA_spec hρ) hx
  refine ⟨hx, ⟨hx.sol.coord_cont 3, hinc hA, hx.init, ?_⟩, ?_⟩
  · simpa [pStarA] using (tendsto_pi_nhds.1 hlim) 3
  · simpa using (tendsto_pi_nhds.1 hlim) 0

/-- **`hRegA`** (regularity of `E^{1,A}_A` on the lower branch, used by `D_shape` and the hazard
formula): for every `ρ > 0`, `E^{1,A}_A` has the right derivative `slopeA = F^{1,A}/F^p` at every
`p ∈ [0, p*_{BA})`. From Proposition 4 `prop:uniqeq1p` (`solA_spec`, `solA_unique`, `ṗ > 0` on the
lower branch) under `hSM`, via `E^{1,A}_A = e^{1,A} ∘ τ` along the path with prior `0`. -/
theorem hRegA_of_SM (hSM : OneDimStableManifoldStatement) :
    ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ), HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p := by
  intro ρ hρ q hq
  obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
  set x := solA ρ 0
  have hpd := lower_pdot_pos hSM hρ le_rfl (pStarA_pos hρ) hx
  have hE : ∀ t, 0 ≤ t → xA ρ (x t 3) = x t := fun t ht =>
    xA_path hSM hρ hx ht (hP.lt_lim ht).ne
  have hd := hP.hasDerivWithinAt_comp_tau (f := fun s => x s 0) (F := E1A ρ)
    (df := fun t => Asymmetric.field ρ (x t) 0) (dp := fun t => Asymmetric.field ρ (x t) 3)
    (fun t ht => coord_deriv hx.sol 0 ht) (fun t ht => coord_deriv hx.sol 3 ht)
    (fun t ht => (hpd t ht).ne') (fun t ht => by simp only [E1A, hE t ht]) hq
  obtain ⟨h0, h1⟩ := hP.tau_spec hq
  generalize Symmetric.IncPath.tau (fun t => x t 3) q = t at hd h0 h1
  subst h1
  refine hd.congr_deriv ?_
  simp only [slopeA, E1A, E1B, E0B, hE t h0]
  rfl

/-- `F^p > 0` at `(E^{1,A}_A, E^{1,B}_A, E^{0,B}_A, p)` on the lower branch `[0, p*_{BA})`. -/
theorem lower_Fp_pos (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) :
    ∀ q ∈ Ico 0 (pStarA ρ), 0 < Asymmetric.Fp ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q := by
  intro q hq
  obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
  set x := solA ρ 0
  have hpd := lower_pdot_pos hSM hρ le_rfl (pStarA_pos hρ) hx
  obtain ⟨h0, h1⟩ := hP.tau_spec hq
  generalize Symmetric.IncPath.tau (fun t => x t 3) q = t at h0 h1
  subst h1
  simp only [E1A, E1B, E0B, xA_path hSM hρ hx h0 (hP.lt_lim h0).ne]
  exact hpd t h0

/-- Each coordinate of `xA` is continuous on the lower branch `[0, p*_{BA})` (`= x_i ∘ τ`). -/
theorem lower_coord_contOn (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (i : Fin 4) :
    ContinuousOn (fun q => xA ρ q i) (Ico 0 (pStarA ρ)) := by
  intro q hq
  obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
  set x := solA ρ 0
  have hpd := lower_pdot_pos hSM hρ le_rfl (pStarA_pos hρ) hx
  have hd := hP.hasDerivWithinAt_comp_tau (f := fun s => x s i) (F := fun q => xA ρ q i)
    (df := fun t => Asymmetric.field ρ (x t) i) (dp := fun t => Asymmetric.field ρ (x t) 3)
    (fun t ht => coord_deriv hx.sol i ht) (fun t ht => coord_deriv hx.sol 3 ht)
    (fun t ht => (hpd t ht).ne')
    (fun t ht => by simp only [xA_path hSM hρ hx ht (hP.lt_lim ht).ne]) hq
  exact hd.continuousWithinAt.mono Ico_subset_Ici_self

/-- **`hRegB`** (used by `MixSol` / the mixing phase of `prop_alleq`): for every `ρ > 0`,
`E^{1,B}_A`, `E^{0,B}_A` and `slopeA = F^{1,A}/F^p` are continuous on `[0, p*_{BA})`. From
Proposition 4 `prop:uniqeq1p` under `hSM` (coordinates `x_i ∘ τ` along the lower branch,
`F^p > 0` there). -/
theorem hRegB_of_SM (hSM : OneDimStableManifoldStatement) :
    ∀ ρ, 0 < ρ → ContinuousOn (E1B ρ) (Ico 0 (pStarA ρ)) ∧
      ContinuousOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ContinuousOn (slopeA ρ) (Ico 0 (pStarA ρ)) := by
  intro ρ hρ
  have h0 := lower_coord_contOn hSM hρ 0
  have h1 := lower_coord_contOn hSM hρ 1
  have h2 := lower_coord_contOn hSM hρ 2
  refine ⟨h1, h2, ?_⟩
  have hv : ContinuousOn (fun q => (E1A ρ q, E1B ρ q, E0B ρ q, q)) (Ico 0 (pStarA ρ)) :=
    h0.prodMk (h1.prodMk (h2.prodMk continuousOn_id))
  have hF1 : Continuous fun v : ℝ × ℝ × ℝ × ℝ =>
      Asymmetric.F1A ρ v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    unfold Asymmetric.F1A; fun_prop
  have hFp : Continuous fun v : ℝ × ℝ × ℝ × ℝ =>
      Asymmetric.Fp ρ v.1 v.2.1 v.2.2.1 v.2.2.2 := by
    unfold Asymmetric.Fp; fun_prop
  exact (hF1.comp_continuousOn hv).div (hFp.comp_continuousOn hv) fun q hq =>
    (lower_Fp_pos hSM hρ q hq).ne'

/-- **`hRegC`** (continuity of `E^{1,A}_A` on `[0, p*_S]`, used by `D_shape` and `charmix_main`):
on `[0, p*_{BA})` from `hRegA_of_SM`; at `p*_{BA}` both branches converge to the critical point
(`lem_convSS1p`; from the right along the H0 upper branch); on `(p*_{BA}, p*_S]` continuity along
the H0 upper branch through a prior in `(p*_S, 1)`, whose belief is strictly decreasing. -/
theorem hRegC_of_SM (hSM : OneDimStableManifoldStatement) :
    ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ)) := by
  intro ρ hρ
  have hAS := pStarA_lt_pStarS hρ
  have hS1 := pStarS_lt_one hρ
  have hval : E1A ρ (pStarA ρ) = (critA ρ).1 := by simp [E1A, xA]
  -- the lower branch: limit from the left at `p*_{BA}`
  have hleft : Tendsto (E1A ρ) (𝓝[<] pStarA ρ) (𝓝 (critA ρ).1) := by
    obtain ⟨hx, hP, hlim⟩ := lower_incPath hSM hρ
    refine hP.tendsto_left_of_comp hlim fun t ht => ?_
    simp only [E1A, xA_path hSM hρ hx ht (hP.lt_lim ht).ne]
  -- the upper branch through `p̂' = (p*_S + 1)/2 ∈ (p*_S, 1)`
  set ph' := (pStarS ρ + 1) / 2 with hph'_def
  have hph' : pStarS ρ < ph' := by rw [hph'_def]; linarith
  have hph'1 : ph' < 1 := by rw [hph'_def]; linarith
  have hy := solA_spec hSM hρ (by linarith [pStarA_pos hρ]) hph'1 (by linarith : ph' ≠ pStarA ρ)
  set y := solA ρ ph'
  obtain ⟨hlimy, -, hdec⟩ := Asymmetric.lem_convSS1p hρ (critA_spec hρ) hy
  have hdec' : StrictAntiOn (fun t => y t 3) (Ici 0) := hdec (by linarith : pStarA ρ < ph')
  have hPy : Symmetric.IncPath (fun t => -(y t 3)) (-ph') (-pStarA ρ) := by
    refine ⟨(hy.sol.coord_cont 3).neg, fun a ha b hb hab => neg_lt_neg (hdec' ha hb hab),
      ?_, ?_⟩
    · show -(y 0 3) = -ph'
      rw [hy.init]
    · simpa [pStarA] using ((tendsto_pi_nhds.1 hlimy) 3).neg
  have hEy : ∀ t, 0 ≤ t → (fun z => E1A ρ (-z)) (-(y t 3)) = y t 0 := by
    intro t ht
    have hgt : pStarA ρ < y t 3 := by have := hPy.lt_lim ht; linarith
    simp only [neg_neg, E1A, xA_path hSM hρ hy ht hgt.ne']
  have hright : ∀ q ∈ Ioo (pStarA ρ) ph', ContinuousAt (E1A ρ) q := by
    intro q hq
    have h := hPy.continuousAt_of_comp (F := fun z => E1A ρ (-z)) (hy.sol.coord_cont 0) hEy
      (q := -q) ⟨neg_lt_neg hq.2, neg_lt_neg hq.1⟩
    have h2 := h.comp (f := fun z : ℝ => -z) continuous_neg.continuousAt
    simpa [Function.comp_def] using h2
  have hrlim : Tendsto (E1A ρ) (𝓝[>] pStarA ρ) (𝓝 (critA ρ).1) := by
    have h := hPy.tendsto_left_of_comp (F := fun z => E1A ρ (-z)) (f := fun t => y t 0)
      (by simpa using (tendsto_pi_nhds.1 hlimy) 0) hEy
    have hneg : Tendsto (fun z : ℝ => -z) (𝓝[>] pStarA ρ) (𝓝[<] (-pStarA ρ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto _).mono_left nhdsWithin_le_nhds,
        ?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz using mem_Iio.2 (neg_lt_neg (mem_Ioi.1 hz))
    simpa [Function.comp_def] using h.comp hneg
  intro q hq
  rcases lt_trichotomy q (pStarA ρ) with h | h | h
  · exact (hRegA_of_SM hSM ρ hρ q ⟨hq.1, h⟩).continuousWithinAt.mono Icc_subset_Ici_self
  · rw [h]
    refine (continuousAt_iff_continuous_left'_right'.2 ⟨?_, ?_⟩).continuousWithinAt
    · rw [ContinuousWithinAt, hval]; exact hleft
    · rw [ContinuousWithinAt, hval]; exact hrlim
  · exact (hright q ⟨h, hq.2.trans_lt hph'⟩).continuousWithinAt

end

end RevealingRR.Regularity
