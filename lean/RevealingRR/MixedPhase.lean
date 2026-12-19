import RevealingRR.Common

/-!
# Generic tools for the mixing phase (Lemma F.2 `lem:postponeRcor`, Proposition 8 `nprop:alleq` (b))

Model-free lemmas used in `MainTheorem` to identify every equilibrium path of the mixed region
with the backward mixing solution of N7(a), and to build that path in time:

* `eq_zero_of_rderiv_linear`: backward Grönwall with right derivatives (`W' = K W`, `|K| ≤ M`,
  `W b = 0` ⇒ `W = 0` on `[a, b]`);
* `backward_induction`: real induction downwards from `b` (closed from the right, open to the
  left);
* `tau`: the time change `τ(x) = ∫₀ˣ dy / H(y)` for an autonomous scalar ODE `ṗ = H(p)` with `H`
  continuous and positive on `[0, c]`; `tau_comp`: every solution with `p₀ = 0` satisfies
  `τ(p_t) = t` (uniqueness); `tauInv`: the solution (existence).
-/

namespace RevealingRR.MixedPhase

open Set Filter Topology

/-- **Backward Grönwall** (right derivatives): if `W' = K W` on `[a, b)` with `|K| ≤ M` and
`W b = 0`, then `W = 0` on `[a, b]`. -/
theorem eq_zero_of_rderiv_linear {W K : ℝ → ℝ} {a b M : ℝ}
    (hc : ContinuousOn W (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt W (K t * W t) (Ici t) t)
    (hK : ∀ t ∈ Ico a b, |K t| ≤ M) (hb : W b = 0) {t : ℝ} (ht : t ∈ Icc a b) : W t = 0 := by
  set u : ℝ → ℝ := fun s => W s ^ 2 * Real.exp (2 * M * s)
  have hu : ∀ s ∈ Ico t b, HasDerivWithinAt u
      (2 * W s * (K s * W s) * Real.exp (2 * M * s) + W s ^ 2 * (Real.exp (2 * M * s) * (2 * M)))
      (Ici s) s := by
    intro s hs
    have h1 := (hd s ⟨ht.1.trans hs.1, hs.2⟩).fun_pow 2
    have h2 : HasDerivAt (fun s => Real.exp (2 * M * s)) (Real.exp (2 * M * s) * (2 * M)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * M)).exp
    refine (h1.mul h2.hasDerivWithinAt).congr_deriv ?_
    push_cast; ring
  have hcu : ContinuousOn u (Icc t b) :=
    ((hc.mono (Icc_subset_Icc ht.1 le_rfl)).pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hmono := ge_of_rderiv_ge (c := 0) ht.2 hcu hu (fun s hs => by
    have hKs := hK s ⟨ht.1.trans hs.1, hs.2⟩
    have hK' : 0 ≤ K s + M := by linarith [neg_abs_le (K s)]
    have he := Real.exp_pos (2 * M * s)
    have : 0 ≤ 2 * W s ^ 2 * (K s + M) * Real.exp (2 * M * s) := by positivity
    linarith [show 2 * W s * (K s * W s) * Real.exp (2 * M * s) +
      W s ^ 2 * (Real.exp (2 * M * s) * (2 * M)) =
      2 * W s ^ 2 * (K s + M) * Real.exp (2 * M * s) by ring])
  have hub : u b = 0 := by simp [u, hb]
  have hut : u t = 0 := le_antisymm (by linarith) (by positivity)
  have : W t ^ 2 = 0 := by
    rcases mul_eq_zero.1 hut with h | h
    · exact h
    · exact absurd h (Real.exp_pos _).ne'
  exact pow_eq_zero_iff two_ne_zero |>.1 this

/-- A function continuous within `[t, b]` at `t` that is constant on `(t, b]` has that value at
`t`. -/
theorem eq_of_right_lim {f : ℝ → ℝ} {t b c : ℝ} (htb : t < b)
    (hc : ContinuousWithinAt f (Icc t b) t) (h : ∀ x ∈ Ioc t b, f x = c) : f t = c := by
  have h1 : Tendsto f (𝓝[>] t) (𝓝 (f t)) := hc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGT htb)
  have h2 : Tendsto f (𝓝[>] t) (𝓝 c) := tendsto_const_nhds.congr' (by
    filter_upwards [Ioc_mem_nhdsGT htb] with x hx using (h x hx).symm)
  exact tendsto_nhds_unique h1 h2

/-- **Downward real induction.** If `P b`, `P` is closed from the right on `[a, b)`, and every
`t ∈ (a, b]` with `P t` has a left neighbourhood `[t − ε, t]` in `P`, then `P` holds on
`[a, b]`. -/
theorem backward_induction {P : ℝ → Prop} {a b : ℝ} (hab : a ≤ b) (hb : P b)
    (hcl : ∀ t ∈ Ico a b, (∀ x ∈ Ioc t b, P x) → P t)
    (hstep : ∀ t ∈ Ioc a b, P t → ∃ ε > 0, ∀ x ∈ Icc (t - ε) t, P x) :
    ∀ t ∈ Icc a b, P t := by
  set S := {t | t ∈ Icc a b ∧ ∀ x ∈ Icc t b, P x}
  have hbS : b ∈ S := ⟨⟨hab, le_rfl⟩, fun x hx => by rw [le_antisymm hx.2 hx.1]; exact hb⟩
  have hne : S.Nonempty := ⟨b, hbS⟩
  have hbdd : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set t₁ := sInf S
  have ha1 : a ≤ t₁ := le_csInf hne fun x hx => hx.1.1
  have h1b : t₁ ≤ b := csInf_le hbdd hbS
  have hgt : ∀ x ∈ Ioc t₁ b, P x := by
    intro x hx
    obtain ⟨s, hs, hsx⟩ := exists_lt_of_csInf_lt hne hx.1
    exact hs.2 x ⟨hsx.le, hx.2⟩
  have hP1 : ∀ x ∈ Icc t₁ b, P x := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · exact hgt x ⟨h, hx.2⟩
    · subst h
      rcases h1b.lt_or_eq with h' | h'
      · exact hcl _ ⟨ha1, h'⟩ hgt
      · rw [h']; exact hb
  have ht1 : t₁ = a := by
    by_contra hne'
    have hlt : a < t₁ := lt_of_le_of_ne ha1 (Ne.symm hne')
    obtain ⟨ε, hε, hεP⟩ := hstep t₁ ⟨hlt, h1b⟩ (hP1 t₁ ⟨le_rfl, h1b⟩)
    have hsS : max a (t₁ - ε) ∈ S := ⟨⟨le_max_left _ _, max_le hab (by linarith)⟩, fun x hx => by
      rcases le_or_gt x t₁ with h | h
      · exact hεP x ⟨le_trans (le_max_right _ _) hx.1, h⟩
      · exact hgt x ⟨h, hx.2⟩⟩
    have h1 := csInf_le hbdd hsS
    have h2 : max a (t₁ - ε) < t₁ := max_lt hlt (by linarith)
    linarith
  intro t ht
  exact hP1 t ⟨by rw [ht1]; exact ht.1, ht.2⟩

/-! ## The time change of an autonomous scalar ODE `ṗ = H(p)` with `H > 0` on `[0, c]` -/

/-- Clamping to `[0, c]`. -/
def clamp (c x : ℝ) : ℝ := max 0 (min x c)

theorem continuous_clamp (c : ℝ) : Continuous (clamp c) := by unfold clamp; fun_prop

theorem clamp_mem {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : clamp c x ∈ Icc 0 c :=
  ⟨le_max_left _ _, max_le hc (min_le_right _ _)⟩

theorem clamp_of_mem {c x : ℝ} (hx : x ∈ Icc 0 c) : clamp c x = x := by
  simp only [clamp, min_eq_left hx.2, max_eq_right hx.1]

/-- The time needed to go from `0` to `x` along `ṗ = H(p)`: `τ(x) = ∫₀ˣ dy / H(y)` (with `H`
clamped to `[0, c]`, so that the integrand is continuous on `ℝ`). -/
noncomputable def tau (H : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, (H (clamp c y))⁻¹

section Tau

variable {H : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hH : ContinuousOn H (Icc 0 c))
  (hpos : ∀ x ∈ Icc 0 c, 0 < H x)
include hc hH hpos

theorem continuous_inv_clamp : Continuous fun y => (H (clamp c y))⁻¹ :=
  (hH.comp_continuous (continuous_clamp c) (clamp_mem hc)).inv₀
    fun y => (hpos _ (clamp_mem hc y)).ne'

theorem tau_hasDerivAt (x : ℝ) : HasDerivAt (tau H c) (H (clamp c x))⁻¹ x :=
  ((continuous_inv_clamp hc hH hpos).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem continuous_tau : Continuous (tau H c) :=
  continuous_iff_continuousAt.2 fun x => (tau_hasDerivAt hc hH hpos x).continuousAt

theorem tau_strictMono : StrictMono (tau H c) :=
  strictMono_of_deriv_pos fun x => by
    rw [(tau_hasDerivAt hc hH hpos x).deriv]; exact inv_pos.2 (hpos _ (clamp_mem hc x))

/-- **Uniqueness for `ṗ = H(p)`, `p₀ = 0`.** Along any solution on `[0, T]` that stays in
`[0, c]`, `τ(p_t) = t`. -/
theorem tau_comp {p : ℝ → ℝ} {T : ℝ} (hp0 : p 0 = 0) (hpc : ContinuousOn p (Icc 0 T))
    (hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 c)
    (hd : ∀ t ∈ Ico 0 T, HasDerivWithinAt p (H (p t)) (Ici t) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    tau H c (p t) = t := by
  have hcf : ContinuousOn (fun s => tau H c (p s) - s) (Icc 0 t) :=
    ((continuous_tau hc hH hpos).comp_continuousOn
      (hpc.mono (Icc_subset_Icc le_rfl ht.2))).sub continuousOn_id
  have hdf : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun s => tau H c (p s) - s) 0 (Ici s) s := by
    intro s hs
    have hs' : s ∈ Ico 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hm := hmaps s (Ico_subset_Icc_self hs')
    have h := (tau_hasDerivAt hc hH hpos (p s)).comp_hasDerivWithinAt s (hd s hs')
    rw [clamp_of_mem hm] at h
    have h' := h.sub (hasDerivWithinAt_id s _)
    rw [inv_mul_cancel₀ (hpos _ hm).ne', sub_self] at h'
    exact h'
  have h1 := le_of_rderiv_le (c := 0) ht.1 hcf hdf (fun _ _ => le_rfl)
  have h2 := ge_of_rderiv_ge (c := 0) ht.1 hcf hdf (fun _ _ => le_rfl)
  have hf0 : tau H c (p 0) = 0 := by simp [tau, hp0]
  simp only [hf0] at h1 h2
  linarith

theorem tau_surjective : Function.Surjective (tau H c) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  set m := (max B 1)⁻¹ with hm_def
  have hm : 0 < m := inv_pos.2 (lt_max_of_lt_right one_pos)
  have hder : ∀ x, m ≤ (H (clamp c x))⁻¹ := fun x => by
    have h1 := hpos _ (clamp_mem hc x)
    have h3 := hB _ (clamp_mem hc x)
    rw [Real.norm_eq_abs] at h3
    exact inv_anti₀ h1 ((le_abs_self _).trans (h3.trans (le_max_left _ _)))
  have hd : ∀ x, HasDerivAt (fun x => tau H c x - m * x) ((H (clamp c x))⁻¹ - m * 1) x :=
    fun x => (tau_hasDerivAt hc hH hpos x).sub ((hasDerivAt_id' x).const_mul m)
  have hmono : Monotone fun x => tau H c x - m * x :=
    monotone_of_deriv_nonneg (fun x => (hd x).differentiableAt) fun x => by
      rw [(hd x).deriv]; linarith [hder x]
  have h0 : tau H c 0 = 0 := by simp [tau]
  intro y
  have hmR : m * (|y| / m) = |y| := mul_div_cancel₀ _ hm.ne'
  have hR : 0 ≤ |y| / m := div_nonneg (abs_nonneg y) hm.le
  have hup : y ≤ tau H c (|y| / m) := by
    have := hmono hR
    simp only [h0, mul_zero, sub_zero] at this
    linarith [le_abs_self y]
  have hlo : tau H c (-(|y| / m)) ≤ y := by
    have := hmono (show -(|y| / m) ≤ 0 by linarith)
    simp only [h0, mul_zero, sub_zero, mul_neg] at this
    linarith [neg_abs_le y]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -(|y| / m) ≤ |y| / m)
    (continuous_tau hc hH hpos).continuousOn ⟨hlo, hup⟩
  exact ⟨x, hx⟩

/-- **Existence for `ṗ = H(p)`**: the inverse `φ = τ⁻¹` is strictly increasing, differentiable,
with `φ' = H(φ)` (`H` clamped to `[0, c]`). -/
theorem exists_inv : ∃ φ : ℝ → ℝ, StrictMono φ ∧ (∀ y, tau H c (φ y) = y) ∧
    (∀ x, φ (tau H c x) = x) ∧ ∀ y, HasDerivAt φ (H (clamp c (φ y))) y := by
  set e := StrictMono.orderIsoOfSurjective (tau H c) (tau_strictMono hc hH hpos)
    (tau_surjective hc hH hpos)
  have h1 : ∀ y, tau H c (e.symm y) = y := fun y => by
    have := e.apply_symm_apply y; rwa [StrictMono.coe_orderIsoOfSurjective] at this
  have h2 : ∀ x, e.symm (tau H c x) = x := fun x => by
    have := e.symm_apply_apply x; rwa [StrictMono.coe_orderIsoOfSurjective] at this
  refine ⟨e.symm, e.symm.strictMono, h1, h2, fun y => ?_⟩
  have := HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt
    (tau_hasDerivAt hc hH hpos (e.symm y)) (inv_ne_zero (hpos _ (clamp_mem hc _)).ne')
    (Eventually.of_forall h1)
  rwa [inv_inv] at this

end Tau

end RevealingRR.MixedPhase
