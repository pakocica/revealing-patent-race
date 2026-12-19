import RevealingRR.Regularity

/-!
# The reductions behind the certificates

Each lemma is stated in the form the certificates use.

1. **Lemma N5.3** (N5): `lemma_N53`, `lemma_N53_false`. A limit
   point with hazard `0` that is a critical point of the symmetric system (32)–(34) and satisfies
   indifference `E^{1,A}_A(p_∞) = e¹_∞` forces `p_∞ = p*_S` and `D(p*_S) = 0`, which N2(a) excludes.
   (The step "limiting hazard `0` ⇒ the limit is a critical point of (32)–(34)" is part of the
   phase-plane argument of Lemma F.3 `nlem:mixing` (i), `hD4ii`, formalized in `D4ii.lean`.)
2. **N6 dispensability**: not a lemma; `MainTheorem.prop_alleq` has no N6 hypothesis.
3. **Zero counting for N2**: `zero_counting` (at most one zero; `D(0) ≤ 0 ⇒ D ≤ 0`; exactly one
   zero if `D(0) > 0 > D(p*_S)`; the "no candidate" certificate `D(p*_S) > 0 ⇒ D > 0`).
4. **Cell induction for N5**: `cell_pos` (one cell), `cells_pos` (the chain of cells, processed
   in order: each cell has `Φ > 0`, or `Φ' > 0` and `Φ > 0` at its left end).
5. **Change of variable in the mixing phase** `dv⁰/dp = v̇⁰/ṗ`: `hasDerivAt_belief_of_time`
   (general), `mixing_belief_of_time` (time form ⇒ `(V⁰_M)' = mixRHS`), `mixing_time_of_belief`
   (`(V⁰_M)' = mixRHS` ⇒ time form); `IncPath.hasDerivWithinAt_comp_tau` (`Regularity.lean`) is
   the version along a whole path on `[0, ∞)`.
6. **Where N4 is needed**: not a lemma; reflected in the range of `hN4` in `prop_alleq`.
-/

namespace RevealingRR.Regularity

open Set Filter Topology RevealingRR.MainTheorem

noncomputable section

/-! ## 1. Lemma N5.3 -/

/-- **Lemma N5.3** (N5; reduction 1; proof of Lemma F.3 `nlem:mixing` (i)). A critical point
`(e¹, e⁰, p)` of the symmetric system (32)–(34) `eq:ODEsyme-eq1`–`eq:ODEsyme-eq3` with `e¹ > 0`,
`p ∈ [0, 1)` is `P*_S` (Lemma D.1 `lem:uniqueSSpp`); if moreover indifference holds there, `E^{1,A}_A(p) = e¹`, then `p = p*_S` and `D(p*_S) = 0`. -/
theorem lemma_N53 {ρ : ℝ} (hρ : 0 < ρ) {e1 e0 p : ℝ} (hc : Symmetric.IsCritical ρ e1 e0 p)
    (he1 : 0 < e1) (hp0 : 0 ≤ p) (hp1 : p < 1) (hind : E1A ρ p = e1) :
    p = pStarS ρ ∧ D ρ (pStarS ρ) = 0 := by
  obtain ⟨hcS, he1S, -, -, -, hpS0, hpS1⟩ := critS_spec hρ
  obtain ⟨h1, -, h3⟩ := Symmetric.critical_unique hρ hc he1 hp0 hp1 hcS he1S hpS0.le hpS1
  have hp : p = pStarS ρ := h3
  have hE1S : E1S ρ (pStarS ρ) = (critS ρ).1 := by simp [E1S]
  refine ⟨hp, ?_⟩
  rw [D, V1A, V1S, hE1S, ← hp, hind, h1]
  ring

/-- **Lemma N5.3, as used** (reduction 1): under N2(a) (`D(p*_S) < 0`, true for
`ρ < ρ_I`) no critical point of (32)–(34) with `e¹ > 0`, `p ∈ [0, 1)` satisfies indifference, so
a mixing path cannot converge with limiting hazard `0`; N5 is needed only at critical points with
`G > 0`. -/
theorem lemma_N53_false {ρ : ℝ} (hρ : 0 < ρ) (hN2a : D ρ (pStarS ρ) < 0) {e1 e0 p : ℝ}
    (hc : Symmetric.IsCritical ρ e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hind : E1A ρ p = e1) : False := by
  have := (lemma_N53 hρ hc he1 hp0 hp1 hind).2
  linarith

/-! ## 3. Zero counting for N2 -/

/-- A derivative within `[0, c]` at `z ∈ [0, c)` is a derivative within `[0, ∞)`. -/
theorem hasDerivWithinAt_Ici_of_Icc {f : ℝ → ℝ} {d c z : ℝ}
    (h : HasDerivWithinAt f d (Icc 0 c) z) (hz : z < c) : HasDerivWithinAt f d (Ici 0) z := by
  rw [← Ici_inter_Iic] at h
  exact (hasDerivWithinAt_inter (Iic_mem_nhds hz)).1 h

/-- A zero at the right end `c` with negative (left) derivative: `f > 0` somewhere in `(a, c)`. -/
theorem exists_pos_left {f : ℝ → ℝ} {d c a : ℝ} (ha0 : 0 ≤ a) (ha : a < c) (hfc : f c = 0)
    (h : HasDerivWithinAt f d (Icc 0 c) c) (hd : d < 0) : ∃ x ∈ Ioo a c, 0 < f x := by
  have h' : HasDerivWithinAt f d (Ioo a c) c :=
    h.mono fun x hx => ⟨ha0.trans hx.1.le, hx.2.le⟩
  have hsl := (hasDerivWithinAt_iff_tendsto_slope'
    (fun (hc : c ∈ Ioo a c) => lt_irrefl c hc.2)).1 h'
  have := right_nhdsWithin_Ioo_neBot ha
  obtain ⟨x, hxs, hx⟩ :=
    ((hsl.eventually (Iio_mem_nhds hd)).and self_mem_nhdsWithin).exists
  refine ⟨x, hx, ?_⟩
  rw [slope_def_field, hfc, sub_zero] at hxs
  by_contra hle
  push Not at hle
  have := div_nonneg_of_nonpos hle (by linarith [hx.2] : x - c ≤ 0)
  linarith

/-- `nonpos_of_zeros_down` started at any point `a ∈ [0, c]` with `f a ≤ 0`. -/
theorem nonpos_after {f : ℝ → ℝ} {c a : ℝ} (hc : ContinuousOn f (Icc 0 c))
    (hz : ∀ z ∈ Ico 0 c, f z = 0 → ∃ d < 0, HasDerivWithinAt f d (Ici 0) z)
    (ha : a ∈ Icc 0 c) (hfa : f a ≤ 0) :
    (∀ x ∈ Icc a c, f x ≤ 0) ∧ ∀ x ∈ Ioo a c, f x < 0 := by
  set g : ℝ → ℝ := fun x => f (a + x)
  have hgc : ContinuousOn g (Icc 0 (c - a)) := by
    refine hc.comp (continuous_const_add a).continuousOn fun x hx => ?_
    exact ⟨by linarith [ha.1, hx.1], by linarith [hx.2]⟩
  have hgz : ∀ z ∈ Ico 0 (c - a), g z = 0 → ∃ d < 0, HasDerivWithinAt g d (Ici 0) z := by
    intro z hzI hgz
    obtain ⟨d, hd, hder⟩ := hz (a + z) ⟨by linarith [ha.1, hzI.1], by linarith [hzI.2]⟩ hgz
    refine ⟨d, hd, ?_⟩
    have hadd : HasDerivWithinAt (fun x : ℝ => a + x) 1 (Ici 0) z :=
      ((hasDerivAt_id z).const_add a).hasDerivWithinAt
    exact (hder.comp z hadd (fun x (hx : 0 ≤ x) => show 0 ≤ a + x by linarith [ha.1])).congr_deriv
      (mul_one d)
  obtain ⟨h1, h2⟩ := nonpos_of_zeros_down hgc (by simpa [g] using hfa) hgz
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simpa [g] using h1 (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simpa [g] using h2 (x - a) ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Zero counting for N2** (reduction 3; Lemma F.1 `nlem:singleCrossing`,
`nlem:crossingPoint`). Let `f` (= `D`) be continuous on `[0, c]` (`c = p*_S`) with a negative
derivative (within `[0, c]`) at each of its zeros. Then
(i) `f` has at most one zero in `[0, c]`;
(ii) if `f(0) ≤ 0` (N1, `ρ ≤ ρ_N`), then `f ≤ 0` on `[0, c]` and `f < 0` on `(0, c]`;
(iii) if `f(0) > 0` and `f(c) < 0`, `f` has exactly one zero in `[0, c]`;
(iv) if `f(c) > 0` ("no candidate" certificate), then `f > 0` on `[0, c]`. -/
theorem zero_counting {f : ℝ → ℝ} {c : ℝ} (hc0 : 0 < c) (hc : ContinuousOn f (Icc 0 c))
    (hz : ∀ z ∈ Icc 0 c, f z = 0 → ∃ d < 0, HasDerivWithinAt f d (Icc 0 c) z) :
    (∀ z₁ ∈ Icc 0 c, ∀ z₂ ∈ Icc 0 c, f z₁ = 0 → f z₂ = 0 → z₁ = z₂) ∧
      (f 0 ≤ 0 → (∀ x ∈ Icc 0 c, f x ≤ 0) ∧ ∀ x ∈ Ioc 0 c, f x < 0) ∧
      (0 < f 0 → f c < 0 → ∃! z, z ∈ Icc 0 c ∧ f z = 0) ∧
      (0 < f c → ∀ x ∈ Icc 0 c, 0 < f x) := by
  have hz' : ∀ z ∈ Ico 0 c, f z = 0 → ∃ d < 0, HasDerivWithinAt f d (Ici 0) z :=
    fun z hzI hfz => by
      obtain ⟨d, hd, h⟩ := hz z (Ico_subset_Icc_self hzI) hfz
      exact ⟨d, hd, hasDerivWithinAt_Ici_of_Icc h hzI.2⟩
  -- a zero at `c` is incompatible with `f ≤ 0` at an earlier point
  have hlast : ∀ a ∈ Ico 0 c, f a ≤ 0 → f c ≠ 0 := by
    intro a ha hfa hfc
    obtain ⟨d, hd, h⟩ := hz c ⟨hc0.le, le_rfl⟩ hfc
    obtain ⟨x, hx, hpos⟩ := exists_pos_left ha.1 ha.2 hfc h hd
    have := (nonpos_after hc hz' (Ico_subset_Icc_self ha) hfa).2 x hx
    linarith
  have huniq : ∀ z₁ ∈ Icc 0 c, ∀ z₂ ∈ Icc 0 c, f z₁ = 0 → f z₂ = 0 → z₁ = z₂ := by
    intro z₁ h₁ z₂ h₂ hf₁ hf₂
    rcases h₁.2.lt_or_eq with h₁c | h₁c
    · rcases h₂.2.lt_or_eq with h₂c | h₂c
      · exact zero_unique_of_zeros_down hc hz' ⟨h₁.1, h₁c⟩ ⟨h₂.1, h₂c⟩ hf₁ hf₂
      · exact (hlast z₁ ⟨h₁.1, h₁c⟩ hf₁.le (h₂c ▸ hf₂)).elim
    · rcases h₂.2.lt_or_eq with h₂c | h₂c
      · exact (hlast z₂ ⟨h₂.1, h₂c⟩ hf₂.le (h₁c ▸ hf₁)).elim
      · rw [h₁c, h₂c]
  refine ⟨huniq, fun h0 => ?_, fun h0 hcneg => ?_, fun hcpos x hx => ?_⟩
  · obtain ⟨h1, h2⟩ := nonpos_of_zeros_down hc h0 hz'
    refine ⟨h1, fun x hx => ?_⟩
    rcases hx.2.lt_or_eq with h | h
    · exact h2 x ⟨hx.1, h⟩
    · rw [h]
      exact lt_of_le_of_ne (h1 c ⟨hc0.le, le_rfl⟩) (hlast 0 ⟨le_rfl, hc0⟩ h0)
  · obtain ⟨z, hzI, hfz⟩ := intermediate_value_Icc' hc0.le hc ⟨hcneg.le, h0.le⟩
    exact ⟨z, ⟨hzI, hfz⟩, fun w hw => huniq w hw.1 z hzI hw.2 hfz⟩
  · by_contra hle
    push Not at hle
    obtain ⟨z, hzI, hfz⟩ :=
      intermediate_value_Icc hx.2 (hc.mono (Icc_subset_Icc hx.1 le_rfl)) ⟨hle, hcpos.le⟩
    have hzc : z < c := lt_of_le_of_ne hzI.2 fun h => by rw [h] at hfz; linarith
    have := (nonpos_after hc hz' ⟨hx.1.trans hzI.1, hzc.le⟩ hfz.le).1 c ⟨hzc.le, le_rfl⟩
    linarith

/-! ## 4. Cell induction for N5 -/

/-- **One cell of the N5 certificate** (reduction 4): `Φ' > 0` on the
cell and `Φ > 0` at its left end give `Φ > 0` on the cell. -/
theorem cell_pos {Φ Φ' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn Φ (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt Φ (Φ' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < Φ' x)
    (ha : 0 < Φ a) : ∀ x ∈ Icc a b, 0 < Φ x := by
  have hmono : StrictMonoOn Φ (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hc (f' := Φ') (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [interior_Icc] at hx ⊢; exact (hd x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx; exact hpos x hx
  intro x hx
  exact ha.trans_le (hmono.monotoneOn ⟨le_rfl, hab⟩ hx hx.1)

theorem chain_le {a : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, a i ≤ a (i + 1)) :
    ∀ k ≤ n, a 0 ≤ a k := by
  intro k hk
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (ih (by omega)).trans (hmono k (by omega))

/-- **The chain of cells of the N5 certificate**: cells
`[a_i, a_{i+1}]`, `i < n`, processed from `p = a_0`; each cell has `Φ > 0` on it, or `Φ' > 0` on it
(with `Φ` continuous); with `Φ(a_0) > 0` (certified, or Lemma N5.2 + N3) this gives `Φ > 0` on
`[a_0, a_n]`. -/
theorem cells_pos {Φ Φ' : ℝ → ℝ} {a : ℕ → ℝ} {n : ℕ} (hmono : ∀ i < n, a i ≤ a (i + 1))
    (hcell : ∀ i < n, (∀ x ∈ Icc (a i) (a (i + 1)), 0 < Φ x) ∨
      (ContinuousOn Φ (Icc (a i) (a (i + 1))) ∧
        ∀ x ∈ Ioo (a i) (a (i + 1)), HasDerivAt Φ (Φ' x) x ∧ 0 < Φ' x))
    (h0 : 0 < Φ (a 0)) : ∀ x ∈ Icc (a 0) (a n), 0 < Φ x := by
  induction n with
  | zero =>
    intro x hx
    rw [le_antisymm hx.2 hx.1]; exact h0
  | succ n ih =>
    have ih' := ih (fun i hi => hmono i (by omega)) (fun i hi => hcell i (by omega))
    have ha0n : a 0 ≤ a n := chain_le hmono n (by omega)
    intro x hx
    rcases le_or_gt x (a n) with h | h
    · exact ih' x ⟨hx.1, h⟩
    · have hleft : 0 < Φ (a n) := ih' (a n) ⟨ha0n, le_rfl⟩
      rcases hcell n (by omega) with hc | ⟨hc, hd⟩
      · exact hc x ⟨h.le, hx.2⟩
      · exact cell_pos (hmono n (by omega)) hc (fun y hy => (hd y hy).1)
          (fun y hy => (hd y hy).2) hleft x ⟨h.le, hx.2⟩

/-! ## 5. Change of variable in the mixing phase -/

/-- **`dv/dp = v̇/ṗ`** (reduction 5): if the belief `p` is continuous and
strictly increasing on a time interval `[a, b]`, `V(p_s) = v_s` there, and at `t ∈ (a, b)` the
derivatives `ṗ ≠ 0`, `v̇` exist, then `V'(p_t) = v̇_t / ṗ_t`. -/
theorem hasDerivAt_belief_of_time {p v V : ℝ → ℝ} {a b t pd vd : ℝ} (ht : t ∈ Ioo a b)
    (hpc : ContinuousOn p (Icc a b)) (hpm : StrictMonoOn p (Icc a b)) (hp : HasDerivAt p pd t)
    (hpd : pd ≠ 0) (hv : HasDerivAt v vd t) (hV : ∀ s ∈ Icc a b, V (p s) = v s) :
    HasDerivAt V (vd / pd) (p t) := by
  set g := Function.invFunOn p (Icc a b)
  have hab : a < b := ht.1.trans ht.2
  have hgs : ∀ y ∈ Icc (p a) (p b), g y ∈ Icc a b ∧ p (g y) = y := fun y hy =>
    ⟨Function.invFunOn_mem (intermediate_value_Icc hab.le hpc hy),
      Function.invFunOn_eq (intermediate_value_Icc hab.le hpc hy)⟩
  have hgp : ∀ s ∈ Icc a b, g (p s) = s := fun s hs => hpm.injOn.leftInvOn_invFunOn hs
  have hta : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have hpa : p a < p t := hpm ⟨le_rfl, hab.le⟩ hta ht.1
  have hpb : p t < p b := hpm hta ⟨hab.le, le_rfl⟩ ht.2
  have hgmono : MonotoneOn g (Ioo (p a) (p b)) := by
    intro y1 hy1 y2 hy2 hle
    by_contra hlt
    push Not at hlt
    obtain ⟨m1, e1⟩ := hgs y1 (Ioo_subset_Icc_self hy1)
    obtain ⟨m2, e2⟩ := hgs y2 (Ioo_subset_Icc_self hy2)
    have := hpm m2 m1 hlt
    rw [e1, e2] at this
    linarith
  have hgc : ContinuousAt g (p t) := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds hgmono (Ioo_mem_nhds hpa hpb) ?_
    rw [hgp t hta]
    refine mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs => ?_
    have hs' : s ∈ Icc a b := Ioo_subset_Icc_self hs
    exact ⟨p s, ⟨hpm ⟨le_rfl, hab.le⟩ hs' hs.1, hpm hs' ⟨hab.le, le_rfl⟩ hs.2⟩, hgp s hs'⟩
  have hev : ∀ᶠ y in 𝓝 (p t), y ∈ Ioo (p a) (p b) := Ioo_mem_nhds hpa hpb
  have hgd : HasDerivAt g pd⁻¹ (p t) := by
    refine HasDerivAt.of_local_left_inverse hgc (by rw [hgp t hta]; exact hp) hpd ?_
    filter_upwards [hev] with y hy using (hgs y (Ioo_subset_Icc_self hy)).2
  have hvg : HasDerivAt (v ∘ g) (vd * pd⁻¹) (p t) := by
    have hv' : HasDerivAt v vd (g (p t)) := by rw [hgp t hta]; exact hv
    exact hv'.comp (p t) hgd
  rw [div_eq_mul_inv]
  refine hvg.congr_of_eventuallyEq ?_
  filter_upwards [hev] with y hy
  obtain ⟨m, e⟩ := hgs y (Ioo_subset_Icc_self hy)
  simp only [Function.comp]
  rw [← hV _ m, e]

/-- **Mixing phase, time ⇒ belief** (reduction 5; Appendix F.4 `apdx:mixed`, `eq:revODEthetamix`):
along a mixing path with `ṗ = (1 − p) · slack ≠ 0` (certified `s > 0`) on `[a, b]`, if `v⁰` solves
the HJB equation in time form `v̇⁰ = −[(e⁰)²/2 + G V^{0,B}_A − (r + G + p E^{1,A}_A) v⁰]`, then
`V⁰_M` with `V⁰_M(p_s) = v⁰_s` solves the backward belief ODE `(V⁰_M)' = mixRHS` integrated by the
certificate. -/
theorem mixing_belief_of_time {ρ : ℝ} {p v V : ℝ → ℝ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (hpc : ContinuousOn p (Icc a b)) (hpm : StrictMonoOn p (Icc a b))
    (hp : HasDerivAt p ((1 - p t) * slackM ρ (p t) (v t)) t)
    (hs : (1 - p t) * slackM ρ (p t) (v t) ≠ 0)
    (hv : HasDerivAt v (-(e0M ρ (p t) (v t) ^ 2 / 2 + GM ρ (p t) (v t) * V0B ρ (p t) -
      (ρ + GM ρ (p t) (v t) + p t * E1A ρ (p t)) * v t)) t)
    (hV : ∀ s ∈ Icc a b, V (p s) = v s) :
    HasDerivAt V (mixRHS ρ (p t) (V (p t))) (p t) := by
  have := hasDerivAt_belief_of_time ht hpc hpm hp hs hv hV
  rw [hV t (Ioo_subset_Icc_self ht)]
  exact this

/-- **Mixing phase, belief ⇒ time** (reduction 5): if `V⁰_M` solves `(V⁰_M)' = mixRHS` at `p_t`
and the belief moves by `ṗ = (1 − p) · slack` with `(1 − p) · slack ≠ 0`, then `v⁰_t = V⁰_M(p_t)`
solves the HJB equation of the mixing phase in time form. -/
theorem mixing_time_of_belief {ρ : ℝ} {V p : ℝ → ℝ} {t : ℝ}
    (hV : HasDerivAt V (mixRHS ρ (p t) (V (p t))) (p t))
    (hp : HasDerivAt p ((1 - p t) * slackM ρ (p t) (V (p t))) t)
    (hs : (1 - p t) * slackM ρ (p t) (V (p t)) ≠ 0) :
    HasDerivAt (fun u => V (p u))
      (-(e0M ρ (p t) (V (p t)) ^ 2 / 2 + GM ρ (p t) (V (p t)) * V0B ρ (p t) -
        (ρ + GM ρ (p t) (V (p t)) + p t * E1A ρ (p t)) * V (p t))) t := by
  refine (hV.comp t hp).congr_deriv ?_
  simp only [mixRHS]
  exact div_mul_cancel₀ _ hs

end

end RevealingRR.Regularity
