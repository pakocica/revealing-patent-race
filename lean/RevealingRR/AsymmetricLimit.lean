import RevealingRR.AsymmetricDynamicsUpper
import RevealingRR.StableManifold
import RevealingRR.CompleteInfo

/-!
# H0: the limit of the upper branch as `p → 1`

H0: as `p̂ → 1`, the equilibrium above `p^B_*`
(`H0_upper`) tends to the complete-information point, so that `V^{1,A}_A(1) = v^{11}_C`.
Normalization `v = a = 1`. Hypothesis: `AsymStableBranch r (−1)` as in `H0_upper` (discharged
by `hSM` in `Bridge.lean`).

* `IsBranchExtU.one_sub_p_ge`: `1 − p_t ≥ (1 − p_0) e^t` backwards along the branch
  (`log(1 − p)` has right derivative `−(e^{0,B} − p e^{1,B}) ≤ 1`), so the belief does not
  reach `1` in finite time.
* `exists_extU_le`, `exists_globalU`: the upper branch continues backwards for all time, as one
  solution `Y` on `ℝ` (`IsGlobalU`).
* Along `Y` as `t → −∞`: `p → 1` (`IsGlobalU.tendsto_p`); `e^{1,A}, e^{1,B} → z* = e^{11}_C`
  (`tendsto_e1`: monotone limits, `ė → 0`, and `ψ(a) = b`, `ψ(b) = a` forces `a = b = z*`);
  `e^{0,B} → c₊ = zroot r z* z*` (`tendsto_e0`, via the scalar lemma
  `tendsto_atBot_of_backward_attractor`: `c₊` repels forwards, hence attracts backwards).
  This replaces the research note's α-limit-set argument (Case C).
* `H0_limit`: the same in the belief domain: for `p̂` close to `1`, the equilibrium of Problem
  `prob:ODE1pe` starts within `ε` of `(z*, z*, c₊)`.
* `zstar_eq_of_effortSystem`: `z* = e^{11}_C` of Prop. `prop:pub`; `e01_lt_cplus`: `e^{01}_C < c₊`.
  So `V^{1,A}_A, V^{1,B}_A → v^{11}_C`, but `V^{0,B}_A → v^{11}_C − c₊ < v^{01}_C`: the limit
  point is `(e^{11}_C, e^{11}_C, c₊, 1)`, **not** `(e^{11}_C, e^{11}_C, e^{01}_C, 1)` as the
  research note states.
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

/-! ### Continuations of the upper branch: no finite-time arrival at `p = 1` -/

namespace IsBranchExtU

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

/-- Along a continuation of the upper branch, `log(1 − p)` has right derivative
`−D = −(e^{0,B} − p e^{1,B}) ≤ 1`, so `1 − p_t ≥ (1 − p_0) e^t` for `t ∈ [s₀, 0]`. -/
theorem one_sub_p_ge (h : IsBranchExtU r γ y s₀) {t : ℝ} (ht : s₀ ≤ t) (ht0 : t ≤ 0) :
    (1 - y 0 3) * Real.exp t ≤ 1 - y t 3 := by
  have hpos : ∀ u, s₀ ≤ u → 0 < 1 - y u 3 := fun u hu => by linarith [(h.adm u hu).p_lt]
  have hd : ∀ u ∈ Ico t 0, HasDerivWithinAt (fun u => Real.log (1 - y u 3)) (-Dfun (y u))
      (Ici u) u := by
    intro u hu
    have hu' : s₀ ≤ u := ht.trans hu.1
    have h1 := ((h.sol.coord 3 hu').const_sub 1).log (hpos u hu').ne'
    convert h1 using 1
    rw [field_three_eq]
    field_simp [(hpos u hu').ne']
  have hle : ∀ u ∈ Ico t 0, -Dfun (y u) ≤ 1 := by
    intro u hu
    have ha := h.adm u (ht.trans hu.1)
    have : y u 3 * y u 1 ≤ 1 * y u 1 :=
      mul_le_mul_of_nonneg_right ha.p_lt.le ha.e1B_pos.le
    unfold Dfun
    linarith [ha.e0B_pos, ha.e1B_lt]
  have hc : ContinuousOn (fun u => Real.log (1 - y u 3)) (Icc t 0) :=
    ((continuousOn_const.sub (h.sol.coord_cont 3)).mono
      fun u (hu : u ∈ Icc t 0) => mem_Ici.2 (ht.trans hu.1)).log
      fun u (hu : u ∈ Icc t 0) => (hpos u (ht.trans hu.1)).ne'
  have key := le_of_rderiv_le ht0 hc hd hle
  have h0 := hpos 0 h.le
  have h2 : Real.log ((1 - y 0 3) * Real.exp t) ≤ Real.log (1 - y t 3) := by
    rw [Real.log_mul h0.ne' (Real.exp_pos t).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (mul_pos h0 (Real.exp_pos t)) (hpos t ht)).1 h2

end IsBranchExtU

/-- The continuation of the upper branch reaches arbitrarily early times. -/
theorem exists_extU_le {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r (-1) xs γ) (N : ℝ) :
    ∃ s₀ y, IsBranchExtU r γ y s₀ ∧ s₀ ≤ N := by
  have hγ1 : 0 < 1 - γ 0 3 := by linarith [(hB.adm 0 le_rfl).p_lt]
  have he := Real.exp_pos N
  obtain ⟨s₀, y, hy, hys⟩ := exists_extU_reaching hr hB
    (ph := 1 - (1 - γ 0 3) * Real.exp N / 2) (by nlinarith)
  refine ⟨s₀, y, hy, ?_⟩
  have h1 := hy.one_sub_p_ge le_rfl hy.le
  rw [hy.eq 0 le_rfl] at h1
  have h2 : (1 - γ 0 3) * Real.exp s₀ < (1 - γ 0 3) * Real.exp N := by nlinarith
  exact (Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left h2 hγ1.le)).le

/-- **Global backward continuation of the upper branch**: a single solution `Y` on `ℝ` that is a
continuation of the branch from every time `s ≤ 0`. -/
theorem exists_globalU {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r (-1) xs γ) :
    ∃ Y : ℝ → Fin 4 → ℝ, ∀ s, s ≤ 0 → IsBranchExtU r γ Y s := by
  have hex := fun n : ℕ => exists_extU_le hr hB (-(n : ℝ))
  choose S y hy hS using hex
  have hSN : ∀ t, S ⌈-t⌉₊ ≤ t := fun t => (hS _).trans (by linarith [Nat.le_ceil (-t)])
  refine ⟨fun t => y ⌈-t⌉₊ t, fun s hs => ?_⟩
  have hys : IsBranchExtU r γ (y ⌈-s⌉₊) s :=
    ⟨hs, (hy _).sol.mono (hSN s), (hy _).eq, fun t ht => (hy _).adm t ((hSN s).trans ht),
      fun t ht => (hy _).pdot t ((hSN s).trans ht)⟩
  refine hys.congr fun t (ht : s ≤ t) => ?_
  exact (hy _).eqOn_of (hy _) (mem_Ici.2 (max_le (hSN t) ((hSN s).trans ht)))

/-! ### A scalar backward attractor -/

/-- **Backward attraction.** Let `c` solve `ċ = ½ (c − c₊)(c + c₊ + 2k) + P(t)` on `ℝ` with `k > 0`,
`c₊ ≥ 0`, `0 < c < 1`, and `P(t) → 0` as `t → −∞`. Then `c(t) → c₊` as `t → −∞` (`c₊` is a
repeller forwards in time, hence an attractor backwards: if `c ≤ c₊ − ε` at some very early time,
it stays there and decreases at a uniform rate until `P` is large, and leaves `(0, 1)`; likewise
above `c₊ + ε`). -/
theorem tendsto_atBot_of_backward_attractor {c c' P : ℝ → ℝ} {cp k : ℝ} (hk : 0 < k)
    (hcp : 0 ≤ cp) (hd : ∀ t, HasDerivAt c (c' t) t) (hc : ∀ t, 0 < c t ∧ c t < 1)
    (hc' : ∀ t, c' t = 1 / 2 * (c t - cp) * (c t + cp + 2 * k) + P t)
    (hP : Tendsto P atBot (𝓝 0)) : Tendsto c atBot (𝓝 cp) := by
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  have hdw : ∀ t, HasDerivWithinAt c (c' t) (Ici t) t := fun t => (hd t).hasDerivWithinAt
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set κ := (cp - a') * k with hκ
    have hκ0 : 0 < κ := mul_pos (by linarith) hk
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hP.eventually (Ioo_mem_nhds
      (by linarith : -(κ / 2) < 0) (by linarith : (0 : ℝ) < κ / 2)))
    refine eventually_atBot.2 ⟨T - 2 / κ, fun t ht => ?_⟩
    by_contra hle
    push Not at hle
    have h2κ : 0 < 2 / κ := by positivity
    have htT : t ≤ T := by linarith
    have hinv : ∀ u ∈ Icc t T, c u ≤ a' := by
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := c) (B := fun _ => a')
        (B' := fun _ => 0) hcont.continuousOn (fun u _ => hdw u) hle continuousOn_const
        (fun u _ => hasDerivWithinAt_const _ _ _) ?_
      intro u hu hcu
      have hPu := (hT u hu.2.le).2
      have h1 := (hc u).1
      have hm : (cp - c u) * (2 * k) ≤ (cp - c u) * (c u + cp + 2 * k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hc' u]
      rw [hcu] at hm h1 ⊢
      nlinarith
    have hrate : ∀ u ∈ Ico t T, c' u ≤ -(κ / 2) := by
      intro u hu
      have hcu := hinv u ⟨hu.1, hu.2.le⟩
      have hPu := (hT u hu.2.le).2
      have hm := mul_le_mul (by linarith : cp - a' ≤ cp - c u)
        (by linarith [(hc u).1] : 2 * k ≤ c u + cp + 2 * k) (by positivity) (by linarith)
      have e : c' u = -(1 / 2) * ((cp - c u) * (c u + cp + 2 * k)) + P u := by rw [hc' u]; ring
      rw [e]
      nlinarith
    have key := le_of_rderiv_le htT hcont.continuousOn (fun u _ => hdw u) hrate
    have h1 : κ / 2 * (2 / κ) = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left (show 2 / κ ≤ T - t by linarith)
      (by positivity : (0 : ℝ) ≤ κ / 2)
    linarith [(hc T).1, (hc t).2]
  · intro a' ha'
    set κ := (a' - cp) * k with hκ
    have hκ0 : 0 < κ := mul_pos (by linarith) hk
    obtain ⟨T, hT⟩ := eventually_atBot.1 (hP.eventually (Ioo_mem_nhds
      (by linarith : -(κ / 2) < 0) (by linarith : (0 : ℝ) < κ / 2)))
    refine eventually_atBot.2 ⟨T - 2 / κ, fun t ht => ?_⟩
    by_contra hle
    push Not at hle
    have h2κ : 0 < 2 / κ := by positivity
    have htT : t ≤ T := by linarith
    have hinv : ∀ u ∈ Icc t T, -c u ≤ -a' := by
      refine image_le_of_deriv_right_lt_deriv_boundary' (f := fun u => -c u) (B := fun _ => -a')
        (B' := fun _ => 0) hcont.neg.continuousOn (fun u _ => (hdw u).neg) (by linarith)
        continuousOn_const (fun u _ => hasDerivWithinAt_const _ _ _) ?_
      intro u hu hcu
      have hPu := (hT u hu.2.le).1
      have hcu' : c u = a' := by linarith
      have hm : (a' - cp) * (2 * k) ≤ (a' - cp) * (a' + cp + 2 * k) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hc' u, hcu']
      nlinarith
    have hrate : ∀ u ∈ Ico t T, κ / 2 ≤ c' u := by
      intro u hu
      have hcu : a' ≤ c u := by linarith [hinv u ⟨hu.1, hu.2.le⟩]
      have hPu := (hT u hu.2.le).1
      have hm := mul_le_mul (by linarith : a' - cp ≤ c u - cp)
        (by linarith [(hc u).1] : 2 * k ≤ c u + cp + 2 * k) (by positivity) (by linarith)
      have e : c' u = 1 / 2 * ((c u - cp) * (c u + cp + 2 * k)) + P u := by rw [hc' u]; ring
      rw [e]
      nlinarith
    have key := ge_of_rderiv_ge htT hcont.continuousOn (fun u _ => hdw u) hrate
    have h1 : κ / 2 * (2 / κ) = 1 := by field_simp
    have h2 := mul_le_mul_of_nonneg_left (show 2 / κ ≤ T - t by linarith)
      (by positivity : (0 : ℝ) ≤ κ / 2)
    linarith [(hc T).2]

/-! ### The global upper branch and its limit as `t → −∞` -/

/-- `Y` continues the upper branch `γ` from every time `s ≤ 0`. -/
def IsGlobalU (r : ℝ) (γ Y : ℝ → Fin 4 → ℝ) : Prop := ∀ s, s ≤ 0 → IsBranchExtU r γ Y s

namespace IsGlobalU

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ Y : ℝ → Fin 4 → ℝ}

theorem ext (hY : IsGlobalU r γ Y) (t : ℝ) : IsBranchExtU r γ Y (min t 0) :=
  hY _ (min_le_right _ _)

theorem adm (hY : IsGlobalU r γ Y) (t : ℝ) : Admissible (Y t) :=
  (hY.ext t).adm t (min_le_left _ _)

theorem hasDerivAt (hY : IsGlobalU r γ Y) (t : ℝ) : HasDerivAt Y (field r (Y t)) t :=
  (hY.ext (t - 1)).sol.hasDerivAt (lt_of_le_of_lt (min_le_left _ _) (by linarith))

theorem coord_hasDerivAt (hY : IsGlobalU r γ Y) (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun s => Y s i) (field r (Y t) i) t :=
  hasDerivAt_pi.1 (hY.hasDerivAt t) i

theorem pdot (hY : IsGlobalU r γ Y) (t : ℝ) : field r (Y t) 3 < 0 :=
  (hY.ext t).pdot t (min_le_left _ _)

theorem e1_neg (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (hY : IsGlobalU r γ Y)
    (t : ℝ) : field r (Y t) 0 < 0 ∧ field r (Y t) 1 < 0 :=
  (hY.ext t).e1_neg hr hB t (min_le_left _ _)

theorem e1_ge (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (hY : IsGlobalU r γ Y)
    (t : ℝ) : xs 0 ≤ Y t 0 ∧ xs 1 ≤ Y t 1 :=
  (hY.ext t).e1_ge hr hB t (min_le_left _ _)

theorem strictAnti_coord (hY : IsGlobalU r γ Y) {i : Fin 4} (hneg : ∀ t, field r (Y t) i < 0) :
    StrictAnti (fun t => Y t i) :=
  strictAnti_of_deriv_neg fun t => by rw [(hY.coord_hasDerivAt i t).deriv]; exact hneg t

/-- **The belief tends to `1` as `t → −∞`** (backwards along the upper branch). -/
theorem tendsto_p (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (hY : IsGlobalU r γ Y) :
    Tendsto (fun t => Y t 3) atBot (𝓝 1) := by
  have hanti := hY.strictAnti_coord hY.pdot
  rw [tendsto_order]
  constructor
  · intro a' ha'
    obtain ⟨s₀, y, hy, hys⟩ := exists_extU_reaching hr hB (ph := (a' + 1) / 2) (by linarith)
    refine eventually_atBot.2 ⟨s₀, fun t ht => ?_⟩
    have h1 := congrFun ((hY s₀ hy.le).eqOn_of hy (mem_Ici.2 (le_of_eq (max_self s₀)))) 3
    have h2 := hanti.antitone ht
    linarith
  · intro a' ha'
    exact Eventually.of_forall fun t => (hY.adm t).p_lt.trans ha'

/-- **The efforts `e^{1,A}`, `e^{1,B}` tend to `z* = e^{11}_C` as `t → −∞`.** They are monotone
(Lemma SE.4 `lem:e1ABinc` reversed), so they converge; at the limit `ė^{1,A}`, `ė^{1,B}` must
vanish, and with `p → 1` the limits solve `ψ(a) = b`, `ψ(b) = a`, whose only solution in
`(0, 1)` is `a = b = z*`. -/
theorem tendsto_e1 (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (hY : IsGlobalU r γ Y) :
    Tendsto (fun t => Y t 0) atBot (𝓝 (zStar r)) ∧
      Tendsto (fun t => Y t 1) atBot (𝓝 (zStar r)) := by
  have hc := hB.isCrit hr
  have hA := tendsto_atBot_ciSup (hY.strictAnti_coord fun t => (hY.e1_neg hr hB t).1).antitone
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hY.adm t).e1A_lt.le⟩
  have hB' := tendsto_atBot_ciSup (hY.strictAnti_coord fun t => (hY.e1_neg hr hB t).2).antitone
    ⟨1, by rintro _ ⟨t, rfl⟩; exact (hY.adm t).e1B_lt.le⟩
  set A := ⨆ t, Y t 0
  set B := ⨆ t, Y t 1
  have hP := hY.tendsto_p hr hB
  have hFA : Tendsto (fun t => field r (Y t) 0) atBot (𝓝 (1 / 2 * A ^ 2 - (r + 1 * B) * (1 - A))) :=
    (((hA.pow 2).const_mul (1 / 2)).sub ((tendsto_const_nhds.add (hP.mul hB')).mul
      (tendsto_const_nhds.sub hA))).congr fun t => by simp [F1A]
  have hFB : Tendsto (fun t => field r (Y t) 1) atBot (𝓝 (1 / 2 * B ^ 2 - (r + A) * (1 - B))) :=
    (((hB'.pow 2).const_mul (1 / 2)).sub ((tendsto_const_nhds.add hA).mul
      (tendsto_const_nhds.sub hB'))).congr fun t => by simp [F1B]
  have e1 := eq_zero_of_tendsto_atBot (T := 0) (fun t _ => hY.coord_hasDerivAt 0 t) hA hFA
  have e2 := eq_zero_of_tendsto_atBot (T := 0) (fun t _ => hY.coord_hasDerivAt 1 t) hB' hFB
  have hA0 : xs 0 ≤ A := ge_of_tendsto hA (Eventually.of_forall fun t => (hY.e1_ge hr hB t).1)
  have hB0 : xs 1 ≤ B := ge_of_tendsto hB' (Eventually.of_forall fun t => (hY.e1_ge hr hB t).2)
  have hA1 : A ≤ 1 := le_of_tendsto hA (Eventually.of_forall fun t => (hY.adm t).e1A_lt.le)
  have hB1 : B ≤ 1 := le_of_tendsto hB' (Eventually.of_forall fun t => (hY.adm t).e1B_lt.le)
  have hApos : 0 < A := hc.e1A_pos.trans_le hA0
  have hBpos : 0 < B := hc.e1B_pos.trans_le hB0
  have hA1' : A < 1 := by
    rcases hA1.lt_or_eq with h | h
    · exact h
    · rw [h] at e1; norm_num at e1
  have hB1' : B < 1 := by
    rcases hB1.lt_or_eq with h | h
    · exact h
    · rw [h] at e2; norm_num at e2
  have hpA : psi r A = B := (psi_eq_iff hA1').2 (by linear_combination 2 * e1)
  have hpB : psi r B = A := (psi_eq_iff hB1').2 (by linear_combination 2 * e2)
  have hAB : A = B := by
    rcases lt_trichotomy A B with h | h | h
    · have := psi_lt_psi (r := r) hApos.le h hB1'
      rw [hpA, hpB] at this; linarith
    · exact h
    · have := psi_lt_psi (r := r) hBpos.le h hA1'
      rw [hpA, hpB] at this; linarith
  obtain ⟨hz0, hz1, hzfix, -⟩ := zstar_spec hr
  have hz2 := (psi_eq_iff hz1).1 hzfix
  have hA2 : A ^ 2 = 2 * (1 - A) * (A + r) := by
    have := (psi_eq_iff hA1').1 hpA; rw [← hAB] at this; exact this
  have hAz : A = zStar r := by
    have hfac : (A - zStar r) * (3 * A + 3 * zStar r + 2 * r - 2) = 0 := by
      linear_combination hA2 - hz2
    rcases mul_eq_zero.1 hfac with h | h
    · linarith
    · exfalso
      nlinarith [mul_pos hz0 hApos]
  rw [← hAz]
  exact ⟨hA, hAB ▸ hB'⟩

/-- **`e^{0,B}` tends to `c₊ = zroot r z* z*` as `t → −∞`**, the positive root of
`½ c² − ½ z*² + (r + z*) c = 0` (backward attraction, `tendsto_atBot_of_backward_attractor`). -/
theorem tendsto_e0 (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (hY : IsGlobalU r γ Y) :
    Tendsto (fun t => Y t 2) atBot (𝓝 (zroot r (zStar r) (zStar r))) := by
  obtain ⟨hz0, -, -, -⟩ := zstar_spec hr
  obtain ⟨hA, hB'⟩ := hY.tendsto_e1 hr hB
  set z := zStar r
  have hcp : 0 ≤ zroot r z z := (zroot_pos (by linarith) hz0).le
  refine tendsto_atBot_of_backward_attractor (c' := fun t => field r (Y t) 2)
    (P := fun t => field r (Y t) 2 -
      1 / 2 * (Y t 2 - zroot r z z) * (Y t 2 + zroot r z z + 2 * (r + z)))
    (by linarith : 0 < r + z) hcp (fun t => hY.coord_hasDerivAt 2 t)
    (fun t => ⟨(hY.adm t).e0B_pos, by linarith [(hY.adm t).e0B_lt, (hY.adm t).e1B_pos]⟩)
    (fun t => by ring) ?_
  -- the perturbation: `P = −½ (e^{1,B}² − z*²) + (e^{1,A} − z*) e^{0,B}`
  have hPeq : ∀ t, field r (Y t) 2 - 1 / 2 * (Y t 2 - zroot r z z) *
      (Y t 2 + zroot r z z + 2 * (r + z)) =
      -(1 / 2) * (Y t 1 ^ 2 - z ^ 2) + (Y t 0 - z) * Y t 2 := by
    intro t
    have := kappa_factor r z z (Y t 2)
    simp only [field_two, F0B]
    linear_combination this
  have hbound : ∀ t, ‖-(1 / 2) * (Y t 1 ^ 2 - z ^ 2) + (Y t 0 - z) * Y t 2‖ ≤
      1 / 2 * |Y t 1 ^ 2 - z ^ 2| + |Y t 0 - z| := by
    intro t
    have h0 := (hY.adm t).e0B_pos
    have h1 : Y t 2 < 1 := by linarith [(hY.adm t).e0B_lt, (hY.adm t).e1B_pos]
    rw [Real.norm_eq_abs]
    calc |-(1 / 2) * (Y t 1 ^ 2 - z ^ 2) + (Y t 0 - z) * Y t 2|
        ≤ |-(1 / 2) * (Y t 1 ^ 2 - z ^ 2)| + |(Y t 0 - z) * Y t 2| := abs_add_le _ _
      _ ≤ 1 / 2 * |Y t 1 ^ 2 - z ^ 2| + |Y t 0 - z| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos h0]
        have := abs_nonneg (Y t 0 - z)
        nlinarith
  have hlim : Tendsto (fun t => 1 / 2 * |Y t 1 ^ 2 - z ^ 2| + |Y t 0 - z|) atBot (𝓝 0) := by
    have h1 := (hB'.pow 2).sub_const (z ^ 2)
    rw [sub_self] at h1
    have h2 := hA.sub_const z
    rw [sub_self] at h2
    have := (h1.abs.const_mul (1 / 2)).add h2.abs
    simp only [abs_zero, mul_zero, add_zero] at this
    exact this
  refine squeeze_zero_norm (fun t => ?_) hlim
  rw [hPeq t]
  exact hbound t

/-- **The upper branch converges, as `t → −∞` (i.e. `p → 1`), to `(z*, z*, c₊, 1)`.** -/
theorem tendsto_atBot (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ)
    (hY : IsGlobalU r γ Y) :
    Tendsto Y atBot (𝓝 ![zStar r, zStar r, zroot r (zStar r) (zStar r), 1]) := by
  obtain ⟨hA, hB'⟩ := hY.tendsto_e1 hr hB
  refine tendsto_pi_nhds.2 fun i => ?_
  fin_cases i
  · exact hA
  · exact hB'
  · exact hY.tendsto_e0 hr hB
  · exact hY.tendsto_p hr hB

end IsGlobalU

/-! ### H0's limit at `p → 1`, in the belief domain -/

/-- **H0, limit as `p̂ → 1`.** Under the same
hypothesis as `H0_upper`, the equilibrium of Problem S1 `prob:ODE1pe` with initial belief
`p̂ ∈ (p^B_*, 1)` (unique by `H0_upper`) starts, as `p̂ → 1`, arbitrarily close to
`(z*, z*, c₊)`, where `z* = e^{11}_C` (`zstar_eq_of_effortSystem`) and `c₊ = zroot r z* z*` is the
positive root of `½ c² − ½ z*² + (r + z*) c = 0`. That is, `E^{1,A}_A(p̂), E^{1,B}_A(p̂) → e^{11}_C`
and `E^{0,B}_A(p̂) → c₊`; so `V^{1,A}_A(p̂) = 1 − E^{1,A}_A(p̂) → v^{11}_C` (with `v = a = 1`), and
likewise `V^{1,B}_A → v^{11}_C`, but `V^{0,B}_A = V^{1,B}_A − E^{0,B}_A → v^{11}_C − c₊`, which is
*not* `v^{01}_C` (`e01_lt_cplus`).

Proof: the upper branch continues backwards for all time (`exists_globalU`; the belief cannot reach
`1` in finite time, `one_sub_p_ge`); along it `p → 1` (`exists_extU_reaching`), the monotone efforts
`e^{1,A}`, `e^{1,B}` converge to a solution of `ψ(a) = b`, `ψ(b) = a`, i.e. to `z*`
(`IsGlobalU.tendsto_e1`), and `e^{0,B}` is attracted backwards to `c₊`
(`tendsto_atBot_of_backward_attractor`). No α-limit sets are needed. -/
theorem H0_limit {r : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r (-1)) {a b c q : ℝ}
    (hcrit : IsCrit r a b c q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ph, q < ph → 1 - δ < ph → ph < 1 → ∀ x, IsProblemSol r ph x →
      |x 0 0 - zStar r| < ε ∧ |x 0 1 - zStar r| < ε ∧
        |x 0 2 - zroot r (zStar r) (zStar r)| < ε := by
  obtain ⟨xs, γ, hB⟩ := hSB
  have hq : xs 3 = q := (IsCrit.unique hr (hB.isCrit hr) hcrit).2.2.2
  obtain ⟨Y, hY⟩ := exists_globalU hr hB
  have hY : IsGlobalU r γ Y := hY
  have hlim := hY.tendsto_atBot hr hB
  set P₁ : Fin 4 → ℝ := ![zStar r, zStar r, zroot r (zStar r) (zStar r), 1]
  obtain ⟨T, hT⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hlim ε hε)
  set T' := min T 0
  have hT'0 : T' ≤ 0 := min_le_right _ _
  have hp1 := (hY.adm T').p_lt
  refine ⟨1 - Y T' 3, by linarith, fun ph hqph hph1 hph x hx => ?_⟩
  have hcontY : Continuous Y :=
    continuous_iff_continuousAt.2 fun t => (hY.hasDerivAt t).continuousAt
  -- an early time where the belief is above `p̂`
  obtain ⟨S, hS⟩ := eventually_atBot.1 ((hY.tendsto_p hr hB).eventually (lt_mem_nhds hph))
  set s₀ := min S T'
  have hs₀T : s₀ ≤ T' := min_le_right _ _
  have hys : ph ≤ Y s₀ 3 := (hS s₀ (min_le_left _ _)).le
  -- the time `σ ∈ [s₀, T']` with `p(σ) = p̂`
  obtain ⟨σ, hσ, hσp⟩ := intermediate_value_Icc' (f := fun t => Y t 3) hs₀T
    ((continuous_apply 3).comp hcontY).continuousOn
    (show ph ∈ Icc (Y T' 3) (Y s₀ 3) from ⟨by linarith, hys⟩)
  have hE := eqOn_branchU hr hB (hq ▸ hqph) (hY s₀ (hs₀T.trans hT'0)) hσ.1 hσp hys hx
  have hx0 : x 0 = Y σ := by simpa using hE (mem_Ici.2 le_rfl)
  have hd := hT σ (hσ.2.trans (min_le_left _ _))
  have hi : ∀ i : Fin 4, |Y σ i - P₁ i| < ε := fun i =>
    (Real.dist_eq _ _ ▸ dist_le_pi_dist (Y σ) P₁ i).trans_lt hd
  rw [hx0]
  exact ⟨by simpa [P₁] using hi 0, by simpa [P₁] using hi 1, by simpa [P₁] using hi 2⟩

/-! ### Identification with the complete-information game -/

/-- `z*` is the complete-information effort `e^{11}_C` of Prop. `prop:pub`. -/
theorem zstar_eq_of_effortSystem {r e00 e01 e10 e11 : ℝ} (hr : 0 < r)
    (h : CompleteInfo.EffortSystem r e00 e01 e10 e11) : e11 = zStar r := by
  obtain ⟨hz0, hz1, hzfix, -⟩ := zstar_spec hr
  have hz2 := (psi_eq_iff hz1).1 hzfix
  have hfac : (e11 - zStar r) * (3 * e11 + 3 * zStar r + 2 * r - 2) = 0 := by
    linear_combination 2 * h.z11 - hz2
  rcases mul_eq_zero.1 hfac with h' | h'
  · linarith
  · exfalso
    nlinarith [mul_pos hz0 h.pos11, h.z11]

/-- **The limit of `E^{0,B}_A` at `p = 1` is not the complete-information effort `e^{01}_C`:**
`e^{01}_C < c₊`. At `p → 1` firm `A` exerts `e^{11}_C` (it believes `B` is successful), whereas in
the complete-information state `(0,1)` it exerts `e^{10}_C < e^{11}_C`; so a state-0 firm `B` faces
a stronger rival and works harder. Hence `V^{0,B}_A(1⁻) = v^{11}_C − c₊ < v^{01}_C`. -/
theorem e01_lt_cplus {r e00 e01 e10 e11 : ℝ} (hr : 0 < r)
    (h : CompleteInfo.EffortSystem r e00 e01 e10 e11) : e01 < zroot r e11 e11 := by
  have h11 := h.pos11
  have hcp := zroot_pos (by linarith : 0 < r + e11) h11
  have hk := kappa_factor r e11 e11 (zroot r e11 e11)
  simp only [sub_self, zero_mul, mul_zero] at hk
  have h1 := h.e10_lt_e11 hr
  have h2 := h.e01_lt hr
  have h01 := h.z01
  have h11' := h.z11
  by_contra hle
  push Not at hle
  set cp := zroot r e11 e11
  -- `½ c₊² = (r + e^{11})(1 − e^{11} − c₊)` and `½ (e^{01})² = (r + e^{10})(1 − e^{11} − e^{01})`
  have hcpe : 1 / 2 * cp ^ 2 = (r + e11) * (1 - e11 - cp) := by linear_combination hk + h11'
  have he01 : 1 / 2 * e01 ^ 2 = (r + e10) * (1 - e11 - e01) := by linear_combination h01
  have m1 : (r + e11) * (1 - e11 - e01) ≤ (r + e11) * (1 - e11 - cp) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have m2 : (r + e10) * (1 - e11 - e01) < (r + e11) * (1 - e11 - e01) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  have m3 : cp ^ 2 ≤ e01 ^ 2 := pow_le_pow_left₀ hcp.le hle 2
  linarith

end

end RevealingRR.Asymmetric
