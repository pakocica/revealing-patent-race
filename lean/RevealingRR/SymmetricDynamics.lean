import RevealingRR.Symmetric
import RevealingRR.SymmetricLinear
import RevealingRR.Revelation
import RevealingRR.StableManifold

/-!
# Dynamics of the symmetric system: Problem 1 `prob:ODEsyme`, Lemma SD.3 `lem:bothConv`, Lemma D.3 `lem:SalltoSS`

Appendix D (`sec:priv:proofs`) and Supplementary Appendix SD (`SA:H`). Normalization `v = a = 1`,
discount rate `r = ρ`. This file needs no stable-manifold input.

* `Prob1Sol r p̂ e¹ e⁰ p`: a solution of Problem 1 (`prob:ODEsyme`), equations (32)–(34)
  (`eq:ODEsyme-eq1`–`eq:ODEsyme-eq3`) on `t ≥ 0` (right derivative at `t = 0`), with prior
  `p₀ = p̂`, the constraints for all `t ≥ 0`, and the Markov property
  (`e^k_t = E^k(p_t)` for some functions `E¹`, `E⁰`).
* `lem_bothConv` (Lemma SD.3 `lem:bothConv`) and its core `bothConv_of_sign`.
* `lem_SalltoSS` (Lemma D.3 `lem:SalltoSS`): every solution of Problem 1 `prob:ODEsyme` converges to the
  critical point, and `p` is strictly increasing if `p̂ < p*`.

## Steps of the proof of Lemma D.3 `lem:SalltoSS`

* "Markov ⇒ `p` monotone": under the Markov property the right derivative of `p` is
  `Φ(p_t) = F^p(E¹(p_t), E⁰(p_t), p_t)`, and `monotoneOn_or_antitoneOn_of_autonomous`
  (`Common.lean`; Lemma A.4 `lem:monotone`) applies
  (no regularity of `E¹`, `E⁰` is needed).
* "`ṗ → 0`": `eq_zero_of_tendsto_atTop` (`StableManifold.lean`).
* `p_∞ < 1`: if `p_∞ = 1` then eventually `ṗ < 0` (the paper's argument).
* *Strict* monotonicity: if `p_s = p_t` with `s < t`, the Markov property makes the state
  constant on `[s, t]`, hence a critical point, hence the critical point of Lemma D.1
  `lem:uniqueSSpp`; backward uniqueness of solutions (Lipschitz field) then puts the state at
  the critical point already at `t = 0`, contradicting `p̂ < p*`.
-/

open Set Filter Topology Metric

noncomputable section

namespace RevealingRR.Symmetric

/-! ## Problem 1 `prob:ODEsyme` -/

/-- **Problem 1 (`prob:ODEsyme`)**, normalization `v = a = 1`: `(e¹, e⁰, p)` solves (27)–(29) on
`t ≥ 0` (right derivative at `0`, two-sided for `t > 0`), `p₀ = p̂`, the constraints
`e¹ ∈ (0,1)`, `e⁰ ∈ (0, 1 − e¹)`, `p ∈ [0,1)` hold for all `t ≥ 0`, and strategies are Markov:
`e¹_t = E¹(p_t)`, `e⁰_t = E⁰(p_t)` for some functions `E¹`, `E⁰`. -/
structure Prob1Sol (r ph : ℝ) (e1 e0 p : ℝ → ℝ) : Prop where
  d1 : ∀ t, 0 ≤ t → HasDerivWithinAt e1 (F1 r (e1 t) (e0 t) (p t)) (Ici 0) t
  d0 : ∀ t, 0 ≤ t → HasDerivWithinAt e0 (F0 r (e1 t) (e0 t) (p t)) (Ici 0) t
  dp : ∀ t, 0 ≤ t → HasDerivWithinAt p (Fp r (e1 t) (e0 t) (p t)) (Ici 0) t
  init : p 0 = ph
  cons : ∀ t, 0 ≤ t → 0 < e1 t ∧ e1 t < 1 ∧ 0 < e0 t ∧ e0 t < 1 - e1 t ∧ 0 ≤ p t ∧ p t < 1
  markov : ∃ E1 E0 : ℝ → ℝ, ∀ t, 0 ≤ t → e1 t = E1 (p t) ∧ e0 t = E0 (p t)

/-- The state `(e¹, e⁰, p)` as a vector of `ℝ³ = Fin 3 → ℝ`, coordinates ordered as in `vf`. -/
def vec3 (a b c : ℝ) : Fin 3 → ℝ := ![a, b, c]

@[simp] theorem vec3_0 (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_1 (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_2 (a b c : ℝ) : vec3 a b c 2 = c := rfl

theorem vf_vec3 (r a b c : ℝ) :
    vf r (vec3 a b c) = vec3 (F1 r a b c) (F0 r a b c) (Fp r a b c) := rfl

theorem vec3_eta (x : Fin 3 → ℝ) : vec3 (x 0) (x 1) (x 2) = x := by
  funext i; fin_cases i <;> rfl

theorem vec3_inj {a b c a' b' c' : ℝ} (h : vec3 a b c = vec3 a' b' c') :
    a = a' ∧ b = b' ∧ c = c' :=
  ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

/-- The vector field (27)–(29) is smooth (it is polynomial). -/
theorem vf_contDiff (r : ℝ) : ContDiff ℝ 1 (vf r) := by
  refine contDiff_pi.2 fun i => ?_
  have h0 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 0) := by fun_prop
  have h1 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 1) := by fun_prop
  have h2 : ContDiff ℝ 1 (fun x : Fin 3 → ℝ => x 2) := by fun_prop
  fin_cases i
  · exact ((h0.pow 2).const_smul (1 / 2 : ℝ)).sub ((contDiff_const.add (h2.mul h0)).mul
      (contDiff_const.sub h0))
  · exact (((h1.pow 2).const_smul (1 / 2 : ℝ)).sub ((h0.pow 2).const_smul (1 / 2 : ℝ))).add
      ((contDiff_const.add (h2.mul h0)).mul h1)
  · exact (contDiff_const.sub h2).mul (h1.sub (h2.mul h0))

/-- Componentwise derivatives give the derivative of the state vector. -/
theorem hasDerivWithinAt_vec3 {e1 e0 p : ℝ → ℝ} {d1 d0 dp t : ℝ} {s : Set ℝ}
    (h1 : HasDerivWithinAt e1 d1 s t) (h0 : HasDerivWithinAt e0 d0 s t)
    (hp : HasDerivWithinAt p dp s t) :
    HasDerivWithinAt (fun u => vec3 (e1 u) (e0 u) (p u)) (vec3 d1 d0 dp) s t := by
  refine hasDerivWithinAt_pi.2 fun i => ?_
  fin_cases i
  · exact h1
  · exact h0
  · exact hp

theorem hasDerivWithinAt_of_vec3 {X : ℝ → Fin 3 → ℝ} {D : Fin 3 → ℝ} {t : ℝ} {s : Set ℝ}
    (h : HasDerivWithinAt X D s t) (i : Fin 3) :
    HasDerivWithinAt (fun u => X u i) (D i) s t :=
  hasDerivWithinAt_pi.1 h i

namespace Prob1Sol

variable {r ph : ℝ} {e1 e0 p : ℝ → ℝ}

/-- The state vector of a trajectory. -/
abbrev X (e1 e0 p : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ := vec3 (e1 t) (e0 t) (p t)

theorem hasDerivAt_e1 (h : Prob1Sol r ph e1 e0 p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt e1 (F1 r (e1 t) (e0 t) (p t)) t :=
  (h.d1 t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem hasDerivAt_e0 (h : Prob1Sol r ph e1 e0 p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt e0 (F0 r (e1 t) (e0 t) (p t)) t :=
  (h.d0 t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem hasDerivAt_p (h : Prob1Sol r ph e1 e0 p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt p (Fp r (e1 t) (e0 t) (p t)) t :=
  (h.dp t ht.le).hasDerivAt (Ici_mem_nhds ht)

theorem cont_e1 (h : Prob1Sol r ph e1 e0 p) : ContinuousOn e1 (Ici 0) :=
  fun t ht => (h.d1 t ht).continuousWithinAt

theorem cont_e0 (h : Prob1Sol r ph e1 e0 p) : ContinuousOn e0 (Ici 0) :=
  fun t ht => (h.d0 t ht).continuousWithinAt

theorem cont_p (h : Prob1Sol r ph e1 e0 p) : ContinuousOn p (Ici 0) :=
  fun t ht => (h.dp t ht).continuousWithinAt

theorem vec_deriv (h : Prob1Sol r ph e1 e0 p) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (X e1 e0 p) (vf r (X e1 e0 p t)) (Ici 0) t := by
  rw [vf_vec3]; exact hasDerivWithinAt_vec3 (h.d1 t ht) (h.d0 t ht) (h.dp t ht)

theorem vec_cont (h : Prob1Sol r ph e1 e0 p) : ContinuousOn (X e1 e0 p) (Ici 0) :=
  fun _ ht => (h.vec_deriv ht).continuousWithinAt

theorem vec_hasDerivAt (h : Prob1Sol r ph e1 e0 p) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (X e1 e0 p) (vf r (X e1 e0 p t)) t :=
  (h.vec_deriv ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- The time-shifted trajectory `t ↦ x(t + s)`, `s ≥ 0`, is again a solution of Problem 1 `prob:ODEsyme`, with
prior `p_s`. -/
theorem shift (h : Prob1Sol r ph e1 e0 p) {s : ℝ} (hs : 0 ≤ s) :
    Prob1Sol r (p s) (fun t => e1 (t + s)) (fun t => e0 (t + s)) (fun t => p (t + s)) := by
  have key : ∀ (f : ℝ → ℝ) (F : ℝ → ℝ), (∀ t, 0 ≤ t → HasDerivWithinAt f (F t) (Ici 0) t) →
      ∀ t, 0 ≤ t → HasDerivWithinAt (fun u => f (u + s)) (F (t + s)) (Ici 0) t := by
    intro f F hf t ht
    have h1 := hf (t + s) (by linarith)
    have hmap : MapsTo (fun u => u + s) (Ici 0) (Ici 0) := fun u hu => by
      simp only [mem_Ici] at hu ⊢; linarith
    have := h1.comp t ((hasDerivAt_id t).add_const s).hasDerivWithinAt hmap
    simpa [Function.comp_def] using this
  obtain ⟨E1, E0, hE⟩ := h.markov
  refine ⟨key e1 _ h.d1, key e0 _ h.d0, key p _ h.dp, by simp, fun t ht => h.cons _ (by linarith),
    ⟨E1, E0, fun t ht => hE _ (by linarith)⟩⟩

end Prob1Sol

/-- A strictly increasing belief path makes any strategy Markov: `E^k := e^k ∘ p⁻¹`. -/
theorem markov_of_injOn {e1 e0 p : ℝ → ℝ} (hp : InjOn p (Ici 0)) :
    ∃ E1 E0 : ℝ → ℝ, ∀ t, 0 ≤ t → e1 t = E1 (p t) ∧ e0 t = E0 (p t) := by
  refine ⟨fun q => e1 (Function.invFunOn p (Ici 0) q),
    fun q => e0 (Function.invFunOn p (Ici 0) q), fun t ht => ?_⟩
  have := hp.leftInvOn_invFunOn (mem_Ici.2 ht)
  simp only [this, and_self]

/-! ## "Markov ⇒ monotone", two-sided form

Proved once in `Common.lean` (`RevealingRR.monotoneOn_or_antitoneOn_of_autonomous`). -/

@[deprecated RevealingRR.monotoneOn_or_antitoneOn_of_autonomous (since := "2026-10-29")]
alias monotone_or_antitone_of_autonomous := RevealingRR.monotoneOn_or_antitoneOn_of_autonomous

/-! ## Lemma SD.3 (`lem:bothConv`) -/

/-- **Core of Lemma SD.3 `lem:bothConv`.** Let `ω^t → ω^∞` uniformly on `[0,1]`, `ω^∞` continuous, negative to
the left of `z_∞` and positive to its right on `[0,1]`. If `ż = ω^t(z)` with `z_t ∈ [0,1]` for
`t ≥ 0`, then `z_t → z_∞`. -/
theorem bothConv_of_sign {ω : ℝ → ℝ → ℝ} {ωinf z : ℝ → ℝ} {zinf : ℝ}
    (hunif : TendstoUniformlyOn ω ωinf atTop (Icc 0 1)) (hcont : ContinuousOn ωinf (Icc 0 1))
    (hneg : ∀ y ∈ Icc (0 : ℝ) 1, y < zinf → ωinf y < 0)
    (hpos : ∀ y ∈ Icc (0 : ℝ) 1, zinf < y → 0 < ωinf y)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (ω t (z t)) (Ici 0) t)
    (hzI : ∀ t, 0 ≤ t → z t ∈ Icc (0 : ℝ) 1) :
    Tendsto z atTop (𝓝 zinf) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := Icc (0 : ℝ) 1 ∩ {y | ε ≤ |y - zinf|} with hKdef
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_id.sub
      continuous_const).abs)
  rcases K.eq_empty_or_nonempty with hK | hK
  · refine ⟨0, fun t ht => ?_⟩
    rw [Real.dist_eq]
    by_contra hge
    have : z t ∈ K := ⟨hzI t ht, not_lt.1 hge⟩
    rw [hK] at this; exact this
  obtain ⟨y0, hy0, hmin⟩ := hKc.exists_isMinOn hK ((hcont.mono inter_subset_left).abs)
  have hy0ne : ωinf y0 ≠ 0 := by
    have hne : y0 ≠ zinf := by
      intro he; have := hy0.2; simp only [mem_ofPred_eq, he, sub_self, abs_zero] at this; linarith
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hneg y0 hy0.1 h).ne
    · exact (hpos y0 hy0.1 h).ne'
  set L := |ωinf y0| / 2
  have hL : 0 < L := by positivity
  have hbig : ∀ y ∈ K, 2 * L ≤ |ωinf y| := fun y hy => by
    have : |ωinf y0| ≤ |ωinf y| := hmin hy
    simp only [L]; linarith
  obtain ⟨τ, hτ⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 hunif L hL)
  refine ⟨max τ 0, fun t ht => ?_⟩
  have htτ : τ ≤ t := le_trans (le_max_left _ _) ht
  have ht0 : 0 ≤ t := le_trans (le_max_right _ _) ht
  rw [Real.dist_eq]
  by_contra hge
  push Not at hge
  have hzt := hzI t ht0
  set T := 2 / L
  have hT : 0 < T := by positivity
  have hLT : L * T = 2 := by simp only [T]; field_simp
  have hcz : ContinuousOn z (Icc t (t + T)) := fun u hu =>
    ((hz u (by linarith [hu.1])).continuousWithinAt).mono
      (fun v hv => mem_Ici.2 (by linarith [hv.1]))
  have hdz : ∀ u ∈ Ico t (t + T), HasDerivWithinAt z (ω u (z u)) (Ici u) u := fun u hu =>
    (hz u (by linarith [hu.1])).mono (fun v hv => mem_Ici.2 (by linarith [hu.1, mem_Ici.1 hv]))
  have hclose : ∀ u, t ≤ u → |ω u (z u) - ωinf (z u)| < L := fun u hu => by
    have := hτ u (le_trans htτ hu) (z u) (hzI u (by linarith))
    rwa [Real.dist_eq, abs_sub_comm] at this
  rcases le_or_gt (z t) zinf with hlt | hgt
  · -- below: `z` decreases at rate `L` and leaves `[0,1]`
    have hlow : z t ≤ zinf - ε := by
      have : zinf - z t = |z t - zinf| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hcomp := image_le_of_deriv_right_lt_deriv_boundary' (a := t) (b := t + T) hcz hdz
      (B := fun u => z t - L * (u - t)) (B' := fun _ => -L) (by simp)
      (by fun_prop) (fun u _ => by
        have := ((hasDerivAt_id u).sub_const t).const_mul L |>.const_sub (z t)
        simpa using this.hasDerivWithinAt)
      (fun u hu hzu => by
        have hzuK : z u ∈ K := by
          refine ⟨hzI u (by linarith [hu.1]), ?_⟩
          have : z u ≤ zinf - ε := by
            rw [hzu]; nlinarith [mul_nonneg hL.le (by linarith [hu.1] : (0 : ℝ) ≤ u - t)]
          simp only [mem_ofPred_eq]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        have hn : ωinf (z u) < 0 := hneg _ hzuK.1 (by
          have : z u ≤ zinf - ε := by
            rw [hzu]; nlinarith [mul_nonneg hL.le (by linarith [hu.1] : (0 : ℝ) ≤ u - t)]
          linarith)
        have h2 := hbig _ hzuK
        rw [abs_of_neg hn] at h2
        have h3 := hclose u hu.1
        have := (abs_lt.1 h3).2
        linarith)
      (right_mem_Icc.2 (by linarith))
    have := (hzI (t + T) (by linarith)).1
    simp only [add_sub_cancel_left] at hcomp
    linarith [hzt.2]
  · -- above: `z` increases at rate `L` and leaves `[0,1]`
    have hhigh : zinf + ε ≤ z t := by
      have : z t - zinf = |z t - zinf| := by rw [abs_of_nonneg (by linarith)]
      linarith
    have hcomp := image_le_of_deriv_right_lt_deriv_boundary' (a := t) (b := t + T)
      (f := fun u => z t + L * (u - t)) (f' := fun _ => L) (by fun_prop)
      (fun u _ => by
        have := ((hasDerivAt_id u).sub_const t).const_mul L |>.const_add (z t)
        simpa using this.hasDerivWithinAt)
      (B := z) (B' := fun u => ω u (z u)) (by simp) hcz hdz
      (fun u hu hzu => by
        have hzu' : z t + L * (u - t) = z u := hzu
        have hzuK : z u ∈ K := by
          refine ⟨hzI u (by linarith [hu.1]), ?_⟩
          have : zinf + ε ≤ z u := by
            rw [← hzu']; nlinarith [mul_nonneg hL.le (by linarith [hu.1] : (0 : ℝ) ≤ u - t)]
          simp only [mem_ofPred_eq]; rw [abs_of_nonneg (by linarith)]; linarith
        have hp : 0 < ωinf (z u) := hpos _ hzuK.1 (by
          have : zinf + ε ≤ z u := by
            rw [← hzu']; nlinarith [mul_nonneg hL.le (by linarith [hu.1] : (0 : ℝ) ≤ u - t)]
          linarith)
        have h2 := hbig _ hzuK
        rw [abs_of_pos hp] at h2
        have h3 := hclose u hu.1
        have := (abs_lt.1 h3).1
        linarith)
      (right_mem_Icc.2 (by linarith))
    have := (hzI (t + T) (by linarith)).2
    simp only [add_sub_cancel_left] at hcomp
    linarith [hzt.1]

/-- **Lemma SD.3 (`lem:bothConv`).** Let `ω^t` converge uniformly on `[0,1]` to a continuous
`ω^∞` that has a unique root `z_∞ ∈ [0,1]` there, with `(ω^∞)'(z_∞) > 0`. If `ż_t = ω^t(z_t)` with
`z_t ∈ [0,1]` for all `t ≥ 0`, then `z_t → z_∞`. (The paper also assumes each `ω^t` is `C¹`;
that is not needed.) -/
theorem lem_bothConv {ω : ℝ → ℝ → ℝ} {ωinf z : ℝ → ℝ} {zinf d : ℝ}
    (hunif : TendstoUniformlyOn ω ωinf atTop (Icc 0 1)) (hcont : ContinuousOn ωinf (Icc 0 1))
    (hzinf : zinf ∈ Icc (0 : ℝ) 1) (hroot : ωinf zinf = 0)
    (huniq : ∀ y ∈ Icc (0 : ℝ) 1, ωinf y = 0 → y = zinf)
    (hderiv : HasDerivAt ωinf d zinf) (hd : 0 < d)
    (hz : ∀ t, 0 ≤ t → HasDerivWithinAt z (ω t (z t)) (Ici 0) t)
    (hzI : ∀ t, 0 ≤ t → z t ∈ Icc (0 : ℝ) 1) :
    Tendsto z atTop (𝓝 zinf) := by
  -- the sign pattern of `ω^∞` from the derivative, the unique root and the IVT
  have hslope := hasDerivAt_iff_tendsto_slope.1 hderiv
  have hev : ∀ᶠ y in 𝓝[≠] zinf, 0 < slope ωinf zinf y := hslope.eventually (lt_mem_nhds hd)
  have hright : ∀ᶠ y in 𝓝[>] zinf, 0 < ωinf y := by
    filter_upwards [nhdsWithin_mono _
      (fun y (hy : y ∈ Ioi zinf) => show y ∈ ({zinf}ᶜ : Set ℝ) from ne_of_gt hy) hev,
      self_mem_nhdsWithin] with y hy (hy' : zinf < y)
    rw [slope_def_field, hroot, sub_zero] at hy
    exact (div_pos_iff_of_pos_right (sub_pos.2 hy')).1 hy
  have hleft : ∀ᶠ y in 𝓝[<] zinf, ωinf y < 0 := by
    filter_upwards [nhdsWithin_mono _
      (fun y (hy : y ∈ Iio zinf) => show y ∈ ({zinf}ᶜ : Set ℝ) from ne_of_lt hy) hev,
      self_mem_nhdsWithin] with y hy (hy' : y < zinf)
    rw [slope_def_field, hroot, sub_zero] at hy
    rcases div_pos_iff.1 hy with ⟨-, h2⟩ | ⟨h1, -⟩
    · linarith
    · exact h1
  refine bothConv_of_sign hunif hcont ?_ ?_ hz hzI
  · intro y hy hyz
    by_contra hc
    push Not at hc
    -- a point slightly left of `z_∞` where `ω^∞ < 0`
    obtain ⟨w, hw1, hw2⟩ := (hleft.and (Ioo_mem_nhdsLT hyz)).exists
    have hroot' : ∃ c ∈ Icc y w, ωinf c = 0 := by
      have hcw : ContinuousOn ωinf (Icc y w) :=
        hcont.mono (Icc_subset_Icc hy.1 (by linarith [hw2.2, hzinf.2]))
      obtain ⟨c, hc', hc''⟩ := intermediate_value_Icc' hw2.1.le hcw ⟨hw1.le, hc⟩
      exact ⟨c, hc', hc''⟩
    obtain ⟨c, hc1, hc2⟩ := hroot'
    have := huniq c ⟨le_trans hy.1 hc1.1, by linarith [hc1.2, hw2.2, hzinf.2]⟩ hc2
    linarith [hc1.2, hw2.2]
  · intro y hy hyz
    by_contra hc
    push Not at hc
    obtain ⟨w, hw1, hw2⟩ := (hright.and (Ioo_mem_nhdsGT hyz)).exists
    have hcw : ContinuousOn ωinf (Icc w y) :=
      hcont.mono (Icc_subset_Icc (by linarith [hw2.1, hzinf.1]) hy.2)
    obtain ⟨c, hc1, hc2⟩ := intermediate_value_Icc' hw2.2.le hcw ⟨hc, hw1.le⟩
    have := huniq c ⟨by linarith [hc1.1, hw2.1, hzinf.1], le_trans hc1.2 hy.2⟩ hc2
    linarith [hc1.1, hw2.1]

/-! ## Lemma D.3 (`lem:SalltoSS`) -/

/-- A monotone or antitone path with values in `[0, 1]` converges. -/
theorem exists_tendsto_of_monotone_or_antitone {p : ℝ → ℝ}
    (hm : MonotoneOn p (Ici 0) ∨ AntitoneOn p (Ici 0)) (hb : ∀ t, 0 ≤ t → p t ∈ Icc (0 : ℝ) 1) :
    ∃ L, Tendsto p atTop (𝓝 L) := by
  set q : ℝ → ℝ := fun t => p (max t 0)
  have hbdd : BddAbove (range q) := ⟨1, by rintro _ ⟨t, rfl⟩; exact (hb _ (le_max_right _ _)).2⟩
  have hbdd' : BddBelow (range q) := ⟨0, by rintro _ ⟨t, rfl⟩; exact (hb _ (le_max_right _ _)).1⟩
  have hpq : q =ᶠ[atTop] p :=
    eventually_atTop.2 ⟨0, fun t ht => by simp only [q, max_eq_left ht]⟩
  rcases hm with hm | hm
  · have hq : Monotone q := fun a b hab =>
      hm (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
    exact ⟨_, (tendsto_atTop_ciSup hq hbdd).congr' hpq⟩
  · have hq : Antitone q := fun a b hab =>
      hm (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _)) (max_le_max hab le_rfl)
    exact ⟨_, (tendsto_atTop_ciInf hq hbdd').congr' hpq⟩

/-- Uniform convergence on `[0,1]` from a uniform bound that tends to `0`. -/
theorem tendstoUniformlyOn_of_bound {ω : ℝ → ℝ → ℝ} {ωinf g : ℝ → ℝ}
    (hb : ∀ t, ∀ z ∈ Icc (0 : ℝ) 1, |ω t z - ωinf z| ≤ g t) (hg : Tendsto g atTop (𝓝 0)) :
    TendstoUniformlyOn ω ωinf atTop (Icc 0 1) := by
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  filter_upwards [hg.eventually (gt_mem_nhds hε)] with t ht z hz
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hb t z hz) ht

/-- The constant vector at a critical point is a rest point of `vf`. -/
theorem vf_crit {r e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps) :
    vf r (vec3 e1s e0s ps) = 0 := by
  rw [vf_vec3, hcrit.1, hcrit.2.1, hcrit.2.2]
  funext i; fin_cases i <;> rfl

/-- A solution of Problem 1 `prob:ODEsyme` that is at the critical point at some time `s ≥ 0` was there already
at `t = 0` (backward uniqueness). -/
theorem Prob1Sol.eq_crit_zero {r ph : ℝ} {e1 e0 p : ℝ → ℝ} (h : Prob1Sol r ph e1 e0 p)
    {e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps) {s : ℝ} (hs : 0 ≤ s)
    (hXs : Prob1Sol.X e1 e0 p s = vec3 e1s e0s ps) :
    Prob1Sol.X e1 e0 p 0 = vec3 e1s e0s ps := by
  have := ode_unique_left (vf_contDiff r) (a := 0) (b := s) (x := Prob1Sol.X e1 e0 p)
    (y := fun _ => vec3 e1s e0s ps) (h.vec_cont.mono Icc_subset_Ici_self)
    (fun t ht => (h.vec_hasDerivAt ht.1).hasDerivWithinAt) continuousOn_const
    (fun t _ => by rw [vf_crit hcrit]; exact hasDerivWithinAt_const _ _ _) hXs
  exact this (left_mem_Icc.2 hs)
/-- **Lemma D.3 (`lem:SalltoSS`).** Every solution of Problem 1 `prob:ODEsyme` converges to the
critical point `(e¹_*, e⁰_*, p_*)` (any critical point with `e¹_* > 0`, `p_* ∈ [0,1)`, which by
Lemma D.1 `lem:uniqueSSpp` is the one), and if `p̂ < p_*` the belief is strictly increasing. Proof:
the paper's, step by step as in the module docstring; Lemma SD.3 `lem:bothConv` is used in the form
`bothConv_of_sign`. -/
theorem lem_SalltoSS {r : ℝ} (hr : 0 < r) {ph : ℝ} {e1 e0 p : ℝ → ℝ}
    (h : Prob1Sol r ph e1 e0 p) {e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) :
    Tendsto e1 atTop (𝓝 e1s) ∧ Tendsto e0 atTop (𝓝 e0s) ∧ Tendsto p atTop (𝓝 ps) ∧
      (ph < ps → StrictMonoOn p (Ici 0)) := by
  obtain ⟨E1, E0, hE⟩ := h.markov
  -- Step 1: Markov ⇒ `p` monotone or antitone
  have hmono : MonotoneOn p (Ici 0) ∨ AntitoneOn p (Ici 0) := by
    refine RevealingRR.monotoneOn_or_antitoneOn_of_autonomous
      (Φ := fun q => Fp r (E1 q) (E0 q) q) h.cont_p ?_
    intro t ht
    have := (h.dp t ht).mono (Ici_subset_Ici.2 ht)
    obtain ⟨h1, h0⟩ := hE t ht
    rw [h1, h0] at this
    exact this
  -- Step 2: `p` converges
  obtain ⟨pinf, hpinf⟩ := exists_tendsto_of_monotone_or_antitone hmono
    (fun t ht => ⟨(h.cons t ht).2.2.2.2.1, (h.cons t ht).2.2.2.2.2.le⟩)
  have hpinf0 : 0 ≤ pinf :=
    ge_of_tendsto hpinf (eventually_atTop.2 ⟨0, fun t ht => (h.cons t ht).2.2.2.2.1⟩)
  have hpinf1 : pinf ≤ 1 :=
    le_of_tendsto hpinf (eventually_atTop.2 ⟨0, fun t ht => (h.cons t ht).2.2.2.2.2.le⟩)
  -- Step 3: `e¹` converges (Lemma SD.3 `lem:bothConv` with `κ¹`)
  set a1 : ℝ := 1 / 2 + pinf
  set b1 : ℝ := r - pinf
  set e1inf := posRoot a1 b1 (-r)
  have ha1 : 0 < a1 := by simp only [a1]; linarith
  have hc1 : -r < 0 := by linarith
  obtain ⟨he1pos, he1root⟩ := posRoot_spec ha1 hc1
  have he1lt : e1inf < 1 :=
    (quad_pos_iff ha1 hc1 he1pos he1root zero_le_one).1 (by simp only [a1, b1]; linarith)
  have he1 : Tendsto e1 atTop (𝓝 e1inf) := by
    refine bothConv_of_sign (ω := fun t z => 1 / 2 * z ^ 2 - (r + p t * z) * (1 - z))
      (ωinf := fun z => a1 * z ^ 2 + b1 * z + -r) ?_ (by fun_prop) ?_ ?_ (fun t ht => h.d1 t ht)
      (fun t ht => ⟨(h.cons t ht).1.le, (h.cons t ht).2.1.le⟩)
    · refine tendstoUniformlyOn_of_bound (g := fun t => |p t - pinf|) (fun t z hz => ?_) ?_
      · have hz' : |z ^ 2 - z| ≤ 1 := by
          rw [abs_le]; constructor <;> nlinarith [hz.1, hz.2]
        have : 1 / 2 * z ^ 2 - (r + p t * z) * (1 - z) - (a1 * z ^ 2 + b1 * z + -r) =
            (p t - pinf) * (z ^ 2 - z) := by simp only [a1, b1]; ring
        rw [this, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hz'
      · simpa using (hpinf.sub_const pinf).abs
    · exact fun y hy hlt => (quad_neg_iff ha1 hc1 he1pos he1root hy.1).2 hlt
    · exact fun y hy hlt => (quad_pos_iff ha1 hc1 he1pos he1root hy.1).2 hlt
  -- Step 4: `e⁰` converges (Lemma SD.3 `lem:bothConv` with `κ⁰`)
  set b0 : ℝ := r + pinf * e1inf
  set c0 : ℝ := -(1 / 2 * e1inf ^ 2)
  set e0inf := posRoot (1 / 2) b0 c0
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hc0 : c0 < 0 := by simp only [c0]; nlinarith
  obtain ⟨he0pos, he0root⟩ := posRoot_spec ha0 hc0
  have he0lt : e0inf < e1inf :=
    (quad_pos_iff ha0 hc0 he0pos he0root he1pos.le).1 (by
      simp only [b0, c0]; nlinarith [mul_nonneg hpinf0 he1pos.le])
  have he0 : Tendsto e0 atTop (𝓝 e0inf) := by
    refine bothConv_of_sign
      (ω := fun t z => 1 / 2 * z ^ 2 - 1 / 2 * e1 t ^ 2 + (r + p t * e1 t) * z)
      (ωinf := fun z => 1 / 2 * z ^ 2 + b0 * z + c0) ?_ (by fun_prop) ?_ ?_
      (fun t ht => h.d0 t ht) (fun t ht => ⟨(h.cons t ht).2.2.1.le, by
        linarith [(h.cons t ht).2.2.2.1, (h.cons t ht).1]⟩)
    · refine tendstoUniformlyOn_of_bound
        (g := fun t => 1 / 2 * |e1 t ^ 2 - e1inf ^ 2| + |p t * e1 t - pinf * e1inf|)
        (fun t z hz => ?_) ?_
      · have : 1 / 2 * z ^ 2 - 1 / 2 * e1 t ^ 2 + (r + p t * e1 t) * z -
            (1 / 2 * z ^ 2 + b0 * z + c0) =
            -(1 / 2 * (e1 t ^ 2 - e1inf ^ 2)) + (p t * e1 t - pinf * e1inf) * z := by
          simp only [b0, c0]; ring
        rw [this]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_neg, abs_mul]; norm_num
        · rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (by rw [abs_of_nonneg hz.1]; exact hz.2)
      · have h1 : Tendsto (fun t => e1 t ^ 2 - e1inf ^ 2) atTop (𝓝 0) := by
          have := (he1.pow 2).sub_const (e1inf ^ 2); rwa [sub_self] at this
        have h2 : Tendsto (fun t => p t * e1 t - pinf * e1inf) atTop (𝓝 0) := by
          have := (hpinf.mul he1).sub_const (pinf * e1inf); rwa [sub_self] at this
        have := (h1.abs.const_mul (1 / 2)).add h2.abs
        simp only [abs_zero, mul_zero, add_zero] at this
        exact this
    · exact fun y hy hlt => (quad_neg_iff ha0 hc0 he0pos he0root hy.1).2 hlt
    · exact fun y hy hlt => (quad_pos_iff ha0 hc0 he0pos he0root hy.1).2 hlt
  -- Step 5: `ṗ → 0`
  have hFp : Fp r e1inf e0inf pinf = 0 := by
    refine eq_zero_of_tendsto_atTop (z := p) (z' := fun t => Fp r (e1 t) (e0 t) (p t)) (T := 0)
      (fun t ht => h.hasDerivAt_p ht) hpinf ?_
    simp only [Fp]
    exact (tendsto_const_nhds.sub hpinf).mul (he0.sub (hpinf.mul he1))
  -- Step 6: `p_∞ < 1`
  have hpinf_lt : pinf < 1 := by
    by_contra hge
    have hp1 : pinf = 1 := le_antisymm hpinf1 (not_lt.1 hge)
    have hlim : Tendsto (fun t => e0 t - p t * e1 t) atTop (𝓝 (e0inf - pinf * e1inf)) :=
      he0.sub (hpinf.mul he1)
    have hneg : e0inf - pinf * e1inf < 0 := by rw [hp1]; linarith
    obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hneg))
    set T' := max T 1
    have hanti : AntitoneOn p (Ici T') := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici T')
        (h.cont_p.mono (Ici_subset_Ici.2 (by simp [T']))) (f' := fun t => Fp r (e1 t) (e0 t) (p t))
        (fun t ht => by
          rw [interior_Ici] at ht
          exact (h.hasDerivAt_p (by linarith [mem_Ioi.1 ht, le_max_right T 1])).hasDerivWithinAt)
        (fun t ht => by
          rw [interior_Ici] at ht
          have ht' : T' < t := ht
          simp only [Fp]
          exact mul_nonpos_of_nonneg_of_nonpos
            (by linarith [(h.cons t (by linarith [le_max_right T 1])).2.2.2.2.2])
            (hT t (by linarith [le_max_left T 1])).le)
    have : pinf ≤ p T' := le_of_tendsto hpinf (eventually_atTop.2 ⟨T', fun t ht =>
      hanti (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht⟩)
    linarith [(h.cons T' (by simp [T'])).2.2.2.2.2]
  -- Step 7: the limit is the critical point
  have hcinf : IsCritical r e1inf e0inf pinf := by
    refine ⟨?_, ?_, hFp⟩
    · simp only [F1]; linear_combination he1root
    · simp only [F0]; linear_combination he0root
  obtain ⟨q1, q0, qp⟩ := critical_unique hr hcinf he1pos hpinf0 hpinf_lt hcrit he1s hps0 hps1
  rw [q1] at he1; rw [q0] at he0; rw [qp] at hpinf
  refine ⟨he1, he0, hpinf, fun hph => ?_⟩
  -- Step 8: strict monotonicity
  have hmon : MonotoneOn p (Ici 0) := by
    rcases hmono with hm | ha
    · exact hm
    · exfalso
      have : ps ≤ ph := le_of_tendsto hpinf (eventually_atTop.2 ⟨0, fun t ht => by
        rw [← h.init]; exact ha (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht⟩)
      linarith
  intro s hs t ht hst
  by_contra hle
  have heq : p s = p t := le_antisymm (hmon hs ht hst.le) (not_lt.1 hle)
  have hs0 : 0 ≤ s := hs
  have hconst : ∀ u ∈ Icc s t, e1 u = e1 s ∧ e0 u = e0 s ∧ p u = p s := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu.1
    have hpu : p u = p s :=
      le_antisymm (heq ▸ hmon (mem_Ici.2 hu0) ht hu.2) (hmon hs (mem_Ici.2 hu0) hu.1)
    obtain ⟨a1', a0'⟩ := hE u hu0
    obtain ⟨b1', b0'⟩ := hE s hs0
    exact ⟨by rw [a1', b1', hpu], by rw [a0', b0', hpu], hpu⟩
  set u := (s + t) / 2
  have hu : u ∈ Ioo s t := ⟨by simp only [u]; linarith, by simp only [u]; linarith⟩
  have hu0 : 0 < u := lt_of_le_of_lt hs0 hu.1
  have hnear : Ioo s t ∈ 𝓝 u := Ioo_mem_nhds hu.1 hu.2
  have hz : ∀ (f : ℝ → ℝ) (d : ℝ), HasDerivAt f d u → (∀ v ∈ Icc s t, f v = f s) → d = 0 := by
    intro f d hf hfc
    have : HasDerivAt f 0 u := (hasDerivAt_const u (f s)).congr_of_eventuallyEq
      (Filter.mem_of_superset hnear fun v hv => hfc v (Ioo_subset_Icc_self hv))
    exact hf.unique this
  have hF1 := hz e1 _ (h.hasDerivAt_e1 hu0) fun v hv => (hconst v hv).1
  have hF0 := hz e0 _ (h.hasDerivAt_e0 hu0) fun v hv => (hconst v hv).2.1
  have hFp' := hz p _ (h.hasDerivAt_p hu0) fun v hv => (hconst v hv).2.2
  obtain ⟨c1u, c0u, cpu⟩ := hconst u (Ioo_subset_Icc_self hu)
  rw [c1u, c0u, cpu] at hF1 hF0 hFp'
  have hcs : IsCritical r (e1 s) (e0 s) (p s) := ⟨hF1, hF0, hFp'⟩
  obtain ⟨s1, s0, sp⟩ := critical_unique hr hcs (h.cons s hs0).1 (h.cons s hs0).2.2.2.2.1
    (h.cons s hs0).2.2.2.2.2 hcrit he1s hps0 hps1
  have hX0 := h.eq_crit_zero hcrit hs0 (by simp only [Prob1Sol.X]; rw [s1, s0, sp])
  have := congrFun hX0 2
  simp only [Prob1Sol.X, vec3_2] at this
  rw [h.init] at this
  linarith

end RevealingRR.Symmetric

end
