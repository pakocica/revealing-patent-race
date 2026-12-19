import RevealingRR.Symmetric

/-!
# Isocline analysis for the symmetric game (Section SD.1 `sec:monotonicity`)

Lemmas SD.5 (`lem:alpha`) and SD.6 (`lem:beta`), and the algebraic core of the proof of
Lemma SD.7 (`lem:e0e1slope`, Claim 2). Normalization `v = a = 1`, discount rate `r = ρ`.

## What is taken as given

The Markov solution of Problem 1 `prob:ODEsyme` enters through the functions `E1 = E¹_S`, `E0 = E⁰_S` of the
belief `p` on `[p̃, p_*]`, with these modelling inputs as explicit hypotheses:

* `E1` solves the ODE `X'(p) = ν(X(p), p) = F¹_S / F^p_S` (equation (S8), `eq:ODEe1prime`) on
  `[p̃, p_*)`, as a right derivative, with `F^p_S > 0` there (`ṗ > 0`); `E1 > 0` there and
  `E1` is continuous on `[p̃, p_*]`;
* `E0 ≥ 0` on `[p̃, p_*]` and, for SD.6, `E0` is differentiable on `[p̃, p_*]` (two-sided; the
  stable manifold is a `C¹` curve through the critical point);
* at the critical point `E1(p_*) = e¹_*`, `E0(p_*) = e⁰_*`;
* for SD.7 Claim 2 (`e0e1slope_claim2`), inequality (i) of SD.7 in the form `(E⁰_S)' ≤ 0` on
  `[p̃, p_*]`.

The isocline `Y(p; m)` is the explicit positive root of `α(·, p; m)` (`Yiso`).

## Finding

Lemma SD.5 `lem:alpha` assumes `Y'(p; m) < m` only on the open interval `(p̃, p_*)` but concludes
`(E¹_S)'(p) < m` on `[p̃, p_*)`. At `p = p̃` the paper's argument needs `Y'(p̃; m) < m` as well
(if `E¹_S(p̃) = Y(p̃; m)` and `Y'(p̃; m) = m`, nothing excludes `(E¹_S)'(p̃) = m`). We assume the
hypothesis on `[p̃, p_*)`. This is harmless: Claim 4 in the proof of SD.6 in fact yields
`Y' < m` on `[p̃, p_*)`, which is what `lem_beta` proves and passes on.
-/

open Set Filter Topology

noncomputable section

namespace RevealingRR.Symmetric

section Isocline

variable {r m : ℝ}

/-- `α(x, p; m) = F¹_S(x, e⁰, p) − m F^p_S(x, e⁰, p)` with `e⁰ = E⁰_S(p)`, in the collected
form of equation (S9) (`α = (½ + p)x² + (r − p + p(1−p)m)x − (r + (1−p)E⁰_S(p)m)`). -/
def alpha (r m e0 p x : ℝ) : ℝ :=
  (1 / 2 + p) * x ^ 2 + (r - p + p * (1 - p) * m) * x - (r + (1 - p) * e0 * m)

/-- `∂α/∂x`. -/
def alphaX (r m p x : ℝ) : ℝ := (1 + 2 * p) * x + (r - p + p * (1 - p) * m)

theorem alpha_eq (r m e0 p x : ℝ) : alpha r m e0 p x = F1 r x e0 p - m * Fp r x e0 p := by
  simp only [alpha, F1, Fp]; ring

/-- The isocline `Y(p; m)`: the positive root of `α(·, p; m)`, with `e⁰ = E⁰_S(p)`. -/
def Yiso (r m e0 p : ℝ) : ℝ :=
  posRoot (1 / 2 + p) (r - p + p * (1 - p) * m) (-(r + (1 - p) * e0 * m))

/-- **Lemma SD.5 (`lem:alpha`), first part.** For `p ∈ [0, 1]`, `m ≥ 0`, `e⁰ = E⁰_S(p) ≥ 0`,
`α(·, p; m)` has the unique positive root `Y(p; m)`, `α_x(Y, p; m) > 0`, and for `x ≥ 0`:
`α > 0 ⇔ x > Y` and `α < 0 ⇔ x < Y` (equation (S10) `eq:alpha equiv`). -/
theorem lem_alpha_root (hr : 0 < r) (hm : 0 ≤ m) {e0 p : ℝ} (he0 : 0 ≤ e0) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) :
    0 < Yiso r m e0 p ∧ alpha r m e0 p (Yiso r m e0 p) = 0 ∧ 0 < alphaX r m p (Yiso r m e0 p) ∧
      (∀ x, 0 < x → alpha r m e0 p x = 0 → x = Yiso r m e0 p) ∧
      (∀ x, 0 ≤ x → (0 < alpha r m e0 p x ↔ Yiso r m e0 p < x) ∧
        (alpha r m e0 p x < 0 ↔ x < Yiso r m e0 p)) := by
  have ha : 0 < 1 / 2 + p := by linarith
  have hc : -(r + (1 - p) * e0 * m) < 0 := by
    have : 0 ≤ (1 - p) * e0 * m := by
      apply mul_nonneg (mul_nonneg (by linarith) he0) hm
    linarith
  obtain ⟨hY, hq⟩ := posRoot_spec ha hc
  have hq' : (1 / 2 + p) * Yiso r m e0 p ^ 2 + (r - p + p * (1 - p) * m) * Yiso r m e0 p +
      -(r + (1 - p) * e0 * m) = 0 := hq
  have hY' : 0 < Yiso r m e0 p := hY
  have hslope : 0 < (1 / 2 + p) * Yiso r m e0 p + (r - p + p * (1 - p) * m) :=
    quad_slope_pos hc hY hq'
  refine ⟨hY, by simp only [alpha]; linarith, ?_, ?_, ?_⟩
  · simp only [alphaX]; nlinarith [mul_pos ha hY']
  · intro x hx hx0
    have : (1 / 2 + p) * x ^ 2 + (r - p + p * (1 - p) * m) * x + -(r + (1 - p) * e0 * m) = 0 := by
      simp only [alpha] at hx0; linarith
    rcases lt_trichotomy x (Yiso r m e0 p) with h | h | h
    · linarith [(quad_neg_iff ha hc hY hq' hx.le).2 h]
    · exact h
    · linarith [(quad_pos_iff ha hc hY hq' hx.le).2 h]
  · intro x hx
    have e : alpha r m e0 p x =
        (1 / 2 + p) * x ^ 2 + (r - p + p * (1 - p) * m) * x + -(r + (1 - p) * e0 * m) := by
      simp only [alpha]; ring
    rw [e]
    exact ⟨quad_pos_iff ha hc hY hq' hx, quad_neg_iff ha hc hY hq' hx⟩

/-- **Claim `claim:alpha star`.** At the critical point, `Y(p_*; m) = e¹_*` for every `m ≥ 0`. -/
theorem Yiso_crit (hr : 0 < r) (hm : 0 ≤ m) {e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) : Yiso r m e0s ps = e1s := by
  obtain ⟨-, he0s, -, -⟩ := hcrit.region hr he1s hps0 hps1
  obtain ⟨-, -, -, huniq, -⟩ := lem_alpha_root hr hm he0s.le hps0 hps1.le
  obtain ⟨h1, -, hp⟩ := hcrit
  refine (huniq e1s he1s ?_).symm
  rw [alpha_eq, h1, hp]; ring

/-- **Claim `claim:alpha slope`.** If `d = (E¹_S)'(p)` solves `d · F^p_S = F¹_S` at
`x = E¹_S(p) ≥ 0` with `F^p_S > 0`, then `d ≥ m ⇔ x ≥ Y(p; m)` and `d = m ⇔ x = Y(p; m)`. -/
theorem alpha_slope (hr : 0 < r) (hm : 0 ≤ m) {e0 p x d : ℝ} (he0 : 0 ≤ e0) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hx : 0 ≤ x) (hFp : 0 < Fp r x e0 p) (hode : d * Fp r x e0 p = F1 r x e0 p) :
    (m ≤ d ↔ Yiso r m e0 p ≤ x) ∧ (d = m ↔ x = Yiso r m e0 p) := by
  obtain ⟨-, -, -, -, hiff⟩ := lem_alpha_root hr hm he0 hp0 hp1
  obtain ⟨hpos, hneg⟩ := hiff x hx
  have hα : alpha r m e0 p x = (d - m) * Fp r x e0 p := by
    rw [alpha_eq, ← hode]; ring
  constructor
  · constructor
    · intro h
      by_contra hc
      have := hneg.2 (not_le.mp hc)
      rw [hα] at this
      nlinarith
    · intro h
      rcases h.lt_or_eq with h' | h'
      · have := hpos.2 h'
        rw [hα] at this
        by_contra hc
        nlinarith [mul_neg_of_neg_of_pos (by linarith : d - m < 0) hFp]
      · by_contra hc
        have hlt : d - m < 0 := by linarith [not_le.mp hc]
        have h0 : alpha r m e0 p x < 0 := by rw [hα]; exact mul_neg_of_neg_of_pos hlt hFp
        rw [← h'] at h0
        obtain ⟨-, hroot, -⟩ := lem_alpha_root hr hm he0 hp0 hp1
        linarith
  · constructor
    · intro h
      have h0 : alpha r m e0 p x = 0 := by rw [hα, h, sub_self, zero_mul]
      rcases hx.lt_or_eq with hx' | hx'
      · obtain ⟨-, -, -, huniq, -⟩ := lem_alpha_root hr hm he0 hp0 hp1
        exact huniq x hx' h0
      · exfalso
        rw [← hx'] at h0
        simp only [alpha] at h0
        have : 0 ≤ (1 - p) * e0 * m := mul_nonneg (mul_nonneg (by linarith) he0) hm
        linarith
    · intro h
      obtain ⟨-, hroot, -⟩ := lem_alpha_root hr hm he0 hp0 hp1
      rw [← h, hα] at hroot
      have := (mul_eq_zero.mp hroot).resolve_right hFp.ne'
      linarith

/-- A positive right derivative at `a` gives a point `q ∈ (a, b)` with `f q > f a`. -/
theorem exists_gt_of_rderiv_pos {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivWithinAt f f' (Ici a) a) (hpos : 0 < f') : ∃ q ∈ Ioo a b, f a < f q := by
  have hsub : Ioi a ⊆ Ici a \ {a} := fun t (ht : a < t) => ⟨le_of_lt ht, ne_of_gt ht⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono _ hsub)
  have h1 : ∀ᶠ q in 𝓝[>] a, 0 < slope f a q := ht.eventually (lt_mem_nhds hpos)
  have h2 : ∀ᶠ q in 𝓝[>] a, q ∈ Ioo a b := Ioo_mem_nhdsGT hab
  obtain ⟨q, hq1, hq2⟩ := (h1.and h2).exists
  refine ⟨q, hq2, ?_⟩
  rw [slope_def_field] at hq1
  have : 0 < q - a := by linarith [hq2.1]
  have := (div_pos_iff_of_pos_right this).mp hq1
  linarith

/-- A negative left derivative at `b` gives a point `q ∈ (a, b)` with `f q > f b`. -/
theorem exists_gt_of_lderiv_neg {f : ℝ → ℝ} {f' a b : ℝ} (hab : a < b)
    (hf : HasDerivWithinAt f f' (Iic b) b) (hneg : f' < 0) : ∃ q ∈ Ioo a b, f b < f q := by
  have hsub : Iio b ⊆ Iic b \ {b} := fun t (ht : t < b) => ⟨le_of_lt ht, ne_of_lt ht⟩
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp hf).mono_left (nhdsWithin_mono _ hsub)
  have h1 : ∀ᶠ q in 𝓝[<] b, slope f b q < 0 := ht.eventually (gt_mem_nhds hneg)
  have h2 : ∀ᶠ q in 𝓝[<] b, q ∈ Ioo a b := Ioo_mem_nhdsLT hab
  obtain ⟨q, hq1, hq2⟩ := (h1.and h2).exists
  refine ⟨q, hq2, ?_⟩
  rw [slope_def_field] at hq1
  have : q - b < 0 := by linarith [hq2.2]
  have := (div_neg_iff.mp hq1)
  rcases this with ⟨h, h'⟩ | ⟨h, h'⟩
  · linarith
  · linarith

/-- **Lemma SD.5 (`lem:alpha`), second part.** Let `E1 = E¹_S` solve `X' = ν(X, p)` on
`[p̃, p_*)` (right derivative `dE1`, `dE1 · F^p_S = F¹_S`, `F^p_S > 0`, `E1 > 0`), be continuous on
`[p̃, p_*]` with `E1(p_*) = e¹_*`, and let `E0 = E⁰_S ≥ 0` be continuous with
`E0(p_*) = e⁰_*`. If the isocline `Y(·; m)` has right derivative `dY < m` on `[p̃, p_*)`,
then `(E¹_S)'(p) < m` on `[p̃, p_*)`. (The paper assumes `Y' < m` only on `(p̃, p_*)`; see the
module docstring.) -/
theorem lem_alpha (hr : 0 < r) (hm : 0 ≤ m) {e1s e0s ps pt : ℝ}
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hpt0 : 0 ≤ pt) (hpt : pt < ps)
    (hps1 : ps < 1) {E1 E0 dE1 dY : ℝ → ℝ}
    (hE1c : ContinuousOn E1 (Icc pt ps)) (hE0c : ContinuousOn E0 (Icc pt ps))
    (hE0 : ∀ p ∈ Icc pt ps, 0 ≤ E0 p) (hE1pos : ∀ p ∈ Ico pt ps, 0 < E1 p)
    (hE1d : ∀ p ∈ Ico pt ps, HasDerivWithinAt E1 (dE1 p) (Ici p) p)
    (hFp : ∀ p ∈ Ico pt ps, 0 < Fp r (E1 p) (E0 p) p)
    (hode : ∀ p ∈ Ico pt ps, dE1 p * Fp r (E1 p) (E0 p) p = F1 r (E1 p) (E0 p) p)
    (hE1s : E1 ps = e1s) (hE0s : E0 ps = e0s)
    (hYd : ∀ p ∈ Ico pt ps, HasDerivWithinAt (fun q => Yiso r m (E0 q) q) (dY p) (Ici p) p)
    (hdY : ∀ p ∈ Ico pt ps, dY p < m) :
    ∀ p ∈ Ico pt ps, dE1 p < m := by
  set Y : ℝ → ℝ := fun q => Yiso r m (E0 q) q with hYdef
  have hps0 : 0 ≤ ps := by linarith
  -- continuity of the isocline on `[p̃, p_*]`
  have hYc : ContinuousOn Y (Icc pt ps) := by
    simp only [hYdef, Yiso, posRoot]
    refine ContinuousOn.div ?_ ?_ ?_
    · fun_prop
    · fun_prop
    · intro q hq; have := hq.1; nlinarith
  -- the slope claim at each `p ∈ [p̃, p_*)`
  have hslope : ∀ p ∈ Ico pt ps, (m ≤ dE1 p ↔ Y p ≤ E1 p) ∧ (dE1 p = m ↔ E1 p = Y p) := by
    intro p hp
    exact alpha_slope hr hm (hE0 p ⟨hp.1, hp.2.le⟩) (by linarith [hp.1]) (by linarith [hp.2])
      (hE1pos p hp).le (hFp p hp) (hode p hp)
  intro p0 hp0
  by_contra hcon
  have hge : m ≤ dE1 p0 := not_lt.mp hcon
  have hYle : Y p0 ≤ E1 p0 := ((hslope p0 hp0).1).1 hge
  have hsub : Icc p0 ps ⊆ Icc pt ps := Icc_subset_Icc_left hp0.1
  have hsub' : Ico p0 ps ⊆ Ico pt ps := Ico_subset_Ico_left hp0.1
  -- Step 1: `Y ≤ E1` on `[p₀, p_*]` (at a touching point `E1' = m > Y'`)
  have step1 : ∀ x ∈ Icc p0 ps, Y x ≤ E1 x :=
    image_le_of_deriv_right_lt_deriv_boundary' (hYc.mono hsub)
      (fun x hx => hYd x (hsub' hx)) hYle (hE1c.mono hsub) (fun x hx => hE1d x (hsub' hx))
      (fun x hx hxe => by
        have := ((hslope x (hsub' hx)).2).2 hxe.symm
        rw [this]; exact hdY x (hsub' hx))
  -- Step 2: hence `D = E1 − Y` has positive right derivative on `[p₀, p_*)`
  have hDd : ∀ x ∈ Ico p0 ps, HasDerivWithinAt (fun q => E1 q - Y q) (dE1 x - dY x) (Ici x) x :=
    fun x hx => (hE1d x (hsub' hx)).sub (hYd x (hsub' hx))
  have hDpos : ∀ x ∈ Ico p0 ps, 0 < dE1 x - dY x := by
    intro x hx
    have h1 := ((hslope x (hsub' hx)).1).2 (step1 x ⟨hx.1, hx.2.le⟩)
    linarith [hdY x (hsub' hx)]
  -- Step 3: `D` increases strictly just after `p₀`
  obtain ⟨q, hq, hDq⟩ := exists_gt_of_rderiv_pos hp0.2 (hDd p0 ⟨le_rfl, hp0.2⟩)
    (hDpos p0 ⟨le_rfl, hp0.2⟩)
  have hD0 : 0 ≤ E1 p0 - Y p0 := by linarith
  -- Step 4: `D(q) ≤ D(p_*) = 0`, a contradiction
  have hsubq : Icc q ps ⊆ Icc pt ps := Icc_subset_Icc_left (by linarith [hq.1, hp0.1])
  have hsubq' : Ico q ps ⊆ Ico p0 ps := Ico_subset_Ico_left hq.1.le
  have step4 := image_le_of_deriv_right_lt_deriv_boundary' (f := fun _ => E1 q - Y q)
    (f' := fun _ => 0) (a := q) (b := ps) (B := fun x => E1 x - Y x) continuousOn_const
    (fun x _ => hasDerivWithinAt_const _ _ _) le_rfl
    ((hE1c.mono hsubq).sub (hYc.mono hsubq)) (fun x hx => hDd x (hsubq' hx))
    (fun x hx _ => hDpos x (hsubq' hx)) ⟨hq.2.le, le_rfl⟩
  have hYs : Y ps = e1s := Yiso_crit hr hm (by rw [hE0s]; exact hcrit) he1s hps0 hps1
  rw [hE1s, hYs, sub_self] at step4
  linarith


/-! ## Lemma SD.6 (`lem:beta`): slope of the isoclines -/

/-- `β(x, p; m) = x² + (2m − 1)x + m[r − p + m p(1−p) + E⁰_S(p) − (1−p)(E⁰_S)'(p)]`
(equation (S11) `eq:betaPoly`), with `e0 = E⁰_S(p)`, `de0 = (E⁰_S)'(p)`. -/
def beta (r m e0 de0 p x : ℝ) : ℝ :=
  x ^ 2 + (2 * m - 1) * x + m * (r - p + m * p * (1 - p) + e0 - (1 - p) * de0)

set_option linter.unusedVariables false in
/-- `∂α/∂p` (with `E⁰_S` depending on `p`). -/
def alphaP (r m e0 de0 p x : ℝ) : ℝ :=
  x ^ 2 + (-1 + (1 - 2 * p) * m) * x + e0 * m - (1 - p) * de0 * m

/-- `α_p` is the partial derivative of `α` in `p` (for fixed `x`), when `E⁰_S` has derivative
`de0` at `p`. -/
theorem hasDerivAt_alpha_p {E0 : ℝ → ℝ} {de0 p x : ℝ} (hE0 : HasDerivAt E0 de0 p) :
    HasDerivAt (fun q => alpha r m (E0 q) q x) (alphaP r m (E0 p) de0 p x) p := by
  have hq : HasDerivAt (fun q : ℝ => q) 1 p := hasDerivAt_id p
  have := (((hasDerivAt_const p (1 / 2 : ℝ)).add hq).mul_const (x ^ 2)).add
    ((((hasDerivAt_const p r).sub hq).add
      ((hq.mul ((hasDerivAt_const p (1 : ℝ)).sub hq)).mul_const m)).mul_const x)
    |>.sub ((hasDerivAt_const p r).add
      ((((hasDerivAt_const p (1 : ℝ)).sub hq).mul hE0).mul_const m))
  convert this using 1
  · funext q
    simp only [alpha, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  · simp only [alphaP, Pi.sub_apply]; ring

/-- `eq:betaPoly` is correct: `β = α_p + m α_x`. -/
theorem beta_eq (r m e0 de0 p x : ℝ) :
    beta r m e0 de0 p x = alphaP r m e0 de0 p x + m * alphaX r m p x := by
  simp only [beta, alphaP, alphaX]; ring

/-- **Claim `claim:beta1`** (with the implicit function theorem made explicit). If `E⁰_S` is
differentiable at `p ∈ [0, 1)` with `E⁰_S(p) ≥ 0`, the isocline `Y(·; m)` is differentiable at
`p`, `α_x Y' + α_p = 0` there, and `β(Y(p; m), p; m) > 0 ⇔ Y'(p; m) < m`. -/
theorem Yiso_deriv (hr : 0 < r) (hm : 0 ≤ m) {E0 : ℝ → ℝ} {de0 p : ℝ}
    (hE0 : HasDerivAt E0 de0 p) (he0 : 0 ≤ E0 p) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ dY, HasDerivAt (fun q => Yiso r m (E0 q) q) dY p ∧
      alphaX r m p (Yiso r m (E0 p) p) * dY + alphaP r m (E0 p) de0 p (Yiso r m (E0 p) p) = 0 ∧
      (0 < beta r m (E0 p) de0 p (Yiso r m (E0 p) p) ↔ dY < m) := by
  set Y : ℝ → ℝ := fun q => Yiso r m (E0 q) q with hYdef
  have hcp : -(r + (1 - p) * E0 p * m) < 0 := by
    have : 0 ≤ (1 - p) * E0 p * m := mul_nonneg (mul_nonneg (by linarith) he0) hm
    linarith
  have hap : 0 < 1 / 2 + p := by linarith
  have hDp : 0 < (r - p + p * (1 - p) * m) ^ 2 - 4 * (1 / 2 + p) * -(r + (1 - p) * E0 p * m) := by
    nlinarith [sq_nonneg (r - p + p * (1 - p) * m), mul_pos hap (neg_pos.mpr hcp)]
  have hdiff : DifferentiableAt ℝ Y p := by
    have hE0d : DifferentiableAt ℝ E0 p := hE0.differentiableAt
    have h2 : (2 * (1 / 2 + p)) ≠ 0 := by positivity
    simp only [hYdef, Yiso, posRoot]
    refine DifferentiableAt.div ?_ ?_ h2
    · refine DifferentiableAt.add (by fun_prop) ?_
      exact DifferentiableAt.sqrt (by fun_prop) hDp.ne'
    · fun_prop
  set dY := deriv Y p
  have hY : HasDerivAt Y dY p := hdiff.hasDerivAt
  -- the identity `α(Y(q), q) = 0` holds near `p`
  have hcont : ContinuousAt (fun q => -(r + (1 - q) * E0 q * m)) p := by
    have := hE0.continuousAt; fun_prop
  have hev1 : ∀ᶠ q in 𝓝 p, -(r + (1 - q) * E0 q * m) < 0 :=
    hcont.eventually_lt continuousAt_const hcp
  have hev2 : ∀ᶠ q in 𝓝 p, 0 < 1 / 2 + q :=
    (eventually_gt_nhds (by linarith : (-1 / 2 : ℝ) < p)).mono fun q hq => by linarith
  have hG : (fun q => alpha r m (E0 q) q (Y q)) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hev1, hev2] with q h1 h2
    have := (posRoot_spec (b := r - q + q * (1 - q) * m) h2 h1).2
    simp only [hYdef, Yiso, alpha]
    linarith
  have hG0 : HasDerivAt (fun q => alpha r m (E0 q) q (Y q)) 0 p :=
    (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hG
  have hq : HasDerivAt (fun q : ℝ => q) 1 p := hasDerivAt_id p
  have hG1 := (((hasDerivAt_const p (1 / 2 : ℝ)).add hq).mul (hY.pow 2)).add
    ((((hasDerivAt_const p r).sub hq).add
      ((hq.mul ((hasDerivAt_const p (1 : ℝ)).sub hq)).mul_const m)).mul hY)
    |>.sub ((hasDerivAt_const p r).add
      ((((hasDerivAt_const p (1 : ℝ)).sub hq).mul hE0).mul_const m))
  have hG1' : HasDerivAt (fun q => alpha r m (E0 q) q (Y q))
      (alphaX r m p (Y p) * dY + alphaP r m (E0 p) de0 p (Y p)) p := by
    convert hG1 using 1
    · funext q
      simp only [alpha, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
    · simp only [alphaX, alphaP, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.pow_apply]
      ring
  have himp := hG1'.unique hG0
  refine ⟨dY, hY, himp, ?_⟩
  obtain ⟨-, -, hX, -, -⟩ := lem_alpha_root hr hm he0 hp0 hp1.le
  have hb : beta r m (E0 p) de0 p (Y p) = alphaX r m p (Y p) * (m - dY) := by
    rw [beta_eq]; linear_combination himp
  rw [hb]
  constructor
  · intro h; by_contra hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hX.le (by linarith : m - dY ≤ 0)]
  · intro h; exact mul_pos hX (by linarith)

/-- **Claim `claim:beta2`.** `β(·, p; m)` is a quadratic with minimum at `½ − m`; if
`β(x̂) > 0` for some `x̂ ∈ [½ − m, Y]`, then `β(Y) > 0`. -/
theorem beta_pos_of_le {e0 de0 p xh Y : ℝ} (hxh : 1 / 2 - m ≤ xh) (hxY : xh ≤ Y)
    (hb : 0 < beta r m e0 de0 p xh) : 0 < beta r m e0 de0 p Y := by
  have : beta r m e0 de0 p Y - beta r m e0 de0 p xh = (Y - xh) * (Y + xh + 2 * m - 1) := by
    simp only [beta]; ring
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ Y - xh) (by linarith : (0:ℝ) ≤ Y + xh + 2 * m - 1)]

/-- **Lemma SD.6 (`lem:beta`).** In the setting of `lem_alpha`, assume moreover that `E⁰_S` is
differentiable on `[p̃, p_*]` (derivative `dE0`) and let `m ≥ 0` with
`(1 − p_*) m ≥ ½ − e¹_*`. If `β(e¹_* − (p_* − p)m, p; m) > 0` for all `p ∈ [p̃, p_*]`
(equation (S12) `eq:betaCond`), then the isocline satisfies `Y'(p; m) < m` on `[p̃, p_*)` (Claim
`claim:beta4`, on the half-open interval) and `(E¹_S)'(p) < m` on `[p̃, p_*)`. -/
theorem lem_beta (hr : 0 < r) (hm : 0 ≤ m) {e1s e0s ps pt : ℝ}
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hpt0 : 0 ≤ pt) (hpt : pt < ps)
    (hps1 : ps < 1) {E1 E0 dE1 dE0 : ℝ → ℝ}
    (hE1c : ContinuousOn E1 (Icc pt ps))
    (hE0 : ∀ p ∈ Icc pt ps, 0 ≤ E0 p) (hE1pos : ∀ p ∈ Ico pt ps, 0 < E1 p)
    (hE1d : ∀ p ∈ Ico pt ps, HasDerivWithinAt E1 (dE1 p) (Ici p) p)
    (hE0d : ∀ p ∈ Icc pt ps, HasDerivAt E0 (dE0 p) p)
    (hFp : ∀ p ∈ Ico pt ps, 0 < Fp r (E1 p) (E0 p) p)
    (hode : ∀ p ∈ Ico pt ps, dE1 p * Fp r (E1 p) (E0 p) p = F1 r (E1 p) (E0 p) p)
    (hE1s : E1 ps = e1s) (hE0s : E0 ps = e0s)
    (hmcond : 1 / 2 - e1s ≤ (1 - ps) * m)
    (hbeta : ∀ p ∈ Icc pt ps, 0 < beta r m (E0 p) (dE0 p) p (e1s - (ps - p) * m)) :
    (∀ p ∈ Ico pt ps, deriv (fun q => Yiso r m (E0 q) q) p < m) ∧
      ∀ p ∈ Ico pt ps, dE1 p < m := by
  set Y : ℝ → ℝ := fun q => Yiso r m (E0 q) q with hYdef
  set Yh : ℝ → ℝ := fun q => e1s - (ps - q) * m with hYhdef
  have hps0 : 0 ≤ ps := by linarith
  have hmem : ∀ p ∈ Icc pt ps, 0 ≤ p ∧ p < 1 := fun p hp => ⟨by linarith [hp.1], by linarith [hp.2]⟩
  -- derivative of the isocline and Claim 1 at every `p ∈ [p̃, p_*]`
  have hder : ∀ p ∈ Icc pt ps, HasDerivAt Y (deriv Y p) p ∧
      (0 < beta r m (E0 p) (dE0 p) p (Y p) ↔ deriv Y p < m) := by
    intro p hp
    obtain ⟨dY, hY, -, hiff⟩ := Yiso_deriv hr hm (hE0d p hp) (hE0 p hp) (hmem p hp).1 (hmem p hp).2
    rw [hY.deriv]
    exact ⟨hY, hiff⟩
  -- Claim 3: `Ŷ ≥ ½ − m`, so `β(Ŷ) > 0` and `Ŷ ≤ Y` give `Y' < m`
  have claim3 : ∀ p ∈ Icc pt ps, Yh p ≤ Y p → deriv Y p < m := by
    intro p hp hle
    have hlow : 1 / 2 - m ≤ Yh p := by
      simp only [hYhdef]; nlinarith [hp.1, mul_nonneg (by linarith [hp.1] : (0:ℝ) ≤ p) hm]
    exact (hder p hp).2.1 (beta_pos_of_le hlow hle (hbeta p hp))
  -- at `p_*` the two curves meet
  have hYs : Y ps = e1s := Yiso_crit hr hm (by rw [hE0s]; exact hcrit) he1s hps0 hps1
  have hYhs : Yh ps = e1s := by simp [hYhdef]
  have hps_mem : ps ∈ Icc pt ps := ⟨hpt.le, le_rfl⟩
  have hdYs : deriv Y ps < m := claim3 ps hps_mem (by rw [hYs, hYhs])
  -- Claim 4
  have claim4 : ∀ p ∈ Ico pt ps, deriv Y p < m := by
    intro q hq
    by_contra hcon
    have hqmem : q ∈ Icc pt ps := ⟨hq.1, hq.2.le⟩
    have hlt : Y q < Yh q := by
      by_contra h2; exact hcon (claim3 q hqmem (not_lt.mp h2))
    set K : ℝ → ℝ := fun x => Y x - Yh x with hK
    have hKd : ∀ x ∈ Icc pt ps, HasDerivAt K (deriv Y x - m) x := by
      intro x hx
      have := (hder x hx).1.sub ((hasDerivAt_const x e1s).sub
        (((hasDerivAt_const x ps).sub (hasDerivAt_id x)).mul_const m))
      convert this using 1
      · funext y; simp only [hK, hYhdef, Pi.sub_apply, id]
      · ring
    have hKs : K ps = 0 := by simp only [hK]; rw [hYs, hYhs, sub_self]
    obtain ⟨q', hq', hKq'⟩ := exists_gt_of_lderiv_neg hq.2 (hKd ps hps_mem).hasDerivWithinAt
      (by linarith)
    rw [hKs] at hKq'
    have hsub : Icc q q' ⊆ Icc pt ps := Icc_subset_Icc hq.1 hq'.2.le
    have hle := image_le_of_deriv_right_lt_deriv_boundary' (f := K) (a := q) (b := q')
      (B := fun _ => 0) (B' := fun _ => 0)
      (fun x hx => (hKd x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hKd x (hsub (Ico_subset_Icc_self hx))).hasDerivWithinAt)
      (by simp only [hK]; linarith) continuousOn_const
      (fun x _ => hasDerivWithinAt_const _ _ _)
      (fun x hx hx0 => by
        have hxm := hsub (Ico_subset_Icc_self hx)
        have : Yh x ≤ Y x := by simp only [hK] at hx0; linarith
        linarith [claim3 x hxm this])
      ⟨hq'.1.le, le_rfl⟩
    linarith
  refine ⟨claim4, ?_⟩
  have hE0c : ContinuousOn E0 (Icc pt ps) :=
    fun x hx => (hE0d x hx).continuousAt.continuousWithinAt
  exact lem_alpha hr hm hcrit he1s hpt0 hpt hps1 hE1c hE0c hE0 hE1pos hE1d hFp hode hE1s hE0s
    (fun p hp => (hder p ⟨hp.1, hp.2.le⟩).1.hasDerivWithinAt) claim4

/-! ## Lemma SD.7 (`lem:e0e1slope`), Claim 2: verification of `eq:betaCond` -/

/-- The expansion of `β(e¹_* − (p_* − p)e⁰_*, p; e⁰_*)` in the proof of Claim 2 of SD.7 is
correct (second displayed form, with `E⁰_S(p_*) = e⁰_*`, `(E⁰_S)'(p_*) = m⁰_*`). -/
theorem beta_expand (r e1s e0s ps m0s e0 de0 p : ℝ) :
    beta r e0s e0 de0 p (e1s - (ps - p) * e0s) =
      beta r e0s e0s m0s ps e1s + (ps - p) * e0s * (2 * ps * e0s + 2 - 2 * e1s - 3 * e0s) +
        e0s * (e0 - e0s) + e0s * ((1 - ps) * m0s - (1 - p) * de0) := by
  simp only [beta]; ring

/-- **Algebraic core of Claim 2 in the proof of Lemma SD.7 `lem:e0e1slope`.** At the critical point, for
`p ∈ [0, p_*]`, if `E⁰_S(p) ≥ e⁰_*` and `(E⁰_S)'(p) ≤ 0` (inequality (i) of SD.7), then
`β(e¹_* − (p_* − p)e⁰_*, p; e⁰_*) > 0`, i.e. `eq:betaCond` holds with `m = e⁰_*`. The proof is
the paper's: the lower bound `β̂` is affine in `p` and positive at `p_*` and at `0` by
Lemma SD.4 `lem:ppSSeqOMG`. -/
theorem e0e1slope_betaCond (hr : 0 < r) {e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) {e0 de0 p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ ps)
    (he0 : e0s ≤ e0) (hde0 : de0 ≤ 0) :
    0 < beta r e0s e0 de0 p (e1s - (ps - p) * e0s) := by
  obtain ⟨hlt1, he0s, he01, hpspos⟩ := hcrit.region hr he1s hps0 hps1
  obtain ⟨hi, hii⟩ := lem_ppSSeqOMG hcrit he1s hps1
  set m := e0s
  -- `β̂(p_*)` and `β̂(0)`
  set bs := e1s ^ 2 + (2 * m - 1) * e1s + m * (r - ps + m * ps * (1 - ps) + m) with hbs
  set k := 2 * ps * m + 2 - 2 * e1s - 3 * m with hk
  have hbs_pos : r * ps * (2 - e1s) < bs := by
    rw [← hi, hbs]
    nlinarith [mul_pos (mul_pos he0s he0s) (mul_pos hpspos (by linarith : (0:ℝ) < 1 - ps))]
  have hb0_pos : r * ps * (2 * m + e1s) < bs + ps * m * k := by
    have : ps * (2 * r - r * e1s + 2 * m - 2 * m * e1s - 3 * m ^ 2) < bs + ps * m * k := by
      rw [hk]; nlinarith [mul_pos hpspos (mul_pos (mul_pos hpspos he0s) he0s)]
    calc r * ps * (2 * m + e1s) = ps * (r * (2 * m + e1s)) := by ring
      _ = ps * (2 * r - r * e1s + 2 * m - 2 * m * e1s - 3 * m ^ 2) := by rw [← hii]
      _ < bs + ps * m * k := this
  have hA : 0 < bs := by nlinarith [mul_pos hr hpspos]
  have hB : 0 < bs + ps * m * k := by nlinarith [mul_pos hr hpspos]
  -- `β̂(p) = bs + (p_* − p) m k` is a convex combination of `β̂(p_*)` and `β̂(0)`
  have hhat : 0 < bs + (ps - p) * m * k := by
    have hcomb : ps * (bs + (ps - p) * m * k) = p * bs + (ps - p) * (bs + ps * m * k) := by ring
    have : 0 < ps * (bs + (ps - p) * m * k) := by
      rw [hcomb]
      rcases hp.lt_or_eq with h | h
      · nlinarith [mul_nonneg hp0 hA.le, mul_pos (by linarith : (0:ℝ) < ps - p) hB]
      · rw [h, sub_self, zero_mul, add_zero]; exact mul_pos (by linarith) hA
    exact pos_of_mul_pos_right this hpspos.le
  rw [beta_expand r e1s m ps 0 e0 de0 p]
  have h1 : 0 ≤ m * (e0 - m) := mul_nonneg he0s.le (by linarith)
  have h2 : 0 ≤ m * ((1 - ps) * 0 - (1 - p) * de0) := by
    apply mul_nonneg he0s.le
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : (0:ℝ) ≤ 1 - p) hde0]
  have h3 : beta r m m 0 ps e1s = bs := by simp only [beta, hbs]; ring
  rw [h3]
  linarith

/-- **Lemma SD.7 (`lem:e0e1slope`), Claim 2, conditional form.** In the setting of
`lem_beta` with `m = e⁰_*`: if `(E⁰_S)' ≤ 0` on `[p̃, p_*]` (inequality (i) of SD.7), then
`(E¹_S)'(p) < e⁰_*` on `[p̃, p_*)`, i.e. inequality (ii) of SD.7 in terms of `p`. -/
theorem e0e1slope_claim2 (hr : 0 < r) {e1s e0s ps pt : ℝ}
    (hcrit : IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hpt0 : 0 ≤ pt) (hpt : pt < ps)
    (hps1 : ps < 1) {E1 E0 dE1 dE0 : ℝ → ℝ}
    (hE1c : ContinuousOn E1 (Icc pt ps)) (hE1pos : ∀ p ∈ Ico pt ps, 0 < E1 p)
    (hE1d : ∀ p ∈ Ico pt ps, HasDerivWithinAt E1 (dE1 p) (Ici p) p)
    (hE0d : ∀ p ∈ Icc pt ps, HasDerivAt E0 (dE0 p) p)
    (hFp : ∀ p ∈ Ico pt ps, 0 < Fp r (E1 p) (E0 p) p)
    (hode : ∀ p ∈ Ico pt ps, dE1 p * Fp r (E1 p) (E0 p) p = F1 r (E1 p) (E0 p) p)
    (hE1s : E1 ps = e1s) (hE0s : E0 ps = e0s) (hdE0 : ∀ p ∈ Icc pt ps, dE0 p ≤ 0) :
    ∀ p ∈ Ico pt ps, dE1 p < e0s := by
  have hps0 : 0 ≤ ps := by linarith
  obtain ⟨-, he0s, -, -⟩ := hcrit.region hr he1s hps0 hps1
  obtain ⟨⟨hi, -⟩, -, -⟩ := lem_ppSSineq hr hcrit he1s hps0 hps1
  -- `E⁰_S` is antitone on `[p̃, p_*]`, so `E⁰_S ≥ e⁰_*` there
  have hanti : AntitoneOn E0 (Icc pt ps) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc pt ps)
      (fun x hx => (hE0d x hx).continuousAt.continuousWithinAt)
    · intro x hx
      rw [interior_Icc] at hx
      exact (hE0d x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hdE0 x (Ioo_subset_Icc_self hx)
  have hE0ge : ∀ p ∈ Icc pt ps, e0s ≤ E0 p := fun p hp => by
    rw [← hE0s]; exact hanti hp ⟨hpt.le, le_rfl⟩ hp.2
  refine (lem_beta hr he0s.le hcrit he1s hpt0 hpt hps1 hE1c
    (fun p hp => le_trans he0s.le (hE0ge p hp)) hE1pos hE1d hE0d hFp hode hE1s hE0s ?_ ?_).2
  · nlinarith [mul_pos (by linarith : (0:ℝ) < 1 - ps) he0s]
  · intro p hp
    exact e0e1slope_betaCond hr hcrit he1s hps0 hps1 (by linarith [hp.1]) hp.2 (hE0ge p hp)
      (hdE0 p hp)

end Isocline

end RevealingRR.Symmetric

end
