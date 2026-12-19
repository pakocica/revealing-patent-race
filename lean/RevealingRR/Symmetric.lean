import RevealingRR.Common

/-!
# Private information, both firms in the unknown state (Section `sec:priv:unknown`)

Main-text Section 5 `sec:priv:unknown`, Appendix A (Lemma A.3 `lem:norm`), Appendix C
(`apdx:value`), Appendix D (`sec:priv:proofs`) and Supplementary Appendix SD (`SA:H`).

## Normalization

The Appendix from Lemma A.3 on uses `v = 1`, `a = 1` (footnote `foot:normalization`); the
discount rate is then the research difficulty `ρ = a r / v`, written `r` below as in the
paper's appendices. `lem_norm` (Lemma A.3 `lem:norm`) proves that this is without loss of generality for
the six-ODE system `eq:ODEs-eq1`–`eq:ODEs-eq3` with the first-order conditions `eq:priv:foc`
and the constraints; it follows from a general change of units of value and time
(`PrivSol.scale`).

## What is modelled, and what is taken as given

* `foc_max` (Appendix C): the maximization in the HJB equation gives the first-order condition
  `eq:priv:foc` and the value ODE.
* `PrivSol` is the six-ODE system (28)–(30) with (31) and the constraints, for firms
  `j ∈ Fin 2` on `t > 0` (time derivatives as `HasDerivAt`). `problem1_of_sym` derives
  Problem 1 (`prob:ODEsyme`, eqs. (32)–(34)) from the symmetric system (4)–(7);
  `constraints_iff` shows that the constraints of the two formulations agree.
* The vector field `(F1, F0, Fp)` of Problem 1 `prob:ODEsyme` is a plain polynomial function. Its critical
  point (Lemma D.1 `lem:uniqueSSpp`, `lem_uniqueSSpp`) and Lemmas SD.1 `lem:psi` (`lem_psi`),
  SD.2 `lem:ppSSineq` (`lem_ppSSineq`) and SD.4 `lem:ppSSeqOMG` (`lem_ppSSeqOMG`) are proved
  outright. `psi`, `psiInv`, `zStar` are the only copies in the
  project; `Asymmetric.lean` re-exports them, and Proposition 7 `prop:compSS`
  (`Asymmetric.prop_compSS`) uses
  `IsCritical`. Statements "at the critical point" take any
  `(e¹, e⁰, p)` with `IsCritical`, `e¹ > 0`, `p ∈ [0,1)`; by `critical_unique` this is the
  critical point of Lemma D.1 `lem:uniqueSSpp`.
* Lemma D.6 `lem:constraints` (`lem_constraints`): the conclusions of Lemmas D.3 `lem:SalltoSS`
  (convergence) and D.5 `lem:e over time` (monotonicity) enter as explicit hypotheses on the
  trajectory, which solves (32)–(34) on
  `[0, ∞)`; the rest is proved. `constraints_at_zero` shows that only `p₀ < 1` and `ṗ₀ > 0`
  need those inputs.

The linearization (Lemmas D.2 `lem:uniquenu`, D.4 `lem:nunu`, the Jacobian) is in
`SymmetricLinear.lean`; the isocline analysis (Lemmas SD.5 `lem:alpha`, SD.6 `lem:beta`, SD.7
`lem:e0e1slope` Claim 2) is in `SymmetricIsocline.lean`.
-/

open Set Filter Topology

noncomputable section

namespace RevealingRR.Symmetric

/-! ## Appendix C: optimal effort -/

/-- **Appendix C (`apdx:value`), first-order condition (31) `eq:priv:foc`.** For a gain
`Δ = v^{k+1,j} − v^{k,j} ≥ 0` and cost parameter `a > 0`, the objective
`Δ e − (a/2) e²` of the HJB equation is maximized over `e ≥ 0` exactly at `e = Δ / a`, and the
maximum equals `(a/2) e²` at that effort, which gives the value ODEs (28)–(29). -/
theorem foc_max {a Δ : ℝ} (ha : 0 < a) (hΔ : 0 ≤ Δ) :
    0 ≤ Δ / a ∧ (∀ e, Δ * e - a / 2 * e ^ 2 ≤ Δ * (Δ / a) - a / 2 * (Δ / a) ^ 2) ∧
    (∀ e, Δ * e - a / 2 * e ^ 2 = Δ * (Δ / a) - a / 2 * (Δ / a) ^ 2 → e = Δ / a) ∧
    Δ * (Δ / a) - a / 2 * (Δ / a) ^ 2 = a / 2 * (Δ / a) ^ 2 := by
  have key : ∀ e, Δ * (Δ / a) - a / 2 * (Δ / a) ^ 2 - (Δ * e - a / 2 * e ^ 2) =
      a / 2 * (e - Δ / a) ^ 2 := by
    intro e; field_simp; ring
  refine ⟨div_nonneg hΔ ha.le, fun e => ?_, fun e he => ?_, by field_simp; ring⟩
  · nlinarith [key e, sq_nonneg (e - Δ / a)]
  · have h1 := key e
    have h2 : a / 2 * (e - Δ / a) ^ 2 = 0 := by linarith
    have : (e - Δ / a) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp this]

/-! ## Appendix C: the six-ODE system and the normalization (Lemma A.3 `lem:norm`) -/

/-- Paths of the private-information game: for each firm `j ∈ Fin 2` the values
`V1 j t = v^{1,j}_t`, `V0 j t = v^{0,j}_t`, efforts `E1 j t = e^{1,j}_t`, `E0 j t = e^{0,j}_t`
and the belief `P j t = p^j_t` that `j` is in state 1. The rival of `j` is `1 - j`. -/
structure PrivPath where
  V1 : Fin 2 → ℝ → ℝ
  V0 : Fin 2 → ℝ → ℝ
  E1 : Fin 2 → ℝ → ℝ
  E0 : Fin 2 → ℝ → ℝ
  P : Fin 2 → ℝ → ℝ

/-- The system (28)–(30) with the first-order conditions (31) (`eq:ODEs-eq1`–`eq:ODEs-eq3`,
`eq:priv:foc`) and the constraints `v^{k,j} ∈ (0, v)`, `v^{0,j} < v^{1,j}`, `p^j ∈ [0,1)`,
with parameters `a` (cost), `v` (patent value), `r` (discount rate). The ODEs are imposed for
`t > 0`, the algebraic conditions for `t ≥ 0`. -/
structure PrivSol (a v r : ℝ) (X : PrivPath) : Prop where
  foc1 : ∀ j t, 0 ≤ t → a * X.E1 j t = v - X.V1 j t
  foc0 : ∀ j t, 0 ≤ t → a * X.E0 j t = X.V1 j t - X.V0 j t
  ode1 : ∀ j t, 0 < t → HasDerivAt (X.V1 j)
    (-(a / 2 * X.E1 j t ^ 2 - (r + X.P (1 - j) t * X.E1 (1 - j) t) * X.V1 j t)) t
  ode0 : ∀ j t, 0 < t → HasDerivAt (X.V0 j)
    (-(a / 2 * X.E0 j t ^ 2 - (r + X.P (1 - j) t * X.E1 (1 - j) t) * X.V0 j t)) t
  odep : ∀ j t, 0 < t → HasDerivAt (X.P j) ((1 - X.P j t) * (X.E0 j t - X.P j t * X.E1 j t)) t
  v1pos : ∀ j t, 0 ≤ t → 0 < X.V1 j t
  v1lt : ∀ j t, 0 ≤ t → X.V1 j t < v
  v0pos : ∀ j t, 0 ≤ t → 0 < X.V0 j t
  v0lt : ∀ j t, 0 ≤ t → X.V0 j t < X.V1 j t
  pnonneg : ∀ j t, 0 ≤ t → 0 ≤ X.P j t
  plt : ∀ j t, 0 ≤ t → X.P j t < 1

/-- Change of units: values divided by `α > 0`, time sped up by `c > 0`
(`t ↦ c t`); efforts are rates, so they are multiplied by `c`. -/
def PrivPath.scale (α c : ℝ) (X : PrivPath) : PrivPath where
  V1 j t := X.V1 j (c * t) / α
  V0 j t := X.V0 j (c * t) / α
  E1 j t := c * X.E1 j (c * t)
  E0 j t := c * X.E0 j (c * t)
  P j t := X.P j (c * t)

theorem hasDerivAt_comp_mul {f : ℝ → ℝ} {f' c t : ℝ} (h : HasDerivAt f f' (c * t)) :
    HasDerivAt (fun s => f (c * s)) (f' * c) t := by
  have hl : HasDerivAt (fun s : ℝ => c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  exact h.comp t hl

/-- A change of units maps solutions of (28)–(31) with parameters `(a, v, r)` to solutions with
parameters `(a / (α c), v / α, c r)`. -/
theorem PrivSol.scale {a v r α c : ℝ} (hα : 0 < α) (hc : 0 < c) {X : PrivPath}
    (h : PrivSol a v r X) : PrivSol (a / (α * c)) (v / α) (c * r) (X.scale α c) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  have hct' : ∀ t, 0 < t → 0 < c * t := fun t ht => mul_pos hc ht
  constructor
  · intro j t ht
    have := h.foc1 j (c * t) (hct t ht)
    simp only [PrivPath.scale]
    field_simp
    linear_combination this
  · intro j t ht
    have := h.foc0 j (c * t) (hct t ht)
    simp only [PrivPath.scale]
    field_simp
    linear_combination this
  · intro j t ht
    have := (hasDerivAt_comp_mul (h.ode1 j (c * t) (hct' t ht))).div_const α
    simp only [PrivPath.scale]
    convert this using 1
    field_simp
  · intro j t ht
    have := (hasDerivAt_comp_mul (h.ode0 j (c * t) (hct' t ht))).div_const α
    simp only [PrivPath.scale]
    convert this using 1
    field_simp
  · intro j t ht
    have := hasDerivAt_comp_mul (h.odep j (c * t) (hct' t ht))
    simp only [PrivPath.scale]
    convert this using 1
    ring
  · intro j t ht; exact div_pos (h.v1pos j _ (hct t ht)) hα
  · intro j t ht; exact div_lt_div_of_pos_right (h.v1lt j _ (hct t ht)) hα
  · intro j t ht; exact div_pos (h.v0pos j _ (hct t ht)) hα
  · intro j t ht; exact div_lt_div_of_pos_right (h.v0lt j _ (hct t ht)) hα
  · intro j t ht; exact h.pnonneg j _ (hct t ht)
  · intro j t ht; exact h.plt j _ (hct t ht)

theorem PrivSol.congr_params {a v r a' v' r' : ℝ} {X : PrivPath} (h : PrivSol a v r X)
    (ha : a = a') (hv : v = v') (hr : r = r') : PrivSol a' v' r' X := by
  subst ha hv hr; exact h

/-- The normalized path of the proof of Lemma A.3 `lem:norm`:
`v̂^{k,j}_t = v^{k,j}_{t a / v} / v`, `ê^{k,j}_t = a e^{k,j}_{t a / v} / v`,
`p̂^j_t = p^j_{t a / v}`. -/
def PrivPath.normalize (a v : ℝ) (X : PrivPath) : PrivPath := X.scale v (a / v)

theorem PrivPath.normalize_V1 (a v : ℝ) (X : PrivPath) (j : Fin 2) (t : ℝ) :
    (X.normalize a v).V1 j t = X.V1 j (t * a / v) / v := by
  simp [PrivPath.normalize, PrivPath.scale]; ring_nf

theorem PrivPath.normalize_E1 (a v : ℝ) (X : PrivPath) (j : Fin 2) (t : ℝ) :
    (X.normalize a v).E1 j t = a * X.E1 j (t * a / v) / v := by
  simp [PrivPath.normalize, PrivPath.scale]; ring_nf

/-- **Lemma A.3 (`lem:norm`).** A path solves the private-information system (28)–(31) with
its constraints for parameters `(a, v, r)` if and only if its normalization solves it for
`v̂ = 1`, `â = 1` and discount rate `ρ = a r / v`. -/
theorem lem_norm {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (X : PrivPath) :
    PrivSol a v r X ↔ PrivSol 1 1 (a * r / v) (X.normalize a v) := by
  have hc : 0 < a / v := div_pos ha hv
  constructor
  · intro h
    exact (h.scale hv hc).congr_params (by field_simp) (by field_simp) (by ring)
  · intro h
    have h' := h.scale (inv_pos.mpr hv) (div_pos hv ha)
    have hX : (X.normalize a v).scale v⁻¹ (v / a) = X := by
      cases X
      simp only [PrivPath.normalize, PrivPath.scale, PrivPath.mk.injEq]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext j t; field_simp)
    rw [hX] at h'
    exact h'.congr_params (by field_simp) (by field_simp) (by field_simp)

/-! ## Section 5 `sec:priv:unknown`: the symmetric system and Problem 1 `prob:ODEsyme` -/

set_option linter.unusedVariables false in
/-- Right-hand side `F¹_S` of (32) (`eq:ODEsyme-eq1`), normalization `v = a = 1`. -/
def F1 (r e1 e0 p : ℝ) : ℝ := 1 / 2 * e1 ^ 2 - (r + p * e1) * (1 - e1)

/-- Right-hand side `F⁰_S` of (33) (`eq:ODEsyme-eq2`). -/
def F0 (r e1 e0 p : ℝ) : ℝ := 1 / 2 * e0 ^ 2 - 1 / 2 * e1 ^ 2 + (r + p * e1) * e0

set_option linter.unusedVariables false in
/-- Right-hand side `F^p_S` of (34) (`eq:ODEsyme-eq3`). -/
def Fp (r e1 e0 p : ℝ) : ℝ := (1 - p) * (e0 - p * e1)

/-- **Problem 1 `prob:ODEsyme` from (4)–(7).** With `v = a = 1`, if `(v¹, v⁰, p)` solves the
symmetric system
(4)–(6) (`eq:ODEsym-eq1`–`eq:ODEsym-eq3`) at time `t` and the efforts are given by (7)
(`eq:ODEsym-eq4`), then `(e¹, e⁰, p)` solves (32)–(34) at `t`. -/
theorem problem1_of_sym {r t : ℝ} {v1 v0 e1 e0 p : ℝ → ℝ}
    (he1 : ∀ s, e1 s = 1 - v1 s) (he0 : ∀ s, e0 s = v1 s - v0 s)
    (h1 : HasDerivAt v1 (-(1 / 2 * e1 t ^ 2 - (r + p t * e1 t) * v1 t)) t)
    (h0 : HasDerivAt v0 (-(1 / 2 * e0 t ^ 2 - (r + p t * e1 t) * v0 t)) t)
    (hp : HasDerivAt p ((1 - p t) * (e0 t - p t * e1 t)) t) :
    HasDerivAt e1 (F1 r (e1 t) (e0 t) (p t)) t ∧ HasDerivAt e0 (F0 r (e1 t) (e0 t) (p t)) t ∧
      HasDerivAt p (Fp r (e1 t) (e0 t) (p t)) t := by
  have hv1 : v1 t = 1 - e1 t := by rw [he1]; ring
  have hv0 : v0 t = 1 - e1 t - e0 t := by rw [he1, he0]; ring
  refine ⟨?_, ?_, hp⟩
  · have d : HasDerivAt (fun s => 1 - v1 s) (F1 r (e1 t) (e0 t) (p t)) t := by
      convert (hasDerivAt_const t (1 : ℝ)).sub h1 using 1
      rw [hv1]; simp only [F1]; ring
    exact d.congr_of_eventuallyEq (Filter.Eventually.of_forall he1)
  · have d : HasDerivAt (fun s => v1 s - v0 s) (F0 r (e1 t) (e0 t) (p t)) t := by
      convert h1.sub h0 using 1
      rw [hv1, hv0]; simp only [F0]; ring
    exact d.congr_of_eventuallyEq (Filter.Eventually.of_forall he0)


/-! ## Quadratics with a positive leading coefficient and a negative constant term -/

/-- The larger root `(-b + √(b² - 4ac)) / (2a)` of `a z² + b z + c`. -/
def posRoot (a b c : ℝ) : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

theorem posRoot_spec {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < posRoot a b c ∧ a * posRoot a b c ^ 2 + b * posRoot a b c + c = 0 := by
  have hD : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b, mul_pos ha (neg_pos.2 hc)]
  set s := Real.sqrt (b ^ 2 - 4 * a * c) with hs_def
  have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsb : b < s := by nlinarith [mul_pos ha (neg_pos.2 hc)]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  unfold posRoot
  rw [← hs_def]
  field_simp
  linear_combination hs

theorem quad_slope_pos {a b c e : ℝ} (hc : c < 0) (he : 0 < e) (hq : a * e ^ 2 + b * e + c = 0) :
    0 < a * e + b := by
  have : e * (a * e + b) = -c := by linear_combination hq
  exact pos_of_mul_pos_right (by rw [this]; linarith) he.le

/-- For `z ≥ 0`, the quadratic is negative exactly to the left of its positive root `e`. -/
theorem quad_neg_iff {a b c e z : ℝ} (ha : 0 < a) (hc : c < 0) (he : 0 < e)
    (hq : a * e ^ 2 + b * e + c = 0) (hz : 0 ≤ z) :
    a * z ^ 2 + b * z + c < 0 ↔ z < e := by
  have hk : 0 < a * z + a * e + b := by nlinarith [quad_slope_pos hc he hq, mul_nonneg ha.le hz]
  have hf : a * z ^ 2 + b * z + c = (z - e) * (a * z + a * e + b) := by linear_combination hq
  rw [hf]
  constructor
  · intro h; by_contra h'; nlinarith
  · intro h; nlinarith

/-- For `z ≥ 0`, the quadratic is positive exactly to the right of its positive root `e`. -/
theorem quad_pos_iff {a b c e z : ℝ} (ha : 0 < a) (hc : c < 0) (he : 0 < e)
    (hq : a * e ^ 2 + b * e + c = 0) (hz : 0 ≤ z) :
    0 < a * z ^ 2 + b * z + c ↔ e < z := by
  have hk : 0 < a * z + a * e + b := by nlinarith [quad_slope_pos hc he hq, mul_nonneg ha.le hz]
  have hf : a * z ^ 2 + b * z + c = (z - e) * (a * z + a * e + b) := by linear_combination hq
  rw [hf]
  constructor
  · intro h; by_contra h'; nlinarith
  · intro h; nlinarith

/-! ## Lemma SD.1 (`lem:psi`): the function `ψ` -/

/-- `ψ(z) = z² / (2(1 − z)) − r`, equation (S2) `eq:psi`. -/
def psi (r z : ℝ) : ℝ := z ^ 2 / (2 * (1 - z)) - r

/-- The explicit inverse of `ψ`: `ψ⁻¹(y) = √(s² + 2s) − s` with `s = y + r`. -/
def psiInv (r y : ℝ) : ℝ := Real.sqrt ((y + r) ^ 2 + 2 * (y + r)) - (y + r)

/-- The positive fixed point `z_*` of `ψ`, the positive root of `3z² + (2r − 2)z − 2r`. -/
def zStar (r : ℝ) : ℝ := posRoot 3 (2 * r - 2) (-2 * r)

theorem psi_sub_self {r z : ℝ} (hz : z < 1) :
    psi r z - z = (3 * z ^ 2 + (2 * r - 2) * z + -2 * r) / (2 * (1 - z)) := by
  have : (1 - z) ≠ 0 := by linarith
  unfold psi; field_simp; ring

theorem psi_strictMonoOn (r : ℝ) : StrictMonoOn (psi r) (Ico 0 1) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  unfold psi
  have h1 : 0 < 1 - x := by linarith
  have h2 : 0 < 1 - y := by linarith
  have : x ^ 2 / (2 * (1 - x)) < y ^ 2 / (2 * (1 - y)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hx0 hx0,
      mul_pos (by linarith : (0:ℝ) < y - x) (by linarith : (0:ℝ) < y + x)]
  linarith

theorem psi_strictConvexOn (r : ℝ) : StrictConvexOn ℝ (Ico 0 1) (psi r) := by
  refine ⟨convex_Ico 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  obtain rfl : b = 1 - a := by linarith
  have hu0 : 0 < 1 - x := by linarith
  have hv0 : 0 < 1 - y := by linarith
  have huv : (1 - x) - (1 - y) ≠ 0 := by intro h; apply hxy; linarith
  have hw0 : 0 < a * (1 - x) + (1 - a) * (1 - y) := by nlinarith
  have hw : 1 - (a * x + (1 - a) * y) = a * (1 - x) + (1 - a) * (1 - y) := by ring
  have key : ∀ z, z < 1 → psi r z = (1 / (1 - z) - 1 - z) / 2 - r := by
    intro z hz
    have : 1 - z ≠ 0 := by linarith
    unfold psi; field_simp; ring
  simp only [smul_eq_mul]
  rw [key _ hx1, key _ hy1, key _ (by nlinarith), hw]
  have hgap : a / (1 - x) + (1 - a) / (1 - y) - 1 / (a * (1 - x) + (1 - a) * (1 - y)) =
      a * (1 - a) * ((1 - x) - (1 - y)) ^ 2 /
        ((1 - x) * (1 - y) * (a * (1 - x) + (1 - a) * (1 - y))) := by
    field_simp
    ring
  have hpos : 0 < a * (1 - a) * ((1 - x) - (1 - y)) ^ 2 /
      ((1 - x) * (1 - y) * (a * (1 - x) + (1 - a) * (1 - y))) := by
    have : 0 < ((1 - x) - (1 - y)) ^ 2 := by positivity
    have : 0 < 1 - a := by linarith
    positivity
  have e1 : a * ((1 / (1 - x) - 1 - x) / 2 - r) + (1 - a) * ((1 / (1 - y) - 1 - y) / 2 - r) =
      (a / (1 - x) + (1 - a) / (1 - y) - 1 - (a * x + (1 - a) * y)) / 2 - r := by ring
  rw [e1]
  linarith

theorem psi_ge {r z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) : -r ≤ psi r z := by
  have : 0 < 1 - z := by linarith [hz.2]
  unfold psi
  have : 0 ≤ z ^ 2 / (2 * (1 - z)) := by positivity
  linarith

theorem psiInv_spec {r y : ℝ} (hy : -r ≤ y) :
    psiInv r y ∈ Ico (0 : ℝ) 1 ∧ psi r (psiInv r y) = y := by
  set s := y + r with hs
  have hs0 : 0 ≤ s := by linarith
  have hD : 0 ≤ s ^ 2 + 2 * s := by positivity
  have hq := Real.sq_sqrt hD
  have hq0 := Real.sqrt_nonneg (s ^ 2 + 2 * s)
  have hlo : s ≤ Real.sqrt (s ^ 2 + 2 * s) := by nlinarith
  have hhi : Real.sqrt (s ^ 2 + 2 * s) < s + 1 := by nlinarith
  have hmem : psiInv r y ∈ Ico (0 : ℝ) 1 := by
    unfold psiInv; rw [← hs]; constructor <;> linarith
  refine ⟨hmem, ?_⟩
  have h1 : 0 < 1 - psiInv r y := by linarith [hmem.2]
  have hsq : psiInv r y ^ 2 = 2 * s * (1 - psiInv r y) := by
    unfold psiInv; rw [← hs]; linear_combination hq
  unfold psi
  rw [hsq]
  field_simp
  linarith

theorem psiInv_psi {r z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) : psiInv r (psi r z) = z := by
  obtain ⟨hz0, hz1⟩ := hz
  have h1 : 0 < 1 - z := by linarith
  set s := psi r z + r with hs
  have hs' : s = z ^ 2 / (2 * (1 - z)) := by rw [hs]; unfold psi; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsq : s ^ 2 + 2 * s = (s + z) ^ 2 := by
    have : z ^ 2 = 2 * s * (1 - z) := by rw [hs']; field_simp
    linear_combination -this
  unfold psiInv
  rw [← hs, hsq, Real.sqrt_sq (by linarith)]
  ring

/-- If `f` is strictly increasing and strictly convex on `s` and `g` is its inverse on `t`
(with `g` mapping `t` into `s`), then `g` is strictly concave on `t`. -/
theorem strictConcaveOn_of_inverse {f g : ℝ → ℝ} {s t : Set ℝ} (hs : Convex ℝ s)
    (ht : Convex ℝ t) (hf : StrictConvexOn ℝ s f) (hfm : StrictMonoOn f s) (hg : MapsTo g t s)
    (hfg : ∀ y ∈ t, f (g y) = y) : StrictConcaveOn ℝ t g := by
  refine ⟨ht, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hgx := hg hx
  have hgy := hg hy
  have hne : g x ≠ g y := by
    intro h; apply hxy; rw [← hfg x hx, ← hfg y hy, h]
  have hmem : a • g x + b • g y ∈ s := hs hgx hgy ha.le hb.le hab
  have hmem' : g (a • x + b • y) ∈ s := hg (ht hx hy ha.le hb.le hab)
  have h1 := hf.2 hgx hgy hne ha hb hab
  rw [hfg x hx, hfg y hy] at h1
  by_contra hcon
  have hle : g (a • x + b • y) ≤ a • g x + b • g y := not_lt.mp hcon
  have := hfm.monotoneOn hmem' hmem hle
  rw [hfg _ (ht hx hy ha.le hb.le hab)] at this
  exact lt_irrefl _ (lt_of_le_of_lt this h1)

theorem zStar_spec {r : ℝ} (hr : 0 < r) :
    0 < zStar r ∧ 3 * zStar r ^ 2 + (2 * r - 2) * zStar r + -2 * r = 0 :=
  posRoot_spec (by norm_num) (by linarith)

/-- **Lemma SD.1 (`lem:psi`).** For `r > 0`, `ψ` is strictly increasing and strictly convex
on `[0,1)`, maps `[0,1)` bijectively onto `[−r, ∞)` with inverse `psiInv` (strictly increasing
and strictly concave on `[−r, ∞)`), has a unique fixed point `z_*` in `(0,1)`, `z_* ∈ (2/3, 1)`,
`ψ(z) < z` on `[0, z_*)` and `ψ(z) > z` on `(z_*, 1)`. -/
theorem lem_psi {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (psi r) (Ico 0 1) ∧ StrictConvexOn ℝ (Ico 0 1) (psi r) ∧
    MapsTo (psi r) (Ico 0 1) (Ici (-r)) ∧ MapsTo (psiInv r) (Ici (-r)) (Ico 0 1) ∧
    (∀ y ∈ Ici (-r), psi r (psiInv r y) = y) ∧ (∀ z ∈ Ico (0 : ℝ) 1, psiInv r (psi r z) = z) ∧
    StrictMonoOn (psiInv r) (Ici (-r)) ∧ StrictConcaveOn ℝ (Ici (-r)) (psiInv r) ∧
    (zStar r ∈ Ioo (2 / 3 : ℝ) 1 ∧ psi r (zStar r) = zStar r ∧
      ∀ z ∈ Ioo (0 : ℝ) 1, psi r z = z → z = zStar r) ∧
    (∀ z ∈ Ico 0 (zStar r), psi r z < z) ∧ (∀ z ∈ Ioo (zStar r) 1, z < psi r z) := by
  obtain ⟨hz0, hzq⟩ := zStar_spec hr
  -- `z_* ∈ (2/3, 1)`
  have hz23 : 2 / 3 < zStar r := by
    by_contra h
    have hq : 3 * (2 / 3 : ℝ) ^ 2 + (2 * r - 2) * (2 / 3) + -2 * r < 0 := by nlinarith
    have := (quad_neg_iff (by norm_num : (0:ℝ) < 3) (by linarith : -2 * r < 0) hz0 hzq
      (by norm_num : (0:ℝ) ≤ 2 / 3)).1 hq
    linarith
  have hz1 : zStar r < 1 := by
    have hq : 0 < 3 * (1 : ℝ) ^ 2 + (2 * r - 2) * 1 + -2 * r := by nlinarith
    exact (quad_pos_iff (by norm_num : (0:ℝ) < 3) (by linarith : -2 * r < 0) hz0 hzq
      (by norm_num : (0:ℝ) ≤ 1)).1 hq
  have hsign : ∀ z, 0 ≤ z → z < 1 →
      (psi r z < z ↔ z < zStar r) ∧ (z < psi r z ↔ zStar r < z) := by
    intro z h0 h1
    have hd : 0 < 2 * (1 - z) := by linarith
    have e := psi_sub_self (r := r) h1
    constructor
    · rw [← sub_neg, e, div_neg_iff]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · linarith
        · exact (quad_neg_iff (by norm_num) (by linarith) hz0 hzq h0).1 h
      · intro h
        exact Or.inr ⟨(quad_neg_iff (by norm_num) (by linarith) hz0 hzq h0).2 h, hd⟩
    · rw [← sub_pos, e, div_pos_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact (quad_pos_iff (by norm_num) (by linarith) hz0 hzq h0).1 h
        · linarith
      · intro h
        exact Or.inl ⟨(quad_pos_iff (by norm_num) (by linarith) hz0 hzq h0).2 h, hd⟩
  have hfix : psi r (zStar r) = zStar r := by
    have e := psi_sub_self (r := r) hz1
    rw [hzq, zero_div, sub_eq_zero] at e
    exact e
  have hmaps : MapsTo (psiInv r) (Ici (-r)) (Ico 0 1) := fun y hy => (psiInv_spec hy).1
  have hright : ∀ y ∈ Ici (-r), psi r (psiInv r y) = y := fun y hy => (psiInv_spec hy).2
  refine ⟨psi_strictMonoOn r, psi_strictConvexOn r, fun z hz => psi_ge hz, hmaps, hright,
    fun z hz => psiInv_psi hz, ?_, ?_, ⟨⟨hz23, hz1⟩, hfix, ?_⟩, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra h
    have := (psi_strictMonoOn r).monotoneOn (hmaps hy) (hmaps hx) (not_lt.mp h)
    rw [hright x hx, hright y hy] at this
    linarith
  · exact strictConcaveOn_of_inverse (convex_Ico 0 1) (convex_Ici _) (psi_strictConvexOn r)
      (psi_strictMonoOn r) hmaps hright
  · intro z hz hfz
    rcases lt_trichotomy z (zStar r) with h | h | h
    · linarith [((hsign z hz.1.le hz.2).1).2 h]
    · exact h
    · linarith [((hsign z hz.1.le hz.2).2).2 h]
  · intro z hz
    exact ((hsign z hz.1 (by linarith [hz.2])).1).2 hz.2
  · intro z hz
    exact ((hsign z (by linarith [hz.1]) hz.2).2).2 hz.1


/-! ## Lemma D.1 (`lem:uniqueSSpp`): the critical point -/

/-- `(e¹, e⁰, p)` is a critical point of (32)–(34). -/
def IsCritical (r e1 e0 p : ℝ) : Prop := F1 r e1 e0 p = 0 ∧ F0 r e1 e0 p = 0 ∧ Fp r e1 e0 p = 0

/-- `Φ(z) = (ψ(z)/z)² + ψ(z)/(1 − z)` of the proof of Lemma D.1 `lem:uniqueSSpp` (Supplementary
Appendix). -/
def Phi (r z : ℝ) : ℝ := (psi r z / z) ^ 2 + psi r z / (1 - z)

section CriticalPoint

variable {r e1 e0 p : ℝ}

/-- For `p < 1` a critical point is `e⁰ = p e¹` together with (equations (S3)–(S4) `eq:ppSS1`,
`eq:ppSS2`)
`(e¹)² = 2 (r + e⁰)(1 − e¹)` and `(e¹)² = 3 (e⁰)² + 2 r e⁰`. -/
theorem IsCritical.eqs (h : IsCritical r e1 e0 p) (hp1 : p < 1) :
    e0 = p * e1 ∧ e1 ^ 2 = 2 * (r + e0) * (1 - e1) ∧ e1 ^ 2 = 3 * e0 ^ 2 + 2 * r * e0 := by
  obtain ⟨h1, h0, hp⟩ := h
  simp only [F1, F0, Fp] at h1 h0 hp
  have hg : e0 = p * e1 := by
    have : e0 - p * e1 = 0 :=
      (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr (by linarith : (1:ℝ) ≠ p))
    linarith
  subst hg
  exact ⟨rfl, by linear_combination 2 * h1, by linear_combination -2 * h0⟩

theorem isCritical_of_eqs (hg : e0 = p * e1) (hA : e1 ^ 2 = 2 * (r + e0) * (1 - e1))
    (hB : e1 ^ 2 = 3 * e0 ^ 2 + 2 * r * e0) : IsCritical r e1 e0 p := by
  subst hg
  refine ⟨?_, ?_, ?_⟩ <;> simp only [F1, F0, Fp]
  · linear_combination hA / 2
  · linear_combination -hB / 2
  · ring

/-- A critical point with `e¹ > 0` and `p ∈ [0, 1)` lies in the region of Lemma D.1 `lem:uniqueSSpp`. -/
theorem IsCritical.region (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : e1 < 1 ∧ 0 < e0 ∧ e0 < e1 ∧ 0 < p := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  have he0 : 0 ≤ e0 := by rw [hg]; positivity
  have hlt1 : e1 < 1 := by
    by_contra hc
    have : 2 * (r + e0) * (1 - e1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hpos0 : 0 < e0 := by
    rcases he0.lt_or_eq with h' | h'
    · exact h'
    · rw [← h'] at hB; nlinarith
  have hp : 0 < p := by
    by_contra hc
    have : p = 0 := le_antisymm (not_lt.mp hc) hp0
    rw [this] at hg; linarith
  exact ⟨hlt1, hpos0, by rw [hg]; nlinarith, hp⟩

/-- At a critical point in the region: `e⁰ = ψ(e¹)`, `Φ(e¹) = 1`, `p = e⁰/e¹` (proof of Lemma D.1
`lem:uniqueSSpp`, equations (S5)–(S6) `eq:ppSSres1`, `eq:ppSSres2`). -/
theorem IsCritical.psi_phi (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) : e0 = psi r e1 ∧ Phi r e1 = 1 ∧ p = e0 / e1 := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  obtain ⟨hlt1, -, -, -⟩ := h.region hr he1 hp0 hp1
  have h1 : 1 - e1 ≠ 0 := by linarith
  have he1' : e1 ≠ 0 := he1.ne'
  have hpsi : e0 = psi r e1 := by
    unfold psi; rw [hA]; field_simp; ring
  refine ⟨hpsi, ?_, by rw [hg]; field_simp⟩
  unfold Phi; rw [← hpsi]
  field_simp
  linear_combination e0 * hA - (1 - e1) * hB

theorem Phi_strictMonoOn (r : ℝ) (hr : 0 < r) :
    StrictMonoOn (Phi r) {z | z ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ psi r z} := by
  rintro x ⟨⟨hx0, hx1⟩, hpx⟩ y ⟨⟨hy0, hy1⟩, hpy⟩ hxy
  have hps : psi r x < psi r y :=
    psi_strictMonoOn r ⟨hx0.le, hx1⟩ ⟨hy0.le, hy1⟩ hxy
  have hform : ∀ z, 0 < z → z < 1 → psi r z / z = z / (2 * (1 - z)) - r / z := by
    intro z h0 h1
    have : 1 - z ≠ 0 := by linarith
    unfold psi; field_simp
  have hq : psi r x / x < psi r y / y := by
    rw [hform x hx0 hx1, hform y hy0 hy1]
    have h1 : x / (2 * (1 - x)) < y / (2 * (1 - y)) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have h2 : r / y < r / x := div_lt_div_of_pos_left hr hx0 hxy
    linarith
  have hq0 : 0 ≤ psi r x / x := div_nonneg hpx hx0.le
  have hsq : (psi r x / x) ^ 2 < (psi r y / y) ^ 2 := by
    exact pow_lt_pow_left₀ hq hq0 (by norm_num)
  have h3 : psi r x / (1 - x) < psi r y / (1 - y) := by
    calc psi r x / (1 - x) < psi r y / (1 - x) := div_lt_div_of_pos_right hps (by linarith)
      _ < psi r y / (1 - y) := div_lt_div_of_pos_left (by linarith) (by linarith) (by linarith)
  unfold Phi
  linarith

/-- **Uniqueness part of Lemma D.1 `lem:uniqueSSpp`**, in a stronger form: two critical points with `e¹ > 0`
and `p ∈ [0, 1)` coincide. -/
theorem critical_unique (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) {e1' e0' p' : ℝ} (h' : IsCritical r e1' e0' p') (he1' : 0 < e1')
    (hp0' : 0 ≤ p') (hp1' : p' < 1) : e1 = e1' ∧ e0 = e0' ∧ p = p' := by
  obtain ⟨hpsi, hphi, hp⟩ := h.psi_phi hr he1 hp0 hp1
  obtain ⟨hpsi', hphi', hp'⟩ := h'.psi_phi hr he1' hp0' hp1'
  obtain ⟨hlt, he0, -, -⟩ := h.region hr he1 hp0 hp1
  obtain ⟨hlt', he0', -, -⟩ := h'.region hr he1' hp0' hp1'
  have hS : e1 ∈ {z | z ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ psi r z} := ⟨⟨he1, hlt⟩, by rw [← hpsi]; exact he0.le⟩
  have hS' : e1' ∈ {z | z ∈ Ioo (0 : ℝ) 1 ∧ 0 ≤ psi r z} :=
    ⟨⟨he1', hlt'⟩, by rw [← hpsi']; exact he0'.le⟩
  have heq : e1 = e1' := (Phi_strictMonoOn r hr).injOn hS hS' (by rw [hphi, hphi'])
  subst heq
  have : e0 = e0' := by rw [hpsi, hpsi']
  subst this
  exact ⟨rfl, rfl, by rw [hp, hp']⟩

/-- Existence part of Lemma D.1 `lem:uniqueSSpp`: a critical point in the region, with `e¹ ∈ (ψ⁻¹(0), z_*)`. -/
theorem critical_exists (hr : 0 < r) :
    ∃ e1 e0 p : ℝ, IsCritical r e1 e0 p ∧ 0 < e1 ∧ e1 < 1 ∧ 0 < e0 ∧ e0 < e1 ∧ 0 < p ∧ p < 1 := by
  obtain ⟨hmono, -, -, -, -, -, -, -, ⟨⟨hz23, hz1⟩, hfix, -⟩, hbelow, habove⟩ := lem_psi hr
  set zs := zStar r
  set z0 := psiInv r 0
  obtain ⟨⟨hz00, hz01⟩, hpsi0⟩ := psiInv_spec (r := r) (y := 0) (by linarith)
  have hz0pos : 0 < z0 := by
    rcases hz00.lt_or_eq with h | h
    · exact h
    · exfalso; rw [← h] at hpsi0; unfold psi at hpsi0; simp at hpsi0; linarith
  have hz0lt : z0 < zs := by
    by_contra hc
    rcases (not_lt.mp hc).lt_or_eq with h | h
    · have := habove z0 ⟨h, hz01⟩; linarith
    · rw [h] at hfix; linarith
  have hcont : ContinuousOn (Phi r) (Icc z0 zs) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hx0 : x ≠ 0 := by linarith [hx.1]
    have hx1 : 1 - x ≠ 0 := by linarith [hx.2]
    have hx2 : 2 * (1 - x) ≠ 0 := by linarith [hx.2]
    unfold Phi psi
    fun_prop (disch := assumption)
  have hPhi0 : Phi r z0 = 0 := by unfold Phi; rw [hpsi0]; simp
  have hPhis : 1 < Phi r zs := by
    unfold Phi; rw [hfix, div_self (by linarith)]
    have : 0 < zs / (1 - zs) := div_pos (by linarith) (by linarith)
    linarith
  obtain ⟨z, ⟨hzl, hzu⟩, hz⟩ :=
    intermediate_value_Icc hz0lt.le hcont ⟨by rw [hPhi0]; norm_num, hPhis.le⟩
  have hzz0 : z0 < z := by
    rcases hzl.lt_or_eq with h | h
    · exact h
    · rw [← h, hPhi0] at hz; norm_num at hz
  have hzzs : z < zs := by
    rcases hzu.lt_or_eq with h | h
    · exact h
    · rw [h] at hz; linarith
  have hz0' : 0 < z := by linarith
  have hz1' : z < 1 := by linarith
  have hpos : 0 < psi r z := by
    rw [← hpsi0]; exact hmono ⟨hz00, hz01⟩ ⟨hz0'.le, hz1'⟩ hzz0
  have hlt : psi r z < z := hbelow z ⟨hz0'.le, hzzs⟩
  set e0 := psi r z with he0
  have h1 : 1 - z ≠ 0 := by linarith
  have hA : z ^ 2 = 2 * (r + e0) * (1 - z) := by rw [he0]; unfold psi; field_simp; ring
  have hA' : e0 ^ 2 * (1 - z) + e0 * z ^ 2 = z ^ 2 * (1 - z) := by
    unfold Phi at hz; rw [← he0] at hz
    field_simp at hz
    linear_combination hz
  have hB : z ^ 2 = 3 * e0 ^ 2 + 2 * r * e0 := by
    have : (1 - z) * (3 * e0 ^ 2 + 2 * r * e0 - z ^ 2) = 0 := by linear_combination hA' - e0 * hA
    have := (mul_eq_zero.mp this).resolve_left h1
    linarith
  refine ⟨z, e0, e0 / z, isCritical_of_eqs (by field_simp) hA hB, hz0', hz1', hpos, hlt,
    div_pos hpos hz0', (div_lt_one hz0').2 hlt⟩

/-- **Lemma D.1 (`lem:uniqueSSpp`).** For `r > 0` the system (32)–(34) has a unique critical
point `(e¹_{S,*}, e⁰_{S,*}, p_{S,*})` with `e¹ ∈ (0,1)`, `e⁰ ∈ (0, e¹)`, `p ∈ (0,1)`.
(`critical_unique` gives uniqueness among all critical points with `e¹ > 0`, `p ∈ [0,1)`.) -/
theorem lem_uniqueSSpp (hr : 0 < r) :
    ∃! x : ℝ × ℝ × ℝ, IsCritical r x.1 x.2.1 x.2.2 ∧ 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2.1 ∧
      x.2.1 < x.1 ∧ 0 < x.2.2 ∧ x.2.2 < 1 := by
  obtain ⟨e1, e0, p, h, h1, h2, h3, h4, h5, h6⟩ := critical_exists hr
  refine ⟨(e1, e0, p), ⟨h, h1, h2, h3, h4, h5, h6⟩, ?_⟩
  rintro ⟨e1', e0', p'⟩ ⟨h', h1', -, -, -, h5', h6'⟩
  obtain ⟨a, b, c⟩ := critical_unique hr h' h1' h5'.le h6' h h1 h5.le h6
  simp only at a b c
  rw [a, b, c]

/-! ## Lemma SD.2 (`lem:ppSSineq`) and Lemma SD.4 (`lem:ppSSeqOMG`) -/

/-- **Lemma SD.2 (`lem:ppSSineq`).** At the critical point (any critical point with `e¹ > 0`,
`p ∈ [0,1)`, which by Lemma D.1 `lem:uniqueSSpp` is the one), with `v¹ = 1 − e¹`:
(i) `e¹ > 1/2 > v¹`; (ii) `e⁰ > v¹ e¹`; (iii) `r + e⁰ > e¹/2`. -/
theorem lem_ppSSineq (hr : 0 < r) (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp0 : 0 ≤ p)
    (hp1 : p < 1) :
    (1 / 2 < e1 ∧ 1 - e1 < 1 / 2) ∧ (1 - e1) * e1 < e0 ∧ e1 / 2 < r + e0 := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  obtain ⟨hlt1, he0, he01, -⟩ := h.region hr he1 hp0 hp1
  have hi : 1 / 2 < e1 := by
    by_contra hc
    have hc' : e1 ≤ 1 / 2 := not_lt.mp hc
    have hre : r + e0 ≤ 1 / 4 := by nlinarith
    have hge : r + e0 ≤ 3 * e0 ^ 2 + 2 * r * e0 := by nlinarith
    nlinarith
  have hii : (1 - e1) * e1 < e0 := by
    have hA' : e0 ^ 2 * (1 - e1) + e0 * e1 ^ 2 = e1 ^ 2 * (1 - e1) := by
      linear_combination e0 * hA - (1 - e1) * hB
    by_contra hc
    have hc' : e0 ≤ (1 - e1) * e1 := not_lt.mp hc
    have h1 : 0 < 1 - e1 := by linarith
    have hsq : e0 ^ 2 ≤ ((1 - e1) * e1) ^ 2 := pow_le_pow_left₀ he0.le hc' 2
    have : e1 ^ 2 * (1 - e1) ≤ e1 ^ 2 * (1 - e1) * ((1 - e1) ^ 2 + e1) := by
      nlinarith [mul_le_mul_of_nonneg_left hsq h1.le, mul_le_mul_of_nonneg_left hc' (sq_nonneg e1)]
    have hpos : 0 < e1 ^ 2 * (1 - e1) := by positivity
    have : 1 ≤ (1 - e1) ^ 2 + e1 := by
      by_contra hc2; nlinarith
    nlinarith
  refine ⟨⟨hi, by linarith⟩, hii, ?_⟩
  nlinarith

/-- **Lemma SD.4 (`lem:ppSSeqOMG`).** At the critical point:
(i) `(e¹)² − e¹ + e⁰ (2e¹ + r + e⁰ − p) = r p (2 − e¹)`;
(ii) `2r − r e¹ + 2e⁰ − 2e⁰e¹ − 3(e⁰)² = r (2e⁰ + e¹)`. -/
theorem lem_ppSSeqOMG (h : IsCritical r e1 e0 p) (he1 : 0 < e1) (hp1 : p < 1) :
    e1 ^ 2 - e1 + e0 * (2 * e1 + r + e0 - p) = r * p * (2 - e1) ∧
      2 * r - r * e1 + 2 * e0 - 2 * e0 * e1 - 3 * e0 ^ 2 = r * (2 * e0 + e1) := by
  obtain ⟨hg, hA, hB⟩ := h.eqs hp1
  obtain ⟨h1, h0, -⟩ := h
  simp only [F1, F0] at h1 h0
  have hg' : e0 - p * e1 = 0 := by linarith
  constructor
  · have : e1 * (e1 ^ 2 - e1 + e0 * (2 * e1 + r + e0 - p) - r * p * (2 - e1)) = 0 := by
      linear_combination (2 * e0 * e1 - e0 - e1 * r + 2 * r) * hg' + 4 * e0 * h1 - 2 * (e1 - 1) * h0
    have := (mul_eq_zero.mp this).resolve_left he1.ne'
    linarith
  · linear_combination (-2 * (e0 + e1 - 1)) * hg' - 2 * h1 - 2 * h0

end CriticalPoint


/-! ## Lemma D.6 (`lem:constraints`) -/

section Constraints

variable {r : ℝ} {e1 e0 p : ℝ → ℝ}

/-- The constraints of Problem 1 `prob:ODEsyme` hold at `t = 0` for a trajectory of (32)–(34) on
`[0, ∞)`
that satisfies them for `t > 0` (`e¹ ∈ (0,1)`, `e⁰ ∈ (0, 1 − e¹)`, `p ≥ 0`). The proof only
uses the ODE at `t = 0` (one-sided derivative); `p₀ < 1` is not included here. -/
theorem constraints_at_zero (hr : 0 < r)
    (hd1 : ∀ t, 0 ≤ t → HasDerivWithinAt e1 (F1 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hd0 : ∀ t, 0 ≤ t → HasDerivWithinAt e0 (F0 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hdp : ∀ t, 0 ≤ t → HasDerivWithinAt p (Fp r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hc : ∀ t, 0 < t → 0 < e1 t ∧ e1 t < 1 ∧ 0 < e0 t ∧ e0 t < 1 - e1 t ∧ 0 ≤ p t ∧ p t < 1) :
    0 < e1 0 ∧ e1 0 < 1 ∧ 0 < e0 0 ∧ e0 0 < 1 - e1 0 ∧ 0 ≤ p 0 := by
  have c1 := (hd1 0 le_rfl).continuousWithinAt
  have c0 := (hd0 0 le_rfl).continuousWithinAt
  have cp := (hdp 0 le_rfl).continuousWithinAt
  have hp0 : 0 ≤ p 0 := rval_ge cp fun t ht => (hc t ht).2.2.2.2.1
  have hp1 : p 0 ≤ 1 := rval_le cp fun t ht => (hc t ht).2.2.2.2.2.le
  have he1a : 0 ≤ e1 0 := rval_ge c1 fun t ht => (hc t ht).1.le
  have he1b : e1 0 ≤ 1 := rval_le c1 fun t ht => (hc t ht).2.1.le
  have he0a : 0 ≤ e0 0 := rval_ge c0 fun t ht => (hc t ht).2.2.1.le
  -- `e¹₀ > 0`: otherwise `ė¹₀ = −r < 0`, while `e¹ > 0 = e¹₀` for `t > 0`
  have he1pos : 0 < e1 0 := by
    rcases he1a.lt_or_eq with h | h
    · exact h
    · exfalso
      have := rderiv_zero_nonneg (hd1 0 le_rfl) (fun t ht => by rw [← h]; exact (hc t ht).1.le)
      simp only [F1, ← h] at this
      linarith
  -- `e¹₀ < 1`: otherwise `ė¹₀ = 1/2 > 0`, while `e¹ < 1 = e¹₀` for `t > 0`
  have he1lt : e1 0 < 1 := by
    rcases he1b.lt_or_eq with h | h
    · exact h
    · exfalso
      have := rderiv_zero_nonpos (hd1 0 le_rfl) (fun t ht => by rw [h]; exact (hc t ht).2.1.le)
      simp only [F1, h] at this
      linarith
  -- `e⁰₀ > 0`: otherwise `ė⁰₀ = −(e¹₀)²/2 < 0`, while `e⁰ > 0 = e⁰₀` for `t > 0`
  have he0pos : 0 < e0 0 := by
    rcases he0a.lt_or_eq with h | h
    · exact h
    · exfalso
      have := rderiv_zero_nonneg (hd0 0 le_rfl) (fun t ht => by rw [← h]; exact (hc t ht).2.2.1.le)
      simp only [F0, ← h] at this
      nlinarith
  -- `e⁰₀ + e¹₀ < 1`: otherwise `ė⁰₀ + ė¹₀ = (e⁰₀)²/2 > 0`, while `e⁰ + e¹ < 1` for `t > 0`
  have hsum : e0 0 < 1 - e1 0 := by
    have cs : ContinuousWithinAt (fun t => e0 t + e1 t) (Ici 0) 0 := c0.add c1
    have hle : e0 0 + e1 0 ≤ 1 := rval_le cs fun t ht => by linarith [(hc t ht).2.2.2.1]
    rcases hle.lt_or_eq with h | h
    · linarith
    · exfalso
      have := rderiv_zero_nonpos ((hd0 0 le_rfl).add (hd1 0 le_rfl))
        (fun t ht => by simp only [Pi.add_apply]; rw [h]; linarith [(hc t ht).2.2.2.1])
      have hv : e1 0 = 1 - e0 0 := by linarith
      simp only [F0, F1, hv] at this
      nlinarith
  exact ⟨he1pos, he1lt, he0pos, hsum, hp0⟩

/-- **Lemma D.6 (`lem:constraints`).** Let `(e¹, e⁰, p)` solve (32)–(34) on `[0, ∞)` and satisfy
the constraints of Problem 1 `prob:ODEsyme` for `t > 0`. Assume the conclusions of Lemma D.3
`lem:SalltoSS`
(convergence to the critical point `(e¹_*, e⁰_*, p_*)`, `ṗ > 0`) and Lemma D.5 `lem:e over time`
(`ė¹ > 0`, `ė⁰ < 0`) for `t > 0`;
these are the inputs used in the paper's proof. Then the constraints and `ṗ₀ > 0` hold at
`t = 0`. (`constraints_at_zero` shows that all constraints except `p₀ < 1` need none of these
inputs.) -/
theorem lem_constraints (hr : 0 < r) {e1s e0s ps : ℝ} (hcrit : IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps1 : ps < 1)
    (hd1 : ∀ t, 0 ≤ t → HasDerivWithinAt e1 (F1 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hd0 : ∀ t, 0 ≤ t → HasDerivWithinAt e0 (F0 r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hdp : ∀ t, 0 ≤ t → HasDerivWithinAt p (Fp r (e1 t) (e0 t) (p t)) (Ici 0) t)
    (hc : ∀ t, 0 < t → 0 < e1 t ∧ e1 t < 1 ∧ 0 < e0 t ∧ e0 t < 1 - e1 t ∧ 0 ≤ p t ∧ p t < 1)
    (hlim1 : Tendsto e1 atTop (𝓝 e1s)) (hlim0 : Tendsto e0 atTop (𝓝 e0s))
    (hlimp : Tendsto p atTop (𝓝 ps))
    (hmon1 : ∀ t, 0 < t → 0 < F1 r (e1 t) (e0 t) (p t))
    (hmon0 : ∀ t, 0 < t → F0 r (e1 t) (e0 t) (p t) < 0)
    (hmonp : ∀ t, 0 < t → 0 < Fp r (e1 t) (e0 t) (p t)) :
    (0 < e1 0 ∧ e1 0 < 1 ∧ 0 < e0 0 ∧ e0 0 < 1 - e1 0 ∧ 0 ≤ p 0 ∧ p 0 < 1) ∧
      0 < Fp r (e1 0) (e0 0) (p 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := constraints_at_zero hr hd1 hd0 hdp hc
  obtain ⟨hg, -, -⟩ := hcrit.eqs hps1
  -- monotonicity on `[0, ∞)` from the derivative signs on `(0, ∞)`
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have cont : ∀ f : ℝ → ℝ, (∀ t, 0 ≤ t → ∃ f', HasDerivWithinAt f f' (Ici 0) t) →
      ContinuousOn f (Ici 0) := fun f hf t ht => by
    obtain ⟨f', h⟩ := hf t ht; exact h.continuousWithinAt
  have m1 : MonotoneOn e1 (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (cont e1 fun t ht => ⟨_, hd1 t ht⟩)
      (fun t ht => by rw [hint] at ht ⊢; exact (hd1 t (le_of_lt ht)).mono Ioi_subset_Ici_self)
      (fun t ht => by rw [hint] at ht; exact (hmon1 t ht).le)
  have m0 : AntitoneOn e0 (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (cont e0 fun t ht => ⟨_, hd0 t ht⟩)
      (fun t ht => by rw [hint] at ht ⊢; exact (hd0 t (le_of_lt ht)).mono Ioi_subset_Ici_self)
      (fun t ht => by rw [hint] at ht; exact (hmon0 t ht).le)
  have mp : StrictMonoOn p (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (cont p fun t ht => ⟨_, hdp t ht⟩)
      (fun t ht => by rw [hint] at ht ⊢; exact (hdp t (le_of_lt ht)).mono Ioi_subset_Ici_self)
      (fun t ht => by rw [hint] at ht; exact hmonp t ht)
  have b1 : e1 0 ≤ e1s := ge_of_tendsto hlim1
    (eventually_atTop.2 ⟨0, fun t ht => m1 (self_mem_Ici (a := (0:ℝ))) ht ht⟩)
  have b0 : e0s ≤ e0 0 := le_of_tendsto hlim0
    (eventually_atTop.2 ⟨0, fun t ht => m0 (self_mem_Ici (a := (0:ℝ))) ht ht⟩)
  have bp1 : p 1 ≤ ps := ge_of_tendsto hlimp
    (eventually_atTop.2 ⟨1, fun t ht => mp.monotoneOn (by norm_num : (1:ℝ) ∈ Ici 0)
      (by simp only [mem_Ici]; linarith) ht⟩)
  have bp : p 0 < ps :=
    lt_of_lt_of_le (mp (self_mem_Ici (a := (0:ℝ))) (by norm_num : (1:ℝ) ∈ Ici 0) one_pos) bp1
  refine ⟨⟨h1, h2, h3, h4, h5, by linarith⟩, ?_⟩
  -- `ṗ₀ = (1 − p₀)(e⁰₀ − p₀e¹₀) > (1 − p₀)(e⁰_* − p_* e¹_*) = 0`
  simp only [Fp]
  apply mul_pos (by linarith)
  have : p 0 * e1 0 ≤ p 0 * e1s := mul_le_mul_of_nonneg_left b1 h5
  have : p 0 * e1s < ps * e1s := mul_lt_mul_of_pos_right bp he1s
  linarith

end Constraints

/-- The constraints of (4)–(7) (`v⁰, v¹ ∈ (0,1)`, `v⁰ < v¹`) are those of Problem 1 `prob:ODEsyme`
(`e¹ ∈ (0,1)`, `e⁰ ∈ (0, 1 − e¹)`; footnote to these constraints in Appendix D). -/
theorem constraints_iff {v1 v0 : ℝ} :
    (0 < v1 ∧ v1 < 1 ∧ 0 < v0 ∧ v0 < 1 ∧ v0 < v1) ↔
      (0 < 1 - v1 ∧ 1 - v1 < 1 ∧ 0 < v1 - v0 ∧ v1 - v0 < 1 - (1 - v1)) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

end RevealingRR.Symmetric

end
