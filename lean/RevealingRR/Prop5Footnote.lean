import RevealingRR.Regularity
import RevealingRR.SMProof

/-!
# Proposition 5 `prop:1peff`, footnote: `e^{0,B}` decreases and `e^{0,B} < e^{1,B}`

The footnote to Proposition 5 `prop:1peff` says (by a computer-assisted proof) that, in the
equilibrium of Proposition 4 `prop:uniqeq1p` (one firm's breakthrough public, belief `p̂ < p^B_*`),
firm `B`'s effort `e^{0,B}_t` before its first breakthrough decreases over time, and that it jumps up at the first
breakthrough, `e^{0,B}_t < e^{1,B}_t`. Supplementary Appendix SE (before Lemma SE.5 `lem:e0Bdec`)
states that `(E^{0,B}_A)' < 0` globally. This file reduces both claims, for every
`ρ > 0`, to two pointwise polynomial inequalities in the branch state, `QU φ > 0` and `QW φ ≥ 0`
(`prop_1peff_footnote_core`, `prop_1peff_footnote`; for the Markov strategies
`E0B_strictAnti_of_branch`); for `φ = 1`, `QU` is automatic (`prop_1peff_footnote_one`).

## The argument (a cone for the velocity, backwards in time)
Write `(a, b, c, p) = (e^{1,A}, e^{1,B}, e^{0,B}, p^B)` and `(A, B, C, P)` for the field
`(F^{1,A}, F^{1,B}, F^{0,B}, F^p)` along the path; `A, B, P > 0` (Lemma SE.4 `lem:e1ABinc`, and
`ṗ > 0`). The claim is `C < 0`. Three functions of time:
* `−C`; at a zero of `C`, `Ċ = cA − bB = W` (`deriv_F0B`);
* `W = cA − bB` (`Wf`): the slope ratio `E^{1,B}'/E^{1,A}'` is below `c/b`;
* `U = φ(1 − a)P − (1 − p)A` (`Uf`): the slope `E^{1,A}'` is below `φ(1 − a)/(1 − p)`.
All three tend to `0` along the path. `W/P` and `U/P` tend to `c* s₀ − b* s₁ > 0` and
`φ(1 − a*) − (1 − q) s₀ > 0`, where `s = μ/μ^p` is the stable eigenvector
(`IsAsymStableBranch.tangent`), by the eigen-equations and Lemma SE.8 `lem:nunu1p`
(`crit_W_pos`, `crit_U_pos`; the second needs `φ ≥ 2/3` and `a* > 1/2`, Lemma `lem:e1ASS`); so `W`,
`U` are eventually positive, and then so is `−C` (`neg_of_drift`: `Ċ = W + (c + r + a) C`,
`C → 0`). At the last time `τ` where `min(−C, W, U) ≤ 0` (`cone_of_faces`), one of them vanishes
and its right derivative is `≥ 0`; but
* `−C = 0`, `W > 0`: `d(−C)/dt = −W < 0`;
* `W = 0`: `b Ẇ = bCA − bB² + A E − c b² (1 − a) P` (`W_face`), negative when `C ≤ 0`, `U ≥ 0`
  and `QW ≥ 0`;
* `U = 0`: `b (1 − p) U̇ ≤ −(1 − a)(1 − p) P · QU` (`U_face`), negative when `C ≤ 0`, `W ≥ 0`,
  `φ ≤ 1` and `QU > 0`.
So `C < 0`, `W > 0`, `U > 0` for all `t ≥ 0`. Finally `C < 0` gives `c < b`
(`c² + 2(r + a)c < b²`).

## What is assumed
Proved inputs: Propositions 4 `prop:uniqeq1p` and 5 `prop:1peff` (`prop_1peff`, stable branch
from `oneDimStableManifoldStatement`), Lemma SE.8 `lem:nunu1p` (`lem_nunu1p`), Lemma SE.7
`lem:e1ASS` (`lem_e1ASS`). Taken as hypotheses in this file: `QU φ r (x t) > 0` and
`QW φ (x t) ≥ 0` at the states of the path (they may use that the cone holds after `t`,
`ConeAfter`); `Prop5FootnoteCert.lean` proves them for `φ = 2/3` and every `ρ > 0` from a
certificate checked in Lean. For `φ = 1`, `QU = b(a + r + c) > 0` is automatic; numerically (not
part of any proof), with `φ = 1`, `QW < 0` near `p^B_*` for small `ρ`, which is why `φ = 2/3` is
used.
-/

namespace RevealingRR.Prop5Footnote

open Set Filter Topology RevealingRR.Asymmetric

noncomputable section

/-! ### The three functions and the two pointwise conditions -/

/-- `W = e^{0,B} F^{1,A} − e^{1,B} F^{1,B}`: `W > 0` says `E^{1,B}'/E^{1,A}' < E^{0,B}/E^{1,B}`. -/
def Wf (r : ℝ) (y : Fin 4 → ℝ) : ℝ := y 2 * field r y 0 - y 1 * field r y 1

/-- `U = φ (1 − e^{1,A}) F^p − (1 − p) F^{1,A}`: `U > 0` says
`E^{1,A}' < φ (1 − E^{1,A})/(1 − p)`. -/
def Uf (φ r : ℝ) (y : Fin 4 → ℝ) : ℝ := φ * (1 - y 0) * field r y 3 - (1 - y 3) * field r y 0

/-- The condition at the face `U = 0`, multiplied by `b`:
`QU = φ b (a + r + c) − (1 − φ)(φ b (c − p b) + (1 − p) b² + p φ (1 − a) c)`.
For `φ = 1` it is `b (a + r + c) > 0`. -/
def QU (φ r : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  φ * y 1 * (y 0 + r + y 2) -
    (1 - φ) * (φ * y 1 * (y 2 - y 3 * y 1) + (1 - y 3) * y 1 ^ 2 + y 3 * φ * (1 - y 0) * y 2)

/-- The condition at the face `W = 0`, multiplied by `b²`:
`QW = c b² (1 − p) − φ (b² (1 − b) − c b² (1 − p) − c² p (1 − a))`. -/
def QW (φ : ℝ) (y : Fin 4 → ℝ) : ℝ :=
  y 2 * y 1 ^ 2 * (1 - y 3) -
    φ * (y 1 ^ 2 * (1 - y 1) - y 2 * y 1 ^ 2 * (1 - y 3) - y 2 ^ 2 * y 3 * (1 - y 0))

/-! ### The face computations (pure algebra) -/

/-- **The face `W = 0`.** With `A = F^{1,A}`, `B = F^{1,B}`, `C = F^{0,B}`, `P = F^p` as reals and
`Ȧ`, `Ḃ` as in `IsSolFrom.hasDerivWithinAt_F1A`/`_F1B`, the right derivative of `W` at a time with
`cA = bB` is negative if `C ≤ 0`, `U ≥ 0` and `QW ≥ 0`. -/
theorem W_face {a b c p r φ A B C P : ℝ} (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hp1 : p < 1)
    (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hC : C ≤ 0)
    (hU : 0 ≤ φ * (1 - a) * P - (1 - p) * A) (hW : c * A - b * B = 0)
    (hQ : 0 ≤ c * b ^ 2 * (1 - p) -
      φ * (b ^ 2 * (1 - b) - c * b ^ 2 * (1 - p) - c ^ 2 * p * (1 - a))) :
    C * A + c * (a * A - ((P * b + p * B) * (1 - a) - (r + p * b) * A)) - B * B -
      b * (b * B - (A * (1 - b) - (r + a) * B)) < 0 := by
  set E := b ^ 2 * (1 - b) - c * b ^ 2 * (1 - p) - c ^ 2 * p * (1 - a) with hE
  have key : b * (C * A + c * (a * A - ((P * b + p * B) * (1 - a) - (r + p * b) * A)) - B * B -
      b * (b * B - (A * (1 - b) - (r + a) * B))) =
      b * C * A - b * B ^ 2 + A * E - c * b ^ 2 * (1 - a) * P := by
    rw [hE]
    linear_combination (-(a * b) + a * c * p - b ^ 2 - b * r - c * p) * (-hW)
  have hAE : A * E ≤ c * b ^ 2 * (1 - a) * P := by
    rcases le_or_gt E 0 with hE0 | hE0
    · have : A * E ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hA.le hE0
      have : 0 < c * b ^ 2 * (1 - a) * P := by
        have : 0 < 1 - a := by linarith
        positivity
      linarith
    · have h1p : 0 < 1 - p := by linarith
      -- `(1 − p) A E ≤ φ (1 − a) P E ≤ (1 − a) P c b² (1 − p)`
      have s1 : (1 - p) * A * E ≤ φ * (1 - a) * P * E := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 - p) * A ≤ φ * (1 - a) * P) hE0.le
        linarith
      have s2 : φ * (1 - a) * P * E ≤ (1 - a) * P * (c * b ^ 2 * (1 - p)) := by
        have h1a : 0 ≤ (1 - a) * P := mul_nonneg (by linarith) hP.le
        have : φ * E ≤ c * b ^ 2 * (1 - p) := by rw [hE]; linarith
        have := mul_le_mul_of_nonneg_left this h1a
        linarith
      have : (1 - p) * (A * E) ≤ (1 - p) * (c * b ^ 2 * (1 - a) * P) := by nlinarith
      exact le_of_mul_le_mul_left this h1p
  have hneg : b * C * A - b * B ^ 2 + A * E - c * b ^ 2 * (1 - a) * P < 0 := by
    have : b * C * A ≤ 0 := by
      have := mul_nonpos_of_nonpos_of_nonneg hC hA.le
      nlinarith
    have : 0 < b * B ^ 2 := by positivity
    linarith
  rw [← key] at hneg
  by_contra hcon
  push Not at hcon
  have := mul_nonneg hb.le hcon
  linarith

/-- **The face `U = 0`.** With `P = (1 − p)(c − p b)` (the definition of `F^p`) and `Ṗ` the
derivative of `F^p` along the path, the right derivative of `U` at a time with `U = 0` is
negative if `C ≤ 0`, `W ≥ 0`, `φ ≤ 1` and `QU > 0`. -/
theorem U_face {a b c p r φ A B C P : ℝ} (ha1 : a < 1) (hb : 0 < b) (hc : 0 < c) (hp0 : 0 ≤ p)
    (hp1 : p < 1) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hP : 0 < P) (hC : C ≤ 0)
    (hPdef : P = (1 - p) * (c - p * b)) (hW : 0 ≤ c * A - b * B)
    (hU : φ * (1 - a) * P - (1 - p) * A = 0)
    (hQ : 0 < φ * b * (a + r + c) -
      (1 - φ) * (φ * b * (c - p * b) + (1 - p) * b ^ 2 + p * φ * (1 - a) * c)) :
    -φ * A * P + φ * (1 - a) * (-P * (c - p * b) + (1 - p) * (C - (P * b + p * B))) + P * A -
      (1 - p) * (a * A - ((P * b + p * B) * (1 - a) - (r + p * b) * A)) < 0 := by
  set X := (1 - φ) * φ * (c - p * b) + (1 - φ) * (1 - p) * b - φ * (a + r + c) with hX
  have key : (1 - p) * (-φ * A * P + φ * (1 - a) * (-P * (c - p * b) + (1 - p) * (C - (P * b +
      p * B))) + P * A - (1 - p) * (a * A - ((P * b + p * B) * (1 - a) - (r + p * b) * A))) =
      (1 - a) * (1 - p) * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C) := by
    rw [hX]
    linear_combination (P * φ - P - a * p + a - b * p ^ 2 + b * p - p * r + r) * hU +
      (P * φ * (a - 1) * (φ - 1)) * hPdef
  have h1a : 0 < 1 - a := by linarith
  have h1p : 0 < 1 - p := by linarith
  -- bound the `B` term by `b B ≤ c A` and `(1 − p) A = φ (1 − a) P`
  have hBb : b * ((1 - p) * B) ≤ c * φ * (1 - a) * P := by
    have : (1 - p) * A = φ * (1 - a) * P := by linarith
    nlinarith
  have hinner : b * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C) ≤
      -(P * (φ * b * (a + r + c) -
        (1 - φ) * (φ * b * (c - p * b) + (1 - p) * b ^ 2 + p * φ * (1 - a) * c))) := by
    have t1 : b * (φ * (1 - p) * C) ≤ 0 := by
      have : φ * (1 - p) * C ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hC
      nlinarith
    have t2 : b * (p * (1 - p) * (1 - φ) * B) ≤ p * (1 - φ) * (c * φ * (1 - a) * P) := by
      have hpφ : 0 ≤ p * (1 - φ) := mul_nonneg hp0 (by linarith)
      have := mul_le_mul_of_nonneg_left hBb hpφ
      nlinarith
    rw [hX]
    nlinarith
  have hpos : 0 < P * (φ * b * (a + r + c) -
      (1 - φ) * (φ * b * (c - p * b) + (1 - p) * b ^ 2 + p * φ * (1 - a) * c)) := mul_pos hP hQ
  have hbody : b * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C) < 0 := by linarith
  have hk : 0 < (1 - a) * (1 - p) := mul_pos h1a h1p
  have hprod :
      (1 - a) * (1 - p) * (b * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C)) < 0 :=
    mul_neg_of_pos_of_neg hk hbody
  set D := -φ * A * P + φ * (1 - a) * (-P * (c - p * b) + (1 - p) * (C - (P * b + p * B))) +
    P * A - (1 - p) * (a * A - ((P * b + p * B) * (1 - a) - (r + p * b) * A)) with hD
  have hbD : b * ((1 - p) * D) < 0 := by
    rw [key]
    have e : b * ((1 - a) * (1 - p) * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C)) =
        (1 - a) * (1 - p) * (b * (P * X + p * (1 - p) * (1 - φ) * B + φ * (1 - p) * C)) := by
      ring
    rw [e]; exact hprod
  by_contra hcon
  push Not at hcon
  have := mul_nonneg (mul_nonneg hb.le h1p.le) hcon
  have e2 : b * ((1 - p) * D) = b * (1 - p) * D := by ring
  linarith


/-! ### At the critical point: the cone is entered strictly

`s = μ/μ^p` for a stable eigenvector `μ` of `J_A` (eigenvalue `l < 0`); Lemma SE.8 `lem:nunu1p`:
`s₀, s₁ > 0 > s₂`. These are the limits of `F^{1,A}/F^p`, `F^{1,B}/F^p` along the branch. -/

/-- The four rows of `J_A μ = l μ` at a critical point, divided by `μ^p`. -/
theorem crit_rows {r a b c q l : ℝ} {μ : Fin 4 → ℝ} (h3 : μ 3 ≠ 0)
    (hev : (JA r a b c q).mulVec μ = l • μ) :
    (r + a + c) * (μ 0 / μ 3) - q * (1 - a) * (μ 1 / μ 3) - b * (1 - a) = l * (μ 0 / μ 3) ∧
      c * (μ 0 / μ 3) - b * (μ 1 / μ 3) + (r + a + c) * (μ 2 / μ 3) = l * (μ 2 / μ 3) ∧
      -(q * (1 - q)) * (μ 1 / μ 3) + (1 - q) * (μ 2 / μ 3) - b * (1 - q) = l := by
  have c0 := congrFun hev 0
  have c2 := congrFun hev 2
  have c3 := congrFun hev 3
  simp only [Matrix.mulVec, dotProduct, JA, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_four, Matrix.cons_val_one,
    Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at c0 c2 c3
  refine ⟨?_, ?_, ?_⟩
  · field_simp; linear_combination c0
  · field_simp; linear_combination c2
  · field_simp; linear_combination c3

/-- **`W/P → c* s₀ − b* s₁ > 0`** (row 2 of the eigen-equation:
`c s₀ − b s₁ = (l − r − a − c) s₂`). -/
theorem crit_W_pos {r a b c q l : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) (hl : l < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c q).mulVec μ = l • μ) :
    0 < c * (μ 0 / μ 3) - b * (μ 1 / μ 3) := by
  obtain ⟨h3, -, -, h2⟩ := lem_nunu1p hr h hl hμ hev
  obtain ⟨-, r2, -⟩ := crit_rows h3 hev
  have ha := h.e1A_pos; have hc := h.e0B_pos
  have : c * (μ 0 / μ 3) - b * (μ 1 / μ 3) = (l - r - a - c) * (μ 2 / μ 3) := by linarith
  rw [this]
  exact mul_pos_of_neg_of_neg (by linarith) h2

/-- **`U/P → φ(1 − a*) − (1 − q) s₀ > 0`** for `φ ∈ [2/3, 1]`. Rows 0 and 3 give
`s₀ Σ = (1 − a)(b + q s₁)` with `Σ = r + a + b + q(1 − q) s₁ − (1 − q) s₂ > r + a + b`; with
`s₁ < q s₀` (`crit_W_pos`) this bounds `s₀ (r + a + b − q²(1 − a)) < (1 − a) b`, and
`3 b (1 − q) ≤ 2 (r + a + b − q²(1 − a))` since `a > 1/2` (Lemma SE.7 `lem:e1ASS`). -/
theorem crit_U_pos {r a b c q l φ : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) (hl : l < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c q).mulVec μ = l • μ) (hφ : 2 / 3 ≤ φ) :
    0 < φ * (1 - a) - (1 - q) * (μ 0 / μ 3) := by
  obtain ⟨h3, h0, h1, h2⟩ := lem_nunu1p hr h hl hμ hev
  obtain ⟨r0, -, r3⟩ := crit_rows h3 hev
  have hW := crit_W_pos hr h hl hμ hev
  obtain ⟨⟨-, -, hA, hAB⟩, -, -⟩ := lem_e1ASS hr h
  have hcq : c = q * b := h.e0B_eq
  have hq0 := h.p_pos; have hq1 := h.p_lt; have hb1 := h.e1B_lt; have hb0 := h.e1B_pos
  have ha1 := h.e1A_lt
  set s0 := μ 0 / μ 3; set s1 := μ 1 / μ 3; set s2 := μ 2 / μ 3
  -- `s₀ Σ = (1 − a)(b + q s₁)`
  have hS : s0 * (r + a + b + q * (1 - q) * s1 - (1 - q) * s2) = (1 - a) * (b + q * s1) := by
    rw [hcq] at r0
    linear_combination r0 - s0 * r3
  have hs1 : s1 < q * s0 := by
    rw [hcq] at hW
    by_contra hc; push Not at hc
    nlinarith
  have hSig : r + a + b < r + a + b + q * (1 - q) * s1 - (1 - q) * s2 := by
    have : 0 < q * (1 - q) * s1 := mul_pos (mul_pos hq0 (by linarith)) h1
    have : 0 < -((1 - q) * s2) := by nlinarith
    linarith
  have h1a : 0 < 1 - a := by linarith
  have h1q : 0 < 1 - q := by linarith
  set D := r + a + b - q ^ 2 * (1 - a) with hDdef
  have hkey : s0 * D < (1 - a) * b := by
    have e1 : s0 * (r + a + b) < s0 * (r + a + b + q * (1 - q) * s1 - (1 - q) * s2) :=
      mul_lt_mul_of_pos_left hSig h0
    have e2 : (1 - a) * (q * s1) < (1 - a) * (q * (q * s0)) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hs1 hq0) h1a
    have e3 : s0 * D = s0 * (r + a + b) - (1 - a) * (q * (q * s0)) := by rw [hDdef]; ring
    have e4 : (1 - a) * (b + q * s1) = (1 - a) * b + (1 - a) * (q * s1) := by ring
    linarith
  have hq2 : q ^ 2 ≤ 1 := by nlinarith
  have hD : 0 < D := by
    have : q ^ 2 * (1 - a) ≤ 1 - a := by nlinarith
    rw [hDdef]; linarith
  have h23 : 3 * b * (1 - q) ≤ 2 * D := by
    rw [hDdef]
    rcases le_or_gt (1 / 3) q with hq | hq
    · have t1 : 3 * b * (1 - q) ≤ 2 * b := by nlinarith
      have t2 : q ^ 2 * (1 - a) ≤ 1 - a := by nlinarith
      linarith
    · have t1 : 2 * q ^ 2 * (1 - a) ≤ 3 * b * q := by
        have : q ^ 2 * (1 - a) ≤ q * q := by nlinarith
        have : 2 * (q * q) ≤ 3 * b * q := by nlinarith
        linarith
      linarith
  have k1 : (1 - q) * (s0 * D) < (1 - q) * ((1 - a) * b) := mul_lt_mul_of_pos_left hkey h1q
  have k2 : (1 - a) * ((1 - q) * b) ≤ (1 - a) * (2 / 3 * D) :=
    mul_le_mul_of_nonneg_left (by linarith) h1a.le
  have k3 : ((1 - q) * s0) * D < (2 / 3 * (1 - a)) * D := by
    have e1 : (1 - q) * (s0 * D) = ((1 - q) * s0) * D := by ring
    have e2 : (1 - q) * ((1 - a) * b) = (1 - a) * ((1 - q) * b) := by ring
    have e3 : (1 - a) * (2 / 3 * D) = (2 / 3 * (1 - a)) * D := by ring
    linarith
  have k4 : (1 - q) * s0 < 2 / 3 * (1 - a) := lt_of_mul_lt_mul_right k3 hD.le
  have k5 : 2 / 3 * (1 - a) ≤ φ * (1 - a) := mul_le_mul_of_nonneg_right hφ h1a.le
  linarith


/-! ### Derivatives along a solution -/

section Deriv

variable {r : ℝ} {x : ℝ → Fin 4 → ℝ}

/-- Right derivative of `F^{0,B}` along a solution: `Ċ = cC − bB + Ac + (r + a)C`. -/
theorem deriv_F0B (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => field r (x s) 2)
      (x t 2 * field r (x t) 2 - x t 1 * field r (x t) 1 + field r (x t) 0 * x t 2 +
        (r + x t 0) * field r (x t) 2) (Ici t) t := by
  have hA := hx.coord 0 ht; have hB := hx.coord 1 ht; have hC := hx.coord 2 ht
  have H := (((hC.pow 2).const_mul (1 / 2)).sub ((hB.pow 2).const_mul (1 / 2))).add
    ((hA.const_add r).mul hC)
  convert H using 1
  · funext s; simp only [field_two, F0B, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  · push_cast; ring

/-- Right derivative of `F^p = (1 − p)(c − p b)` along a solution. -/
theorem deriv_Fp (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => field r (x s) 3)
      (-field r (x t) 3 * (x t 2 - x t 3 * x t 1) +
        (1 - x t 3) * (field r (x t) 2 - (field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1)))
      (Ici t) t := by
  have hB := hx.coord 1 ht; have hC := hx.coord 2 ht; have hp := hx.coord 3 ht
  have H := (hp.const_sub 1).mul (hC.sub (hp.mul hB))
  convert H using 1
  funext s; simp only [field_three, Fp, Pi.sub_apply, Pi.mul_apply]

theorem deriv_F1A (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => field r (x s) 0)
      (x t 0 * field r (x t) 0 - ((field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1) *
        (1 - x t 0) - (r + x t 3 * x t 1) * field r (x t) 0)) (Ici t) t := by
  have := hx.hasDerivWithinAt_F1A (σ := 1) ht
  simp only [one_mul] at this
  exact this

theorem deriv_F1B (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => field r (x s) 1)
      (x t 1 * field r (x t) 1 - (field r (x t) 0 * (1 - x t 1) - (r + x t 0) * field r (x t) 1))
      (Ici t) t := by
  have := hx.hasDerivWithinAt_F1B (σ := 1) ht
  simp only [one_mul] at this
  exact this

/-- Right derivative of `W = cA − bB` along a solution. -/
theorem deriv_W (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Wf r (x s))
      (field r (x t) 2 * field r (x t) 0 + x t 2 * (x t 0 * field r (x t) 0 -
        ((field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1) * (1 - x t 0) -
          (r + x t 3 * x t 1) * field r (x t) 0)) - field r (x t) 1 * field r (x t) 1 -
        x t 1 * (x t 1 * field r (x t) 1 - (field r (x t) 0 * (1 - x t 1) -
          (r + x t 0) * field r (x t) 1))) (Ici t) t := by
  have H := ((hx.coord 2 ht).mul (deriv_F1A hx ht)).sub ((hx.coord 1 ht).mul (deriv_F1B hx ht))
  convert H using 1
  · funext s; simp only [Wf, Pi.sub_apply, Pi.mul_apply]
  · ring

/-- Right derivative of `U = φ(1 − a)P − (1 − p)A` along a solution. -/
theorem deriv_U (φ : ℝ) (hx : IsSolFrom r x 0) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => Uf φ r (x s))
      (-φ * field r (x t) 0 * field r (x t) 3 + φ * (1 - x t 0) *
        (-field r (x t) 3 * (x t 2 - x t 3 * x t 1) +
          (1 - x t 3) * (field r (x t) 2 - (field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1))) +
        field r (x t) 3 * field r (x t) 0 - (1 - x t 3) * (x t 0 * field r (x t) 0 -
          ((field r (x t) 3 * x t 1 + x t 3 * field r (x t) 1) * (1 - x t 0) -
            (r + x t 3 * x t 1) * field r (x t) 0))) (Ici t) t := by
  have H := (((hx.coord 0 ht).const_sub 1).const_mul φ |>.mul (deriv_Fp hx ht)).sub
    (((hx.coord 3 ht).const_sub 1).mul (deriv_F1A hx ht))
  convert H using 1
  · funext s; simp only [Uf, Pi.sub_apply, Pi.mul_apply]
  · ring

theorem cont_field (hx : IsSolFrom r x 0) (i : Fin 4) :
    ContinuousOn (fun s => field r (x s) i) (Ici 0) :=
  (continuous_apply i).comp_continuousOn ((continuous_field r).comp_continuousOn hx.cont)

end Deriv

/-! ### Barrier: once `C ≥ 0` where `W > 0`, `C` stays away from `0` -/

/-- Once at or above a level `x` where the drift is positive, a path stays there (as
`D4ii.stay_above`). -/
theorem stay_above' {u u' : ℝ → ℝ} {T x t₁ : ℝ} (hc : ContinuousOn u (Ici T))
    (hd : ∀ t, T ≤ t → HasDerivWithinAt u (u' t) (Ici t) t)
    (hpos : ∀ t, T ≤ t → u t = x → 0 < u' t) (ht₁ : T ≤ t₁) (hx : x ≤ u t₁) :
    ∀ t, t₁ ≤ t → x ≤ u t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  obtain ⟨τ, hτ, hτx, hbel⟩ := last_downcrossing ht
    (hc.mono fun y hy => mem_Ici.2 (ht₁.trans hy.1)) hx hlt
  have hev := eventually_lt_of_rderiv_pos (hd τ (ht₁.trans hτ.1)) (hpos τ (ht₁.trans hτ.1) hτx)
  obtain ⟨y, hy1, hy2⟩ := (hev.and (Ioc_mem_nhdsGT hτ.2)).exists
  have := hbel y hy2
  linarith

/-- **`C < 0` from the time on which `W > 0`.** If `Ċ = W + κ C` with `κ > 0`, `W > 0` on
`[T, ∞)` and `C → 0`, then `C < 0` on `[T, ∞)`. -/
theorem neg_of_drift {C C' W κ : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn C (Ici T))
    (hd : ∀ t, T ≤ t → HasDerivWithinAt C (C' t) (Ici t) t)
    (hC' : ∀ t, T ≤ t → C' t = W t + κ t * C t) (hW : ∀ t, T ≤ t → 0 < W t)
    (hκ : ∀ t, T ≤ t → 0 < κ t) (hlim : Tendsto C atTop (𝓝 0)) : ∀ t, T ≤ t → C t < 0 := by
  intro t₁ ht₁
  by_contra h0
  push Not at h0
  have hd1 : 0 < C' t₁ := by
    rw [hC' t₁ ht₁]; have := mul_nonneg (hκ t₁ ht₁).le h0; linarith [hW t₁ ht₁]
  obtain ⟨t₂, ht₂, ht₁₂⟩ := ((eventually_lt_of_rderiv_pos (hd t₁ ht₁) hd1).and
    self_mem_nhdsWithin).exists
  have hx0 : 0 < C t₂ := lt_of_le_of_lt h0 ht₂
  have hstay := stay_above' hc hd (x := C t₂) (fun t ht hCt => by
    rw [hC' t ht, hCt]; have := mul_pos (hκ t ht) hx0; linarith [hW t ht])
    (ht₁.trans (le_of_lt ht₁₂)) le_rfl
  obtain ⟨t₃, ht₃⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hx0))
  have := hstay (max t₃ t₂) (le_max_right _ _)
  have := ht₃ (max t₃ t₂) (le_max_left _ _)
  linarith

/-! ### The cone argument along a solution -/

/-- The cone holds after time `t`: `C < 0`, `W > 0`, `U > 0` on `(t, ∞)`. -/
def ConeAfter (φ r : ℝ) (x : ℝ → Fin 4 → ℝ) (t : ℝ) : Prop :=
  ∀ s, t < s → field r (x s) 2 < 0 ∧ 0 < Wf r (x s) ∧ 0 < Uf φ r (x s)

/-- **The cone is invariant backwards in time.** Let `x` solve the system on `[0, ∞)` inside the
constraint set, with `F^{1,A}, F^{1,B}, F^p > 0`, `F^{0,B} → 0`, and `W, U > 0` for all large
`t`. If `QU > 0` and `QW ≥ 0` hold at every time after which the cone holds, then
`F^{0,B} < 0`, `W > 0` and `U > 0` at all `t ≥ 0`. -/
theorem cone_of_faces {r φ : ℝ} {x : ℝ → Fin 4 → ℝ} (hr : 0 < r) (hφ : 0 < φ) (hφ1 : φ ≤ 1)
    (hx : IsSolFrom r x 0) (hadm : ∀ t, 0 ≤ t → Admissible (x t))
    (hAB : ∀ t, 0 ≤ t → 0 < field r (x t) 0 ∧ 0 < field r (x t) 1)
    (hP : ∀ t, 0 ≤ t → 0 < field r (x t) 3)
    (hev : ∀ᶠ t in atTop, 0 < Wf r (x t) ∧ 0 < Uf φ r (x t))
    (hC0 : Tendsto (fun t => field r (x t) 2) atTop (𝓝 0))
    (HU : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 < QU φ r (x t))
    (HW : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 ≤ QW φ (x t)) :
    ∀ t, 0 ≤ t → field r (x t) 2 < 0 ∧ 0 < Wf r (x t) ∧ 0 < Uf φ r (x t) := by
  have cW : ContinuousOn (fun s => Wf r (x s)) (Ici 0) := by
    unfold Wf
    exact ((hx.coord_cont 2).mul (cont_field hx 0)).sub ((hx.coord_cont 1).mul (cont_field hx 1))
  have cU : ContinuousOn (fun s => Uf φ r (x s)) (Ici 0) := by
    unfold Uf
    exact ((continuousOn_const.mul (continuousOn_const.sub (hx.coord_cont 0))).mul
      (cont_field hx 3)).sub ((continuousOn_const.sub (hx.coord_cont 3)).mul (cont_field hx 0))
  have cC : ContinuousOn (fun s => field r (x s) 2) (Ici 0) := cont_field hx 2
  -- 1. eventually `C < 0`
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  set T' := max T 0
  have hCneg : ∀ t, T' ≤ t → field r (x t) 2 < 0 := by
    refine neg_of_drift (C := fun s => field r (x s) 2) (W := fun s => Wf r (x s))
      (κ := fun s => x s 2 + r + x s 0) (cC.mono (Ici_subset_Ici.2 (le_max_right _ _)))
      (fun t ht => deriv_F0B hx ((le_max_right _ _).trans ht)) (fun t _ => by simp only [Wf]; ring)
      (fun t ht => (hT t ((le_max_left _ _).trans ht)).1) (fun t ht => ?_) hC0
    have hh := hadm t ((le_max_right _ _).trans ht)
    have := hh.e0B_pos; have := hh.e1A_pos
    linarith
  -- 2. the last bad time
  set Dm := fun s => min (-field r (x s) 2) (min (Wf r (x s)) (Uf φ r (x s)))
  have cCn : ContinuousOn (fun s => -field r (x s) 2) (Ici 0) := cC.neg
  have cD : ContinuousOn Dm (Ici 0) := ContinuousOn.inf cCn (ContinuousOn.inf cW cU)
  have hevD : ∀ᶠ t in atTop, 0 < Dm t := by
    filter_upwards [eventually_ge_atTop T'] with t ht
    have h1 := hCneg t ht
    have h2 := hT t ((le_max_left _ _).trans ht)
    exact lt_min (by linarith) (lt_min h2.1 h2.2)
  intro t₀ ht₀
  by_contra hbad
  have hD₀ : Dm t₀ ≤ 0 := by
    by_contra h; push Not at h
    apply hbad
    have h' := lt_min_iff.1 h
    have h'' := lt_min_iff.1 h'.2
    exact ⟨by linarith [h'.1], h''.1, h''.2⟩
  obtain ⟨τ, hτ0, hDτ, hafter⟩ := exists_last_nonpos cD hevD ht₀ hD₀
  have hcone : ConeAfter φ r x τ := fun s hs => by
    have h' := lt_min_iff.1 (hafter s hs)
    have h'' := lt_min_iff.1 h'.2
    exact ⟨by linarith [h'.1], h''.1, h''.2⟩
  have hcw : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ContinuousWithinAt f (Ici τ) τ := fun hf =>
    (hf τ (mem_Ici.2 hτ0)).mono (Ici_subset_Ici.2 hτ0)
  have hC_le : field r (x τ) 2 ≤ 0 := by
    have := nonneg_of_pos_right (f := fun s => -field r (x s) 2) (hcw cCn)
      (fun s hs => by have := (hcone s hs).1; linarith)
    linarith
  have hW_ge : 0 ≤ Wf r (x τ) :=
    nonneg_of_pos_right (f := fun s => Wf r (x s)) (hcw cW) (fun s hs => (hcone s hs).2.1)
  have hU_ge : 0 ≤ Uf φ r (x τ) :=
    nonneg_of_pos_right (f := fun s => Uf φ r (x s)) (hcw cU) (fun s hs => (hcone s hs).2.2)
  -- the state at `τ`
  have ha := hadm τ hτ0
  obtain ⟨hA, hB⟩ := hAB τ hτ0
  have hPτ := hP τ hτ0
  have hPdef : field r (x τ) 3 = (1 - x τ 3) * (x τ 2 - x τ 3 * x τ 1) := rfl
  have hb0 := ha.e1B_pos; have hc0 := ha.e0B_pos; have ha1 := ha.e1A_lt; have hp1 := ha.p_lt
  have hp0 := ha.p_nonneg; have ha0 := ha.e1A_pos
  by_cases hW0 : Wf r (x τ) = 0
  · -- face `W = 0`
    have hneg := W_face (r := r) (φ := φ) ha1 hb0 hc0 hp1 hA hB hPτ hC_le hU_ge hW0
      (HW τ hτ0 hcone)
    have hnn := rderiv_nonneg (deriv_W hx hτ0) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hW0]; exact (hcone s hs).2.1.le)
    linarith
  have hWpos : 0 < Wf r (x τ) := lt_of_le_of_ne hW_ge (Ne.symm hW0)
  by_cases hC0' : field r (x τ) 2 = 0
  · -- face `C = 0`: `d(−C)/dt = −W < 0`
    have hd : HasDerivWithinAt (fun s => -field r (x s) 2) (-(x τ 2 * field r (x τ) 2 -
        x τ 1 * field r (x τ) 1 + field r (x τ) 0 * x τ 2 + (r + x τ 0) * field r (x τ) 2))
        (Ici τ) τ := (deriv_F0B hx hτ0).neg
    have hnn := rderiv_nonneg hd (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hC0']; have := (hcone s hs).1; linarith)
    have : x τ 2 * field r (x τ) 2 - x τ 1 * field r (x τ) 1 + field r (x τ) 0 * x τ 2 +
        (r + x τ 0) * field r (x τ) 2 = Wf r (x τ) := by
      rw [hC0']; simp only [Wf]; ring
    linarith
  · -- face `U = 0`
    have hCneg' : field r (x τ) 2 < 0 := lt_of_le_of_ne hC_le hC0'
    have hU0 : Uf φ r (x τ) = 0 := by
      have hmin : min (-field r (x τ) 2) (min (Wf r (x τ)) (Uf φ r (x τ))) ≤ 0 := hDτ
      rcases min_le_iff.1 hmin with h | h
      · linarith
      · rcases min_le_iff.1 h with h' | h'
        · linarith
        · linarith
    have hneg := U_face (r := r) (B := field r (x τ) 1) ha1 hb0 hc0 hp0 hp1 hφ hφ1 hPτ hC_le
      hPdef hW_ge hU0 (HU τ hτ0 hcone)
    have hnn := rderiv_nonneg (deriv_U φ hx hτ0) (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hU0]; exact (hcone s hs).2.2.le)
    linarith


/-! ### Proposition `prop:1peff`, footnote -/

/-- **Proposition 5 `prop:1peff`, footnote**, conditional on the stable branch (the
hypothesis of `prop_1peff`) and on the two face conditions (`prop_1peff_footnote` below drops the
first; `Prop5FootnoteCert.lean` proves the second for `φ = 2/3`). In the equilibrium of
Proposition 4 `prop:uniqeq1p` (`p̂ ∈ [0, p^B_*)`), for `φ ∈ [2/3, 1]`: if `QU φ > 0` and `QW φ ≥ 0` at every state `x t` after
which the cone holds (`ConeAfter`; in particular if they hold at every state of the path), then
firm `B`'s effort before its first breakthrough strictly decreases over time
(`ė^{0,B}_t < 0`) and is below its effort after the breakthrough (`e^{0,B}_t < e^{1,B}_t`). -/
theorem prop_1peff_footnote_core {r φ : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r 1)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q)
    {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) (hφ : 2 / 3 ≤ φ) (hφ1 : φ ≤ 1)
    (HU : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 < QU φ r (x t))
    (HW : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 ≤ QW φ (x t)) :
    (∀ t, 0 ≤ t → field r (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
      StrictAntiOn (fun t => x t 2) (Ici 0) := by
  have hAB := (prop_1peff hr hSB hcrit hph0 hph hx).1
  obtain ⟨xs, γ, hB⟩ := hSB
  have hq : xs 3 = q := (IsCrit.unique hr (hB.isCrit hr) hcrit).2.2.2
  rw [← hq] at hph
  obtain ⟨s₀, y, σ, hy, hσ, hyσ, hys⟩ := exists_branch_time hr hB hph0 hph
  have hE := eqOn_branch hr hB hph hy hσ hyσ hys hx
  have hP : ∀ t, 0 ≤ t → 0 < field r (x t) 3 := fun t ht => by
    rw [hE (mem_Ici.2 ht)]; exact hy.pdot (t + σ) (by linarith)
  -- the path is eventually the branch, shifted
  have hev_eq : (fun t => γ (t + σ)) =ᶠ[atTop] x := by
    refine eventually_atTop.2 ⟨max 0 (-σ), fun t ht => ?_⟩
    have h0 : 0 ≤ t := (le_max_left _ _).trans ht
    have h1 : 0 ≤ t + σ := by linarith [le_max_right 0 (-σ)]
    rw [hE (mem_Ici.2 h0)]; exact (hy.eq (t + σ) h1).symm
  have hshift : Tendsto (fun t => t + σ) atTop atTop := tendsto_atTop_add_const_right _ σ tendsto_id
  have hlim : Tendsto x atTop (𝓝 xs) := (hB.tendsto.comp hshift).congr' hev_eq
  have hcx := hB.isCrit hr
  obtain ⟨l, hl, μ, hμ, hevμ, hA, hBt⟩ := hB.tangent
  have hA' : Tendsto (fun t => field r (x t) 0 / field r (x t) 3) atTop (𝓝 (μ 0 / μ 3)) :=
    (hA.comp hshift).congr' (by filter_upwards [hev_eq] with t ht; simp only [Function.comp, ht])
  have hB' : Tendsto (fun t => field r (x t) 1 / field r (x t) 3) atTop (𝓝 (μ 1 / μ 3)) :=
    (hBt.comp hshift).congr' (by filter_upwards [hev_eq] with t ht; simp only [Function.comp, ht])
  have hco : ∀ i, Tendsto (fun t => x t i) atTop (𝓝 (xs i)) := fun i => tendsto_pi_nhds.1 hlim i
  -- `W/P` and `U/P` tend to positive limits
  have hWlim : Tendsto (fun t => x t 2 * (field r (x t) 0 / field r (x t) 3) -
      x t 1 * (field r (x t) 1 / field r (x t) 3)) atTop
      (𝓝 (xs 2 * (μ 0 / μ 3) - xs 1 * (μ 1 / μ 3))) :=
    ((hco 2).mul hA').sub ((hco 1).mul hB')
  have hUlim : Tendsto (fun t => φ * (1 - x t 0) - (1 - x t 3) *
      (field r (x t) 0 / field r (x t) 3)) atTop
      (𝓝 (φ * (1 - xs 0) - (1 - xs 3) * (μ 0 / μ 3))) :=
    ((tendsto_const_nhds.sub (hco 0)).const_mul φ).sub ((tendsto_const_nhds.sub (hco 3)).mul hA')
  have hW0 := crit_W_pos hr hcx hl hμ hevμ
  have hU0 := crit_U_pos hr hcx hl hμ hevμ hφ
  have hev : ∀ᶠ t in atTop, 0 < Wf r (x t) ∧ 0 < Uf φ r (x t) := by
    filter_upwards [hWlim.eventually (lt_mem_nhds hW0), hUlim.eventually (lt_mem_nhds hU0),
      eventually_ge_atTop 0] with t h1 h2 h3
    have hPt := hP t h3
    constructor
    · have : Wf r (x t) = field r (x t) 3 * (x t 2 * (field r (x t) 0 / field r (x t) 3) -
          x t 1 * (field r (x t) 1 / field r (x t) 3)) := by
        simp only [Wf]; field_simp
      rw [this]; exact mul_pos hPt h1
    · have : Uf φ r (x t) = field r (x t) 3 * (φ * (1 - x t 0) - (1 - x t 3) *
          (field r (x t) 0 / field r (x t) 3)) := by
        simp only [Uf]; field_simp
      rw [this]; exact mul_pos hPt h2
  have hC0 : Tendsto (fun t => field r (x t) 2) atTop (𝓝 0) := by
    have hc : Tendsto (fun t => field r (x t) 2) atTop (𝓝 (field r xs 2)) :=
      (((continuous_apply 2).comp (continuous_field r)).tendsto xs).comp hlim
    have h0 : field r xs 2 = 0 := hcx.f0B
    rwa [h0] at hc
  have hcone := cone_of_faces hr (by linarith) hφ1 hx.sol hx.adm hAB hP hev hC0 HU HW
  have hneg : ∀ t, 0 ≤ t → field r (x t) 2 < 0 := fun t ht => (hcone t ht).1
  refine ⟨fun t ht => ⟨hneg t ht, ?_⟩, strictAntiOn_of_rderiv_neg (hx.sol.coord_cont 2)
    (fun t ht => hx.sol.coord 2 ht) hneg⟩
  -- `F^{0,B} < 0` gives `c² + 2(r + a)c < b²`, hence `c < b`
  have h := hneg t ht
  have ha := hx.adm t ht
  simp only [field_two, F0B] at h
  have := ha.e0B_pos; have := ha.e1A_pos; have := ha.e1B_pos
  by_contra hcb; push Not at hcb
  nlinarith

/-- **The footnote with `φ = 1`**: `QU` is automatic, so the only condition is `QW 1 ≥ 0`,
`(1 − b) b² ≤ 2 c b² (1 − p) + c² p (1 − a)`, at the states of the path. -/
theorem prop_1peff_footnote_one {r : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r 1)
    {a b c q : ℝ} (hcrit : IsCrit r a b c q) {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q)
    {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x)
    (HW : ∀ t, 0 ≤ t → ConeAfter 1 r x t → 0 ≤ QW 1 (x t)) :
    (∀ t, 0 ≤ t → field r (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
      StrictAntiOn (fun t => x t 2) (Ici 0) := by
  refine prop_1peff_footnote_core hr hSB hcrit hph0 hph hx (by norm_num) le_rfl
    (fun t ht _ => ?_) HW
  have ha := hx.adm t ht
  have := ha.e0B_pos; have := ha.e1A_pos; have := ha.e1B_pos
  simp only [QU, sub_self, zero_mul, sub_zero, one_mul]
  positivity

/-- **Proposition 5 `prop:1peff`, footnote, without the stable-branch hypothesis**
(`oneDimStableManifoldStatement`): for every `ρ > 0`, every `p̂ ∈ [0, p^B_*)`, the equilibrium
path of Proposition 4 `prop:uniqeq1p` has `ė^{0,B} < 0` and `e^{0,B} < e^{1,B}` at all times,
given `QU φ > 0` and `QW φ ≥ 0` (`φ ∈ [2/3, 1]`) at its states. -/
theorem prop_1peff_footnote {r φ : ℝ} (hr : 0 < r) {a b c q : ℝ} (hcrit : IsCrit r a b c q)
    {ph : ℝ} (hph0 : 0 ≤ ph) (hph : ph < q) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x)
    (hφ : 2 / 3 ≤ φ) (hφ1 : φ ≤ 1)
    (HU : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 < QU φ r (x t))
    (HW : ∀ t, 0 ≤ t → ConeAfter φ r x t → 0 ≤ QW φ (x t)) :
    (∀ t, 0 ≤ t → field r (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
      StrictAntiOn (fun t => x t 2) (Ici 0) :=
  prop_1peff_footnote_core hr (asymStableBranch_both oneDimStableManifoldStatement hr).1 hcrit
    hph0 hph hx hφ hφ1 HU HW


/-! ### In terms of the Markov strategies `E^{0,B}_A`, `E^{1,B}_A` -/

/-- **Proposition 5 `prop:1peff`, footnote, for the Markov strategies**: for every `ρ > 0`
and `φ ∈ [2/3, 1]`, if `QU φ > 0` and `QW φ ≥ 0` hold at every state `xA ρ q` of the lower branch
(`q ∈ [0, p^B_*)`), then `E^{0,B}_A` is strictly decreasing on `[0, p^B_*)` and
`E^{0,B}_A < E^{1,B}_A` there. (Every equilibrium path of Proposition 4 `prop:uniqeq1p` runs along this
branch, `Regularity.xA_path`; the conditions are pointwise in the branch state, so a tube enclosure of the
branch can certify them.) -/
theorem E0B_strictAnti_of_branch {ρ φ : ℝ} (hρ : 0 < ρ) (hφ : 2 / 3 ≤ φ) (hφ1 : φ ≤ 1)
    (HU : ∀ q ∈ Ico 0 (MainTheorem.pStarA ρ), 0 < QU φ ρ (MainTheorem.xA ρ q))
    (HW : ∀ q ∈ Ico 0 (MainTheorem.pStarA ρ), 0 ≤ QW φ (MainTheorem.xA ρ q)) :
    StrictAntiOn (MainTheorem.E0B ρ) (Ico 0 (MainTheorem.pStarA ρ)) ∧
      ∀ q ∈ Ico 0 (MainTheorem.pStarA ρ), MainTheorem.E0B ρ q < MainTheorem.E1B ρ q := by
  obtain ⟨hx, hP, -⟩ := Regularity.lower_incPath oneDimStableManifoldStatement hρ
  set x := MainTheorem.solA ρ 0
  have hpath : ∀ t, 0 ≤ t → MainTheorem.xA ρ (x t 3) = x t := fun t ht =>
    Regularity.xA_path oneDimStableManifoldStatement hρ hx ht (hP.lt_lim ht).ne
  have hmem : ∀ t, 0 ≤ t → x t 3 ∈ Ico 0 (MainTheorem.pStarA ρ) := fun t ht =>
    ⟨(hx.adm t ht).p_nonneg, hP.lt_lim ht⟩
  obtain ⟨hdec, hmono⟩ := prop_1peff_footnote hρ (MainTheorem.critA_spec hρ) le_rfl
    (MainTheorem.pStarA_pos hρ) hx hφ hφ1
    (fun t ht _ => by rw [← hpath t ht]; exact HU _ (hmem t ht))
    (fun t ht _ => by rw [← hpath t ht]; exact HW _ (hmem t ht))
  have hval : ∀ t, 0 ≤ t → MainTheorem.E0B ρ (x t 3) = x t 2 ∧
      MainTheorem.E1B ρ (x t 3) = x t 1 := fun t ht => by
    simp only [MainTheorem.E0B, MainTheorem.E1B, hpath t ht, and_self]
  refine ⟨fun q₁ hq₁ q₂ hq₂ h12 => ?_, fun q hq => ?_⟩
  · obtain ⟨t₁, ht₁, hp₁⟩ := hP.surj hq₁
    obtain ⟨t₂, ht₂, hp₂⟩ := hP.surj hq₂
    have ht12 : t₁ < t₂ := by
      by_contra h; push Not at h
      have := hP.mono.monotoneOn ht₂ ht₁ h
      simp only [hp₁, hp₂] at this
      linarith
    have := hmono ht₁ ht₂ ht12
    rw [← hp₁, ← hp₂, (hval t₁ ht₁).1, (hval t₂ ht₂).1]
    exact this
  · obtain ⟨t, ht, hp⟩ := hP.surj hq
    rw [← hp, (hval t ht).1, (hval t ht).2]
    exact (hdec t ht).2

end

end RevealingRR.Prop5Footnote
