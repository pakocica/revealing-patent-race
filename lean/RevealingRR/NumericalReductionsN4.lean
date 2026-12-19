import Mathlib
import RevealingRR.Asymmetric
import RevealingRR.NumericalReductionsPoly

/-!
# N4 at the asymmetric critical point `p*_{BA}`: reduction and proof

Numerical fact **N4** (`V^{1,B}_A > V̄`, a hypothesis of Lemma F.2 `lem:postponeRcor` (ii))
in its pointwise form is
`(1 − p)(E^{1,A}_A)'(p) > E^{1,B}_A(p) − E^{1,A}_A(p)`. At `p = p*_{BA}` the slope is the
eigenvector ratio `μ^{1,A}/μ^{p}` of the stable eigenvector of `J_A` (tangency of the stable
manifold, Lemma SE.8 `lem:nunu1p`). Normalization `v = a = 1`, so `r = ρ`.

Notation: `a = e^{1,A}_*`, `b = e^{1,B}_*`, `c = e^{0,B}_*`, `p = p*_{BA}` (`IsCrit r a b c p`).

## Reduction
* `eigvec_ratio`: `μ^{1,A}/μ^{p} = R(λ)` (`RA`).
* `N4crit_iff_qHat`: `(1 − p) μ^{1,A}/μ^{p} > b − a ⇔ q(λ₁) < 0`, `q = qHat` the `λ̂`-quadratic.
* `qHat_neg_iff`: given `q(0) < 0`, `q(λ) < 0 ⇔ λ > λ̂` on `(−∞, 0]`.
* `QA_pos_iff`: `Q_A(x) > 0 ⇔ x < λ₁` on `(−∞, 0]` (coefficient signs of `lem_uniquenu1p`).
* `N4crit_iff_QA`: `(1 − p) μ^{1,A}/μ^{p} > b − a ⇔ λ₁ > λ̂ ⇔ Q_A(λ̂) > 0`.

## Proof for every `ρ > 0`
* `QA_pdiv`: `(b − a)³ Q_A(λ) = D(s) q(λ) + (a − 1) α̃ s + (a − 1) β̃`, `s = −λ`.
* `crit_curve`: the critical point lies on the curve of `NumericalReductionsPoly` with `p < 1/2`.
* `alphaT_neg`, `betaT_neg`: `α̃, β̃ < 0` (bridging identities by `linear_combination`, then
  `EA_neg`, `EB_neg`).
* `QA_lamhat_pos`: `Q_A(λ̂) > 0` for every non-positive root `λ̂` of `q`.
* `qHat_zero_neg`, `exists_lamhat`: `q(0) < 0`, so `λ̂ < 0` exists (`(1 − p) R(0) > b − a`).
* `N4_at_crit`: **N4 at `p*_{BA}`**, `b − a < (1 − p) μ^{1,A}/μ^{p}`, for all `r > 0`.

No model inputs: everything is algebra at the critical point. What remains of N4 is the
interior `[0, p̄_M]` of the lower branch (an ODE statement).
-/

namespace RevealingRR.NumericalReductions

open RevealingRR.Asymmetric Set

noncomputable section

/-! ### Pseudo-division data (generated with sympy) -/

/-- `α̃`: the coefficient of `s = −λ` in the pseudo-remainder of `Q_A(−s)` by the
`λ̂`-quadratic is `(a − 1) α̃` (`QA_pdiv`). -/
def alphaT (r a b c p : ℝ) : ℝ :=
  -b ^ (3:ℕ) + 2 * b ^ (3:ℕ) * p + b ^ (4:ℕ) + 2 * a * b ^ (2:ℕ) * p + 2 * a * b ^ (3:ℕ) -
    a ^ (2:ℕ) * b * p - a ^ (2:ℕ) * b ^ (2:ℕ) + r * b ^ (3:ℕ) - r * a * b ^ (2:ℕ) -
    2 * b ^ (3:ℕ) * p ^ (2:ℕ) - b ^ (3:ℕ) * c * p - b ^ (3:ℕ) * c ^ (2:ℕ) + b ^ (4:ℕ) * c -
    2 * a * b ^ (2:ℕ) * p ^ (2:ℕ) + 3 * a * b ^ (2:ℕ) * c * p + 3 * a * b ^ (2:ℕ) * c ^ (2:ℕ) -
    10 * a * b ^ (3:ℕ) * p - 3 * a * b ^ (3:ℕ) * c - a * b ^ (4:ℕ) + a ^ (2:ℕ) * b * p ^ (2:ℕ) -
    3 * a ^ (2:ℕ) * b * c * p - 3 * a ^ (2:ℕ) * b * c ^ (2:ℕ) + 4 * a ^ (2:ℕ) * b ^ (2:ℕ) * p +
    3 * a ^ (2:ℕ) * b ^ (2:ℕ) * c - a ^ (2:ℕ) * b ^ (3:ℕ) + a ^ (3:ℕ) * c * p +
    a ^ (3:ℕ) * c ^ (2:ℕ) - a ^ (3:ℕ) * b * c + a ^ (3:ℕ) * b ^ (2:ℕ) - 2 * r * b ^ (3:ℕ) * p +
    2 * r * a * b ^ (2:ℕ) * p - r * a * b ^ (3:ℕ) + r * a ^ (2:ℕ) * b ^ (2:ℕ) +
    b ^ (3:ℕ) * p ^ (3:ℕ) + b ^ (4:ℕ) * c * p - b ^ (5:ℕ) * p + 7 * a * b ^ (3:ℕ) * p ^ (2:ℕ) -
    3 * a * b ^ (3:ℕ) * c * p + 4 * a * b ^ (4:ℕ) * p + 3 * a ^ (2:ℕ) * b ^ (2:ℕ) * c * p +
    2 * a ^ (2:ℕ) * b ^ (3:ℕ) * p - a ^ (3:ℕ) * b * p ^ (2:ℕ) - a ^ (3:ℕ) * b * c * p -
    2 * a ^ (3:ℕ) * b ^ (2:ℕ) * p + r * b ^ (3:ℕ) * p ^ (2:ℕ) - r * a * b ^ (2:ℕ) * p ^ (2:ℕ) +
    2 * r * a * b ^ (3:ℕ) * p - 2 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p - 2 * a * b ^ (3:ℕ) * p ^ (3:ℕ)
    - 5 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) + 2 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) -
    r * a * b ^ (3:ℕ) * p ^ (2:ℕ) + r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) +
    a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (3:ℕ)

/-- `β̃`: the constant pseudo-remainder of `Q_A(−s)` by the `λ̂`-quadratic is `(a − 1) β̃`
(`QA_pdiv`). -/
def betaT (r a b c p : ℝ) : ℝ :=
  -b ^ (3:ℕ) * p - b ^ (4:ℕ) + a * b ^ (2:ℕ) * p - a * b ^ (3:ℕ) - r * b ^ (3:ℕ) +
    2 * b ^ (3:ℕ) * p ^ (2:ℕ) - b ^ (3:ℕ) * c * p + 5 * b ^ (4:ℕ) * p + b ^ (4:ℕ) * c -
    2 * a * b ^ (2:ℕ) * p ^ (2:ℕ) + 2 * a * b ^ (2:ℕ) * c * p + 2 * a * b ^ (3:ℕ) * p -
    3 * a * b ^ (3:ℕ) * c + 6 * a * b ^ (4:ℕ) - a ^ (2:ℕ) * b * c * p - a ^ (2:ℕ) * b ^ (2:ℕ) * p
    + 3 * a ^ (2:ℕ) * b ^ (2:ℕ) * c - 2 * a ^ (2:ℕ) * b ^ (3:ℕ) - a ^ (3:ℕ) * b * c +
    3 * r * b ^ (3:ℕ) * p + 2 * r * b ^ (4:ℕ) + 2 * r * a * b ^ (3:ℕ) -
    2 * r * a ^ (2:ℕ) * b ^ (2:ℕ) + r ^ (2:ℕ) * b ^ (3:ℕ) - r ^ (2:ℕ) * a * b ^ (2:ℕ) -
    b ^ (3:ℕ) * p ^ (3:ℕ) + b ^ (3:ℕ) * c * p ^ (2:ℕ) - b ^ (3:ℕ) * c ^ (2:ℕ) * p -
    6 * b ^ (4:ℕ) * p ^ (2:ℕ) + 2 * b ^ (4:ℕ) * c * p - b ^ (4:ℕ) * c ^ (2:ℕ) - 3 * b ^ (5:ℕ) * p
    + b ^ (6:ℕ) + a * b ^ (2:ℕ) * p ^ (3:ℕ) - 2 * a * b ^ (2:ℕ) * c * p ^ (2:ℕ) +
    3 * a * b ^ (2:ℕ) * c ^ (2:ℕ) * p - 3 * a * b ^ (3:ℕ) * p ^ (2:ℕ) - 5 * a * b ^ (3:ℕ) * c * p
    + 2 * a * b ^ (3:ℕ) * c ^ (2:ℕ) - 8 * a * b ^ (4:ℕ) * p + a * b ^ (4:ℕ) * c -
    4 * a * b ^ (5:ℕ) + a ^ (2:ℕ) * b * c * p ^ (2:ℕ) - 3 * a ^ (2:ℕ) * b * c ^ (2:ℕ) * p +
    3 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) + 5 * a ^ (2:ℕ) * b ^ (2:ℕ) * c * p -
    5 * a ^ (2:ℕ) * b ^ (3:ℕ) * p - 3 * a ^ (2:ℕ) * b ^ (3:ℕ) * c + a ^ (2:ℕ) * b ^ (4:ℕ) +
    a ^ (3:ℕ) * c ^ (2:ℕ) * p - 3 * a ^ (3:ℕ) * b * c * p - 2 * a ^ (3:ℕ) * b * c ^ (2:ℕ) +
    5 * a ^ (3:ℕ) * b ^ (2:ℕ) * p + 3 * a ^ (3:ℕ) * b ^ (2:ℕ) * c - a ^ (3:ℕ) * b ^ (3:ℕ) +
    a ^ (4:ℕ) * c * p + a ^ (4:ℕ) * c ^ (2:ℕ) - a ^ (4:ℕ) * b * p - a ^ (4:ℕ) * b * c +
    a ^ (4:ℕ) * b ^ (2:ℕ) - 3 * r * b ^ (3:ℕ) * p ^ (2:ℕ) - r * b ^ (3:ℕ) * c * p -
    r * b ^ (3:ℕ) * c ^ (2:ℕ) - 3 * r * b ^ (4:ℕ) * p + r * b ^ (4:ℕ) * c +
    3 * r * a * b ^ (2:ℕ) * c * p + 3 * r * a * b ^ (2:ℕ) * c ^ (2:ℕ) - 9 * r * a * b ^ (3:ℕ) * p
    - 3 * r * a * b ^ (3:ℕ) * c - 2 * r * a * b ^ (4:ℕ) - 3 * r * a ^ (2:ℕ) * b * c * p -
    3 * r * a ^ (2:ℕ) * b * c ^ (2:ℕ) + 7 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p +
    3 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * c - r * a ^ (2:ℕ) * b ^ (3:ℕ) + r * a ^ (3:ℕ) * c * p +
    r * a ^ (3:ℕ) * c ^ (2:ℕ) - r * a ^ (3:ℕ) * b * p - r * a ^ (3:ℕ) * b * c +
    2 * r * a ^ (3:ℕ) * b ^ (2:ℕ) - 2 * r ^ (2:ℕ) * b ^ (3:ℕ) * p +
    2 * r ^ (2:ℕ) * a * b ^ (2:ℕ) * p - r ^ (2:ℕ) * a * b ^ (3:ℕ) +
    r ^ (2:ℕ) * a ^ (2:ℕ) * b ^ (2:ℕ) + 2 * b ^ (4:ℕ) * p ^ (3:ℕ) - b ^ (4:ℕ) * c * p ^ (2:ℕ) +
    b ^ (4:ℕ) * c ^ (2:ℕ) * p + 2 * b ^ (5:ℕ) * p ^ (2:ℕ) - b ^ (5:ℕ) * c * p +
    2 * a * b ^ (3:ℕ) * p ^ (3:ℕ) + a * b ^ (3:ℕ) * c * p ^ (2:ℕ) -
    3 * a * b ^ (3:ℕ) * c ^ (2:ℕ) * p + 10 * a * b ^ (4:ℕ) * p ^ (2:ℕ) +
    3 * a * b ^ (4:ℕ) * c * p + 2 * a * b ^ (5:ℕ) * p - 2 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) +
    a ^ (2:ℕ) * b ^ (2:ℕ) * c * p ^ (2:ℕ) + 3 * a ^ (2:ℕ) * b ^ (2:ℕ) * c ^ (2:ℕ) * p +
    2 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) - 4 * a ^ (2:ℕ) * b ^ (3:ℕ) * c * p +
    7 * a ^ (2:ℕ) * b ^ (4:ℕ) * p - a ^ (3:ℕ) * b * c * p ^ (2:ℕ) - a ^ (3:ℕ) * b * c ^ (2:ℕ) * p
    - 2 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) + 3 * a ^ (3:ℕ) * b ^ (2:ℕ) * c * p -
    2 * a ^ (3:ℕ) * b ^ (3:ℕ) * p - a ^ (4:ℕ) * b * c * p - a ^ (4:ℕ) * b ^ (2:ℕ) * p +
    r * b ^ (3:ℕ) * p ^ (3:ℕ) + 2 * r * b ^ (4:ℕ) * p ^ (2:ℕ) + r * b ^ (4:ℕ) * c * p -
    r * b ^ (5:ℕ) * p + 6 * r * a * b ^ (3:ℕ) * p ^ (2:ℕ) - 3 * r * a * b ^ (3:ℕ) * c * p +
    7 * r * a * b ^ (4:ℕ) * p - 2 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) +
    3 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * c * p - r * a ^ (3:ℕ) * b * c * p -
    3 * r * a ^ (3:ℕ) * b ^ (2:ℕ) * p + r ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) -
    r ^ (2:ℕ) * a * b ^ (2:ℕ) * p ^ (2:ℕ) + 2 * r ^ (2:ℕ) * a * b ^ (3:ℕ) * p -
    2 * r ^ (2:ℕ) * a ^ (2:ℕ) * b ^ (2:ℕ) * p - 4 * a * b ^ (4:ℕ) * p ^ (3:ℕ) +
    a * b ^ (4:ℕ) * c * p ^ (2:ℕ) - 2 * a * b ^ (5:ℕ) * p ^ (2:ℕ) -
    a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (3:ℕ) - 2 * a ^ (2:ℕ) * b ^ (3:ℕ) * c * p ^ (2:ℕ) -
    4 * a ^ (2:ℕ) * b ^ (4:ℕ) * p ^ (2:ℕ) + a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) +
    a ^ (3:ℕ) * b ^ (2:ℕ) * c * p ^ (2:ℕ) - a ^ (3:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) +
    a ^ (4:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) - 2 * r * a * b ^ (3:ℕ) * p ^ (3:ℕ) -
    2 * r * a * b ^ (4:ℕ) * p ^ (2:ℕ) - 3 * r * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) +
    2 * r * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) - r ^ (2:ℕ) * a * b ^ (3:ℕ) * p ^ (2:ℕ) +
    r ^ (2:ℕ) * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) + 2 * a ^ (2:ℕ) * b ^ (4:ℕ) * p ^ (3:ℕ) +
    r * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (3:ℕ)

/-- The pseudo-quotient (quadratic in `s`). -/
def DN4 (r a b c p s : ℝ) : ℝ :=
  b ^ (2:ℕ) + b ^ (2:ℕ) * s - 2 * b ^ (2:ℕ) * p + b ^ (2:ℕ) * c - b ^ (3:ℕ) - a * b * s -
    a * b * c - a * b ^ (2:ℕ) + b ^ (2:ℕ) * s ^ (2:ℕ) - b ^ (2:ℕ) * p * s + b ^ (2:ℕ) * p ^ (2:ℕ)
    + 2 * b ^ (2:ℕ) * c * s - b ^ (2:ℕ) * c * p + b ^ (2:ℕ) * c ^ (2:ℕ) - b ^ (3:ℕ) * s +
    b ^ (3:ℕ) * p - b ^ (3:ℕ) * c - 2 * a * b * s ^ (2:ℕ) + a * b * p * s - 4 * a * b * c * s +
    a * b * c * p - 2 * a * b * c ^ (2:ℕ) + 2 * a * b ^ (2:ℕ) * s + 3 * a * b ^ (2:ℕ) * p +
    2 * a * b ^ (2:ℕ) * c + a ^ (2:ℕ) * s ^ (2:ℕ) + 2 * a ^ (2:ℕ) * c * s + a ^ (2:ℕ) * c ^ (2:ℕ)
    - 2 * a ^ (2:ℕ) * b * s - 2 * a ^ (2:ℕ) * b * c + 2 * a ^ (2:ℕ) * b ^ (2:ℕ) + a ^ (3:ℕ) * s +
    a ^ (3:ℕ) * c - a ^ (3:ℕ) * b + r * b ^ (2:ℕ) * s + r * b ^ (2:ℕ) * c - r * b ^ (3:ℕ) -
    2 * r * a * b * s - 2 * r * a * b * c + 2 * r * a * b ^ (2:ℕ) + r * a ^ (2:ℕ) * s +
    r * a ^ (2:ℕ) * c - r * a ^ (2:ℕ) * b + a * b ^ (2:ℕ) * p * s - 2 * a * b ^ (2:ℕ) * p ^ (2:ℕ)
    + a * b ^ (2:ℕ) * c * p - a * b ^ (3:ℕ) * p - a ^ (2:ℕ) * b * p * s - a ^ (2:ℕ) * b * c * p -
    a ^ (2:ℕ) * b ^ (2:ℕ) * p + a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ)


/-! ### The `λ̂`-quadratic and the eigenvector ratio -/

/-- `K(λ) = (w − λ)(w + h − λ) − p v^{1,A} v^{1,B}` with `w = r + a + c`, `w + h = r + a + b`
(proof of Lemma SE.8 `lem:nunu1p`); positive for `λ ≤ 0` at the critical point. -/
def KA (r a b c p l : ℝ) : ℝ := (r + a + c - l) * (r + a + b - l) - p * (1 - a) * (1 - b)

/-- The ratio `R(λ) = μ^{1,A}/μ^{p}` of the eigenvector of `J_A` for the eigenvalue `λ`
(N4): `R(λ) = b (1 − a) (w + h − λ) / K(λ)`. -/
def RA (r a b c p l : ℝ) : ℝ := b * (1 - a) * (r + a + b - l) / KA r a b c p l

/-- The quadratic `q(λ) = (b − a) K(λ) − (1 − p) b (1 − a) (w + h − λ)`; for `K(λ) > 0`,
`(1 − p) R(λ) = b − a ⇔ q(λ) = 0`, and `λ̂` is its non-positive root. -/
def qHat (r a b c p l : ℝ) : ℝ :=
  (b - a) * KA r a b c p l - (1 - p) * b * (1 - a) * (r + a + b - l)

/-- `K(λ) > 0` for `λ ≤ 0` at the critical point. -/
theorem KA_pos {r a b c p l : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl : l ≤ 0) :
    0 < KA r a b c p l := by
  obtain ⟨⟨hvv, hvA, hA, hAB⟩, -, -⟩ := lem_e1ASS hr h
  have hc0 := h.e0B_pos; have hcB := h.e0B_lt; have hp0 := h.p_pos; have hp1 := h.p_lt
  have hB1 := h.e1B_lt
  unfold KA
  have k1 : (r + a + c) ^ 2 ≤ (r + a + c - l) * (r + a + b - l) := by nlinarith
  have k2 : p * (1 - a) * (1 - b) < (r + a + c) ^ 2 := by
    have : (1 - a) * (1 - b) < 1 / 4 := by nlinarith
    have : p * ((1 - a) * (1 - b)) ≤ (1 - a) * (1 - b) := by
      have : 0 ≤ (1 - a) * (1 - b) := by nlinarith
      nlinarith
    nlinarith
  linarith

/-- **Eigenvector ratio.** For an eigenvector `μ ≠ 0` of `J_A` with eigenvalue `λ < 0`:
`μ^{p} ≠ 0` and `μ^{1,A}/μ^{p} = R(λ)` (proof of Lemma SE.8 `lem:nunu1p`). -/
theorem eigvec_ratio {r a b c p l : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl : l < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c p).mulVec μ = l • μ) :
    μ 3 ≠ 0 ∧ μ 0 / μ 3 = RA r a b c p l := by
  have h3 := (lem_nunu1p hr h hl hμ hev).1
  have hB1 := h.e1B_lt
  have hK := KA_pos hr h hl.le
  have c0 := congrFun hev 0
  have c1 := congrFun hev 1
  simp only [Matrix.mulVec, dotProduct, JA, neg_sub, add_add_sub_cancel, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    Fin.sum_univ_four, Matrix.cons_val_one, neg_mul, Matrix.cons_val, zero_mul, add_zero,
    Pi.smul_apply, smul_eq_mul] at c0 c1
  refine ⟨h3, ?_⟩
  have hvB : (1 - b) ≠ 0 := by linarith
  -- `K μ₀ = b (1 − a)(w + h − λ) μ₃`
  have key : KA r a b c p l * μ 0 = b * (1 - a) * (r + a + b - l) * μ 3 := by
    unfold KA
    apply mul_left_cancel₀ hvB
    linear_combination (1 - b) * (r + a + b - l) * c0 + (1 - b) * p * (1 - a) * c1
  unfold RA
  rw [div_eq_div_iff h3 hK.ne']
  linarith

/-- **N4 at `p*_{BA}`, step 1.** With `μ` the eigenvector of the stable eigenvalue `λ₁`
(`lem_uniquenu1p`), `(1 − p) μ^{1,A}/μ^{p} > b − a` iff `q(λ₁) < 0`. The left side is
`(1 − p)(E^{1,A}_A)'(p) − [E^{1,B}_A − E^{1,A}_A]` at `p*_{BA}`, the pointwise form of N4
(N4), by tangency of the stable manifold to `μ`. -/
theorem N4crit_iff_qHat {r a b c p l : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl : l < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c p).mulVec μ = l • μ) :
    b - a < (1 - p) * (μ 0 / μ 3) ↔ qHat r a b c p l < 0 := by
  rw [(eigvec_ratio hr h hl hμ hev).2]
  have hK := KA_pos hr h hl.le
  unfold RA qHat
  rw [mul_div_assoc', lt_div_iff₀ hK]
  constructor <;> intro H <;> nlinarith

/-- **N4 at `p*_{BA}`, step 2.** If `q(0) < 0` and `λ̂ ≤ 0` is a root of `q`, then for `λ ≤ 0`:
`q(λ) < 0 ⇔ λ̂ < λ` (`q` is a convex quadratic; divided-difference argument). -/
theorem qHat_neg_iff {r a b c p lh l : ℝ} (hr : 0 < r) (h : IsCrit r a b c p)
    (hq0 : qHat r a b c p 0 < 0) (hlh : lh ≤ 0) (hqh : qHat r a b c p lh = 0) (hl : l ≤ 0) :
    qHat r a b c p l < 0 ↔ lh < l := by
  have hAB := h.e1A_lt_e1B hr
  have dd : ∀ x y : ℝ, y * qHat r a b c p x - x * qHat r a b c p y
      + (x - y) * qHat r a b c p 0 = (b - a) * x * y * (x - y) := by
    intro x y; unfold qHat KA; ring
  have hlh' : lh ≠ 0 := by rintro rfl; linarith
  have hlh0 : lh < 0 := lt_of_le_of_ne hlh hlh'
  have E := dd l lh
  rw [hqh, mul_zero, sub_zero] at E
  constructor
  · intro H
    by_contra hc
    push Not at hc
    rcases hc.lt_or_eq with hc | hc
    · -- `l < lh`: then `q(l) > 0`
      have : (b - a) * l * lh * (l - lh) < 0 := by
        have : 0 < l * lh := mul_pos_of_neg_of_neg (by linarith) hlh0
        have : 0 < (b - a) * (l * lh) := mul_pos (by linarith) this
        nlinarith
      nlinarith
    · rw [hc, hqh] at H; exact lt_irrefl _ H
  · intro H
    have : 0 ≤ (b - a) * l * lh * (l - lh) := by
      have : 0 ≤ l * lh := mul_nonneg_of_nonpos_of_nonpos hl hlh
      have : 0 ≤ (b - a) * (l * lh) := mul_nonneg (by linarith) this
      nlinarith
    nlinarith

/-- **N4 at `p*_{BA}`, step 3 (`λ₁ > λ̂ ⇔ Q_A(λ̂) > 0`).** For `x ≤ 0` and the stable eigenvalue
`λ₁ < 0` (a root of `Q_A`): `Q_A(x) > 0 ⇔ x < λ₁`. Uses the coefficient signs of
`lem_uniquenu1p` (`d₃, d₂ > 0`, `d₀ < 0`). -/
theorem QA_pos_iff {r a b c p l1 x : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl1 : l1 < 0)
    (hQ1 : QA r a b c p l1 = 0) (hx : x ≤ 0) : 0 < QA r a b c p x ↔ x < l1 := by
  obtain ⟨hd3, hd2, hd0, -⟩ := h.coeff_signs hr
  rw [QA_eq_quart] at hQ1 ⊢
  set d3 := cd3 r a b c p; set d2 := cd2 r a b c p
  set d1 := cd1 r a b c p; set d0 := cd0 r a b c p
  have dd : ∀ x y : ℝ, y * quart d3 d2 d1 d0 x - x * quart d3 d2 d1 d0 y + (x - y) * d0
      = x * y * (x - y) * (x ^ 2 + x * y + y ^ 2 - d3 * (x + y) + d2) := by
    intro x y; unfold quart; ring
  have E := dd x l1
  rw [hQ1, mul_zero, sub_zero] at E
  have hS : 0 < x ^ 2 + x * l1 + l1 ^ 2 - d3 * (x + l1) + d2 := by nlinarith
  constructor
  · intro H
    by_contra hc
    push Not at hc
    have : 0 ≤ x * l1 * (x - l1) * (x ^ 2 + x * l1 + l1 ^ 2 - d3 * (x + l1) + d2) := by
      have : 0 ≤ x * l1 := mul_nonneg_of_nonpos_of_nonpos hx hl1.le
      have : 0 ≤ x * l1 * (x - l1) := mul_nonneg this (by linarith)
      positivity
    nlinarith
  · intro H
    have : x * l1 * (x - l1) * (x ^ 2 + x * l1 + l1 ^ 2 - d3 * (x + l1) + d2) < 0 := by
      have : 0 < x * l1 := mul_pos_of_neg_of_neg (by linarith) hl1
      have : x * l1 * (x - l1) < 0 := mul_neg_of_pos_of_neg this (by linarith)
      exact mul_neg_of_neg_of_pos this hS
    nlinarith

/-- An eigenvalue of `J_A` is a root of `Q_A`. -/
theorem QA_eq_zero_of_eig {r a b c p l : ℝ} (h : IsCrit r a b c p) {μ : Fin 4 → ℝ} (hμ : μ ≠ 0)
    (hev : (JA r a b c p).mulVec μ = l • μ) : QA r a b c p l = 0 := by
  have hdet : (JA r a b c p - l • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨μ, hμ, ?_⟩
    rw [Matrix.sub_mulVec, hev, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  have he := h.e0B_eq
  subst he
  rwa [det_JA_sub] at hdet

/-- **Reduction of N4 at `p*_{BA}`.** Let `λ₁ < 0` be the stable eigenvalue of
`J_A` with eigenvector `μ`, and `λ̂ ≤ 0` a root of the `λ̂`-quadratic `q`, with `q(0) < 0` (proved
below: `qHat_zero_neg`). Then
`(1 − p) μ^{1,A}/μ^{p} > b − a ⇔ λ₁ > λ̂ ⇔ Q_A(λ̂) > 0`. -/
theorem N4crit_iff_QA {r a b c p l1 lh : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl1 : l1 < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c p).mulVec μ = l1 • μ)
    (hq0 : qHat r a b c p 0 < 0) (hlh : lh ≤ 0) (hqh : qHat r a b c p lh = 0) :
    (b - a < (1 - p) * (μ 0 / μ 3) ↔ lh < l1) ∧ (lh < l1 ↔ 0 < QA r a b c p lh) := by
  refine ⟨?_, (QA_pos_iff hr h hl1 (QA_eq_zero_of_eig h hμ hev) hlh).symm⟩
  rw [N4crit_iff_qHat hr h hl1 hμ hev]
  exact qHat_neg_iff hr h hq0 hlh hqh hl1.le

/-! ### Proof of `Q_A(λ̂) > 0` on the critical curve -/

/-- Pseudo-division of `Q_A(λ)` by the `λ̂`-quadratic, in `s = −λ`:
`(b − a)³ Q_A(λ) = D(s) q(λ) + (a − 1) α̃ s + (a − 1) β̃`. -/
theorem QA_pdiv (r a b c p l : ℝ) :
    (b - a) ^ 3 * QA r a b c p l = DN4 r a b c p (-l) * qHat r a b c p l
      + (a - 1) * alphaT r a b c p * (-l) + (a - 1) * betaT r a b c p := by
  unfold QA DN4 qHat KA alphaT betaT; ring

/-- **The critical point on the curve `t = p*_{BA}`.** At the critical point of Lemma E.1
`lem:uniqueSS1p` (`lem_uniqueSS1p`), with `a = e^{1,A}_*`, `b = e^{1,B}_*`, `c = e^{0,B}_*`,
`p = p*_{BA}`: `c = p b`, `2 p (r + a) = b (1 − p²)`, `b (1 + p − p²) = 1 − p²`, `G(p, a) = 0`,
and `p < 1/2` (from `a > 1/2`, Lemma SE.7 `lem:e1ASS`). So `b`, `c`, `r` are rational in `(p, a)`
and `a` is the smaller root of `G(p, ·)`. -/
theorem crit_curve {r a b c p : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) :
    c = p * b ∧ 2 * p * (r + a) = b * (1 - p ^ 2) ∧ b * (1 + p - p ^ 2) = 1 - p ^ 2 ∧
      Gc p a = 0 ∧ p < 1 / 2 := by
  have hc := h.e0B_eq
  have hb0 := h.e1B_pos; have hp0 := h.p_pos; have ha1 := h.e1A_lt
  have ha := h.half_lt_e1A hr
  have P1 := h.poly1; have P2 := h.poly2; have P3 := h.poly3
  rw [hc] at P1 P3
  have hR : 2 * p * (r + a) = b * (1 - p ^ 2) := by
    have : b * (2 * p * (r + a) - b * (1 - p ^ 2)) = 0 := by linear_combination P3
    have := (mul_eq_zero.1 this).resolve_left hb0.ne'
    linarith
  have hB : b * (1 + p - p ^ 2) = 1 - p ^ 2 := by
    have : b * (b * (1 + p - p ^ 2) - (1 - p ^ 2)) = 0 := by
      linear_combination (1 - b) * hR - p * P2
    have := (mul_eq_zero.1 this).resolve_left hb0.ne'
    linarith
  have hG : Gc p a = 0 := by
    unfold Gc mC
    linear_combination (1 + p - p ^ 2) * p * P1 - (1 + p - p ^ 2) * (1 - a) * hR
      - (1 - a) * (1 + p ^ 2) * hB
  refine ⟨hc, hR, hB, hG, ?_⟩
  by_contra hp
  push Not at hp
  unfold Gc mC at hG
  have k1 : 3 * (1 - a) < 2 * a * (2 - a) := by nlinarith
  have k2 : 0 < 2 + p - p ^ 2 + p ^ 3 := by nlinarith
  have k3 : (1 - 2 * p) * (2 + p - p ^ 2 + p ^ 3) ≤ 0 := by
    have : 1 - 2 * p ≤ 0 := by linarith
    nlinarith
  -- `(1 − p⁴)(1 − a) = m a (2 − a)`, `m = p (1 + p − p²)`
  have k4 : (1 - p ^ 4) * (1 - a) = p * (1 + p - p ^ 2) * (a * (2 - a)) := by linarith
  have hm : 0 < p * (1 + p - p ^ 2) := by
    have : 0 < 1 + p - p ^ 2 := by nlinarith [h.p_lt]
    positivity
  have k5 : 3 * (p * (1 + p - p ^ 2)) * (1 - a) < 2 * ((1 - p ^ 4) * (1 - a)) := by
    rw [k4]; nlinarith
  have k6 : 3 * (p * (1 + p - p ^ 2)) < 2 * (1 - p ^ 4) := by
    have : 0 < 1 - a := by linarith
    nlinarith
  nlinarith

/-- **Sign of `α̃`** on the critical curve: `α̃ < 0`, hence `(a − 1) α̃ > 0`.
`2 p³ (1 + p − p²)⁶ α̃ = p (1 − p)² (1 + p) (1 + p − p²)² E_A(p, a)` on the curve, and
`E_A < 0` (`EA_neg`). -/
theorem alphaT_neg {r a b c p : ℝ} (hr0 : 0 < r) (h : IsCrit r a b c p) :
    alphaT r a b c p < 0 := by
  obtain ⟨hc, hr, hb, hG, hp2⟩ := crit_curve hr0 h
  have hp0 := h.p_pos; have ha1 := h.e1A_lt
  subst hc
  have hE := EA_neg hp0 hp2.le ha1 hG
  have key : 2 * p ^ 3 * (1 + p - p ^ 2) ^ 6 * alphaT r a b (p * b) p
      = p * (1 - p) ^ 2 * (1 + p) * (1 + p - p ^ 2) ^ 2 * (ellA p * a + cA p) := by
    unfold Gc mC at hG
    unfold alphaT ellA cA
    linear_combination (b ^ (3:ℕ) * p ^ (2:ℕ) - a * b ^ (2:ℕ) * p ^ (2:ℕ) +
      4 * b ^ (3:ℕ) * p ^ (3:ℕ) - 4 * a * b ^ (2:ℕ) * p ^ (3:ℕ) - a * b ^ (3:ℕ) * p ^ (2:ℕ) +
      a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) - 2 * b ^ (3:ℕ) * p ^ (4:ℕ) +
      2 * a * b ^ (2:ℕ) * p ^ (4:ℕ) - 4 * a * b ^ (3:ℕ) * p ^ (3:ℕ) +
      4 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) - 22 * b ^ (3:ℕ) * p ^ (5:ℕ) +
      22 * a * b ^ (2:ℕ) * p ^ (5:ℕ) + 2 * a * b ^ (3:ℕ) * p ^ (4:ℕ) -
      2 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) - b ^ (3:ℕ) * p ^ (6:ℕ) + a * b ^ (2:ℕ) * p ^ (6:ℕ) +
      22 * a * b ^ (3:ℕ) * p ^ (5:ℕ) - 22 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) +
      56 * b ^ (3:ℕ) * p ^ (7:ℕ) - 56 * a * b ^ (2:ℕ) * p ^ (7:ℕ) + a * b ^ (3:ℕ) * p ^ (6:ℕ) -
      a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) - b ^ (3:ℕ) * p ^ (8:ℕ) + a * b ^ (2:ℕ) * p ^ (8:ℕ) -
      56 * a * b ^ (3:ℕ) * p ^ (7:ℕ) + 56 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) -
      82 * b ^ (3:ℕ) * p ^ (9:ℕ) + 82 * a * b ^ (2:ℕ) * p ^ (9:ℕ) + a * b ^ (3:ℕ) * p ^ (8:ℕ) -
      a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) + 23 * b ^ (3:ℕ) * p ^ (10:ℕ) -
      23 * a * b ^ (2:ℕ) * p ^ (10:ℕ) + 82 * a * b ^ (3:ℕ) * p ^ (9:ℕ) -
      82 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) + 64 * b ^ (3:ℕ) * p ^ (11:ℕ) -
      64 * a * b ^ (2:ℕ) * p ^ (11:ℕ) - 23 * a * b ^ (3:ℕ) * p ^ (10:ℕ) +
      23 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) - 41 * b ^ (3:ℕ) * p ^ (12:ℕ) +
      41 * a * b ^ (2:ℕ) * p ^ (12:ℕ) - 64 * a * b ^ (3:ℕ) * p ^ (11:ℕ) +
      64 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) - 14 * b ^ (3:ℕ) * p ^ (13:ℕ) +
      14 * a * b ^ (2:ℕ) * p ^ (13:ℕ) + 41 * a * b ^ (3:ℕ) * p ^ (12:ℕ) -
      41 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) + 22 * b ^ (3:ℕ) * p ^ (14:ℕ) -
      22 * a * b ^ (2:ℕ) * p ^ (14:ℕ) + 14 * a * b ^ (3:ℕ) * p ^ (13:ℕ) -
      14 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) - 8 * b ^ (3:ℕ) * p ^ (15:ℕ) +
      8 * a * b ^ (2:ℕ) * p ^ (15:ℕ) - 22 * a * b ^ (3:ℕ) * p ^ (14:ℕ) +
      22 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) + b ^ (3:ℕ) * p ^ (16:ℕ) -
      a * b ^ (2:ℕ) * p ^ (16:ℕ) + 8 * a * b ^ (3:ℕ) * p ^ (15:ℕ) -
      8 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) - a * b ^ (3:ℕ) * p ^ (16:ℕ) +
      a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ)) * hr + (p ^ (2:ℕ) + b * p ^ (2:ℕ) - 2 * a * p ^ (2:ℕ) -
      6 * p ^ (4:ℕ) + b * p ^ (3:ℕ) + b ^ (2:ℕ) * p ^ (2:ℕ) - a * p ^ (3:ℕ) -
      2 * a * b * p ^ (2:ℕ) + a ^ (2:ℕ) * p ^ (2:ℕ) + 4 * p ^ (5:ℕ) - 6 * b * p ^ (4:ℕ) +
      2 * b ^ (2:ℕ) * p ^ (3:ℕ) + b ^ (3:ℕ) * p ^ (2:ℕ) + 8 * a * p ^ (4:ℕ) -
      3 * a * b * p ^ (3:ℕ) - 2 * a * b ^ (2:ℕ) * p ^ (2:ℕ) + a ^ (2:ℕ) * p ^ (3:ℕ) +
      a ^ (2:ℕ) * b * p ^ (2:ℕ) + 10 * p ^ (6:ℕ) - b * p ^ (5:ℕ) - 5 * b ^ (2:ℕ) * p ^ (4:ℕ) +
      5 * b ^ (3:ℕ) * p ^ (3:ℕ) - 7 * a * p ^ (5:ℕ) + 7 * a * b * p ^ (4:ℕ) -
      5 * a * b ^ (2:ℕ) * p ^ (3:ℕ) - a * b ^ (3:ℕ) * p ^ (2:ℕ) + 2 * a ^ (2:ℕ) * b * p ^ (3:ℕ) +
      a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) - 22 * p ^ (7:ℕ) + 14 * b * p ^ (6:ℕ) -
      6 * b ^ (2:ℕ) * p ^ (5:ℕ) + 5 * b ^ (3:ℕ) * p ^ (4:ℕ) + 2 * a * p ^ (6:ℕ) -
      a * b * p ^ (5:ℕ) - 5 * a * b ^ (3:ℕ) * p ^ (3:ℕ) + 9 * a ^ (2:ℕ) * p ^ (5:ℕ) +
      3 * a ^ (2:ℕ) * b * p ^ (4:ℕ) + 3 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) -
      2 * a ^ (3:ℕ) * p ^ (4:ℕ) + 9 * p ^ (8:ℕ) - 17 * b * p ^ (7:ℕ) + 14 * b ^ (2:ℕ) * p ^ (6:ℕ)
      - 10 * b ^ (3:ℕ) * p ^ (5:ℕ) + 53 * a * p ^ (7:ℕ) - 6 * a * b * p ^ (6:ℕ) -
      16 * a * b ^ (2:ℕ) * p ^ (5:ℕ) - 3 * a * b ^ (3:ℕ) * p ^ (4:ℕ) - 18 * a ^ (2:ℕ) * p ^ (6:ℕ)
      + 20 * a ^ (2:ℕ) * b * p ^ (5:ℕ) + a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) -
      6 * a ^ (3:ℕ) * p ^ (5:ℕ) - 2 * a ^ (3:ℕ) * b * p ^ (4:ℕ) + 40 * p ^ (9:ℕ) -
      9 * b * p ^ (8:ℕ) - 8 * b ^ (2:ℕ) * p ^ (7:ℕ) - 16 * b ^ (3:ℕ) * p ^ (6:ℕ) -
      68 * a * p ^ (8:ℕ) + 61 * a * b * p ^ (7:ℕ) - 26 * a * b ^ (2:ℕ) * p ^ (6:ℕ) +
      18 * a * b ^ (3:ℕ) * p ^ (5:ℕ) - 59 * a ^ (2:ℕ) * p ^ (7:ℕ) +
      4 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) + 6 * a ^ (3:ℕ) * p ^ (6:ℕ) -
      8 * a ^ (3:ℕ) * b * p ^ (5:ℕ) - 47 * p ^ (10:ℕ) + 54 * b * p ^ (9:ℕ) -
      26 * b ^ (2:ℕ) * p ^ (8:ℕ) + 6 * b ^ (3:ℕ) * p ^ (7:ℕ) - 98 * a * p ^ (9:ℕ) -
      23 * a * b * p ^ (8:ℕ) + 116 * a * b ^ (2:ℕ) * p ^ (7:ℕ) + 16 * a * b ^ (3:ℕ) * p ^ (6:ℕ) +
      67 * a ^ (2:ℕ) * p ^ (8:ℕ) - 104 * a ^ (2:ℕ) * b * p ^ (7:ℕ) +
      6 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) + 26 * a ^ (3:ℕ) * p ^ (7:ℕ) - 22 * p ^ (11:ℕ) -
      25 * b * p ^ (10:ℕ) + 54 * b ^ (2:ℕ) * p ^ (9:ℕ) + 10 * b ^ (3:ℕ) * p ^ (8:ℕ) +
      152 * a * p ^ (10:ℕ) - 158 * a * b * p ^ (9:ℕ) + 98 * a * b ^ (2:ℕ) * p ^ (8:ℕ) -
      36 * a * b ^ (3:ℕ) * p ^ (7:ℕ) + 110 * a ^ (2:ℕ) * p ^ (9:ℕ) -
      14 * a ^ (2:ℕ) * b * p ^ (8:ℕ) - 44 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) -
      10 * a ^ (3:ℕ) * p ^ (8:ℕ) + 30 * a ^ (3:ℕ) * b * p ^ (7:ℕ) + 50 * p ^ (12:ℕ) -
      55 * b * p ^ (11:ℕ) + 12 * b ^ (2:ℕ) * p ^ (10:ℕ) + 49 * a * p ^ (11:ℕ) +
      99 * a * b * p ^ (10:ℕ) - 270 * a * b ^ (2:ℕ) * p ^ (9:ℕ) - 20 * a * b ^ (3:ℕ) * p ^ (8:ℕ)
      - 121 * a ^ (2:ℕ) * p ^ (10:ℕ) + 204 * a ^ (2:ℕ) * b * p ^ (9:ℕ) -
      32 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) - 46 * a ^ (3:ℕ) * p ^ (9:ℕ) +
      10 * a ^ (3:ℕ) * b * p ^ (8:ℕ) - 8 * p ^ (13:ℕ) + 50 * b * p ^ (12:ℕ) -
      80 * b ^ (2:ℕ) * p ^ (11:ℕ) + 10 * b ^ (3:ℕ) * p ^ (10:ℕ) - 130 * a * p ^ (12:ℕ) +
      141 * a * b * p ^ (11:ℕ) - 78 * a * b ^ (2:ℕ) * p ^ (10:ℕ) + 52 * a * b ^ (3:ℕ) * p ^ (9:ℕ)
      - 71 * a ^ (2:ℕ) * p ^ (11:ℕ) - 22 * a ^ (2:ℕ) * b * p ^ (10:ℕ) +
      106 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) + 18 * a ^ (3:ℕ) * p ^ (10:ℕ) -
      52 * a ^ (3:ℕ) * b * p ^ (9:ℕ) - 16 * p ^ (14:ℕ) + 9 * b * p ^ (13:ℕ) +
      32 * b ^ (2:ℕ) * p ^ (12:ℕ) - 6 * b ^ (3:ℕ) * p ^ (11:ℕ) + 21 * a * p ^ (13:ℕ) -
      134 * a * b * p ^ (12:ℕ) + 316 * a * b ^ (2:ℕ) * p ^ (11:ℕ) -
      2 * a * b ^ (3:ℕ) * p ^ (10:ℕ) + 104 * a ^ (2:ℕ) * p ^ (12:ℕ) -
      192 * a ^ (2:ℕ) * b * p ^ (11:ℕ) + 24 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) +
      38 * a ^ (3:ℕ) * p ^ (11:ℕ) - 8 * a ^ (3:ℕ) * b * p ^ (10:ℕ) + 8 * p ^ (15:ℕ) -
      24 * b * p ^ (14:ℕ) + 34 * b ^ (2:ℕ) * p ^ (13:ℕ) - 16 * b ^ (3:ℕ) * p ^ (12:ℕ) +
      36 * a * p ^ (14:ℕ) - 17 * a * b * p ^ (13:ℕ) - 74 * a * b ^ (2:ℕ) * p ^ (12:ℕ) -
      44 * a * b ^ (3:ℕ) * p ^ (11:ℕ) - 3 * a ^ (2:ℕ) * p ^ (13:ℕ) +
      84 * a ^ (2:ℕ) * b * p ^ (12:ℕ) - 124 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) -
      22 * a ^ (3:ℕ) * p ^ (12:ℕ) + 50 * a ^ (3:ℕ) * b * p ^ (11:ℕ) - p ^ (16:ℕ) +
      9 * b * p ^ (15:ℕ) - 33 * b ^ (2:ℕ) * p ^ (14:ℕ) + 10 * b ^ (3:ℕ) * p ^ (13:ℕ) -
      17 * a * p ^ (15:ℕ) + 53 * a * b * p ^ (14:ℕ) - 136 * a * b ^ (2:ℕ) * p ^ (13:ℕ) +
      26 * a * b ^ (3:ℕ) * p ^ (12:ℕ) - 30 * a ^ (2:ℕ) * p ^ (14:ℕ) +
      60 * a ^ (2:ℕ) * b * p ^ (13:ℕ) + 34 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) -
      10 * a ^ (3:ℕ) * p ^ (13:ℕ) - 10 * a ^ (3:ℕ) * b * p ^ (12:ℕ) - b * p ^ (16:ℕ) +
      10 * b ^ (2:ℕ) * p ^ (15:ℕ) + 5 * b ^ (3:ℕ) * p ^ (14:ℕ) + 2 * a * p ^ (16:ℕ) -
      19 * a * b * p ^ (15:ℕ) + 100 * a * b ^ (2:ℕ) * p ^ (14:ℕ) +
      10 * a * b ^ (3:ℕ) * p ^ (13:ℕ) + 11 * a ^ (2:ℕ) * p ^ (15:ℕ) -
      55 * a ^ (2:ℕ) * b * p ^ (14:ℕ) + 52 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) +
      10 * a ^ (3:ℕ) * p ^ (14:ℕ) - 20 * a ^ (3:ℕ) * b * p ^ (13:ℕ) - b ^ (2:ℕ) * p ^ (16:ℕ) -
      5 * b ^ (3:ℕ) * p ^ (15:ℕ) + 2 * a * b * p ^ (16:ℕ) - 25 * a * b ^ (2:ℕ) * p ^ (15:ℕ) -
      17 * a * b ^ (3:ℕ) * p ^ (14:ℕ) - a ^ (2:ℕ) * p ^ (16:ℕ) + 14 * a ^ (2:ℕ) * b * p ^ (15:ℕ)
      - 41 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) - 2 * a ^ (3:ℕ) * p ^ (15:ℕ) +
      12 * a ^ (3:ℕ) * b * p ^ (14:ℕ) + b ^ (3:ℕ) * p ^ (16:ℕ) + 2 * a * b ^ (2:ℕ) * p ^ (16:ℕ) +
      7 * a * b ^ (3:ℕ) * p ^ (15:ℕ) - a ^ (2:ℕ) * b * p ^ (16:ℕ) +
      11 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) - 2 * a ^ (3:ℕ) * b * p ^ (15:ℕ) -
      a * b ^ (3:ℕ) * p ^ (16:ℕ) - a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ)) * hb + (p - 2 * p ^ (2:ℕ)
      - 6 * p ^ (3:ℕ) + 10 * p ^ (4:ℕ) - 2 * a * p ^ (3:ℕ) - 4 * a * p ^ (4:ℕ) - 16 * p ^ (6:ℕ) +
      10 * a * p ^ (5:ℕ) + 43 * p ^ (7:ℕ) + 18 * a * p ^ (6:ℕ) - 10 * p ^ (8:ℕ) -
      24 * a * p ^ (7:ℕ) - 77 * p ^ (9:ℕ) - 30 * a * p ^ (8:ℕ) + 52 * p ^ (10:ℕ) +
      34 * a * p ^ (9:ℕ) + 44 * p ^ (11:ℕ) + 20 * a * p ^ (10:ℕ) - 46 * p ^ (12:ℕ) -
      26 * a * p ^ (11:ℕ) - 2 * p ^ (13:ℕ) - 2 * a * p ^ (12:ℕ) + 12 * p ^ (14:ℕ) +
      8 * a * p ^ (13:ℕ) - 3 * p ^ (15:ℕ) - 2 * a * p ^ (14:ℕ)) * hG
  have h2 : 0 < 1 + p - p ^ 2 := by nlinarith
  have hN : 0 < 2 * p ^ 3 * (1 + p - p ^ 2) ^ 6 := by positivity
  have hF : 0 < p * (1 - p) ^ 2 * (1 + p) * (1 + p - p ^ 2) ^ 2 := by
    have : 0 < 1 - p := by linarith
    positivity
  have : 2 * p ^ 3 * (1 + p - p ^ 2) ^ 6 * alphaT r a b (p * b) p < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hF hE
  by_contra hc
  push Not at hc
  nlinarith

/-- **Sign of `β̃`** on the critical curve: `β̃ < 0`, hence `(a − 1) β̃ > 0`.
`4 p⁴ (1 + p − p²)⁸ β̃ = p (1 − p)⁴ (1 + p)² (1 + p − p²)³ E_B(p, a)` on the curve, and
`E_B < 0` (`EB_neg`). -/
theorem betaT_neg {r a b c p : ℝ} (hr0 : 0 < r) (h : IsCrit r a b c p) :
    betaT r a b c p < 0 := by
  obtain ⟨hc, hr, hb, hG, hp2⟩ := crit_curve hr0 h
  have hp0 := h.p_pos; have ha1 := h.e1A_lt
  subst hc
  have hE := EB_neg hp0 hp2.le ha1 hG
  have key : 4 * p ^ 4 * (1 + p - p ^ 2) ^ 8 * betaT r a b (p * b) p
      = p * (1 - p) ^ 4 * (1 + p) ^ 2 * (1 + p - p ^ 2) ^ 3 * (ellB p * a + cB p) := by
    unfold Gc mC at hG
    unfold betaT ellB cB
    linear_combination (-2 * b ^ (3:ℕ) * p ^ (3:ℕ) + b ^ (4:ℕ) * p ^ (2:ℕ) -
      a * b ^ (3:ℕ) * p ^ (2:ℕ) - 10 * b ^ (3:ℕ) * p ^ (4:ℕ) + 10 * b ^ (4:ℕ) * p ^ (3:ℕ) -
      4 * a * b ^ (3:ℕ) * p ^ (3:ℕ) - a * b ^ (4:ℕ) * p ^ (2:ℕ) -
      2 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) + a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) +
      2 * r * b ^ (3:ℕ) * p ^ (3:ℕ) - 2 * r * a * b ^ (2:ℕ) * p ^ (3:ℕ) +
      2 * b ^ (3:ℕ) * p ^ (5:ℕ) + 30 * b ^ (4:ℕ) * p ^ (4:ℕ) - 2 * a * b ^ (3:ℕ) * p ^ (4:ℕ) -
      10 * a * b ^ (4:ℕ) * p ^ (3:ℕ) - 6 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) +
      6 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (3:ℕ) - 2 * a ^ (3:ℕ) * b * p ^ (4:ℕ) +
      2 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) + 12 * r * b ^ (3:ℕ) * p ^ (4:ℕ) -
      12 * r * a * b ^ (2:ℕ) * p ^ (4:ℕ) - 2 * r * a * b ^ (3:ℕ) * p ^ (3:ℕ) +
      2 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) + 74 * b ^ (3:ℕ) * p ^ (6:ℕ) -
      4 * b ^ (4:ℕ) * p ^ (5:ℕ) - 18 * a * b ^ (3:ℕ) * p ^ (5:ℕ) - 28 * a * b ^ (4:ℕ) * p ^ (4:ℕ)
      + 32 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) + 6 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (4:ℕ) -
      14 * a ^ (3:ℕ) * b * p ^ (5:ℕ) + 12 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) +
      10 * r * b ^ (3:ℕ) * p ^ (5:ℕ) - 10 * r * a * b ^ (2:ℕ) * p ^ (5:ℕ) -
      12 * r * a * b ^ (3:ℕ) * p ^ (4:ℕ) + 12 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) +
      36 * b ^ (3:ℕ) * p ^ (7:ℕ) - 159 * b ^ (4:ℕ) * p ^ (6:ℕ) - 101 * a * b ^ (3:ℕ) * p ^ (6:ℕ)
      + 18 * a * b ^ (4:ℕ) * p ^ (5:ℕ) + 136 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) -
      26 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (5:ℕ) - 24 * a ^ (3:ℕ) * b * p ^ (6:ℕ) +
      10 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) - 64 * r * b ^ (3:ℕ) * p ^ (6:ℕ) +
      64 * r * a * b ^ (2:ℕ) * p ^ (6:ℕ) - 10 * r * a * b ^ (3:ℕ) * p ^ (5:ℕ) +
      10 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) - 268 * b ^ (3:ℕ) * p ^ (8:ℕ) -
      124 * b ^ (4:ℕ) * p ^ (7:ℕ) + 32 * a * b ^ (3:ℕ) * p ^ (7:ℕ) +
      183 * a * b ^ (4:ℕ) * p ^ (6:ℕ) - 20 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) -
      45 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (6:ℕ) + 40 * a ^ (3:ℕ) * b * p ^ (7:ℕ) -
      64 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) - 100 * r * b ^ (3:ℕ) * p ^ (7:ℕ) +
      100 * r * a * b ^ (2:ℕ) * p ^ (7:ℕ) + 64 * r * a * b ^ (3:ℕ) * p ^ (6:ℕ) -
      64 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) - 140 * b ^ (3:ℕ) * p ^ (9:ℕ) +
      400 * b ^ (4:ℕ) * p ^ (8:ℕ) + 584 * a * b ^ (3:ℕ) * p ^ (8:ℕ) +
      84 * a * b ^ (4:ℕ) * p ^ (7:ℕ) - 588 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) +
      52 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (7:ℕ) + 140 * a ^ (3:ℕ) * b * p ^ (8:ℕ) -
      100 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) + 168 * r * b ^ (3:ℕ) * p ^ (8:ℕ) -
      168 * r * a * b ^ (2:ℕ) * p ^ (8:ℕ) + 100 * r * a * b ^ (3:ℕ) * p ^ (7:ℕ) -
      100 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) + 628 * b ^ (3:ℕ) * p ^ (10:ℕ) +
      400 * b ^ (4:ℕ) * p ^ (9:ℕ) + 132 * a * b ^ (3:ℕ) * p ^ (9:ℕ) -
      540 * a * b ^ (4:ℕ) * p ^ (8:ℕ) - 224 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) +
      104 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (8:ℕ) - 28 * a ^ (3:ℕ) * b * p ^ (9:ℕ) +
      168 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) + 308 * r * b ^ (3:ℕ) * p ^ (9:ℕ) -
      308 * r * a * b ^ (2:ℕ) * p ^ (9:ℕ) - 168 * r * a * b ^ (3:ℕ) * p ^ (8:ℕ) +
      168 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) + 186 * b ^ (3:ℕ) * p ^ (11:ℕ) -
      711 * b ^ (4:ℕ) * p ^ (10:ℕ) - 1537 * a * b ^ (3:ℕ) * p ^ (10:ℕ) -
      372 * a * b ^ (4:ℕ) * p ^ (9:ℕ) + 1328 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) -
      76 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (9:ℕ) - 336 * a ^ (3:ℕ) * b * p ^ (10:ℕ) +
      308 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) - 320 * r * b ^ (3:ℕ) * p ^ (10:ℕ) +
      320 * r * a * b ^ (2:ℕ) * p ^ (10:ℕ) - 308 * r * a * b ^ (3:ℕ) * p ^ (9:ℕ) +
      308 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) - 1006 * b ^ (3:ℕ) * p ^ (12:ℕ) -
      586 * b ^ (4:ℕ) * p ^ (11:ℕ) - 324 * a * b ^ (3:ℕ) * p ^ (11:ℕ) +
      1047 * a * b ^ (4:ℕ) * p ^ (10:ℕ) + 554 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) -
      99 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (10:ℕ) - 16 * a ^ (3:ℕ) * b * p ^ (11:ℕ) -
      320 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) - 506 * r * b ^ (3:ℕ) * p ^ (11:ℕ) +
      506 * r * a * b ^ (2:ℕ) * p ^ (11:ℕ) + 320 * r * a * b ^ (3:ℕ) * p ^ (10:ℕ) -
      320 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) + 46 * b ^ (3:ℕ) * p ^ (13:ℕ) +
      990 * b ^ (4:ℕ) * p ^ (12:ℕ) + 2502 * a * b ^ (3:ℕ) * p ^ (12:ℕ) +
      602 * a * b ^ (4:ℕ) * p ^ (11:ℕ) - 1970 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) +
      90 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (11:ℕ) + 490 * a ^ (3:ℕ) * b * p ^ (12:ℕ) -
      506 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) + 500 * r * b ^ (3:ℕ) * p ^ (12:ℕ) -
      500 * r * a * b ^ (2:ℕ) * p ^ (12:ℕ) + 506 * r * a * b ^ (3:ℕ) * p ^ (11:ℕ) -
      506 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) + 1030 * b ^ (3:ℕ) * p ^ (14:ℕ) +
      380 * b ^ (4:ℕ) * p ^ (13:ℕ) - 38 * a * b ^ (3:ℕ) * p ^ (13:ℕ) -
      1480 * a * b ^ (4:ℕ) * p ^ (12:ℕ) - 424 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) -
      26 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (12:ℕ) - 10 * a ^ (3:ℕ) * b * p ^ (13:ℕ) +
      500 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) + 454 * r * b ^ (3:ℕ) * p ^ (13:ℕ) -
      454 * r * a * b ^ (2:ℕ) * p ^ (13:ℕ) - 500 * r * a * b ^ (3:ℕ) * p ^ (12:ℕ) +
      500 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) - 436 * b ^ (3:ℕ) * p ^ (15:ℕ) -
      985 * b ^ (4:ℕ) * p ^ (14:ℕ) - 2579 * a * b ^ (3:ℕ) * p ^ (14:ℕ) -
      370 * a * b ^ (4:ℕ) * p ^ (13:ℕ) + 1968 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) -
      38 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (13:ℕ) - 464 * a ^ (3:ℕ) * b * p ^ (14:ℕ) +
      454 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) - 576 * r * b ^ (3:ℕ) * p ^ (14:ℕ) +
      576 * r * a * b ^ (2:ℕ) * p ^ (14:ℕ) - 454 * r * a * b ^ (3:ℕ) * p ^ (13:ℕ) +
      454 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) - 532 * b ^ (3:ℕ) * p ^ (16:ℕ) +
      92 * b ^ (4:ℕ) * p ^ (15:ℕ) + 864 * a * b ^ (3:ℕ) * p ^ (15:ℕ) +
      1449 * a * b ^ (4:ℕ) * p ^ (14:ℕ) - 196 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) +
      157 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (14:ℕ) + 112 * a ^ (3:ℕ) * b * p ^ (15:ℕ) -
      576 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) - 140 * r * b ^ (3:ℕ) * p ^ (15:ℕ) +
      140 * r * a * b ^ (2:ℕ) * p ^ (15:ℕ) + 576 * r * a * b ^ (3:ℕ) * p ^ (14:ℕ) -
      576 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) + 492 * b ^ (3:ℕ) * p ^ (17:ℕ) +
      552 * b ^ (4:ℕ) * p ^ (16:ℕ) + 1408 * a * b ^ (3:ℕ) * p ^ (16:ℕ) -
      204 * a * b ^ (4:ℕ) * p ^ (15:ℕ) - 1148 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ) -
      92 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (15:ℕ) + 252 * a ^ (3:ℕ) * b * p ^ (16:ℕ) -
      140 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) + 392 * r * b ^ (3:ℕ) * p ^ (16:ℕ) -
      392 * r * a * b ^ (2:ℕ) * p ^ (16:ℕ) + 140 * r * a * b ^ (3:ℕ) * p ^ (15:ℕ) -
      140 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) - 4 * b ^ (3:ℕ) * p ^ (18:ℕ) -
      304 * b ^ (4:ℕ) * p ^ (17:ℕ) - 1060 * a * b ^ (3:ℕ) * p ^ (17:ℕ) -
      804 * a * b ^ (4:ℕ) * p ^ (16:ℕ) + 520 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (17:ℕ) -
      120 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (16:ℕ) - 140 * a ^ (3:ℕ) * b * p ^ (17:ℕ) +
      392 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ) - 100 * r * b ^ (3:ℕ) * p ^ (17:ℕ) +
      100 * r * a * b ^ (2:ℕ) * p ^ (17:ℕ) - 392 * r * a * b ^ (3:ℕ) * p ^ (16:ℕ) +
      392 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ) - 170 * b ^ (3:ℕ) * p ^ (19:ℕ) -
      65 * b ^ (4:ℕ) * p ^ (18:ℕ) - 103 * a * b ^ (3:ℕ) * p ^ (18:ℕ) +
      444 * a * b ^ (4:ℕ) * p ^ (17:ℕ) + 216 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (18:ℕ) +
      148 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (17:ℕ) - 40 * a ^ (3:ℕ) * b * p ^ (18:ℕ) -
      100 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (17:ℕ) - 96 * r * b ^ (3:ℕ) * p ^ (18:ℕ) +
      96 * r * a * b ^ (2:ℕ) * p ^ (18:ℕ) + 100 * r * a * b ^ (3:ℕ) * p ^ (17:ℕ) -
      100 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (17:ℕ) + 94 * b ^ (3:ℕ) * p ^ (20:ℕ) +
      130 * b ^ (4:ℕ) * p ^ (19:ℕ) + 396 * a * b ^ (3:ℕ) * p ^ (19:ℕ) +
      105 * a * b ^ (4:ℕ) * p ^ (18:ℕ) - 242 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (19:ℕ) -
      13 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (18:ℕ) + 56 * a ^ (3:ℕ) * b * p ^ (19:ℕ) -
      96 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (18:ℕ) + 74 * r * b ^ (3:ℕ) * p ^ (19:ℕ) -
      74 * r * a * b ^ (2:ℕ) * p ^ (19:ℕ) + 96 * r * a * b ^ (3:ℕ) * p ^ (18:ℕ) -
      96 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (18:ℕ) - 22 * b ^ (3:ℕ) * p ^ (21:ℕ) -
      58 * b ^ (4:ℕ) * p ^ (20:ℕ) - 186 * a * b ^ (3:ℕ) * p ^ (20:ℕ) -
      186 * a * b ^ (4:ℕ) * p ^ (19:ℕ) + 74 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (20:ℕ) -
      58 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (19:ℕ) - 18 * a ^ (3:ℕ) * b * p ^ (20:ℕ) +
      74 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (19:ℕ) - 20 * r * b ^ (3:ℕ) * p ^ (20:ℕ) +
      20 * r * a * b ^ (2:ℕ) * p ^ (20:ℕ) - 74 * r * a * b ^ (3:ℕ) * p ^ (19:ℕ) +
      74 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (19:ℕ) + 2 * b ^ (3:ℕ) * p ^ (22:ℕ) +
      12 * b ^ (4:ℕ) * p ^ (21:ℕ) + 38 * a * b ^ (3:ℕ) * p ^ (21:ℕ) +
      76 * a * b ^ (4:ℕ) * p ^ (20:ℕ) - 8 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (21:ℕ) +
      38 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (20:ℕ) + 2 * a ^ (3:ℕ) * b * p ^ (21:ℕ) -
      20 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (20:ℕ) + 2 * r * b ^ (3:ℕ) * p ^ (21:ℕ) -
      2 * r * a * b ^ (2:ℕ) * p ^ (21:ℕ) + 20 * r * a * b ^ (3:ℕ) * p ^ (20:ℕ) -
      20 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (20:ℕ) - b ^ (4:ℕ) * p ^ (22:ℕ) -
      3 * a * b ^ (3:ℕ) * p ^ (22:ℕ) - 14 * a * b ^ (4:ℕ) * p ^ (21:ℕ) -
      10 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (21:ℕ) + 2 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (21:ℕ) -
      2 * r * a * b ^ (3:ℕ) * p ^ (21:ℕ) + 2 * r * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (21:ℕ) +
      a * b ^ (4:ℕ) * p ^ (22:ℕ) + a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (22:ℕ)) * hr + (p ^ (2:ℕ) +
      3 * p ^ (3:ℕ) + b * p ^ (2:ℕ) - 2 * a * p ^ (2:ℕ) - 7 * p ^ (4:ℕ) + 4 * b * p ^ (3:ℕ) +
      b ^ (2:ℕ) * p ^ (2:ℕ) - 7 * a * p ^ (3:ℕ) - 2 * a * b * p ^ (2:ℕ) + a ^ (2:ℕ) * p ^ (2:ℕ) -
      22 * p ^ (5:ℕ) - 4 * b * p ^ (4:ℕ) + 5 * b ^ (2:ℕ) * p ^ (3:ℕ) + b ^ (3:ℕ) * p ^ (2:ℕ) +
      7 * a * p ^ (4:ℕ) - 9 * a * b * p ^ (3:ℕ) - 2 * a * b ^ (2:ℕ) * p ^ (2:ℕ) +
      4 * a ^ (2:ℕ) * p ^ (3:ℕ) + a ^ (2:ℕ) * b * p ^ (2:ℕ) + 29 * p ^ (6:ℕ) - 28 * b * p ^ (5:ℕ)
      + 6 * b ^ (3:ℕ) * p ^ (3:ℕ) + b ^ (4:ℕ) * p ^ (2:ℕ) + 36 * a * p ^ (5:ℕ) -
      11 * a * b ^ (2:ℕ) * p ^ (3:ℕ) - 2 * a * b ^ (3:ℕ) * p ^ (2:ℕ) + 2 * a ^ (2:ℕ) * p ^ (4:ℕ)
      + 5 * a ^ (2:ℕ) * b * p ^ (3:ℕ) + a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (2:ℕ) + 61 * p ^ (7:ℕ) +
      10 * b * p ^ (6:ℕ) - 31 * b ^ (2:ℕ) * p ^ (5:ℕ) + 5 * b ^ (3:ℕ) * p ^ (4:ℕ) +
      9 * b ^ (4:ℕ) * p ^ (3:ℕ) - 15 * a * p ^ (6:ℕ) + 41 * a * b * p ^ (5:ℕ) -
      9 * a * b ^ (2:ℕ) * p ^ (4:ℕ) - 13 * a * b ^ (3:ℕ) * p ^ (3:ℕ) - a * b ^ (4:ℕ) * p ^ (2:ℕ)
      - 4 * a ^ (2:ℕ) * p ^ (5:ℕ) + 6 * a ^ (2:ℕ) * b * p ^ (4:ℕ) +
      6 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (3:ℕ) + a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (2:ℕ) -
      2 * a ^ (3:ℕ) * p ^ (4:ℕ) - 100 * p ^ (8:ℕ) + 84 * b * p ^ (7:ℕ) -
      14 * b ^ (2:ℕ) * p ^ (6:ℕ) - 26 * b ^ (3:ℕ) * p ^ (5:ℕ) + 25 * b ^ (4:ℕ) * p ^ (4:ℕ) -
      39 * a * p ^ (7:ℕ) + 14 * a * b * p ^ (6:ℕ) + 35 * a * b ^ (2:ℕ) * p ^ (5:ℕ) -
      20 * a * b ^ (3:ℕ) * p ^ (4:ℕ) - 9 * a * b ^ (4:ℕ) * p ^ (3:ℕ) - 12 * a ^ (2:ℕ) * p ^ (6:ℕ)
      - a ^ (2:ℕ) * b * p ^ (5:ℕ) + 11 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) +
      7 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (3:ℕ) - 10 * a ^ (3:ℕ) * p ^ (5:ℕ) -
      2 * a ^ (3:ℕ) * b * p ^ (4:ℕ) - 47 * p ^ (9:ℕ) - 58 * b * p ^ (8:ℕ) +
      91 * b ^ (2:ℕ) * p ^ (7:ℕ) - 16 * b ^ (3:ℕ) * p ^ (6:ℕ) - 10 * b ^ (4:ℕ) * p ^ (5:ℕ) +
      4 * b ^ (5:ℕ) * p ^ (4:ℕ) + 80 * a * p ^ (8:ℕ) - 49 * a * b * p ^ (7:ℕ) +
      22 * a * b ^ (2:ℕ) * p ^ (6:ℕ) + 28 * a * b ^ (3:ℕ) * p ^ (5:ℕ) -
      35 * a * b ^ (4:ℕ) * p ^ (4:ℕ) - 82 * a ^ (2:ℕ) * p ^ (7:ℕ) -
      12 * a ^ (2:ℕ) * b * p ^ (6:ℕ) + 10 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) +
      23 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (4:ℕ) - 2 * a ^ (3:ℕ) * p ^ (6:ℕ) -
      12 * a ^ (3:ℕ) * b * p ^ (5:ℕ) - 4 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (4:ℕ) + 238 * p ^ (10:ℕ) -
      124 * b * p ^ (9:ℕ) + 2 * b ^ (2:ℕ) * p ^ (8:ℕ) + 102 * b ^ (3:ℕ) * p ^ (7:ℕ) -
      158 * b ^ (4:ℕ) * p ^ (6:ℕ) + 28 * b ^ (5:ℕ) * p ^ (5:ℕ) - 179 * a * p ^ (9:ℕ) +
      70 * a * b * p ^ (8:ℕ) - 61 * a * b ^ (2:ℕ) * p ^ (7:ℕ) + 70 * a * b ^ (3:ℕ) * p ^ (6:ℕ) -
      62 * a * b ^ (4:ℕ) * p ^ (5:ℕ) - 34 * a ^ (2:ℕ) * p ^ (8:ℕ) -
      91 * a ^ (2:ℕ) * b * p ^ (7:ℕ) + 16 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) +
      56 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (5:ℕ) + 58 * a ^ (3:ℕ) * p ^ (7:ℕ) -
      12 * a ^ (3:ℕ) * b * p ^ (6:ℕ) - 28 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (5:ℕ) - 149 * p ^ (11:ℕ)
      + 233 * b * p ^ (10:ℕ) - 175 * b ^ (2:ℕ) * p ^ (9:ℕ) - 37 * b ^ (3:ℕ) * p ^ (8:ℕ) -
      120 * b ^ (4:ℕ) * p ^ (7:ℕ) + 48 * b ^ (5:ℕ) * p ^ (6:ℕ) - 261 * a * p ^ (10:ℕ) -
      109 * a * b * p ^ (9:ℕ) + 157 * a * b ^ (2:ℕ) * p ^ (8:ℕ) - 26 * a * b ^ (3:ℕ) * p ^ (7:ℕ)
      + 26 * a * b ^ (4:ℕ) * p ^ (6:ℕ) + 394 * a ^ (2:ℕ) * p ^ (9:ℕ) -
      116 * a ^ (2:ℕ) * b * p ^ (8:ℕ) - 72 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) +
      56 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (6:ℕ) + 50 * a ^ (3:ℕ) * p ^ (8:ℕ) +
      54 * a ^ (3:ℕ) * b * p ^ (7:ℕ) - 48 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (6:ℕ) - 306 * p ^ (12:ℕ)
      + 12 * b * p ^ (11:ℕ) + 169 * b ^ (2:ℕ) * p ^ (10:ℕ) - 362 * b ^ (3:ℕ) * p ^ (9:ℕ) +
      449 * b ^ (4:ℕ) * p ^ (8:ℕ) - 80 * b ^ (5:ℕ) * p ^ (7:ℕ) + 765 * a * p ^ (11:ℕ) -
      450 * a * b * p ^ (10:ℕ) + 149 * a * b ^ (2:ℕ) * p ^ (9:ℕ) + 16 * a * b ^ (3:ℕ) * p ^ (8:ℕ)
      + 306 * a * b ^ (4:ℕ) * p ^ (7:ℕ) + 197 * a ^ (2:ℕ) * p ^ (10:ℕ) +
      351 * a ^ (2:ℕ) * b * p ^ (9:ℕ) - 307 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) -
      212 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (7:ℕ) - 158 * a ^ (3:ℕ) * p ^ (9:ℕ) +
      98 * a ^ (3:ℕ) * b * p ^ (8:ℕ) + 80 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (7:ℕ) + 445 * p ^ (13:ℕ)
      - 460 * b * p ^ (12:ℕ) + 194 * b ^ (2:ℕ) * p ^ (11:ℕ) + 291 * b ^ (3:ℕ) * p ^ (10:ℕ) +
      491 * b ^ (4:ℕ) * p ^ (9:ℕ) - 280 * b ^ (5:ℕ) * p ^ (8:ℕ) + 328 * a * p ^ (12:ℕ) +
      574 * a * b * p ^ (11:ℕ) - 808 * a * b ^ (2:ℕ) * p ^ (10:ℕ) +
      141 * a * b ^ (3:ℕ) * p ^ (9:ℕ) + 293 * a * b ^ (4:ℕ) * p ^ (8:ℕ) -
      916 * a ^ (2:ℕ) * p ^ (11:ℕ) + 509 * a ^ (2:ℕ) * b * p ^ (10:ℕ) +
      54 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) - 575 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (8:ℕ) -
      156 * a ^ (3:ℕ) * p ^ (10:ℕ) - 112 * a ^ (3:ℕ) * b * p ^ (9:ℕ) +
      280 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (8:ℕ) + 126 * p ^ (14:ℕ) + 300 * b * p ^ (13:ℕ) -
      512 * b ^ (2:ℕ) * p ^ (12:ℕ) + 792 * b ^ (3:ℕ) * p ^ (11:ℕ) - 873 * b ^ (4:ℕ) * p ^ (10:ℕ)
      + 56 * b ^ (5:ℕ) * p ^ (9:ℕ) - 1351 * a * p ^ (13:ℕ) + 904 * a * b * p ^ (12:ℕ) -
      234 * a * b ^ (2:ℕ) * p ^ (11:ℕ) - 464 * a * b ^ (3:ℕ) * p ^ (10:ℕ) -
      547 * a * b ^ (4:ℕ) * p ^ (9:ℕ) - 280 * a ^ (2:ℕ) * p ^ (12:ℕ) -
      762 * a ^ (2:ℕ) * b * p ^ (11:ℕ) + 1005 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) +
      211 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (9:ℕ) + 276 * a ^ (3:ℕ) * p ^ (11:ℕ) -
      266 * a ^ (3:ℕ) * b * p ^ (10:ℕ) - 56 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (9:ℕ) -
      489 * p ^ (15:ℕ) + 417 * b * p ^ (14:ℕ) + 22 * b ^ (2:ℕ) * p ^ (13:ℕ) -
      836 * b ^ (3:ℕ) * p ^ (12:ℕ) - 878 * b ^ (4:ℕ) * p ^ (11:ℕ) + 672 * b ^ (5:ℕ) * p ^ (10:ℕ)
      + 25 * a * p ^ (14:ℕ) - 1214 * a * b * p ^ (13:ℕ) + 1760 * a * b ^ (2:ℕ) * p ^ (12:ℕ) -
      434 * a * b ^ (3:ℕ) * p ^ (11:ℕ) - 877 * a * b ^ (4:ℕ) * p ^ (10:ℕ) +
      1280 * a ^ (2:ℕ) * p ^ (13:ℕ) - 884 * a ^ (2:ℕ) * b * p ^ (12:ℕ) +
      66 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) + 1547 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (10:ℕ) +
      228 * a ^ (3:ℕ) * p ^ (12:ℕ) + 166 * a ^ (3:ℕ) * b * p ^ (11:ℕ) -
      672 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (10:ℕ) + 120 * p ^ (16:ℕ) - 508 * b * p ^ (15:ℕ) +
      665 * b ^ (2:ℕ) * p ^ (14:ℕ) - 904 * b ^ (3:ℕ) * p ^ (13:ℕ) + 1334 * b ^ (4:ℕ) * p ^ (12:ℕ)
      + 32 * b ^ (5:ℕ) * p ^ (11:ℕ) + 1235 * a * p ^ (15:ℕ) - 750 * a * b * p ^ (14:ℕ) -
      106 * a * b ^ (2:ℕ) * p ^ (13:ℕ) + 1230 * a * b ^ (3:ℕ) * p ^ (12:ℕ) +
      616 * a * b ^ (4:ℕ) * p ^ (11:ℕ) + 33 * a ^ (2:ℕ) * p ^ (14:ℕ) +
      1154 * a ^ (2:ℕ) * b * p ^ (13:ℕ) - 1790 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) -
      40 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (11:ℕ) - 340 * a ^ (3:ℕ) * p ^ (13:ℕ) +
      394 * a ^ (3:ℕ) * b * p ^ (12:ℕ) - 32 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (11:ℕ) +
      227 * p ^ (17:ℕ) - 78 * b * p ^ (16:ℕ) - 369 * b ^ (2:ℕ) * p ^ (15:ℕ) +
      1363 * b ^ (3:ℕ) * p ^ (14:ℕ) + 766 * b ^ (4:ℕ) * p ^ (13:ℕ) - 980 * b ^ (5:ℕ) * p ^ (12:ℕ)
      - 424 * a * p ^ (16:ℕ) + 1397 * a * b * p ^ (15:ℕ) - 2108 * a * b ^ (2:ℕ) * p ^ (14:ℕ) +
      442 * a * b ^ (3:ℕ) * p ^ (13:ℕ) + 1212 * a * b ^ (4:ℕ) * p ^ (12:ℕ) -
      1056 * a ^ (2:ℕ) * p ^ (15:ℕ) + 709 * a ^ (2:ℕ) * b * p ^ (14:ℕ) +
      86 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) - 2380 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (12:ℕ) -
      164 * a ^ (3:ℕ) * p ^ (14:ℕ) - 222 * a ^ (3:ℕ) * b * p ^ (13:ℕ) +
      980 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (12:ℕ) - 139 * p ^ (18:ℕ) + 328 * b * p ^ (17:ℕ) -
      338 * b ^ (2:ℕ) * p ^ (16:ℕ) + 278 * b ^ (3:ℕ) * p ^ (15:ℕ) - 1499 * b ^ (4:ℕ) * p ^ (14:ℕ)
      + 20 * b ^ (5:ℕ) * p ^ (13:ℕ) - 513 * a * p ^ (17:ℕ) + 36 * a * b * p ^ (16:ℕ) +
      847 * a * b ^ (2:ℕ) * p ^ (15:ℕ) - 1744 * a * b ^ (3:ℕ) * p ^ (14:ℕ) -
      604 * a * b ^ (4:ℕ) * p ^ (13:ℕ) + 272 * a ^ (2:ℕ) * p ^ (16:ℕ) -
      1149 * a ^ (2:ℕ) * b * p ^ (15:ℕ) + 1957 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) +
      196 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (13:ℕ) + 284 * a ^ (3:ℕ) * p ^ (15:ℕ) -
      338 * a ^ (3:ℕ) * b * p ^ (14:ℕ) - 20 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (13:ℕ) -
      18 * p ^ (19:ℕ) - 110 * b * p ^ (18:ℕ) + 389 * b ^ (2:ℕ) * p ^ (17:ℕ) -
      1161 * b ^ (3:ℕ) * p ^ (16:ℕ) - 83 * b ^ (4:ℕ) * p ^ (15:ℕ) + 928 * b ^ (5:ℕ) * p ^ (14:ℕ)
      + 343 * a * p ^ (18:ℕ) - 775 * a * b * p ^ (17:ℕ) + 1227 * a * b ^ (2:ℕ) * p ^ (16:ℕ) +
      195 * a * b ^ (3:ℕ) * p ^ (15:ℕ) - 947 * a * b ^ (4:ℕ) * p ^ (14:ℕ) +
      432 * a ^ (2:ℕ) * p ^ (17:ℕ) - 108 * a ^ (2:ℕ) * b * p ^ (16:ℕ) -
      600 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) + 2315 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (14:ℕ) +
      30 * a ^ (3:ℕ) * p ^ (16:ℕ) + 238 * a ^ (3:ℕ) * b * p ^ (15:ℕ) -
      928 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (14:ℕ) + 37 * p ^ (20:ℕ) - 56 * b * p ^ (19:ℕ) -
      42 * b ^ (2:ℕ) * p ^ (18:ℕ) + 418 * b ^ (3:ℕ) * p ^ (17:ℕ) + 993 * b ^ (4:ℕ) * p ^ (16:ℕ) -
      224 * b ^ (5:ℕ) * p ^ (15:ℕ) + 30 * a * p ^ (19:ℕ) + 290 * a * b * p ^ (18:ℕ) -
      1009 * a * b ^ (2:ℕ) * p ^ (17:ℕ) + 1286 * a * b ^ (3:ℕ) * p ^ (16:ℕ) +
      517 * a * b ^ (4:ℕ) * p ^ (15:ℕ) - 236 * a ^ (2:ℕ) * p ^ (18:ℕ) +
      611 * a ^ (2:ℕ) * b * p ^ (17:ℕ) - 1161 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ) -
      715 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (15:ℕ) - 138 * a ^ (3:ℕ) * p ^ (17:ℕ) +
      140 * a ^ (3:ℕ) * b * p ^ (16:ℕ) + 224 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (15:ℕ) -
      11 * p ^ (21:ℕ) + 48 * b * p ^ (20:ℕ) - 105 * b ^ (2:ℕ) * p ^ (19:ℕ) +
      308 * b ^ (3:ℕ) * p ^ (18:ℕ) - 408 * b ^ (4:ℕ) * p ^ (17:ℕ) - 504 * b ^ (5:ℕ) * p ^ (16:ℕ)
      - 79 * a * p ^ (20:ℕ) + 111 * a * b * p ^ (19:ℕ) - 78 * a * b ^ (2:ℕ) * p ^ (18:ℕ) -
      714 * a * b ^ (3:ℕ) * p ^ (17:ℕ) + 379 * a * b ^ (4:ℕ) * p ^ (16:ℕ) -
      38 * a ^ (2:ℕ) * p ^ (19:ℕ) - 184 * a ^ (2:ℕ) * b * p ^ (18:ℕ) +
      772 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (17:ℕ) - 1247 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (16:ℕ) +
      30 * a ^ (3:ℕ) * p ^ (18:ℕ) - 154 * a ^ (3:ℕ) * b * p ^ (17:ℕ) +
      504 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (16:ℕ) + p ^ (22:ℕ) - 12 * b * p ^ (21:ℕ) +
      60 * b ^ (2:ℕ) * p ^ (20:ℕ) - 318 * b ^ (3:ℕ) * p ^ (19:ℕ) - 200 * b ^ (4:ℕ) * p ^ (18:ℕ) +
      280 * b ^ (5:ℕ) * p ^ (17:ℕ) + 23 * a * p ^ (21:ℕ) - 102 * a * b * p ^ (20:ℕ) +
      367 * a * b ^ (2:ℕ) * p ^ (19:ℕ) - 244 * a * b ^ (3:ℕ) * p ^ (18:ℕ) -
      278 * a * b ^ (4:ℕ) * p ^ (17:ℕ) + 56 * a ^ (2:ℕ) * p ^ (20:ℕ) -
      95 * a ^ (2:ℕ) * b * p ^ (19:ℕ) + 158 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (18:ℕ) +
      812 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (17:ℕ) + 26 * a ^ (3:ℕ) * p ^ (19:ℕ) +
      2 * a ^ (3:ℕ) * b * p ^ (18:ℕ) - 280 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (17:ℕ) + b * p ^ (22:ℕ)
      - 13 * b ^ (2:ℕ) * p ^ (21:ℕ) + 113 * b ^ (3:ℕ) * p ^ (20:ℕ) + 234 * b ^ (4:ℕ) * p ^ (19:ℕ)
      + 80 * b ^ (5:ℕ) * p ^ (18:ℕ) - 2 * a * p ^ (22:ℕ) + 25 * a * b * p ^ (21:ℕ) -
      167 * a * b ^ (2:ℕ) * p ^ (20:ℕ) + 384 * a * b ^ (3:ℕ) * p ^ (19:ℕ) -
      42 * a * b ^ (4:ℕ) * p ^ (18:ℕ) - 14 * a ^ (2:ℕ) * p ^ (21:ℕ) +
      70 * a ^ (2:ℕ) * b * p ^ (20:ℕ) - 318 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (19:ℕ) +
      152 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (18:ℕ) - 14 * a ^ (3:ℕ) * p ^ (20:ℕ) +
      40 * a ^ (3:ℕ) * b * p ^ (19:ℕ) - 80 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (18:ℕ) +
      b ^ (2:ℕ) * p ^ (22:ℕ) - 18 * b ^ (3:ℕ) * p ^ (21:ℕ) - 87 * b ^ (4:ℕ) * p ^ (20:ℕ) -
      112 * b ^ (5:ℕ) * p ^ (19:ℕ) - 2 * a * b * p ^ (22:ℕ) + 31 * a * b ^ (2:ℕ) * p ^ (21:ℕ) -
      158 * a * b ^ (3:ℕ) * p ^ (20:ℕ) + 62 * a * b ^ (4:ℕ) * p ^ (19:ℕ) + a ^ (2:ℕ) * p ^ (22:ℕ)
      - 15 * a ^ (2:ℕ) * b * p ^ (21:ℕ) + 125 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (20:ℕ) -
      308 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (19:ℕ) + 2 * a ^ (3:ℕ) * p ^ (21:ℕ) -
      16 * a ^ (3:ℕ) * b * p ^ (20:ℕ) + 112 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (19:ℕ) +
      b ^ (3:ℕ) * p ^ (22:ℕ) + 15 * b ^ (4:ℕ) * p ^ (21:ℕ) + 36 * b ^ (5:ℕ) * p ^ (20:ℕ) -
      2 * a * b ^ (2:ℕ) * p ^ (22:ℕ) + 29 * a * b ^ (3:ℕ) * p ^ (21:ℕ) -
      5 * a * b ^ (4:ℕ) * p ^ (20:ℕ) + a ^ (2:ℕ) * b * p ^ (22:ℕ) -
      20 * a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (21:ℕ) + 119 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (20:ℕ) +
      2 * a ^ (3:ℕ) * b * p ^ (21:ℕ) - 36 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (20:ℕ) -
      b ^ (4:ℕ) * p ^ (22:ℕ) - 4 * b ^ (5:ℕ) * p ^ (21:ℕ) - 2 * a * b ^ (3:ℕ) * p ^ (22:ℕ) -
      5 * a * b ^ (4:ℕ) * p ^ (21:ℕ) + a ^ (2:ℕ) * b ^ (2:ℕ) * p ^ (22:ℕ) -
      19 * a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (21:ℕ) + 4 * a ^ (3:ℕ) * b ^ (2:ℕ) * p ^ (21:ℕ) +
      a * b ^ (4:ℕ) * p ^ (22:ℕ) + a ^ (2:ℕ) * b ^ (3:ℕ) * p ^ (22:ℕ)) * hb + (p + p ^ (2:ℕ) -
      11 * p ^ (3:ℕ) - 10 * p ^ (4:ℕ) - 2 * a * p ^ (3:ℕ) + 39 * p ^ (5:ℕ) - 8 * a * p ^ (4:ℕ) +
      15 * p ^ (6:ℕ) + 6 * a * p ^ (5:ℕ) - 52 * p ^ (7:ℕ) + 54 * a * p ^ (6:ℕ) + 69 * p ^ (8:ℕ) +
      4 * a * p ^ (7:ℕ) - 52 * p ^ (9:ℕ) - 166 * a * p ^ (8:ℕ) - 281 * p ^ (10:ℕ) -
      36 * a * p ^ (9:ℕ) + 330 * p ^ (11:ℕ) + 304 * a * p ^ (10:ℕ) + 397 * p ^ (12:ℕ) +
      44 * a * p ^ (11:ℕ) - 582 * p ^ (13:ℕ) - 356 * a * p ^ (12:ℕ) - 211 * p ^ (14:ℕ) +
      8 * a * p ^ (13:ℕ) + 508 * p ^ (15:ℕ) + 260 * a * p ^ (14:ℕ) - 37 * p ^ (16:ℕ) -
      58 * a * p ^ (15:ℕ) - 209 * p ^ (17:ℕ) - 104 * a * p ^ (16:ℕ) + 76 * p ^ (18:ℕ) +
      46 * a * p ^ (17:ℕ) + 25 * p ^ (19:ℕ) + 14 * a * p ^ (18:ℕ) - 19 * p ^ (20:ℕ) -
      12 * a * p ^ (19:ℕ) + 3 * p ^ (21:ℕ) + 2 * a * p ^ (20:ℕ)) * hG
  have h2 : 0 < 1 + p - p ^ 2 := by nlinarith
  have hN : 0 < 4 * p ^ 4 * (1 + p - p ^ 2) ^ 8 := by positivity
  have hF : 0 < p * (1 - p) ^ 4 * (1 + p) ^ 2 * (1 + p - p ^ 2) ^ 3 := by
    have : 0 < 1 - p := by linarith
    positivity
  have : 4 * p ^ 4 * (1 + p - p ^ 2) ^ 8 * betaT r a b (p * b) p < 0 := by
    rw [key]; exact mul_neg_of_pos_of_neg hF hE
  by_contra hc
  push Not at hc
  nlinarith

/-- **`λ̂` exists: `q(0) < 0`** at the critical point, for every `r > 0` (equivalently
`(1 − p) R(0) > b − a`). On the curve, `4 p³ (1 + p − p²)⁴ q(0) = −p (1 + p − p²) E_q(p, a)`
and `E_q > 0` (`Eq_pos`). -/
theorem qHat_zero_neg {r a b c p : ℝ} (hr0 : 0 < r) (h : IsCrit r a b c p) :
    qHat r a b c p 0 < 0 := by
  obtain ⟨hc, hr, hb, hG, hp2⟩ := crit_curve hr0 h
  have hp0 := h.p_pos
  subst hc
  have hE := Eq_pos hp0 hp2.le hG
  have key : 4 * p ^ 3 * (1 + p - p ^ 2) ^ 4 * qHat r a b (p * b) p 0
      = -(p * (1 + p - p ^ 2)) * (ellQ p * a + cQ p) := by
    unfold Gc mC at hG
    unfold qHat KA ellQ cQ
    linear_combination (-2 * b * p ^ (2:ℕ) + b ^ (2:ℕ) * p - a * b * p - 6 * b * p ^ (3:ℕ) +
      6 * b ^ (2:ℕ) * p ^ (2:ℕ) - 2 * a * b * p ^ (2:ℕ) - 2 * a ^ (2:ℕ) * p ^ (2:ℕ) +
      2 * r * b * p ^ (2:ℕ) - 2 * r * a * p ^ (2:ℕ) + 4 * b * p ^ (4:ℕ) +
      11 * b ^ (2:ℕ) * p ^ (3:ℕ) + 3 * a * b * p ^ (3:ℕ) - 8 * a ^ (2:ℕ) * p ^ (3:ℕ) +
      8 * r * b * p ^ (3:ℕ) - 8 * r * a * p ^ (3:ℕ) + 20 * b * p ^ (5:ℕ) -
      4 * a ^ (2:ℕ) * p ^ (4:ℕ) + 4 * r * b * p ^ (4:ℕ) - 4 * r * a * p ^ (4:ℕ) -
      6 * b * p ^ (6:ℕ) - 19 * b ^ (2:ℕ) * p ^ (5:ℕ) - 17 * a * b * p ^ (5:ℕ) +
      16 * a ^ (2:ℕ) * p ^ (5:ℕ) - 16 * r * b * p ^ (5:ℕ) + 16 * r * a * p ^ (5:ℕ) -
      26 * b * p ^ (7:ℕ) - 10 * b ^ (2:ℕ) * p ^ (6:ℕ) + 6 * a * b * p ^ (6:ℕ) +
      10 * a ^ (2:ℕ) * p ^ (6:ℕ) - 10 * r * b * p ^ (6:ℕ) + 10 * r * a * p ^ (6:ℕ) +
      12 * b * p ^ (8:ℕ) + 13 * b ^ (2:ℕ) * p ^ (7:ℕ) + 29 * a * b * p ^ (7:ℕ) -
      16 * a ^ (2:ℕ) * p ^ (7:ℕ) + 16 * r * b * p ^ (7:ℕ) - 16 * r * a * p ^ (7:ℕ) +
      12 * b * p ^ (9:ℕ) + 8 * b ^ (2:ℕ) * p ^ (8:ℕ) - 16 * a * b * p ^ (8:ℕ) -
      4 * a ^ (2:ℕ) * p ^ (8:ℕ) + 4 * r * b * p ^ (8:ℕ) - 4 * r * a * p ^ (8:ℕ) -
      10 * b * p ^ (10:ℕ) - 5 * b ^ (2:ℕ) * p ^ (9:ℕ) - 15 * a * b * p ^ (9:ℕ) +
      8 * a ^ (2:ℕ) * p ^ (9:ℕ) - 8 * r * b * p ^ (9:ℕ) + 8 * r * a * p ^ (9:ℕ) +
      2 * b * p ^ (11:ℕ) - 2 * b ^ (2:ℕ) * p ^ (10:ℕ) + 14 * a * b * p ^ (10:ℕ) -
      2 * a ^ (2:ℕ) * p ^ (10:ℕ) + 2 * r * b * p ^ (10:ℕ) - 2 * r * a * p ^ (10:ℕ) +
      b ^ (2:ℕ) * p ^ (11:ℕ) - 3 * a * b * p ^ (11:ℕ)) * hr + (p + p ^ (2:ℕ) + b * p - a * p -
      7 * p ^ (3:ℕ) + 2 * b * p ^ (2:ℕ) + b ^ (2:ℕ) * p - 2 * a * p ^ (2:ℕ) - a * b * p -
      6 * b * p ^ (3:ℕ) + 5 * b ^ (2:ℕ) * p ^ (2:ℕ) + 4 * a * p ^ (3:ℕ) - 3 * a * b * p ^ (2:ℕ) +
      18 * p ^ (5:ℕ) - 2 * b * p ^ (4:ℕ) + 6 * b ^ (2:ℕ) * p ^ (3:ℕ) - 4 * a * p ^ (4:ℕ) +
      2 * a * b * p ^ (3:ℕ) - 20 * p ^ (6:ℕ) + 35 * b * p ^ (5:ℕ) - 3 * b ^ (2:ℕ) * p ^ (4:ℕ) -
      27 * a * p ^ (5:ℕ) - a * b * p ^ (4:ℕ) + 4 * a ^ (2:ℕ) * p ^ (4:ℕ) - 24 * p ^ (7:ℕ) +
      4 * b * p ^ (6:ℕ) - 5 * b ^ (2:ℕ) * p ^ (5:ℕ) + 20 * a * p ^ (6:ℕ) - 33 * a * b * p ^ (5:ℕ)
      + 12 * a ^ (2:ℕ) * p ^ (5:ℕ) + 32 * p ^ (8:ℕ) - 59 * b * p ^ (7:ℕ) + 47 * a * p ^ (7:ℕ) -
      4 * a * b * p ^ (6:ℕ) + 5 * p ^ (9:ℕ) + 12 * b * p ^ (8:ℕ) - 5 * b ^ (2:ℕ) * p ^ (7:ℕ) -
      32 * a * p ^ (8:ℕ) + 61 * a * b * p ^ (7:ℕ) - 20 * a ^ (2:ℕ) * p ^ (7:ℕ) - 13 * p ^ (10:ℕ)
      + 34 * b * p ^ (9:ℕ) + 3 * b ^ (2:ℕ) * p ^ (8:ℕ) - 20 * a * p ^ (9:ℕ) -
      9 * a * b * p ^ (8:ℕ) + 3 * p ^ (11:ℕ) - 20 * b * p ^ (10:ℕ) + 6 * b ^ (2:ℕ) * p ^ (9:ℕ) +
      18 * a * p ^ (10:ℕ) - 38 * a * b * p ^ (9:ℕ) + 12 * a ^ (2:ℕ) * p ^ (9:ℕ) +
      3 * b * p ^ (11:ℕ) - 5 * b ^ (2:ℕ) * p ^ (10:ℕ) - 3 * a * p ^ (11:ℕ) +
      21 * a * b * p ^ (10:ℕ) - 4 * a ^ (2:ℕ) * p ^ (10:ℕ) + b ^ (2:ℕ) * p ^ (11:ℕ) -
      3 * a * b * p ^ (11:ℕ)) * hb + (-4 * p ^ (4:ℕ) - 8 * p ^ (5:ℕ) + 4 * p ^ (6:ℕ) +
      8 * p ^ (7:ℕ) - 4 * p ^ (8:ℕ)) * hG
  have h2 : 0 < 1 + p - p ^ 2 := by nlinarith
  have hN : 0 < 4 * p ^ 3 * (1 + p - p ^ 2) ^ 4 := by positivity
  have : 4 * p ^ 3 * (1 + p - p ^ 2) ^ 4 * qHat r a b (p * b) p 0 < 0 := by
    rw [key]
    have : 0 < p * (1 + p - p ^ 2) := by positivity
    nlinarith
  by_contra hc
  push Not at hc
  nlinarith

/-- **N4 at `p*_{BA}`, main inequality: `Q_A(λ̂) > 0` for every `ρ > 0`.** At the critical point
of Lemma E.1 `lem:uniqueSS1p`, every non-positive root `λ̂` of the `λ̂`-quadratic `q` satisfies
`Q_A(λ̂) > 0` (no numerical input; the margin `Q_A(λ̂)/w⁴ → 0` as `ρ → ∞` is handled exactly by
the parametrization `t = p*_{BA}` of the critical curve). -/
theorem QA_lamhat_pos {r a b c p lh : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hlh : lh ≤ 0)
    (hqh : qHat r a b c p lh = 0) : 0 < QA r a b c p lh := by
  have E := QA_pdiv r a b c p lh
  rw [hqh, mul_zero, zero_add] at E
  have hα := alphaT_neg hr h
  have hβ := betaT_neg hr h
  have ha1 := h.e1A_lt
  have hAB := h.e1A_lt_e1B hr
  have k1 : 0 ≤ (a - 1) * alphaT r a b c p * -lh := by
    have : 0 < (a - 1) * alphaT r a b c p := mul_pos_of_neg_of_neg (by linarith) hα
    have : 0 ≤ -lh := by linarith
    positivity
  have k2 : 0 < (a - 1) * betaT r a b c p := mul_pos_of_neg_of_neg (by linarith) hβ
  have h3 : 0 < (b - a) ^ 3 := by have : 0 < b - a := by linarith
                                  positivity
  by_contra hc
  push Not at hc
  nlinarith

/-- `λ̂` exists: `q` has a root in `(−∞, 0)` (intermediate value theorem; `q(0) < 0` and
`q(λ) → ∞` as `λ → −∞`). -/
theorem exists_lamhat {r a b c p : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) :
    ∃ lh, lh < 0 ∧ qHat r a b c p lh = 0 := by
  have hq0 := qHat_zero_neg hr h
  obtain ⟨⟨hvv, hvA, hA, hAB⟩, -, -⟩ := lem_e1ASS hr h
  have hc0 := h.e0B_pos; have hcB := h.e0B_lt; have hp0 := h.p_pos; have hp1 := h.p_lt
  have hB1 := h.e1B_lt
  set s : ℝ := 2 / (b - a) + 1 with hs
  have hba : 0 < b - a := by linarith
  have hs1 : 1 < s := by have : 0 < 2 / (b - a) := by positivity
                         linarith
  have hbs : 2 ≤ (b - a) * s := by
    rw [hs, mul_add, mul_div_cancel₀ _ hba.ne']; nlinarith
  have hpos : 0 < qHat r a b c p (-s) := by
    unfold qHat KA
    have hW : 0 < r + a + b := by linarith
    have hw : 0 < r + a + c := by linarith
    have e1 : (b - a) * (r + a + c - -s) ≥ 2 := by nlinarith
    have e2 : (1 - p) * b * (1 - a) ≤ 1 := by
      have : (1 - p) * b ≤ 1 := by nlinarith
      nlinarith
    have e3 : (b - a) * (p * (1 - a) * (1 - b)) ≤ 1 := by
      have : p * (1 - a) * (1 - b) ≤ 1 := by
        have : (1 - a) * (1 - b) ≤ 1 := by nlinarith
        nlinarith
      nlinarith
    have hW' : 1 < r + a + b - -s := by linarith
    nlinarith [mul_le_mul_of_nonneg_left e2 (by linarith : (0:ℝ) ≤ r + a + b - -s)]
  have hcont : ContinuousOn (qHat r a b c p) (Icc (-s) 0) := by
    unfold qHat KA; fun_prop
  obtain ⟨lh, ⟨hl1, hl2⟩, hlq⟩ :=
    intermediate_value_Ioo' (by linarith) hcont ⟨hq0, hpos⟩
  exact ⟨lh, hl2, hlq⟩

/-- **N4 at `p*_{BA}` (proved).** For every `ρ = r > 0`, at the critical point `P*` of the
asymmetric system (Lemma E.1 `lem:uniqueSS1p`) the stable eigenvector `μ` of `J_A` (eigenvalue
`λ₁ < 0`, `lem_uniquenu1p`) satisfies `(1 − p*) μ^{1,A}/μ^{p} > e^{1,B}_* − e^{1,A}_*`. By tangency of the
stable manifold to `μ`, this is N4 (`V^{1,B}_A > V̄`, i.e.
`(1 − p)(E^{1,A}_A)'(p) > E^{1,B}_A(p) − E^{1,A}_A(p)`) in the limit `p → p*_{BA}`. -/
theorem N4_at_crit {r a b c p l1 : ℝ} (hr : 0 < r) (h : IsCrit r a b c p) (hl1 : l1 < 0)
    {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (JA r a b c p).mulVec μ = l1 • μ) :
    b - a < (1 - p) * (μ 0 / μ 3) := by
  obtain ⟨lh, hlh, hqh⟩ := exists_lamhat hr h
  have H := N4crit_iff_QA hr h hl1 hμ hev (qHat_zero_neg hr h) hlh.le hqh
  exact H.1.2 (H.2.2 (QA_lamhat_pos hr h hlh.le hqh))

end

end RevealingRR.NumericalReductions
