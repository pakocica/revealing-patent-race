import RevealingRR.N7bTubeInterface

/-!
# N7(b) by tubes, piece R: the symmetric critical belief in closed form (`RhoSqStatement`)

Interface: `N7bTubeInterface.lean` §5 (`RhoSqStatement`).

The closed form in `q` of the critical point (`TubeInterface.lean`;
Lemma D.1 `lem:uniqueSSpp`, `Tube.critS_q`) gives `ρ = ρ_S(p*_S)` with
`ρ_S(q) = (1 − q²)(1 − 3q²)/(2q(1 + q − q²))`. Here `ρ_S = E1(q) · (1 − 3q²)/(2q)` with both
factors positive and strictly decreasing on `(0, 1/√3)` (`E1(x) − E1(y) ∝ (y − x)(1 + xy)`,
`g(x) − g(y) ∝ (y − x)(1 + 3xy)`), and `ρ_S ≤ 0` on `[1/√3, 1)`. So for `ρ > 0` and `q ∈ (0, 1)`:
`q < p*_S ⟺ ρ < ρ_S(q)`, and `q ≤ p*_S ⟹ ρ ≤ ρ_S(q)` (used by the no-candidate piece N).

Main results: `rhoSq` (`RhoSqStatement`; proof `PieceR.lt_pStarS_iff`),
`PieceR.rhoSq_pStarS`, `PieceR.le_rhoSq_of_le_pStarS`. (The theorem `N7bT.rhoSq` shadows the
function `Tube.rhoSq` inside this namespace; later statements write `Tube.rhoSq`.)
-/

namespace RevealingRR.N7bT

open Set RevealingRR.MainTheorem RevealingRR.Tube

/-! Helpers live in the sub-namespace `PieceR` (no clash with lemmas of the parallel pieces). -/

namespace PieceR

/-- `ρ_S(q) = E1(q) · (1 − 3q²)/(2q)` (closed form in `q`). -/
theorem rhoSq_eq_mul {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    rhoSq q = (1 - q ^ 2) / (1 + q - q ^ 2) * ((1 - 3 * q ^ 2) / (2 * q)) := by
  have h1 : 0 < 1 + q - q ^ 2 := by nlinarith
  unfold rhoSq
  field_simp

/-- `ρ_S ≤ 0` on `[1/√3, 1)` (closed form in `q`). -/
theorem rhoSq_nonpos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) (h3 : 1 ≤ 3 * q ^ 2) : rhoSq q ≤ 0 := by
  have h1 : 0 < 1 + q - q ^ 2 := by nlinarith
  unfold rhoSq
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by linarith)

/-- **`ρ_S` is strictly decreasing on `(0, 1/√3]` and below its values there on `[1/√3, 1)`**
(closed form in `q`): for `0 < x < y < 1` with `3x² < 1`, `ρ_S(y) < ρ_S(x)`. -/
theorem rhoSq_lt_of_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 1) (h3 : 3 * x ^ 2 < 1) :
    rhoSq y < rhoSq x := by
  have hx1 : x < 1 := hxy.trans hy
  have hy0 : 0 < y := hx.trans hxy
  have hDx : 0 < 1 + x - x ^ 2 := by nlinarith
  have hDy : 0 < 1 + y - y ^ 2 := by nlinarith
  have hEx : 0 < (1 - x ^ 2) / (1 + x - x ^ 2) := div_pos (by nlinarith) hDx
  have hgx : 0 < (1 - 3 * x ^ 2) / (2 * x) := div_pos (by linarith) (by positivity)
  by_cases h3y : 3 * y ^ 2 < 1
  · rw [rhoSq_eq_mul hx hx1, rhoSq_eq_mul hy0 hy]
    have hEy : 0 < (1 - y ^ 2) / (1 + y - y ^ 2) := div_pos (by nlinarith) hDy
    have hgy : 0 < (1 - 3 * y ^ 2) / (2 * y) := div_pos (by linarith) (by positivity)
    have hE : (1 - y ^ 2) / (1 + y - y ^ 2) < (1 - x ^ 2) / (1 + x - x ^ 2) := by
      rw [div_lt_div_iff₀ hDy hDx]
      nlinarith [mul_pos hx hy0]
    have hg : (1 - 3 * y ^ 2) / (2 * y) < (1 - 3 * x ^ 2) / (2 * x) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_pos hx hy0]
    exact mul_lt_mul'' hE hg hEy.le hgy.le
  · have hx' : 0 < rhoSq x := by rw [rhoSq_eq_mul hx hx1]; positivity
    linarith [rhoSq_nonpos hy0 hy (not_lt.1 h3y)]

/-- **The closed form in `q` at the symmetric critical point** (Lemma D.1 `lem:uniqueSSpp`,
`critS_spec`, `Tube.critS_q`): `ρ = ρ_S(p*_S)`. -/
theorem rhoSq_pStarS {ρ : ℝ} (hρ : 0 < ρ) : ρ = rhoSq (pStarS ρ) := by
  obtain ⟨hC, he1, he1', -, -, hp, hp1⟩ := critS_spec hρ
  exact (critS_q hC he1 he1' hp hp1).2.2

/-- `3 (p*_S)² < 1` (`ρ_S(p*_S) = ρ > 0`; the closed form in `q`, Lemma D.1 `lem:uniqueSSpp`). -/
theorem three_pStarS_sq_lt {ρ : ℝ} (hρ : 0 < ρ) : 3 * pStarS ρ ^ 2 < 1 := by
  by_contra h
  have := rhoSq_nonpos (pStarS_pos hρ) (pStarS_lt_one hρ) (not_lt.1 h)
  linarith [rhoSq_pStarS hρ]
/-- `q < p*_S ⟺ ρ < ρ_S(q)` for `ρ > 0`, `q ∈ (0, 1)` (the closed form in `q`, Lemma D.1
`lem:uniqueSSpp`;
the proof of piece R). -/
theorem lt_pStarS_iff : RhoSqStatement := by
  intro ρ hρ q hq
  have hS := rhoSq_pStarS hρ
  have h3 := three_pStarS_sq_lt hρ
  have hp0 := pStarS_pos hρ
  constructor
  · intro hlt
    have h3q : 3 * q ^ 2 < 1 := by nlinarith [hq.1]
    have := rhoSq_lt_of_lt hq.1 hlt (pStarS_lt_one hρ) h3q
    linarith
  · intro hlt
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · have := rhoSq_lt_of_lt hp0 h hq.2 h3
      linarith
    · rw [← h] at hlt
      linarith

/-- **`q ≤ p*_S ⟹ ρ ≤ ρ_S(q)`** (piece R with the endpoint `ρ = ρ_S(p*_S)`; used by piece N;
the closed form in `q`, Lemma D.1 `lem:uniqueSSpp`). -/
theorem le_rhoSq_of_le_pStarS {ρ q : ℝ} (hρ : 0 < ρ) (hq : 0 < q) (hqS : q ≤ pStarS ρ) :
    ρ ≤ Tube.rhoSq q := by
  rcases hqS.lt_or_eq with h | h
  · exact ((lt_pStarS_iff ρ hρ q ⟨hq, h.trans (pStarS_lt_one hρ)⟩).1 h).le
  · rw [h]; exact (rhoSq_pStarS hρ).le

end PieceR

/-- **Piece R (the closed form of the symmetric critical
point of Lemma D.1 `lem:uniqueSSpp`)**: for `ρ > 0` and `q ∈ (0, 1)`, `q < p*_S ⟺ ρ < ρ_S(q)`
(`ρ_S` strictly decreasing on `(0, 1/√3]`, `≤ 0` on `[1/√3, 1)`, and `ρ = ρ_S(p*_S)`). -/
theorem rhoSq : RhoSqStatement := PieceR.lt_pStarS_iff

end RevealingRR.N7bT
