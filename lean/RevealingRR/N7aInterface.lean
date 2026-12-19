import RevealingRR.N7bStrip

/-!
# N7(a) from the barrier theorem: the shared interface

All four pieces are proved: `MainTheoremN7a.lean`
(`N7a.n7a_of_certs`, `MainTheorem.prop_alleq_SM'''`).

Goal: prove `N7aStatement` (the type of the hypothesis `hN7a` of `MainTheorem.prop_alleq_SM''`,
N7(a): the backward mixing solution `V⁰_M` exists on `[0, p̄]` with `G_M > 0`, slack `> 0`,
`0 < V⁰_M < V^{1,A}_A`) from a barrier theorem, with two new
certified inputs: `N2PCert` and `EtaCert` (the hazard barrier H_g, `η > 0`).
Paper labels: Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`, Lemma F.3 `nlem:mixing` (ii).

The proof: clamp the field `mixRHS` to the band `v⁰_s(p) + ε ≤ v⁰ ≤ m(p)` (slack
`≥ dsdv · ε`, hazard `≥ 0`), get a solution on all of `[0, p̄]` from Mathlib's Picard–Lindelöf in
one step (piece A, `BandODEStatement`), and show by three barriers (slack curve `v⁰_s + ε`, hazard
curve `m`, the line `v⁰ = 0`) that it never touches the band's edges, so the clamp is the identity
along it (piece D). `PointFacts` (piece C) and `BandData` (piece B) collect the pointwise inputs.

Everything here is a definition or a `Prop`, apart from the small lemma `bandClamp_of_mem`; there
is no `sorry`.
-/

namespace RevealingRR.N7a

open Set RevealingRR.MainTheorem RevealingRR.N7b

noncomputable section

/-! ## The hazard curve and the hazard-barrier speed -/

/-- The curve `{G_M = 0}` of the mixing phase: `m(p) = v⁰_s + (e⁰_c − p a)/(dsdv + 1)`, written with
`e⁰_c = 1 − a − v⁰_s` (`m = n + s_max/(κ − 1)`, `dsdv = κ − 1`). -/
def mG (ρ q : ℝ) : ℝ :=
  v0s ρ q + (1 - E1A ρ q - v0s ρ q - q * E1A ρ q) / (dsdv ρ q + 1)

/-- The derivative of `mG` along the branch (quotient rule on `v0sD`, `slopeA`, `dsdvD`; contains
`a″` through `dsdvD`). -/
def mGD (ρ q : ℝ) : ℝ :=
  v0sD ρ q +
    ((-slopeA ρ q - v0sD ρ q - E1A ρ q - q * slopeA ρ q) * (dsdv ρ q + 1) -
        (1 - E1A ρ q - v0s ρ q - q * E1A ρ q) * dsdvD ρ q) / (dsdv ρ q + 1) ^ 2

/-- **The hazard-barrier speed in the belief variable**: `η_p = F(p, m(p)) − m′(p)`, the rate at
which `m − V⁰_M` decreases along a solution through `(p, m(p))`. In terms of `η`:
`η_p = η / (κ (1 − p) s_max) = P_η / (16 (σ^{1A})² T σ^p)` with
`T = σ^{1A} + p (1 − a)(b − a)`. -/
def etaP (ρ q : ℝ) : ℝ := mixRHS ρ q (mG ρ q) - mGD ρ q

/-! ## The new numerical hypotheses -/

/-- **N2P**: `D < 0` on
`[1/8, p*_S]`, so every zero of `D` lies below `1/8`. -/
def N2PCert : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Icc (1 / 8 : ℝ) (pStarS ρ), D ρ p < 0

/-- **H_g** in the belief form `etaP > 0`, on
`[0, 1/8]` (`p*_BA > 1/8`, so `xA` is the lower branch there). -/
def EtaCert : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ q ∈ Icc (0 : ℝ) (1 / 8), 0 < etaP ρ q

/-- The type of `hN7a` in `MainTheorem.prop_alleq` (N7(a), Proposition 12 `prop:charmix` / Proposition 8
`nprop:alleq`): the target of the whole construction. -/
def N7aStatement : Prop :=
  ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
    ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
      (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
      (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
        V0M p < V1A ρ p) ∧
      GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0)

/-! ## Piece A: a scalar ODE on a band, by Picard–Lindelöf on the clamped field -/

/-- Clamp `w` into the band `[lo q, hi q]` (the identity on the band when `lo q ≤ hi q`). -/
def bandClamp (lo hi : ℝ → ℝ) (q w : ℝ) : ℝ := max (lo q) (min w (hi q))

theorem bandClamp_of_mem {lo hi : ℝ → ℝ} {q w : ℝ} (h1 : lo q ≤ w) (h2 : w ≤ hi q) :
    bandClamp lo hi q w = w := by
  simp [bandClamp, min_eq_left h2, max_eq_right h1]

/-- A field quadratic over linear in the state: `−(n₀ + n₁ w + n₂ w²) / (c · (s₀ + s₁ w))`. -/
def qlField (n0 n1 n2 c s0 s1 : ℝ → ℝ) (q w : ℝ) : ℝ :=
  -(n0 q + n1 q * w + n2 q * w ^ 2) / (c q * (s0 q + s1 q * w))

/-- **Piece A.** Continuous coefficients on `[a, b]`, a continuous band `lo ≤ hi`, and a
denominator `≥ σ > 0` on the band: the clamped field has a solution on all of `[a, b]` through any
`x₀` at `b` (Mathlib `IsPicardLindelof`; the clamped field is bounded and Lipschitz in `w`). -/
def BandODEStatement : Prop :=
  ∀ (a b σ x₀ : ℝ) (n0 n1 n2 c s0 s1 lo hi : ℝ → ℝ), a < b → 0 < σ →
    ContinuousOn n0 (Icc a b) → ContinuousOn n1 (Icc a b) → ContinuousOn n2 (Icc a b) →
    ContinuousOn c (Icc a b) → ContinuousOn s0 (Icc a b) → ContinuousOn s1 (Icc a b) →
    ContinuousOn lo (Icc a b) → ContinuousOn hi (Icc a b) → (∀ q ∈ Icc a b, lo q ≤ hi q) →
    (∀ q ∈ Icc a b, ∀ w ∈ Icc (lo q) (hi q), σ ≤ c q * (s0 q + s1 q * w)) →
    ∃ V : ℝ → ℝ, V b = x₀ ∧ ∀ q ∈ Icc a b,
      HasDerivWithinAt V (qlField n0 n1 n2 c s0 s1 q (bandClamp lo hi q (V q))) (Icc a b) q

/-! ## Piece C: the pointwise inputs on `[0, p̄]` -/

/-- Everything the barrier argument uses about the branch on `[0, p̄]`.
Produced by piece C from `hN2`, `hN4`, `hN5`, `hN7_J2`,
`N2PCert`, `EtaCert` and `ΔI > 0`. -/
structure PointFacts (ρ pb : ℝ) : Prop where
  rho_pos : 0 < ρ
  pb_pos : 0 < pb
  pb_lt : pb < pStarA ρ
  /-- from `N2PCert` -/
  pb_lt_eighth : pb < 1 / 8
  /-- regular lower-branch beliefs (`RegPt`) with N4 (`Zq > 0`, from `hN4`) -/
  reg : ∀ q ∈ Icc 0 pb, RegPt ρ q ∧ 0 < Zq ρ q
  /-- branch bounds: `0 < a < b < 1` (Proposition 6 `prop:e1Ae1B`) and `V^{0,B}_A > 0` (constraints of Problem S1 `prob:ODE1pe`) -/
  bounds : ∀ q ∈ Icc 0 pb,
    0 < E1A ρ q ∧ E1A ρ q < E1B ρ q ∧ E1B ρ q < 1 ∧ 0 < V0B ρ q
  /-- `F^p > 0` on the lower branch (`Regularity.lower_Fp_pos`) -/
  Fp_pos : ∀ q ∈ Icc 0 pb, 0 < Fpq ρ q
  /-- `Φ > 0` on `[0, p̄]` (`hN5` on `(0, p̄]`, `Δ_I > 0` at `0` via `N5_sign_at_zero`) -/
  Phi_pos : ∀ q ∈ Icc 0 pb, 0 < PhiA ρ q
  /-- H_g on `[0, p̄]` (`EtaCert` with `p̄ < 1/8`) -/
  eta_pos : ∀ q ∈ Icc 0 pb, 0 < etaP ρ q
  /-- the slack-zero curve and the hazard-zero curve are differentiable along the branch -/
  dv0s : ∀ q ∈ Icc 0 pb, HasDerivWithinAt (v0s ρ) (v0sD ρ q) (Ici 0) q
  dmG : ∀ q ∈ Icc 0 pb, HasDerivWithinAt (mG ρ) (mGD ρ q) (Ici 0) q
  /-- the junction `J = (p̄, V⁰_S(p̄))` lies in the open band: (J1) from `hN2`, (J2) from
  `hN7_J2` -/
  J1 : 0 < GM ρ pb (V0S ρ pb)
  J2 : 0 < slackM ρ pb (V0S ρ pb)
  V0S_pos : 0 < V0S ρ pb

/-- **Piece C, range part.** The `ρ` of `hN7a` (`Δ_N > 0`, `Δ_I > 0`) lie in `(0.1113, 0.1707)`
(only the parts of `hN1`, `hN3`, `hN3_tail` that are needed). -/
def RhoRangeStatement : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) →
    (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) → (∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0) →
    ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000)

/-- **Piece C, main part.** The pointwise facts from the certified inputs (second conjunct of `hN2`,
`hN4`, `hN5`, `hN7_J2`, verbatim from `prop_alleq_SM''`, and the two new ones). -/
def PointFactsStatement : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      slopeS ρ p - slopeA ρ p < 0) →
    (∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ), E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p) →
    (∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
    (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p) →
    N2PCert → EtaCert →
    ∀ ρ pb, ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000) → 0 < ΔI ρ → pb ∈ Ioo 0 (pStarA ρ) →
      D ρ pb = 0 → PointFacts ρ pb

/-- **Piece C, main part, N4 only where used**: `PointFactsStatement`
with the second premise (N4 on `(0, 3]` × lower branch) weakened to the form of `hN4` in
`MainTheorem.prop_alleq_N4z`: N4 on `[0, p̄]` below every zero `p̄ ∈ (0, p*_{BA})` of `D`, for
`ρ ∈ (0.1113, 0.1707)`. -/
def PointFactsStatementN4z : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      slopeS ρ p - slopeA ρ p < 0) →
    (∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p) →
    (∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
    (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p) →
    N2PCert → EtaCert →
    ∀ ρ pb, ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000) → 0 < ΔI ρ → pb ∈ Ioo 0 (pStarA ρ) →
      D ρ pb = 0 → PointFacts ρ pb

/-! ## Piece B: the band, its coefficients and the choice of `ε` -/

/-- Coefficients of `mixRHS ρ q w = −(n₀ + n₁ w + n₂ w²)/((1 − q)(s₀ + s₁ w))`, from
`G_M(q, w) = G_M(q, 0) + gmSlope · w` (`GM_affine`): the numerator is the HJB right side `N`, the
denominator factor `s₀ + s₁ w` is `slackM` (`s₁ = dsdv > 0`). -/
def n0M (ρ q : ℝ) : ℝ := V1A ρ q ^ 2 / 2 + GM ρ q 0 * V0B ρ q
def n1M (ρ q : ℝ) : ℝ := -V1A ρ q + gmSlope ρ q * V0B ρ q - (ρ + GM ρ q 0 + q * E1A ρ q)
def n2M (ρ q : ℝ) : ℝ := 1 / 2 - gmSlope ρ q
def s0M (ρ q : ℝ) : ℝ := V1A ρ q - q * E1A ρ q - GM ρ q 0
def s1M (ρ q : ℝ) : ℝ := -1 - gmSlope ρ q

/-- The band `v⁰_s + ε ≤ v⁰ ≤ m` and everything piece D needs about it (with `Φ > 0` and a
fixed offset `ε`). -/
structure BandData (ρ pb ε : ℝ) : Prop where
  eps_pos : 0 < ε
  c_n0 : ContinuousOn (n0M ρ) (Icc 0 pb)
  c_n1 : ContinuousOn (n1M ρ) (Icc 0 pb)
  c_n2 : ContinuousOn (n2M ρ) (Icc 0 pb)
  c_s0 : ContinuousOn (s0M ρ) (Icc 0 pb)
  c_s1 : ContinuousOn (s1M ρ) (Icc 0 pb)
  c_lo : ContinuousOn (v0s ρ) (Icc 0 pb)
  c_hi : ContinuousOn (mG ρ) (Icc 0 pb)
  lo_lt_hi : ∀ q ∈ Icc 0 pb, v0s ρ q + ε < mG ρ q
  sigma : ∃ σ, 0 < σ ∧ ∀ q ∈ Icc 0 pb, ∀ w ∈ Icc (v0s ρ q + ε) (mG ρ q),
    σ ≤ (1 - q) * (s0M ρ q + s1M ρ q * w)
  ql : ∀ q ∈ Icc 0 pb, ∀ w,
    mixRHS ρ q w = qlField (n0M ρ) (n1M ρ) (n2M ρ) (fun q => 1 - q) (s0M ρ) (s1M ρ) q w
  slack_pos : ∀ q ∈ Icc 0 pb, ∀ w, v0s ρ q < w → 0 < slackM ρ q w
  GM_pos : ∀ q ∈ Icc 0 pb, ∀ w, w < mG ρ q → 0 < GM ρ q w
  GM_nonneg : ∀ q ∈ Icc 0 pb, ∀ w, w ≤ mG ρ q → 0 ≤ GM ρ q w
  /-- the slack barrier (`Φ > 0`): the curve `v⁰_s + ε` is crossed one way only -/
  slack_barrier : ∀ q ∈ Icc 0 pb, mixRHS ρ q (v0s ρ q + ε) < v0sD ρ q
  /-- the junction is strictly inside the band -/
  junction : v0s ρ pb + ε < V0S ρ pb ∧ V0S ρ pb < mG ρ pb

/-- **Piece B.** -/
def BandDataStatement : Prop := ∀ ρ pb, PointFacts ρ pb → ∃ ε, BandData ρ pb ε

/-! ## Piece D: the barrier argument -/

/-- **Piece D, core.** Given piece A, the facts of pieces B and C give the solution of `hN7a`. -/
def BarrierStatement : Prop :=
  BandODEStatement → ∀ ρ pb ε, PointFacts ρ pb → BandData ρ pb ε →
    ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
      (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
      (∀ p ∈ Icc 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
        V0M p < V1A ρ p)

end

end RevealingRR.N7a
