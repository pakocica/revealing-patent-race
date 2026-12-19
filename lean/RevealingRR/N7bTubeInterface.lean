import RevealingRR.F234Interface
import RevealingRR.MainTheoremF234

/-!
# N7(b) from polynomial tube inequalities: the shared interface

Mathematics: the cone, the source identities, Theorem U, the tube pair for `ρ ≥ 1.46`, and the
**v0-barrier** (§1.2 below).

Goal: replace the five N7(b) hypotheses of `Unconditional.prop_alleq_F234_data'`
(`MainTheoremF234.lean`) — `hN7b_nocand`, `hN7b_strip`, `hN7b_cone`, `hN7b_source` and (not
attempted) `hN7b_rhox` — by finitely many polynomial (rational) inequalities on tubes plus Lean
reductions, keeping three small ODE windows: `ρ ∈ [0.86, 0.92]` around `p*_{BA}`
(stage 1 only), `[1.44, 1.455]` around `ρ_x` (strip boxes of the existing run) and the `ρ_x` window
`hN7b_rhox` itself.

Contents (definitions and `Prop` statements only; no theorem, no `sorry`):
* §0 the replaced hypotheses (types verbatim from `prop_alleq_F234_data'`) and `NoRandStop`;
* §1 new Lean objects: true slopes of `E^{1,B}_A`, `E^{0,B}_A`; the v0-barrier `VConeData`
  (a cone in the `(p, v⁰)` plane whose crossing condition uses values and first slopes only — no
  `a″` — so that it can span `p*_{BA}` once slopes are enclosed there);
* §2 state forms (one line per Lean definition, branch values replaced by a state);
* §3 the cube inequalities the certificate checks;
* §4 tube constructors (chart conventions) and the ρ-pieces;
* §5 the piece statements (each a `Prop`; the pieces prove them);
* §6 the generic headline and the two stage headlines.
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Tube
  RevealingRR.F234 RevealingRR.N7b

noncomputable section

/-! ## 0. The hypotheses being replaced (types verbatim from `prop_alleq_F234_data'`) -/

/-- `hN7b_nocand`: no junction candidate, `D ≠ 0` on `[0, p*_S]`, `ρ ∈ [1.46, ∞)`. -/
def HN7bNocand : Prop :=
  ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0

/-- `hN7b_strip`: the barrier strip (`N7b.StripCert3`) on
`[0.181465, 1.45477] ∪ [1.45480625, 1.46]`. -/
def HN7bStrip : Prop :=
  ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪ Icc (232769 / 160000) (73 / 50),
    N7b.StripCert3 ρ

/-- `hN7b_cone`: the cone certificate (`N7b.ConeCert`) on `[0.1706, 0.1827]`. -/
def HN7bCone : Prop := ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ

/-- `hN7b_rhox`: the `ρ_x` window certificate on `[1.45476, 1.45481]` (kept). -/
def HN7bRhoX : Prop := ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ

/-- The source property at one `ρ` (the body of `hN7b_source`). -/
def SourceAt (ρ : ℝ) : Prop :=
  ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
    0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
    ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1

/-- `hN7b_source` verbatim. -/
def HN7bSource : Prop := ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → SourceAt ρ

/-- **What every orbit certificate delivers** (the conclusion shape of `N7b.no_rand_of_cone`,
`no_rand_of_strip3`, `no_rand_of_noZero`, `RhoXData.no_rand`): no equilibrium path randomizes and
then stops revealing. -/
def NoRandStop (ρ : ℝ) : Prop :=
  ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → Randomizes p G →
    (∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) → False

/-! ## 1. New Lean objects -/

/-! ### 1.1 True slopes of `E^{1,B}_A` and `E^{0,B}_A` (as `N7b.aStar`, `N7b.tslopeA`) -/

/-- The true slope of `E^{1,B}_A` at `p*_{BA}`: the limit of `F^{1,B}/F^p` (`= μ₁/μ₃` by
`N7b.tangent_both`). -/
def bStar (ρ : ℝ) : ℝ := limUnder (𝓝[≠] pStarA ρ) (N7b.slopeB ρ)

/-- The true slope of `E^{0,B}_A` at `p*_{BA}` (`= μ₂/μ₃`). -/
def cStar (ρ : ℝ) : ℝ := limUnder (𝓝[≠] pStarA ρ) (N7b.slope0B ρ)

/-- `F^{1,B}/F^p` off `p*_{BA}`, `bStar` at `p*_{BA}`. -/
def tslopeB (ρ q : ℝ) : ℝ := if q = pStarA ρ then bStar ρ else N7b.slopeB ρ q

/-- `F^{0,B}/F^p` off `p*_{BA}`, `cStar` at `p*_{BA}`. -/
def tslope0B (ρ q : ℝ) : ℝ := if q = pStarA ρ then cStar ρ else N7b.slope0B ρ q

/-- `N7b.e0cND` with the true slopes. -/
def e0cNDT (ρ q : ℝ) : ℝ :=
  E1A ρ q * tslopeA ρ q + ρ * tslopeA ρ q -
    (E1A ρ q * (1 - E1B ρ q) + q * tslopeA ρ q * (1 - E1B ρ q) - q * E1A ρ q * tslopeB ρ q)

/-- `N7b.e0cD` with the true slopes. -/
def e0cDT (ρ q : ℝ) : ℝ :=
  (e0cNDT ρ q * (E1B ρ q - E1A ρ q) - e0cN ρ q * (tslopeB ρ q - tslopeA ρ q)) /
    (E1B ρ q - E1A ρ q) ^ 2

/-- `N7b.v0sD` with the true slopes: `(v⁰_s)′ = −a′ − (e⁰_c)′`. -/
def v0sDT (ρ q : ℝ) : ℝ := -tslopeA ρ q - e0cDT ρ q

/-! ### 1.2 The v0-barrier (`VCone`)

The region is `{(p, v⁰) : p ∈ [p_v, p̄], v⁰_s(p) ≤ v⁰ ≤ v⁰_s(p) + m (p − p_v)}`, i.e. slack
`0 ≤ s ≤ k(p) m (p − p_v)`. Along a mixing phase `v̇⁰ = −F_v(p, v⁰)` and `ṗ = (1 − p) s`, so
`ψ = v⁰ − v⁰_s(p) − m (p − p_v)` has `ψ̇ = −F_v − ((v⁰_s)′ + m)(1 − p) s`: **values and first
slopes only**. (In the slack chart the same crossing condition contains `k′`, i.e. `a″`; the `k′`
terms cancel because the barrier is a fixed curve in `v⁰`.)
At `q = p_v > 0` the condition reads `Φ(p_v) < 0`; at `p_v = 0` the corner is excluded by
`IsEqPath.notIR` as in `N7b.no_rand_of_cone`. -/

/-- `−v̇⁰` in the mixing phase, true slope: `e⁰²/2 + G_M V^{0,B} − (ρ + G_M + q a) v⁰`. -/
def FvT (ρ q v0 : ℝ) : ℝ :=
  e0M ρ q v0 ^ 2 / 2 + GMT ρ q v0 * V0B ρ q - (ρ + GMT ρ q v0 + q * E1A ρ q) * v0

/-- The barrier's top at belief `q`: `v⁰_s(q) + m (q − p_v)`. -/
def vTop (ρ m pv q : ℝ) : ℝ := v0s ρ q + m * (q - pv)

/-- **The crossing rate on the barrier**: `ψ̇` at `v⁰ = vTop`. -/
def crossVT (ρ m pv q : ℝ) : ℝ :=
  -FvT ρ q (vTop ρ m pv q) - (v0sDT ρ q + m) * ((1 - q) * slackMT ρ q (vTop ρ m pv q))

/-- **The v0-barrier data for one junction `p̄`** (no integration; `p_e = p̄`):
* junction: slack `> 0`, entry `v⁰_S(p̄) − v⁰_s(p̄) < m (p̄ − p_v)` (the path ends inside),
  `G_M(p̄) > 0` (no restart at `p̄`);
* on `[p_v, p̄]`: N4 (`Z > 0`, true slope), the crossing rate `> 0` (at `q > 0`), and `G_M > 0` on
  the region (it is affine in the slack: `G_M = e⁰_c − q a − S (1 + 1/k)`, `S ∈ [0, k m (q − p_v)]`,
  so the two ends `G0`, `GMtop` suffice).
All quantities use the true slopes (`tslopeA`, `tslopeB`), so the same structure serves stage 2,
where the region may contain `p*_{BA}`. -/
structure VConeData (ρ pb pv m : ℝ) : Prop where
  pv_nonneg : 0 ≤ pv
  pv_lt : pv < pb
  m_pos : 0 < m
  slack_pos : 0 < slackMT ρ pb (V0S ρ pb)
  entry : V0S ρ pb - v0s ρ pb < m * (pb - pv)
  GM_junction : 0 < GMT ρ pb (V0S ρ pb)
  N4 : ∀ q ∈ Icc pv pb, 0 < ZqT ρ q
  cross : ∀ q ∈ Icc pv pb, 0 < q → 0 < crossVT ρ m pv q
  G0 : ∀ q ∈ Icc pv pb, 0 < e0c ρ q - q * E1A ρ q
  GMtop : ∀ q ∈ Icc pv pb, 0 < e0c ρ q - q * E1A ρ q - m * (q - pv) * (dsdvT ρ q + 1)

/-- **The v0-barrier certificate at `ρ`** (stage 2: the region may contain `p*_{BA}`). -/
def VConeCert (ρ : ℝ) : Prop :=
  D ρ (pStarS ρ) ≠ 0 ∧
    ∀ pb ∈ Ico 0 (pStarS ρ), D ρ pb = 0 → ∃ pv m : ℝ, VConeData ρ pb pv m

/-- **Stage 1**: the same with the region off `p*_{BA}` (so the true slopes are Lean's `F/F^p`). -/
def VConeCertReg (ρ : ℝ) : Prop :=
  D ρ (pStarS ρ) ≠ 0 ∧
    ∀ pb ∈ Ico 0 (pStarS ρ), D ρ pb = 0 →
      ∃ pv m : ℝ, VConeData ρ pb pv m ∧ pStarA ρ ∉ Icc pv pb

/-! ## 2. State forms (one line per Lean definition; branch values replaced by a state)

`F234Interface` §2 already has `slopeAS`, `slopeBS`, `slope0BS`, `slope2AS`, `ZqS`, `dsdvS`,
`e0cNS`, `e0cS`, `v0sS`, `ZqDS`, `dsdvDS`, `e0cNDS`, `e0cDS`, `v0sDS`, `VBarS`, `GMS`, `slackMS`,
`dPhiS`, `MS`. -/

/-- `N7b.Hc` in state form (contains `a″` through `dsdvDS`; used only by the `ConeCert` piece on the
lower branch, `q ≤ 1/8`). -/
def HcS (ρ q a b c S : ℝ) : ℝ :=
  2 * e0cS ρ q a b + ρ - S / dsdvS ρ q a b c / 2 +
    (1 + dsdvS ρ q a b c) * ((1 - b - c) - v0sS ρ q a b - S / dsdvS ρ q a b c) +
    (1 - q) * (dsdvDS ρ q a b c / dsdvS ρ q a b c * S - dsdvS ρ q a b c * v0sDS ρ q a b c)

/-- **The mean-value form of `N7b.Wc`** (two beliefs `q`, `ξ`, two states `y`, `y′`):
`−k(q) Φ′(ξ) + m (H(q, m q) − m (1 − q))`. By the mean value theorem on `Φ` (F234 piece D2,
`DPhiDerivStatement`), `Wc ρ m q` equals this at some `ξ ∈ (0, q)` on the branch. The literal `Wc`
is **not** a cube statement: its difference quotient `(Φ(q) − Φ(0))/q` has uncorrelated tube
errors `2Lθ/q` (float: `Wc ≥ −1.1` on the `10⁻⁶` cube). -/
def WcMVTS (ρ m q ξ : ℝ) (y y' : Fin 3 → ℝ) : ℝ :=
  -(dsdvS ρ q (y 0) (y 1) (y 2) * dPhiS ρ ξ (y' 0) (y' 1) (y' 2)) +
    m * (HcS ρ q (y 0) (y 1) (y 2) (m * q) - m * (1 - q))

/-- `N7b.ZqG` in state form (generic slope `a1`). -/
def ZqGS (q a b a1 : ℝ) : ℝ := (1 - q) * a1 - (b - a)
/-- `N7b.dsdvG`. -/
def dsdvGS (q a b a1 : ℝ) : ℝ := (b - a) / ZqGS q a b a1
/-- `N7b.e0cNDG`. -/
def e0cNDGS (ρ q a b a1 b1 : ℝ) : ℝ :=
  a * a1 + ρ * a1 - (a * (1 - b) + q * a1 * (1 - b) - q * a * b1)
/-- `N7b.e0cDG`. -/
def e0cDGS (ρ q a b a1 b1 : ℝ) : ℝ :=
  (e0cNDGS ρ q a b a1 b1 * (b - a) - e0cNS ρ q a b * (b1 - a1)) / (b - a) ^ 2
/-- `N7b.v0sDG`. -/
def v0sDGS (ρ q a b a1 b1 : ℝ) : ℝ := -a1 - e0cDGS ρ q a b a1 b1
/-- `N7b.trJG`. -/
def trJGS (ρ q a b c a1 b1 : ℝ) : ℝ :=
  2 * e0cS ρ q a b + ρ + (1 + dsdvGS q a b a1) * ((1 - b - c) - v0sS ρ q a b) -
    (1 - q) * dsdvGS q a b a1 * v0sDGS ρ q a b a1 b1
/-- `N7b.PhiDG`. -/
def PhiDGS (ρ q a b c a1 b1 c1 : ℝ) : ℝ :=
  e0cS ρ q a b * e0cDGS ρ q a b a1 b1 +
    (e0cDGS ρ q a b a1 b1 - a - q * a1) * (1 - b - c) -
    (e0cS ρ q a b - q * a) * (b1 + c1) - e0cDGS ρ q a b a1 b1 * (1 - a - e0cS ρ q a b) +
    (ρ + e0cS ρ q a b) * (a1 + e0cDGS ρ q a b a1 b1)
/-- `N7b.detJG`. -/
def detJGS (ρ q a b c a1 b1 c1 : ℝ) : ℝ := (1 - q) * dsdvGS q a b a1 * PhiDGS ρ q a b c a1 b1 c1

/-- **`crossVT` in state form with generic slopes `a₁, b₁`** (closed form: slack `S = k β`,
`G_M = e⁰_c − q a − S(1 + 1/k)`, `β = m (q − p_v)`, `k = dsdvGS`, `(v⁰_s)′ = v0sDGS`). Stage 1
evaluates it at `a₁ = slopeAS`, `b₁ = slopeBS` (`crossVS`); stage 2 at the slope coordinates of the
C¹ tube. -/
def crossVGS (ρ m pv q a b c a1 b1 : ℝ) : ℝ :=
  -(((1 - a) - (v0sS ρ q a b + m * (q - pv))) ^ 2 / 2 +
      (e0cS ρ q a b - q * a - (m * (q - pv)) * (dsdvGS q a b a1 + 1)) * (1 - b - c) -
      (ρ + (e0cS ρ q a b - q * a - (m * (q - pv)) * (dsdvGS q a b a1 + 1)) + q * a) *
        (v0sS ρ q a b + m * (q - pv))) -
    (v0sDGS ρ q a b a1 b1 + m) * ((1 - q) * (dsdvGS q a b a1 * (m * (q - pv))))

/-- Stage 1: `crossVGS` at the slopes `F/F^p` of the state. -/
def crossVS (ρ m pv q a b c : ℝ) : ℝ :=
  crossVGS ρ m pv q a b c (slopeAS ρ q a b c) (slopeBS ρ q a b c)

/-- **`N7b.SourceCertG` in state form** with generic slopes (expected `Iff.rfl` after unfolding at
`(a, b, c) = stA ρ q`). -/
def SourceCertGS (ρ q a b c a1 b1 c1 : ℝ) : Prop :=
  0 < ZqGS q a b a1 ∧ 0 < trJGS ρ q a b c a1 b1 ∧ 0 < detJGS ρ q a b c a1 b1 c1

/-! ## 3. The cube inequalities (polynomial or rational; every denominator enclosed away
from `0`) -/

/-- **Where the zeros of `D` can be** (`D = E1S − E1A`): `D > 0` on `[0, lo)`, `D < 0` on
`(hi, phi]` on the product cube (`phi` = the S tube's `p_max`, `≥ p*_S`). The certificate checks
the centre polynomials on all of `[0, phi]`; Lean uses them only at `p ≤ p*_S`. -/
def SepIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA lo hi phi : ℝ → ℝ) :
    Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc 0 (phi ρ),
    (p < lo ρ → θS ρ + θA ρ < cS.Z p ρ 0 - cA.Z p ρ 0) ∧
      (hi ρ < p → cS.Z p ρ 0 - cA.Z p ρ 0 + θS ρ + θA ρ < 0)

/-- **No junction candidate** (`hN7b_nocand`): `D > 0` on `{p ≤ p*_S}`, written with the closed
form `p ≤ p*_S ⟺ ρ ≤ ρ_S(p)` (`RhoSqStatement`) so that the certificate never needs the upper
symmetric branch. -/
def DPosIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc 0 (phi ρ), (p = 0 ∨ ρ ≤ rhoSq p) →
    θS ρ + θA ρ < cS.Z p ρ 0 - cA.Z p ρ 0

/-- **The junction fields of the v0-barrier**, on the candidate cells `[lo, hi]`, with the junction
equation `E1A(p̄) = E1S(p̄)` imposed (`x 0 = y 0`). `v⁰_S = 1 − x 0 − x 1`. -/
def VJuncIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA lo hi pv m : ℝ → ℝ) :
    Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
    let x := cS.Z p ρ + δS
    let y := cA.Z p ρ + δA
    x 0 = y 0 →
      0 < slackMS ρ p (y 0) (y 1) (y 2) (1 - x 0 - x 1) ∧
        (1 - x 0 - x 1) - v0sS ρ p (y 0) (y 1) < m ρ * (p - pv ρ) ∧
        0 < GMS ρ p (y 0) (y 1) (y 2) (1 - x 0 - x 1)

/-- **The region fields of the v0-barrier** on `[p_v, hi]` (stage 1, slopes `F/F^p` at the state):
`F^p` has the sign `sg` (`+1` below `p*_{BA}`, `−1` above; so the region avoids `p*_{BA}`),
`b > a`, N4, the crossing rate, and `G_M` at both ends of the slack range. -/
def VRegionIneq (K : Set ℝ) (cA : TubeCenter 3) (θA pv m hi sg : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ q ∈ Icc (pv ρ) (hi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z q ρ + δ
    0 < sg ρ * (y 2 - q * y 1) ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ q (y 0) (y 1) (y 2) ∧
      (0 < q → 0 < crossVS ρ (m ρ) (pv ρ) q (y 0) (y 1) (y 2)) ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 -
        m ρ * (q - pv ρ) * (dsdvS ρ q (y 0) (y 1) (y 2) + 1)

/-- **The junction fields of `N7b.ConeData` with `p₁ = p̄`** (s-chart entry `s_J < m p̄`). -/
def CJuncIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA lo hi m : ℝ → ℝ) :
    Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
    let x := cS.Z p ρ + δS
    let y := cA.Z p ρ + δA
    x 0 = y 0 →
      0 < slackMS ρ p (y 0) (y 1) (y 2) (1 - x 0 - x 1) ∧
        slackMS ρ p (y 0) (y 1) (y 2) (1 - x 0 - x 1) < m ρ * p ∧
        0 < GMS ρ p (y 0) (y 1) (y 2) (1 - x 0 - x 1)

/-- **The one-point region fields of `N7b.ConeData` with `p₁ = p̄`** on `[0, hi]` (lower branch):
`c − q b > 0`, `b > a`, N4 (`M > 0`), `G_M > 0` at both ends of `S ∈ [0, m q]`. -/
def CRegionIneq (K : Set ℝ) (cA : TubeCenter 3) (θA m hi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ q ∈ Icc 0 (hi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z q ρ + δ
    0 < y 2 - q * y 1 ∧ 0 < y 1 - y 0 ∧ 0 < MS ρ q y ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 - m ρ * q * (1 + 1 / dsdvS ρ q (y 0) (y 1) (y 2))

/-- **The two-point field replacing `ConeData.cone`** (`Wc > 0`) on `0 < ξ ≤ q ≤ hi`. -/
def CMVTIneq (K : Set ℝ) (cA : TubeCenter 3) (θA m hi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ q ∈ Ioc 0 (hi ρ), ∀ ξ ∈ Icc 0 q, ∀ δ δ' : Fin 3 → ℝ,
    (∀ i, |δ i| ≤ θA ρ) → (∀ i, |δ' i| ≤ θA ρ) →
    0 < WcMVTS ρ (m ρ) q ξ (cA.Z q ρ + δ) (cA.Z ξ ρ + δ')

/-- **The source decision** on `[lo, hi]` (stage 1, slopes `F/F^p` at the state): at every cube
point, `Φ ≠ 0`, or `G_crit ≤ 0`, or (`F^p ≠ 0`, `b > a` and the three source inequalities). On the
true branch the third case also forces `P ≠ p*_{BA}`, so `TrueSlopes` is the `F/F^p` case. -/
def SourceDecIneq (K : Set ℝ) (cA : TubeCenter 3) (θA lo hi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p ≠ 0 ∨
      NumericalReductions.Gcrit ρ (y 0) (y 1) p ≤ 0 ∨
      (y 2 - p * y 1 ≠ 0 ∧ 0 < y 1 - y 0 ∧
        SourceCertGS ρ p (y 0) (y 1) (y 2) (slopeAS ρ p (y 0) (y 1) (y 2))
          (slopeBS ρ p (y 0) (y 1) (y 2)) (slope0BS ρ p (y 0) (y 1) (y 2)))

/-! ## 4. Tube constructors and the ρ-pieces -/

/-- **Plain-box centre** (as `F234.centerT5`): `u = 2p/p_max − 1`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`.
Used for the whole-manifold source tubes `T6w` (`p_max = 19/20`). -/
def centerPlain {m : ℕ} (rows : Fin m → List (List ℚ)) (pmax ρa ρb : ℝ) : TubeCenter m :=
  TubeCenter.ofPoly2 rows (fun _ => 2 / pmax) (fun _ => -1) (fun ρ => 2 * (ρ - ρa) / (ρb - ρa) - 1)

/-- **Chart centre** (as design (a), `TubeData.lean`): `s = 1/(1 + ρ)`, `u = 2p(1 + ρ)/q_max − 1`,
`v = (2s − s_a − s_b)/(s_b − s_a)`. Used for `T6` (orbit tubes on `ρ ∈ [0.17, 1.46]`) and `T7`
(`ρ ≥ 1.455`, `s_a = 0`). -/
def centerChart {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb : ℝ) : TubeCenter m :=
  TubeCenter.ofPoly2 rows (fun ρ => 2 * (1 + ρ) / qmax) (fun _ => -1)
    (fun ρ => (2 * sChart ρ - sa - sb) / (sb - sa))

/-- **Fixed-p centre**: `u = 2p/(19/20) − 1`,
`v = 2s/s_B − 1`, whole manifold `p ∈ [0, 19/20]` for `s ∈ (0, s_B]`. Used for `T8` (source,
`ρ ≥ 1/s_B − 1`). -/
def centerFixedP {m : ℕ} (rows : Fin m → List (List ℚ)) (sB : ℝ) : TubeCenter m :=
  TubeCenter.ofPoly2 rows (fun _ => 2 / (19 / 20)) (fun _ => -1) (fun ρ => 2 * sChart ρ / sB - 1)

/-- **`hN7b_cone` on a ρ-piece**: `N7b.ConeData` with `p₁ = p̄`, `V0M = const V⁰_S(p̄)`. -/
structure ConePiece (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (m lo hi : ℝ → ℝ) : Prop where
  validS : TS.Valid symS
  validA : TA.Valid symA
  subS : K ⊆ TS.J
  subA : K ⊆ TA.J
  pmax_le : ∀ ρ ∈ K, TS.pmax ρ ≤ TA.pmax ρ
  rho_le : ∀ ρ ∈ K, ρ ≤ 2
  lo_pos : ∀ ρ ∈ K, 0 < lo ρ
  hi_lt : ∀ ρ ∈ K, hi ρ < 1 / 8
  m_pos : ∀ ρ ∈ K, 0 < m ρ
  sep : SepIneq K TS.c TA.c TS.θ' TA.θ' lo hi TS.pmax
  junc : CJuncIneq K TS.c TA.c TS.θ' TA.θ' lo hi m
  region : CRegionIneq K TA.c TA.θ' m hi
  mvt : CMVTIneq K TA.c TA.θ' m hi
  sigma : SigmaZeroIneq K TA.c TA.θ'

/-- **The v0-barrier on a ρ-piece** (stage 1): `p_v`, `m`, `sg` are explicit functions of `ρ`
(piecewise constant or affine). `hi_lt` puts `p*_S` above every candidate, so
`D(p*_S) < 0`. -/
structure VConePiece (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (pv m lo hi sg : ℝ → ℝ) : Prop where
  validS : TS.Valid symS
  validA : TA.Valid symA
  subS : K ⊆ TS.J
  subA : K ⊆ TA.J
  pmax_le : ∀ ρ ∈ K, TS.pmax ρ ≤ TA.pmax ρ
  pv_nonneg : ∀ ρ ∈ K, 0 ≤ pv ρ
  pv_lt : ∀ ρ ∈ K, pv ρ < lo ρ
  lo_le : ∀ ρ ∈ K, lo ρ ≤ hi ρ
  hi_lt : ∀ ρ ∈ K, hi ρ < 1 ∧ ρ < rhoSq (hi ρ)
  m_pos : ∀ ρ ∈ K, 0 < m ρ
  sep : SepIneq K TS.c TA.c TS.θ' TA.θ' lo hi TS.pmax
  junc : VJuncIneq K TS.c TA.c TS.θ' TA.θ' lo hi pv m
  region : VRegionIneq K TA.c TA.θ' pv m hi sg

/-- **No junction candidate on a ρ-piece** (`hN7b_nocand`, and `hN7b_strip` above `ρ_x`). -/
structure NoCandPiece (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) : Prop where
  validS : TS.Valid symS
  validA : TA.Valid symA
  subS : K ⊆ TS.J
  subA : K ⊆ TA.J
  pmax_le : ∀ ρ ∈ K, TS.pmax ρ ≤ TA.pmax ρ
  dpos : DPosIneq K TS.c TA.c TS.θ' TA.θ' TS.pmax

/-- **The source property on a ρ-piece** (whole manifold, `p ∈ [0, 19/20]`). -/
structure SourcePiece (K : Set ℝ) (TA : CTube 3) : Prop where
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  pmax_ge : ∀ ρ ∈ K, 19 / 20 ≤ TA.pmax ρ ∧ TA.pmax ρ < 1
  dec : SourceDecIneq K TA.c TA.θ' (fun _ => 0) (fun _ => 19 / 20)

/-- **The stage-1 tube certificate**: every `ρ` of each target range lies in a certified piece.
Ranges: cone `[0.1706, 0.1827]`; v0-barrier `[0.1815, 0.86] ∪ [0.92, 1.44]`;
no candidate `[1.455, ∞)`; source `[0.1706, 0.895] ∪ [0.91, ∞)`. -/
structure N7bTubeCert : Prop where
  cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ∃ m lo hi : ℝ → ℝ, ρ ∈ K ∧ ConePiece K TS TA m lo hi
  vcone : ∀ ρ ∈ Icc (363 / 2000 : ℝ) (43 / 50) ∪ Icc (23 / 25) (36 / 25), ∃ K : Set ℝ,
    ∃ TS : CTube 2, ∃ TA : CTube 3, ∃ pv m lo hi sg : ℝ → ℝ,
      ρ ∈ K ∧ VConePiece K TS TA pv m lo hi sg
  nocand : ∀ ρ ∈ Ici (291 / 200 : ℝ), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ρ ∈ K ∧ NoCandPiece K TS TA
  source : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (179 / 200) ∪ Ici (91 / 100), ∃ K : Set ℝ, ∃ TA : CTube 3,
    ρ ∈ K ∧ SourcePiece K TA

/-! ## 5. Statements of the pieces -/

/-- **R (the closed form in `q`, monotone)**: for `ρ > 0`, `q ∈ (0, 1)`: `q < p*_S ⟺ ρ < ρ_S(q)`
(`TubeMain.critS_q` gives `ρ = ρ_S(p*_S)`; `ρ_S` is strictly decreasing on `(0, 1/√3]` and `≤ 0` on
`[1/√3, 1)`). -/
def RhoSqStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ q ∈ Ioo (0 : ℝ) 1, (q < pStarS ρ ↔ ρ < rhoSq q)

/-- **C (cone piece)**: a cone piece gives `N7b.ConeCert` verbatim (piece A of F2–F4 for both
states; `SepIneq` with `hi < 1/8 < p*_{BA}` (Lemma P) gives `D < 0` on `[p*_{BA}, p*_S]` and
`p̄ ∈ [lo, hi]`; `V0M := fun _ => V⁰_S(p̄)`, `deriv` on `Icc p̄ p̄` free; `cone` from `CMVTIneq` by
the mean value theorem and F234 D2). -/
def ConePieceStatement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (m lo hi : ℝ → ℝ), ConePiece K TS TA m lo hi →
    ∀ ρ ∈ K, 0 < ρ → N7b.ConeCert ρ

/-- **V1 (v0-barrier piece, stage 1)**: a v0-barrier piece gives `VConeCertReg` (piece A; the sign
field excludes `p*_{BA}` from `[p_v, hi]`; `crossVT = crossVS` at the state off `p*_{BA}`
(`GMT_eq_cone`, `slackM_eq`); `ρ < ρ_S(hi)` and `RhoSqStatement` give `hi < p*_S`). -/
def VConePieceStatement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (pv m lo hi sg : ℝ → ℝ),
    VConePiece K TS TA pv m lo hi sg → ∀ ρ ∈ K, 0 < ρ → VConeCertReg ρ

/-- **V2 (the v0-barrier excludes randomizing paths, stage 1)**: the argument of
`N7b.no_rand_of_cone` with `ψ = v⁰ − v⁰_s(p) − m (p − p_v)` (`v⁰` from `IsEqPath.v0_deriv`,
`v⁰_s ∘ p` by `hasDeriv_v0s` off `p*_{BA}`), the degenerate curve `p_e = p̄` handled as in
`no_rand_of_strip3`, and the vertex `p = p_v > 0` excluded by `crossVT(p_v) = −Φ(p_v) > 0`. -/
def NoRandVConeRegStatement : Prop := ∀ ρ : ℝ, 0 < ρ → VConeCertReg ρ → NoRandStop ρ

/-- **V2′ (stage 2)**: the same through `p*_{BA}` (true derivatives of `E1B`, `E0B` at `p*_{BA}`
from `N7b.tangent_both`, as `N7b.hasDerivAt_E1A_true`; path lemmas `G_eq_GMT`, `restartT`). -/
def NoRandVConeStatement : Prop := ∀ ρ : ℝ, 0 < ρ → VConeCert ρ → NoRandStop ρ

/-- **N (no-candidate piece)**: piece A for both states (the A state on both branches up to
`p*_S ≤ p_max`), `RhoSqStatement`. -/
def NoCandPieceStatement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (TA : CTube 3), NoCandPiece K TS TA →
    ∀ ρ ∈ K, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p

/-- **S (source piece)**: piece A (both branches up to `19/20`); at a zero `P` of `Φ` with
`G_crit(P) > 0` the third case holds, so `F^p ≠ 0`, `P ≠ p*_{BA}`, `TrueSlopes` is `F/F^p`, and
`SourceCertG` is `SourceCertGS` at the state (`Iff.rfl`). -/
def SourcePieceStatement : Prop :=
  ∀ (K : Set ℝ) (TA : CTube 3), SourcePiece K TA → ∀ ρ ∈ K, 0 < ρ → SourceAt ρ

/-! ## 6. The headlines -/

set_option linter.unusedVariables false in
/-- **H (the generic headline)**: Proposition 8 `nprop:alleq` from the three
data certificates, the two root boxes, and N7(b) in its weakest form:
* `hnorand`: `NoRandStop ρ` for every `ρ` with `Δ_I ≤ 0` and `D(p*_S) ≠ 0`;
* `hx0`: `N7b.RhoXCert ρ` whenever `Δ_I ≤ 0` and `D(p*_S) = 0`;
* `hsrc`: `hN7b_source`.
Proof: the body of `MainTheorem.prop_alleq_SM'_N4z` (derive `hN7b` of `prop_alleq_SM_N4z`:
`hsteady` from `hsrc` via `N7b.no_steady`, `no_steady_cross`; `D(p*_S) = 0` by
`RhoXData.no_rand_x0`;
otherwise `N7b.stops_of_noSteady` and `hnorand`), composed with the discharges of
`Unconditional.prop_alleq_tube_N4u` and `prop_alleq_F234'` (`hSM := oneDimStableManifoldStatement`,
`hN1`, `hN3` from `hth`, `hex`; N7(a) by `N7a.n7a_of_certs_N4z`; F2–F4 by `F234.dataToCert`). -/
def GenHeadline : Prop :=
  ∀ (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hnorand : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) ≠ 0 → NoRandStop ρ)
    (hx0 : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → D ρ (pStarS ρ) = 0 → N7b.RhoXCert ρ)
    (hsrc : HN7bSource), Prop12Conclusion

set_option linter.unusedVariables false in
/-- **Stage-1 headline** (`Unconditional.prop_alleq_N7bTube`): `prop_alleq_F234_data'` with
`hN7b_nocand`, `hN7b_cone` and most of `hN7b_strip`, `hN7b_source` replaced by `hT : N7bTubeCert`.
What stays ODE (sub-ranges of the existing certified runs, so this is a strict strengthening):
* `hN7b_stripW`: `N7b.StripCert3` on the `p*_{BA}` window `[0.86, 0.92]` and the `ρ_x` flanks
  `[1.44, 1.45477] ∪ [1.45480625, 1.455]`;
* `hN7b_rhox` verbatim;
* `hN7b_sourceW`: the source property on `[0.895, 0.91]` (`ρ̂ = 0.90292`).
Proof: `GenHeadline` with `hnorand` by the case split cone / v0-barrier / strip window / no
candidate / ρ_x (`N7b.no_rand_of_cone` with `ΔI ≤ 0`, `NoRandVConeRegStatement`,
`N7b.no_rand_of_strip3`, `N7b.no_rand_of_noZero`, `RhoXData.no_rand`), the cover from
`(hth.hN3_signs hex).1` (`Δ_I > 0` on `(0, 0.1706]`), and `hsrc` from `SourcePieceStatement` and
`hN7b_sourceW`. -/
def Stage1Headline : Prop :=
  ∀ (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hT : N7bTubeCert)
    (hN7b_stripW : ∀ ρ ∈ Icc (43 / 50 : ℝ) (23 / 25) ∪ Icc (36 / 25) (145477 / 100000) ∪
      Icc (232769 / 160000) (291 / 200), N7b.StripCert3 ρ)
    (hN7b_rhox : HN7bRhoX)
    (hN7b_sourceW : ∀ ρ ∈ Icc (179 / 200 : ℝ) (91 / 100), ΔI ρ ≤ 0 → SourceAt ρ),
    Prop12Conclusion

/-! ## 7. Stage 2: the C¹ (slope) tube; no window at `p*_{BA}`

The windows of stage 1 exist only because a C⁰ tube cannot enclose the slopes `F/F^p` near
`p*_{BA}` (`0/0`). The v0-barrier and the source property need **first slopes only**, so a tube for
`(a, b, c, a′, b′, c′)` removes them. In Lean this is the generic `TubeLemmaStatement` (`m = 6`) for
the extended system `ė = F_A`, `Ṡ = slopeField`, `ṗ = F^p`; the slope coordinates converge to the
stable-eigenvector ratios by `N7b.tangent_both` (already proved), which is the only stable-manifold
input. (A tube for `a″` would need a second-order tangency that Lean does not have; nothing below
uses `a″`.) Float check (C¹ cube `θ = 10⁻⁶`, `θ₁ = 10⁻⁵`: PASS on all of
`[0.862, 0.92]`, including `ρ_BA` and `ρ̂`). -/

/-- The branch state with its true slopes `(a, b, c, a′, b′, c′)`. -/
def stA6 (ρ p : ℝ) : Fin 6 → ℝ :=
  ![E1A ρ p, E1B ρ p, E0B ρ p, tslopeA ρ p, tslopeB ρ p, tslope0B ρ p]

/-- **The slope field of the extended system**: for `S = F/F^p` along a
solution, `Ṡ = D_eF·S + ∂_pF − S (D_eF^p·S + ∂_pF^p)`; components for `(a′, b′, c′)`. The first
bracket of component 0 is `F234.dF1AS`, the common factor is `F234.dFpS` (written without
division). -/
def slopeField (ρ p a b c a1 b1 c1 : ℝ) : Fin 3 → ℝ :=
  ![a * a1 + (ρ + p * b) * a1 - (b + p * b1) * (1 - a) -
      a1 * (-(c - p * b) + (1 - p) * (c1 - (b + p * b1))),
    -(1 - b) * a1 + (b + ρ + a) * b1 - b1 * (-(c - p * b) + (1 - p) * (c1 - (b + p * b1))),
    c * a1 - b * b1 + (c + ρ + a) * c1 - c1 * (-(c - p * b) + (1 - p) * (c1 - (b + p * b1)))]

/-- **E1, the conclusion of the C¹ tube lemma** for one tube (`c : TubeCenter 6`, radius `θ′`):
every branch point with its true slopes lies in the closed cube (closed because at `p*_{BA}` the
slopes are limits). Piece E1 proves it from `TubeIneqs symAE …` (the extended `TubeSystem 6`:
`Fe = (F_A, slopeField)`, `J` = symmetric part of `D_{(e,S)} h`, `crit` = `Asymmetric.IsCrit`
and the stable eigenvector equation). -/
def C1PriorStatement (J : Set ℝ) (c : TubeCenter 6) (pmax θ' : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, 0 < ρ → ∀ p ∈ Icc 0 (pmax ρ), p < 1 → ∀ i, |stA6 ρ p i - c.Z p ρ i| ≤ θ' ρ

/-- `MainTheorem.GM` in state form with a generic slope `a₁` (`V̄ = (1 − a) − (1 − q) a₁`). -/
def GMGS (ρ q a b a1 v0 : ℝ) : ℝ :=
  thetaMix 1 ρ q ((1 - a) - v0) a (1 - a) ((1 - a) - (1 - q) * a1) (1 - b)

/-- `MainTheorem.slackM` in state form with a generic slope. -/
def slackMGS (ρ q a b a1 v0 : ℝ) : ℝ := ((1 - a) - v0) - q * a - GMGS ρ q a b a1 v0

/-- The state part `(a, b, c)` of a C¹ tube centre. -/
def state3 (c : TubeCenter 6) : TubeCenter 3 :=
  ⟨fun p ρ i => c.Z p ρ (Fin.castLE (by norm_num) i),
    fun p ρ i => c.Zp p ρ (Fin.castLE (by norm_num) i)⟩

/-- Stage-2 region fields (6-cube, slopes from the tube; no sign condition on `F^p`). -/
def VRegionIneq1 (K : Set ℝ) (c : TubeCenter 6) (θ pv m hi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ q ∈ Icc (pv ρ) (hi ρ), ∀ δ : Fin 6 → ℝ, (∀ i, |δ i| ≤ θ ρ) →
    let y := c.Z q ρ + δ
    0 < y 1 - y 0 ∧ 0 < ZqGS q (y 0) (y 1) (y 3) ∧
      (0 < q → 0 < crossVGS ρ (m ρ) (pv ρ) q (y 0) (y 1) (y 2) (y 3) (y 4)) ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
      0 < e0cS ρ q (y 0) (y 1) - q * y 0 - m ρ * (q - pv ρ) * (dsdvGS q (y 0) (y 1) (y 3) + 1)

/-- Stage-2 junction fields (S 2-cube, A 6-cube, `E1A = E1S` imposed). -/
def VJuncIneq1 (K : Set ℝ) (cS : TubeCenter 2) (c : TubeCenter 6) (θS θ lo hi pv m : ℝ → ℝ) :
    Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ (δS : Fin 2 → ℝ) (δ : Fin 6 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δ i| ≤ θ ρ) →
    let x := cS.Z p ρ + δS
    let y := c.Z p ρ + δ
    x 0 = y 0 →
      0 < slackMGS ρ p (y 0) (y 1) (y 3) (1 - x 0 - x 1) ∧
        (1 - x 0 - x 1) - v0sS ρ p (y 0) (y 1) < m ρ * (p - pv ρ) ∧
        0 < GMGS ρ p (y 0) (y 1) (y 3) (1 - x 0 - x 1)

/-- Stage-2 source decision (6-cube): `Φ ≠ 0`, or `G_crit ≤ 0`, or `b > a` and the source
inequalities at the tube's slopes (covers `P = p*_{BA}`, where `TrueSlopes` is the eigenvector
case: those slopes are `stA6` coordinates, hence in the cube). -/
def SourceDecIneq1 (K : Set ℝ) (c : TubeCenter 6) (θ : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (19 / 20), ∀ δ : Fin 6 → ℝ, (∀ i, |δ i| ≤ θ ρ) →
    let y := c.Z p ρ + δ
    NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p ≠ 0 ∨
      NumericalReductions.Gcrit ρ (y 0) (y 1) p ≤ 0 ∨
      (0 < y 1 - y 0 ∧ SourceCertGS ρ p (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))

/-- **The v0-barrier on a ρ-piece, stage 2** (the region may contain `p*_{BA}`). -/
structure VConePiece1 (K : Set ℝ) (TS : CTube 2) (c : TubeCenter 6)
    (pmax θ pv m lo hi : ℝ → ℝ) : Prop where
  validS : TS.Valid symS
  valid1 : C1PriorStatement K c pmax θ
  subS : K ⊆ TS.J
  pmax_le : ∀ ρ ∈ K, TS.pmax ρ ≤ pmax ρ
  pv_nonneg : ∀ ρ ∈ K, 0 ≤ pv ρ
  pv_lt : ∀ ρ ∈ K, pv ρ < lo ρ
  lo_le : ∀ ρ ∈ K, lo ρ ≤ hi ρ
  hi_lt : ∀ ρ ∈ K, hi ρ < 1 ∧ ρ < rhoSq (hi ρ)
  m_pos : ∀ ρ ∈ K, 0 < m ρ
  sep : SepIneq K TS.c (state3 c) TS.θ' θ lo hi TS.pmax
  junc : VJuncIneq1 K TS.c c TS.θ' θ lo hi pv m
  region : VRegionIneq1 K c θ pv m hi

/-- **The source property on a ρ-piece, stage 2.** -/
structure SourcePiece1 (K : Set ℝ) (c : TubeCenter 6) (pmax θ : ℝ → ℝ) : Prop where
  valid1 : C1PriorStatement K c pmax θ
  pmax_ge : ∀ ρ ∈ K, 19 / 20 ≤ pmax ρ ∧ pmax ρ < 1
  dec : SourceDecIneq1 K c θ

/-- **V1′**: a stage-2 piece gives `VConeCert` (no regularity condition). -/
def VConePiece1Statement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (c : TubeCenter 6) (pmax θ pv m lo hi : ℝ → ℝ),
    VConePiece1 K TS c pmax θ pv m lo hi → ∀ ρ ∈ K, 0 < ρ → VConeCert ρ

/-- **S′**: a stage-2 source piece gives `SourceAt` (at `P = p*_{BA}` the eigenvector slopes of
`TrueSlopes` equal `tslopeA`, `tslopeB`, `tslope0B` there: `N7b.slopeA_tendsto` and its `b`, `c`
analogues, and the limit is unique). -/
def SourcePiece1Statement : Prop :=
  ∀ (K : Set ℝ) (c : TubeCenter 6) (pmax θ : ℝ → ℝ), SourcePiece1 K c pmax θ →
    ∀ ρ ∈ K, 0 < ρ → SourceAt ρ

/-- **The stage-2 tube certificate**: as `N7bTubeCert`, the v0-barrier on all of `[0.1815, 1.44]`
and the source on all of `[0.1706, ∞)` (stage-2 pieces where the region or the rest point is near
`p*_{BA}`, stage-1 pieces elsewhere). -/
structure N7bTubeCert2 : Prop where
  cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ∃ m lo hi : ℝ → ℝ, ρ ∈ K ∧ ConePiece K TS TA m lo hi
  vcone : ∀ ρ ∈ Icc (363 / 2000 : ℝ) (36 / 25), (∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
      ∃ pv m lo hi sg : ℝ → ℝ, ρ ∈ K ∧ VConePiece K TS TA pv m lo hi sg) ∨
    ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ c : TubeCenter 6, ∃ pmax θ pv m lo hi : ℝ → ℝ,
      ρ ∈ K ∧ VConePiece1 K TS c pmax θ pv m lo hi
  nocand : ∀ ρ ∈ Ici (291 / 200 : ℝ), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ρ ∈ K ∧ NoCandPiece K TS TA
  source : ∀ ρ ∈ Ici (853 / 5000 : ℝ), (∃ K : Set ℝ, ∃ TA : CTube 3, ρ ∈ K ∧ SourcePiece K TA) ∨
    ∃ K : Set ℝ, ∃ c : TubeCenter 6, ∃ pmax θ : ℝ → ℝ, ρ ∈ K ∧ SourcePiece1 K c pmax θ

set_option linter.unusedVariables false in
/-- **Stage-2 headline**: as `Stage1Headline` with `hT2 : N7bTubeCert2` and no `p*_{BA}` window;
what stays ODE is `hN7b_stripX` (the `ρ_x` flanks) and `hN7b_rhox`. Proof: as stage 1,
with `NoRandVConeStatement` and `SourcePiece1Statement` for the stage-2 pieces. -/
def Stage2Headline : Prop :=
  ∀ (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hT2 : N7bTubeCert2)
    (hN7b_stripX : ∀ ρ ∈ Icc (36 / 25 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (291 / 200), N7b.StripCert3 ρ)
    (hN7b_rhox : HN7bRhoX), Prop12Conclusion

end

end RevealingRR.N7bT
