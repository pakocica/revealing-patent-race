import RevealingRR.TubeInterface
import RevealingRR.MainTheoremTube

/-!
# F2–F4 from polynomial tube inequalities: the shared interface

Goal: replace the numerical hypotheses `hN2`, `hN7_J2`, `hN2P` (F2) and `hEta`, `hN5`, `hN5_low`,
`hN5_hi` (F3(b), F4) of `MainTheorem.prop_alleq_SM'''` (`MainTheoremN7a.lean`) by finitely many
polynomial (rational) inequalities on tubes, as `TubeMain.lean` did for exclusivity (level 1); and
`hN4` (F3(a)) by its weakened form `HN4w` (stage 2, §6: the chain
`MainTheorem.prop_alleq_N4z` … `prop_alleq_SM'''_N4u`, `Unconditional.prop_alleq_tube_N4u`).

Contents (definitions and `Prop` statements only; no theorem, no `sorry`):
* §0 the exact types of the hypotheses being replaced (copied from `prop_alleq_SM'''`), and the
  weakened `HN4w`, the merged `HN5merged`;
* §1 the branch states `stS`, `stA` at a belief `p`;
* §2 state forms of the Lean quantities (one line per Lean definition, the branch values replaced by
  a state `(a, b, c)`; slopes are `F_e / F_p` at the state);
* §3 the cube inequalities the certificate checks (in the style of `Tube.IPosIneq`);
* §4 certified tubes, the ρ-pieces, the concrete tubes (`tubeSn`, `tubeSex`, `tubeAex`, `tubeT5`)
  and the data certificate `Data` (the 12 fields of the certificate);
* §5 the statements of pieces A–E (each a `Prop`; the pieces prove them);
* §6 the stage-1 and stage-2 headline statements.
-/

namespace RevealingRR.F234

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Tube

noncomputable section

/-! ## 0. The hypotheses being replaced (types verbatim from `prop_alleq_SM'''`) -/

/-- `hN2` (N2, Lemma F.1 `nlem:crossingPoint`). -/
def HN2 : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
    (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
    ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0

/-- `hN7_J2` (the junction condition (J2)). -/
def HN7J2 : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
    E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p

/-- `hN4` verbatim (N4, strategic substitutes on the lower branch). Not a tube fact near the apex;
stage 1 keeps it, stage 2 replaces it by `HN4w` (through `HN4u`). -/
def HN4 : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ), E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p

/-- **`hN4` weakened to what the proof uses**: the five use
sites (three in `MainTheorem.lean`, two in `N7aPoint.lean`) have `ρ ∈ (ρ_N, ρ_I)` and
`p ≤ p̄ < 1/8` (the last from `N2PCert`). -/
def HN4w : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Icc (0 : ℝ) (1 / 8),
    E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p

/-- **The N4 type of the stage-2 headlines**: the type of `hN4` in
`MainTheorem.prop_alleq_SM'''_N4u` and `Unconditional.prop_alleq_tube_N4u`, with `p < p*_{BA}` kept
as a premise so that both `HN4 → HN4u` and `HN4w → HN4u` (`HN4u_of_HN4w`) are one-liners (no
Lemma P needed in `MainTheorem.lean`). With `N2PCert` it gives what the five use sites need, N4 on
`[0, p̄]` below every zero `p̄` of `D` (`N7a.N4z_of_N4u`), the type of `hN4` in
`MainTheorem.prop_alleq_N4z` and the theorems built on it. -/
def HN4u : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), p ≤ 1 / 8 →
    E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p

/-- `hN5` (N5 on `[0.1113, 0.1707]`). -/
def HN5 : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ → ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p

/-- `hN5_low` (N5 below `0.1113`). -/
def HN5low : Prop :=
  ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p

/-- `hN5_hi` (N5 on `[p*_S, 19/20]`, input of Lemma F.3 (i) `nlem:mixing`). -/
def HN5hi : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p

/-- The merged N5: no `p*_S`, no split at `0.1113`. -/
def HN5merged : Prop :=
  ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), 0 < ΔI ρ → ∀ p ∈ Ioc (0 : ℝ) (19 / 20), 0 < PhiA ρ p

/-- The first conjunct of `hN3` (`Δ_I > 0` on `(0, 0.1706]`); needed to recover `hN5_low` from the
merged statement. -/
def HN3pos : Prop := ∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ

/-! ## 1. The branch states at a belief `p` -/

/-- The symmetric state `(E¹_S(p), E⁰_S(p))` (lower branch for `p < p*_S`, critical point at
`p*_S`). -/
def stS (ρ p : ℝ) : Fin 2 → ℝ := ![E1S ρ p, E0S ρ p]

/-- The asymmetric state `(E^{1,A}_A(p), E^{1,B}_A(p), E^{0,B}_A(p))` (lower branch, critical point,
upper branch of H0). -/
def stA (ρ p : ℝ) : Fin 3 → ℝ := ![E1A ρ p, E1B ρ p, E0B ρ p]

/-! ## 2. State forms (one line per Lean definition; branch values replaced by a state `(a, b, c)`)

Each `…S` below is the Lean definition named in its docstring with `E1A ρ q, E1B ρ q, E0B ρ q`
replaced by `a, b, c`. Piece D proves `N7a.etaP ρ q = etaPS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)`
(expected: `rfl` after unfolding). -/

/-- `MainTheorem.slopeA` = `F^{1,A}/F^p`. -/
def slopeAS (ρ q a b c : ℝ) : ℝ := Asymmetric.F1A ρ a b c q / Asymmetric.Fp ρ a b c q
/-- `N7b.slopeB` = `F^{1,B}/F^p`. -/
def slopeBS (ρ q a b c : ℝ) : ℝ := Asymmetric.F1B ρ a b c q / Asymmetric.Fp ρ a b c q
/-- `N7b.slope0B` = `F^{0,B}/F^p`. -/
def slope0BS (ρ q a b c : ℝ) : ℝ := Asymmetric.F0B ρ a b c q / Asymmetric.Fp ρ a b c q
/-- `N7b.dF1Aq`. -/
def dF1AS (ρ q a b c : ℝ) : ℝ :=
  a * slopeAS ρ q a b c + (ρ + q * b) * slopeAS ρ q a b c - (b + q * slopeBS ρ q a b c) * (1 - a)
/-- `N7b.dFpq`. -/
def dFpS (ρ q a b c : ℝ) : ℝ :=
  -(c - q * b) + (1 - q) * (slope0BS ρ q a b c - (b + q * slopeBS ρ q a b c))
/-- `N7b.slope2A` (`a″`). -/
def slope2AS (ρ q a b c : ℝ) : ℝ :=
  (dF1AS ρ q a b c * Asymmetric.Fp ρ a b c q - Asymmetric.F1A ρ a b c q * dFpS ρ q a b c) /
    Asymmetric.Fp ρ a b c q ^ 2
/-- `N7b.Zq` (the N4 quantity). -/
def ZqS (ρ q a b c : ℝ) : ℝ := (1 - q) * slopeAS ρ q a b c - (b - a)
/-- `N7b.dsdv`. -/
def dsdvS (ρ q a b c : ℝ) : ℝ := (b - a) / ZqS ρ q a b c
/-- `N7b.e0cN`. -/
def e0cNS (ρ q a b : ℝ) : ℝ := a ^ 2 / 2 - ρ * (1 - a) - q * a * (1 - b)
/-- `N7b.e0c`. -/
def e0cS (ρ q a b : ℝ) : ℝ := e0cNS ρ q a b / (b - a)
/-- `N7b.v0s`. -/
def v0sS (ρ q a b : ℝ) : ℝ := (1 - a) - e0cS ρ q a b
/-- `N7b.ZqD`. -/
def ZqDS (ρ q a b c : ℝ) : ℝ :=
  -slopeAS ρ q a b c + (1 - q) * slope2AS ρ q a b c - (slopeBS ρ q a b c - slopeAS ρ q a b c)
/-- `N7b.dsdvD`. -/
def dsdvDS (ρ q a b c : ℝ) : ℝ :=
  ((slopeBS ρ q a b c - slopeAS ρ q a b c) * ZqS ρ q a b c - (b - a) * ZqDS ρ q a b c) /
    ZqS ρ q a b c ^ 2
/-- `N7b.e0cND`. -/
def e0cNDS (ρ q a b c : ℝ) : ℝ :=
  a * slopeAS ρ q a b c + ρ * slopeAS ρ q a b c -
    (a * (1 - b) + q * slopeAS ρ q a b c * (1 - b) - q * a * slopeBS ρ q a b c)
/-- `N7b.e0cD`. -/
def e0cDS (ρ q a b c : ℝ) : ℝ :=
  (e0cNDS ρ q a b c * (b - a) - e0cNS ρ q a b * (slopeBS ρ q a b c - slopeAS ρ q a b c)) /
    (b - a) ^ 2
/-- `N7b.v0sD`. -/
def v0sDS (ρ q a b c : ℝ) : ℝ := -slopeAS ρ q a b c - e0cDS ρ q a b c
/-- `N7a.mG`. -/
def mGS (ρ q a b c : ℝ) : ℝ :=
  v0sS ρ q a b + (1 - a - v0sS ρ q a b - q * a) / (dsdvS ρ q a b c + 1)
/-- `N7a.mGD`. -/
def mGDS (ρ q a b c : ℝ) : ℝ :=
  v0sDS ρ q a b c +
    ((-slopeAS ρ q a b c - v0sDS ρ q a b c - a - q * slopeAS ρ q a b c) * (dsdvS ρ q a b c + 1) -
        (1 - a - v0sS ρ q a b - q * a) * dsdvDS ρ q a b c) / (dsdvS ρ q a b c + 1) ^ 2
/-- `MainTheorem.VBar` (`V1A = 1 − a`). -/
def VBarS (ρ q a b c : ℝ) : ℝ := (1 - a) - (1 - q) * slopeAS ρ q a b c
/-- `MainTheorem.GM` (`e0M = V1A − v⁰`, `V1B = 1 − b`). -/
def GMS (ρ q a b c v0 : ℝ) : ℝ :=
  thetaMix 1 ρ q ((1 - a) - v0) a (1 - a) (VBarS ρ q a b c) (1 - b)
/-- `MainTheorem.slackM`. -/
def slackMS (ρ q a b c v0 : ℝ) : ℝ := ((1 - a) - v0) - q * a - GMS ρ q a b c v0
/-- `MainTheorem.mixRHS` (`V0B = 1 − b − c`). -/
def mixRHSS (ρ q a b c v0 : ℝ) : ℝ :=
  -(((1 - a) - v0) ^ 2 / 2 + GMS ρ q a b c v0 * (1 - b - c) - (ρ + GMS ρ q a b c v0 + q * a) * v0) /
    ((1 - q) * slackMS ρ q a b c v0)
/-- **`N7a.etaP` in state form** (H_g). -/
def etaPS (ρ q a b c : ℝ) : ℝ := mixRHSS ρ q a b c (mGS ρ q a b c) - mGDS ρ q a b c

/-- `σ^{1,A} = F^{1,A}(a, b, ·, q)` as in `NumericalReductions.e0crit`, `Gcrit`. -/
def sigQ (ρ q a b : ℝ) : ℝ := Asymmetric.F1A ρ a b 0 q
/-- Its derivative along a path with slopes `a₁ = a′`, `b₁ = b′`. -/
def sigQD (ρ q a b a1 b1 : ℝ) : ℝ := a * a1 - (b + q * b1) * (1 - a) + (ρ + q * b) * a1
/-- `(σ/(b − a))′`. -/
def kD (ρ q a b a1 b1 : ℝ) : ℝ :=
  (sigQD ρ q a b a1 b1 * (b - a) - sigQ ρ q a b * (b1 - a1)) / (b - a) ^ 2
/-- `Gcrit′ = (1 − a) − q a₁ + (σ/(b − a))′`. -/
def GcritD (ρ q a b a1 b1 : ℝ) : ℝ := (1 - a) - q * a1 + kD ρ q a b a1 b1

/-- **`Φ′` along a path with slopes `(a₁, b₁, c₁)`** (dual numbers on `NumericalReductions.PhiN5`:
`e0crit′ = 1 + kD`, `Gcrit′ = GcritD`). -/
def dPhiDual (ρ q a b c a1 b1 c1 : ℝ) : ℝ :=
  NumericalReductions.e0crit ρ a b q * (1 + kD ρ q a b a1 b1) +
    GcritD ρ q a b a1 b1 * (1 - b - c) + NumericalReductions.Gcrit ρ a b q * (-b1 - c1) -
    (GcritD ρ q a b a1 b1 + a + q * a1) * (1 - a - NumericalReductions.e0crit ρ a b q) -
    (ρ + NumericalReductions.Gcrit ρ a b q + q * a) * (-a1 - (1 + kD ρ q a b a1 b1))

/-- **`Φ′` along the branch, in state form**: `dPhiDual` with the slopes `F/F^p` at the state (on
the branch these are `slopeA`, `N7b.slopeB`, `N7b.slope0B`). -/
def dPhiS (ρ q a b c : ℝ) : ℝ :=
  dPhiDual ρ q a b c (slopeAS ρ q a b c) (slopeBS ρ q a b c) (slope0BS ρ q a b c)

/-- (bD): `F¹_S (c − p b) − F^{1,A} (e⁰ − p e¹)`; given (bP) its sign is that of
`slopeS − slopeA` (`D′ = (1 − p)·(bD)/(F^p_S F^p_A)`). -/
def bDS (ρ p : ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Symmetric.F1 ρ (x 0) (x 1) p * (y 2 - p * y 1) -
    Asymmetric.F1A ρ (y 0) (y 1) (y 2) p * (x 1 - p * x 0)

/-- (bJ): `F¹_S − (b − e¹)(e⁰ − p e¹)`; given (bP), `> 0` iff (J2). -/
def bJS (ρ p : ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Symmetric.F1 ρ (x 0) (x 1) p - (y 1 - x 0) * (x 1 - p * x 0)

/-- `M = F^{1,A} − (b − a)(c − p b)`: `N7b.Zq = (1 − p) M / F^p`; given
`c − p b > 0` and `p < 1`, `M > 0` iff N4 at the state. -/
def MS (ρ p : ℝ) (y : Fin 3 → ℝ) : ℝ :=
  Asymmetric.F1A ρ (y 0) (y 1) (y 2) p - (y 1 - y 0) * (y 2 - p * y 1)

/-! ## 3. The cube inequalities (what the certificate checks; polynomial or rational with every
denominator enclosed away from `0`, so that Lean's `x / 0 = 0` never applies) -/

/-- **(F2-a)** `D < 0` on `[1/8, phi]` from the two tube centres:
`Z_{S,0} − Z_{A,0} + θ_S + θ_A ≤ 0` (polynomial in `(p, ρ)`; `phi = p_max` of the S tube, which is
`≥ p*_S` by its `crit` field). -/
def DNegIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (1 / 8 : ℝ) (phi ρ), cS.Z p ρ 0 - cA.Z p ρ 0 + θS ρ + θA ρ ≤ 0

/-- **(F2-b)** on `[0, 1/8]`, on the product cube `|δ_S,i| ≤ θ_S`, `|δ_A,i| ≤ θ_A`: (bP), (bD),
(bJ). -/
def F2bIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
    let x := cS.Z p ρ + δS
    let y := cA.Z p ρ + δA
    0 < x 1 - p * x 0 ∧ 0 < y 2 - p * y 1 ∧ bDS ρ p x y < 0 ∧ 0 < bJS ρ p x y

/-- **(F3(a), N4)** on `[0, 1/8]`: `c − p b > 0` and `M > 0` on the cube. -/
def N4Ineq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    0 < y 2 - p * y 1 ∧ 0 < MS ρ p y

/-- **(F3(b), H_g)** on `[0, 1/8]`: `etaPS > 0` on the cube (rational; denominators `F^p`, `Zq`,
`b − a`, `dsdv + 1`, `V̄ − V^{1,B}_A`, `(1 − q)·slack` enclosed away from `0`). -/
def EtaIneq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    0 < etaPS ρ p (y 0) (y 1) (y 2)

/-- **(F4, `p = 0`)** `σ^{1,A}(0) = a²/2 − ρ(1 − a) > 0` on the cube at `p = 0` (the input of
`N7a.PhiA_zero_pos`). -/
def SigmaZeroIneq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z 0 ρ + δ
    0 < sigmaI ρ (y 0) (y 1)

/-- **(F4, P1)** `Φ′ > 0` on `[0, 1/8]` on the cube (rational; denominators `F^p`, `b − a`). -/
def DPhiIneq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    0 < dPhiS ρ p (y 0) (y 1) (y 2)

/-- **(F4, P2)** `Φ > 0` on `[lo, hi]` on the cube (rational; denominator `b − a`). Used with
`lo = 1/8`, `hi = 19/20` on the whole-manifold tube T5. -/
def PhiIneq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) (lo hi : ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc lo hi, ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    0 < NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p

/-! ## 4. Certified tubes and the ρ-pieces -/

/-- A tube: box `J`, centre `c`, and the functions of `ρ` of `Tube.TubeIneqs`. -/
structure CTube (m : ℕ) where
  J : Set ℝ
  c : TubeCenter m
  pmax : ℝ → ℝ
  θ₀ : ℝ → ℝ
  μ : ℝ → ℝ
  θ' : ℝ → ℝ
  R : ℝ → ℝ

/-- The tube is certified for the system `S` (`IsDeriv` from `Tube.poly2Deriv` for `ofPoly2`
centres; `TubeIneqs` from `TubeBoxIneqs` + constants + `CritQS`/`CritQA`, as in `TubeMain.lean`). -/
def CTube.Valid {m : ℕ} (S : TubeSystem m) (T : CTube m) : Prop :=
  T.c.IsDeriv ∧ TubeIneqs S T.J T.c T.pmax T.θ₀ T.μ T.θ' T.R

/-- **F2 on a ρ-piece `K`** (one S tube, one A tube). Recommended: `K = Ioc 0 (1/7)` with design (d)
`Sn` and T5; `K = Icc (1/7) (1707/10000)` with design (a) `S` and T5. -/
structure F2Piece (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) : Prop where
  validS : TS.Valid symS
  validA : TA.Valid symA
  subS : K ⊆ TS.J
  subA : K ⊆ TA.J
  pmax_le : ∀ ρ ∈ K, TS.pmax ρ ≤ TA.pmax ρ
  dNeg : DNegIneq K TS.c TA.c TS.θ' TA.θ' TS.pmax
  f2b : F2bIneq K TS.c TA.c TS.θ' TA.θ'

/-- **F3 on a ρ-piece** (one A tube; recommended: design (a) `A` on `Icc 0.1113 0.1707`). -/
structure F3Piece (K : Set ℝ) (TA : CTube 3) : Prop where
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  n4 : N4Ineq K TA.c TA.θ'
  eta : EtaIneq K TA.c TA.θ'

/-- **F4 below `1/8` on a ρ-piece** (recommended: design (a) `A` on `Ioc 0 0.1707`). -/
structure F4LowPiece (K : Set ℝ) (TA : CTube 3) : Prop where
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  sigma : SigmaZeroIneq K TA.c TA.θ'
  dphi : DPhiIneq K TA.c TA.θ'

/-- **F4 on `[1/8, 19/20]` on a ρ-piece** (recommended: T5 on `Ioc 0 0.1707`). -/
structure F4HighPiece (K : Set ℝ) (TA : CTube 3) : Prop where
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  pmax_ge : ∀ ρ ∈ K, 19 / 20 ≤ TA.pmax ρ
  phi : PhiIneq K TA.c TA.θ' (1 / 8) (19 / 20)

/-- **The certificate for F2–F4**: every `ρ` of each target range lies in a certified piece. The
concrete instance (data file + `Certificate` structure, as `TubeMain.Data_exclusive`) lists the
pieces and proves these four covers by interval case splits. -/
structure F234Cert : Prop where
  f2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ρ ∈ K ∧ F2Piece K TS TA
  f3 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TA : CTube 3,
    ρ ∈ K ∧ F3Piece K TA
  f4lo : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TA : CTube 3, ρ ∈ K ∧ F4LowPiece K TA
  f4hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TA : CTube 3, ρ ∈ K ∧ F4HighPiece K TA

/-! ### The concrete tubes (reused, already certified) and the new tube T5 -/

/-- Design (d) `Sn` (`Tube.Data_thresholds`; valid by `Data_thresholds.Certificate.tubeSn`). -/
def tubeSn : CTube 2 :=
  ⟨Ioc 0 (1 / 7), Data_thresholds.centerSn, chartPmax (3 / 5), chartθ₀ (11 / 200000000) 0,
    chartμ (183 / 2500), chartθ' (91 / 100000000) 0, chartR (1 / 100)⟩

/-- Design (a) `S` (`Tube.Data_exclusive`; valid by `Data_exclusive.Certificate.tubeS`). -/
def tubeSex : CTube 2 :=
  ⟨Ici (1 / 7), Data_exclusive.centerS, chartPmax (3 / 5), chartθ₀ (71 / 500000) 4,
    chartμ (19 / 100), chartθ' (9 / 10000) 4, chartR (1 / 100)⟩

/-- Design (a) `A` (`Tube.Data_exclusive`; valid by `Data_exclusive.Certificate.tubeA`). -/
def tubeAex : CTube 3 :=
  ⟨Ioi 0, Data_exclusive.centerA, chartPmax (53 / 100), chartθ₀ (111 / 1000000) 4,
    chartμ (273 / 1000), chartθ' (49 / 100000) 4, chartR (1 / 100)⟩

/-- **The new whole-manifold tube T5**: plain `(p, ρ)` box
`[0, 19/20] × (0, 0.1707]`, `u = 40p/19 − 1`, `v = 20000ρ/1707 − 1`, constant radii; the rows
(3 × 9 × 5 rationals, degree (8, 4)) are the certificate's data. -/
def centerT5 (rows : Fin 3 → List (List ℚ)) : TubeCenter 3 :=
  TubeCenter.ofPoly2 rows (fun _ => 40 / 19) (fun _ => -1) (fun ρ => 20000 * ρ / 1707 - 1)

/-- T5 as a `CTube` (constant `θ₀, μ, θ′, R`). -/
def tubeT5 (rows : Fin 3 → List (List ℚ)) (θ₀ μ θ' R : ℝ) : CTube 3 :=
  ⟨Ioc 0 (1707 / 10000), centerT5 rows, fun _ => 19 / 20, fun _ => θ₀, fun _ => μ, fun _ => θ',
    fun _ => R⟩

/-- **The fields the certificate checks**: the
three T5 tube fields and the nine fact inequalities, on exactly these tubes and ranges. With
`Data_exclusive.Certificate` and `Data_thresholds.Certificate` (already certified) it gives
`F234Cert` (`DataToCertStatement`, piece E). -/
structure Data (rows : Fin 3 → List (List ℚ)) (θ₀ μ θ' R : ℝ) : Prop where
  /-- T5: (H1) residual and (H2′) repulsion on `[0, 19/20] × (0, 0.1707]`. -/
  boxT5 : TubeBoxIneqs symA (Ioc 0 (1707 / 10000)) (centerT5 rows) (fun _ => 19 / 20)
    (fun _ => θ₀) (fun _ => μ) (fun _ => R)
  /-- T5: (H4) constants. -/
  constsT5 : 0 < θ' ∧ θ' ≤ R ∧ 0 ≤ θ₀ ∧ θ₀ < μ * θ'
  /-- T5: closed-form critical point. -/
  critQAT5 : CritQA (Ioc 0 (1707 / 10000)) (centerT5 rows) (fun _ => 19 / 20) (fun _ => R)
  /-- F2 on `(0, 1/7]` (`Sn` × T5). -/
  dNeg1 : DNegIneq (Ioc 0 (1 / 7)) Data_thresholds.centerSn (centerT5 rows)
    (chartθ' (91 / 100000000) 0) (fun _ => θ') (chartPmax (3 / 5))
  f2b1 : F2bIneq (Ioc 0 (1 / 7)) Data_thresholds.centerSn (centerT5 rows)
    (chartθ' (91 / 100000000) 0) (fun _ => θ')
  /-- F2 on `[1/7, 0.1707]` (design (a) `S` × T5). -/
  dNeg2 : DNegIneq (Icc (1 / 7) (1707 / 10000)) Data_exclusive.centerS (centerT5 rows)
    (chartθ' (9 / 10000) 4) (fun _ => θ') (chartPmax (3 / 5))
  f2b2 : F2bIneq (Icc (1 / 7) (1707 / 10000)) Data_exclusive.centerS (centerT5 rows)
    (chartθ' (9 / 10000) 4) (fun _ => θ')
  /-- F3 on `[0.1113, 0.1707]` (design (a) `A`). -/
  n4 : N4Ineq (Icc (1113 / 10000) (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4)
  eta : EtaIneq (Icc (1113 / 10000) (1707 / 10000)) Data_exclusive.centerA
    (chartθ' (49 / 100000) 4)
  /-- F4 below `1/8` on `(0, 0.1707]` (design (a) `A`). -/
  sigma : SigmaZeroIneq (Ioc 0 (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4)
  dphi : DPhiIneq (Ioc 0 (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4)
  /-- F4 on `[1/8, 19/20]`, `(0, 0.1707]` (T5). -/
  phi : PhiIneq (Ioc 0 (1707 / 10000)) (centerT5 rows) (fun _ => θ') (1 / 8) (19 / 20)

/-! ## 5. Statements of the pieces -/

/-! ### Piece A: the branch state at every prior lies in the tube -/

/-- **A1, symmetric** (generalises `Tube.pathS_in_tube` from `p̂ = 0`): for `p̂ < p*_S` Lemma T′
along `solS ρ p̂` (Proposition 2 `prop:uniqeq`, `solS_spec`; `lem_SalltoSS`, `p` increasing); at `p̂ = p*_S`
`CritInTubeStatement`. -/
def PriorInTubeS : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter 2) (pmax θ₀ μ θ' R : ℝ → ℝ), c.IsDeriv →
    TubeIneqs symS J c pmax θ₀ μ θ' R → ∀ ρ ∈ J, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ),
      sqDist (stS ρ p) (c.Z p ρ) < θ' ρ ^ 2

/-- **A2, asymmetric, both branches** (generalises `Tube.pathA_in_tube`): for `p̂ < p*_{BA}` the
lower path `solA ρ p̂` (`p` increasing to `p*_{BA} ≤ p_max`); at `p̂ = p*_{BA}`
`CritInTubeStatement` (`D4ii.xA_crit`); for `p̂ ∈ (p*_{BA}, p_max]` the H0 path `solA ρ p̂`
(`solA_spec`; `p` decreasing by `Asymmetric.lem_convSS1p`, so
`p(t) ∈ [p*_{BA}, p̂] ⊆ [0, p_max]`). -/
def PriorInTubeA : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter 3) (pmax θ₀ μ θ' R : ℝ → ℝ), c.IsDeriv →
    TubeIneqs symA J c pmax θ₀ μ θ' R → ∀ ρ ∈ J, 0 < ρ → ∀ p ∈ Icc 0 (pmax ρ), p < 1 →
      sqDist (stA ρ p) (c.Z p ρ) < θ' ρ ^ 2

/-! ### Piece B: Lemma P and Proposition Z -/

/-- **Lemma P** (`p*_{BA} > 1/8`; it holds for `ρ ≤ 2.49`, the crude form `ρ ≤ 2`
suffices here): if `q = p*_{BA} ≤ 1/8` then `K(q) > 3` (`(1 − q²)² > 6q(1 + q − q²)`, `nlinarith`)
and `ρ = K(q) − a > 2` (`Tube.critA_q`, `critA_spec`, `a < 1`). -/
def LemmaPStatement : Prop := ∀ ρ : ℝ, 0 < ρ → ρ ≤ 2 → 1 / 8 < pStarA ρ

/-- The two zero-free F2 facts at one `ρ`: (F2-a) `D < 0` on `[1/8, p*_S]`; (F2-b) `D′ < 0` and (J2)
on `[0, 1/8]` (with Lean's `slopeS`, `slopeA`). -/
def F2At (ρ : ℝ) : Prop :=
  (∀ p ∈ Icc (1 / 8 : ℝ) (pStarS ρ), D ρ p < 0) ∧
    ∀ p ∈ Icc (0 : ℝ) (1 / 8),
      slopeS ρ p - slopeA ρ p < 0 ∧ E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p

/-- **Proposition Z**: the zero-free F2 gives `hN2`, `hN7_J2` and `hN2P`
(`N7a.N2PCert`) verbatim. Premises: Lemma P, `pStarA_lt_pStarS` (Proposition 7 `prop:compSS`). -/
def PropZStatement : Prop :=
  (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), F2At ρ) → HN2 ∧ HN7J2 ∧ N7a.N2PCert

/-! ### Piece C: from a certified piece to the pointwise facts -/

/-- **C2**: an F2 piece gives `F2At` (piece A for both states; `D = E1S − E1A`; the identities
with `F^p_S = (1 − p)(e⁰ − p e¹) > 0`, `F^p_A = (1 − p)(c − p b) > 0`). -/
def F2PieceStatement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (TA : CTube 3), F2Piece K TS TA →
    ∀ ρ ∈ K, 0 < ρ → ρ ≤ 1707 / 10000 → F2At ρ

/-- The F3 facts at one `ρ` (`hN4` weakened, `hEta`). -/
def F3At (ρ : ℝ) : Prop :=
  ∀ p ∈ Icc (0 : ℝ) (1 / 8), E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p ∧ 0 < N7a.etaP ρ p

/-- **C3**: an F3 piece gives `F3At` (piece A; `slopeA = F^{1,A}/F^p`; `etaP = etaPS` at the
state, piece D1). -/
def F3PieceStatement : Prop :=
  ∀ (K : Set ℝ) (TA : CTube 3), F3Piece K TA → ∀ ρ ∈ K, 0 < ρ → ρ ≤ 1707 / 10000 → F3At ρ

/-- The F4 facts below `1/8` at one `ρ`: `σ^{1,A}(0) > 0` and `Φ′ > 0` on `[0, 1/8]`
(state form). -/
def F4LowAt (ρ : ℝ) : Prop :=
  0 < E1A ρ 0 ^ 2 / 2 - ρ * (1 - E1A ρ 0) ∧
    ∀ p ∈ Icc (0 : ℝ) (1 / 8), 0 < dPhiS ρ p (E1A ρ p) (E1B ρ p) (E0B ρ p)

/-- The F4 fact above `1/8` at one `ρ`. -/
def F4HighAt (ρ : ℝ) : Prop := ∀ p ∈ Icc (1 / 8 : ℝ) (19 / 20), 0 < PhiA ρ p

/-- **C4**: the two F4 pieces give `F4LowAt`, `F4HighAt` (piece A; `PhiA` is `PhiN5` at the state by
definition). -/
def F4PieceStatement : Prop :=
  (∀ (K : Set ℝ) (TA : CTube 3), F4LowPiece K TA → ∀ ρ ∈ K, 0 < ρ → ρ ≤ 1707 / 10000 →
      F4LowAt ρ) ∧
    ∀ (K : Set ℝ) (TA : CTube 3), F4HighPiece K TA → ∀ ρ ∈ K, 0 < ρ → F4HighAt ρ

/-! ### Piece D: state identities, the derivative of `Φ` along the branch, Lemma C -/

/-- **D1**: `etaP` is its state form at the branch state (expected `rfl` after unfolding). -/
def EtaStateStatement : Prop :=
  ∀ ρ q : ℝ, N7a.etaP ρ q = etaPS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)

/-- **D2**: `Φ_A` has the right derivative `dPhiS` at every lower-branch belief (`N7b.hasDeriv_E1A`,
`hasDeriv_E1B`, `hasDeriv_E0B` at `RegPt`; chain rule on `PhiN5`; `b − a ≠ 0` by `D4ii.xA_bounds`,
`F^p ≠ 0` by `N7b.Fpq_ne`). -/
def DPhiDerivStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∀ q ∈ Ico 0 (pStarA ρ),
    HasDerivWithinAt (PhiA ρ) (dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)) (Ici 0) q

/-- **D3, Lemma C**: `Φ(0) > 0` from `Δ_I > 0` and
`σ^{1,A}(0) > 0` (`N7a.PhiA_zero_pos`); `Φ` strictly increasing on `[0, 1/8]` (D2, `1/8 < p*_{BA}`
by Lemma P); `Φ > 0` on `[1/8, 19/20]`. -/
def LemmaCStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1707 / 10000 → F4LowAt ρ → F4HighAt ρ → 0 < ΔI ρ →
    ∀ p ∈ Ioc (0 : ℝ) (19 / 20), 0 < PhiA ρ p

/-- **D4**: the merged N5 and `F4HighAt` give `hN5`, `hN5_low` (with `HN3pos`), `hN5_hi` verbatim
(`D4ii.pStarS_lt_19_20`; `1/8 < p*_{BA} < p*_S` for `hN5_hi`). -/
def N5SplitStatement : Prop :=
  HN5merged → (∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), F4HighAt ρ) → HN3pos → HN5 ∧ HN5low ∧ HN5hi

/-! ### Piece E: composition -/

/-- **E1**: the data certificate, with the two certified designs, gives `F234Cert` (pieces
`F2Piece (Ioc 0 (1/7)) tubeSn (tubeT5 …)`, `F2Piece (Icc (1/7) 0.1707) tubeSex (tubeT5 …)`,
`F3Piece (Icc 0.1113 0.1707) tubeAex`, `F4LowPiece (Ioc 0 0.1707) tubeAex`,
`F4HighPiece (Ioc 0 0.1707) (tubeT5 …)`; validity by `poly2Deriv`, `Certificate.tubeSn`, `.tubeS`,
`.tubeA`, `TubeBoxIneqs.tubeIneqsA`; covers by `ρ ≤ 1/7 ∨ 1/7 < ρ`). -/
def DataToCertStatement : Prop :=
  ∀ (rows : Fin 3 → List (List ℚ)) (θ₀ μ θ' R : ℝ), Data_exclusive.Certificate →
    Data_thresholds.Certificate → Data rows θ₀ μ θ' R → F234Cert

/-- **E**: the certificate gives all seven replaced hypotheses verbatim (stage 1) and the weakened
`HN4w` (stage 2). -/
def F234Statement : Prop :=
  F234Cert → HN3pos →
    HN2 ∧ HN7J2 ∧ N7a.N2PCert ∧ N7a.EtaCert ∧ HN5 ∧ HN5low ∧ HN5hi ∧ HN4w

/-! ## 6. The headline variants -/

/-- The conclusion of `MainTheorem.prop_alleq_SM'''` and `Unconditional.prop_alleq_tube` (Proposition 8
`nprop:alleq`), verbatim. -/
def Prop12Conclusion : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
    (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
    ∀ ρ, 0 < ρ →
      (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
      ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
      (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
      (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
          v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
        (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
          p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
          D ρ (p (revEnd fun t => G (p t))) = 0 ∧
          (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
          ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
            (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
        (ρI ≤ ρ → False)) ∧
      (ρN < ρ → ρ < ρI →
        (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
        (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
        ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
          IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
          ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t)

set_option linter.unusedVariables false in
/-- **Stage 1 headline** (`Unconditional.prop_alleq_F234`, `MainTheoremF234.lean`):
`Unconditional.prop_alleq_tube` (`MainTheoremTube.lean`) with `hN2`, `hN7_J2`, `hN2P`, `hEta`,
`hN5`, `hN5_low`, `hN5_hi` replaced by `hF : F234Cert`; `hN4` kept verbatim; every other hypothesis
verbatim. Proof: `prop_alleq_tube hex hth hN1_root (…) hN3_root hN4 …` with the
seven from `F234Statement hF (hth.hN3_signs hex).1`. -/
def Stage1Headline : Prop :=
  ∀ (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN4 : HN4)
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    (hF : F234Cert), Prop12Conclusion

set_option linter.unusedVariables false in
/-- **Stage 2 headline** (`Unconditional.prop_alleq_F234'`): as stage 1
without `hN4`. The weakened chain (`MainTheorem.prop_alleq_N4z` … `prop_alleq_SM'''_N4u`, hence
`Unconditional.prop_alleq_tube_N4u`) takes `HN4u` and `N2PCert`; `HN4u` comes from `HN4w` (F3 of
`hF`), `N2PCert` from F2 of `hF`. -/
def Stage2Headline : Prop :=
  ∀ (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    (hF : F234Cert), Prop12Conclusion

end

end RevealingRR.F234
