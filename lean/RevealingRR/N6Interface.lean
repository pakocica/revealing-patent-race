import RevealingRR.N7aBand
import RevealingRR.F234LemmaC
import RevealingRR.F234Pieces
import RevealingRR.MainTheoremF234

/-!
# N6, "the hazard decreases during mixing": the shared interface

The argument (**Theorem H′**) is proved in Lean in `N6Hazard.lean`.
Paper: Proposition 12 (ii) `prop:charmix` ("firms randomize over revelation at a positive,
decreasing hazard rate") and Lemma F.3 (iii) `nlem:mixing` (the hazard rate is strictly decreasing
on `[0, T)`). N6.

Normalisation `a = v = 1`, `r = ρ`; branch state `(a, b, c) = (E^{1,A}_A, E^{1,B}_A, E^{0,B}_A)` at
belief `p`, `κ = dsdv + 1 = −∂G_M/∂v⁰`, nullcline `n = v⁰_s` (`N7b.v0s`), hazard-zero curve `m`
(`N7a.mG`), `Φ = PhiA`, `η` in belief form `N7a.etaP`, HJB numerator `N = N7a.Band.numM`.

Contents (definitions and `Prop`s only; no theorem, no `sorry`):
* §1 state forms (functions of `(ρ, θ, p, a, b, c)`, one line per quantity, built from the state
  forms of `F234Interface.lean` §2): the barrier curve `φ_θ = n + θΦ/dsdv` (`{s = θΦ}`), its
  `p`-derivative, and the two inequalities of Theorem H′ with `Φ` cancelled (`hzIS`, `hzIIS`);
* §2 the same quantities on the branch (the state form at the branch state, so the identification
  is definitional), `∂ₚG_M` at fixed `v⁰` (`GMpD`) and the Lie derivative `Ġ` of the hazard
  (`hazDot`);
* §3 the standing inputs (`Standing`, those of N7(a)) and the three inputs of Theorem H′
  (`HInputs`: (i_θ), (ii_θ) in the `Φ`-cancelled form, (J3′_θ));
* §4 the target statements: belief form (`GDecBeliefStatement`) and time form
  (`GDecTimeStatement`);
* §5 the cube inequality a certificate checks on a certified asymmetric tube (`HazIneq`,
  `HazPiece`) and the statement that it gives the pointwise inputs (`HazPieceStatement`).
-/

namespace RevealingRR.N6

open Set RevealingRR.MainTheorem RevealingRR.N7b RevealingRR.N7a RevealingRR.F234 RevealingRR.Tube

noncomputable section

/-! ## 1. State forms

Branch values replaced by a state `(a, b, c)`; slopes are `F/F^p` at the state. -/

/-- `Φ = PhiN5` at the state (`MainTheorem.PhiA` at the branch state). -/
def PhiS (ρ q a b c : ℝ) : ℝ := NumericalReductions.PhiN5 ρ a b c q

/-- The barrier curve of Theorem H′, `φ_θ = n + θ Φ/(κ − 1)`, i.e. `{s = θ Φ}`
(`s = dsdv (v⁰ − n)`). -/
def phiThS (ρ θ q a b c : ℝ) : ℝ := v0sS ρ q a b + θ * PhiS ρ q a b c / dsdvS ρ q a b c

/-- Its `p`-derivative along the branch (quotient rule; `Φ′ = dPhiS`, `dsdv′ = dsdvDS` contains
`a″`). -/
def phiThDS (ρ θ q a b c : ℝ) : ℝ :=
  v0sDS ρ q a b c +
    θ * (dPhiS ρ q a b c * dsdvS ρ q a b c - PhiS ρ q a b c * dsdvDS ρ q a b c) /
      dsdvS ρ q a b c ^ 2

/-- `∂N/∂v⁰` on the nullcline: `N(p, n + u) = Φ + N₁ u + (κ + ½) u²` with
`N₁ = −2 e⁰_c − ρ − κ (V^{0,B}_A − n)` (`V^{0,B}_A = 1 − b − c`). -/
def N1S (ρ q a b c : ℝ) : ℝ :=
  -2 * e0cS ρ q a b - ρ - (dsdvS ρ q a b c + 1) * ((1 - b - c) - v0sS ρ q a b)

/-- `N(p, φ_θ)/Φ = 1 + N₁ θ/dsdv + (κ + ½) θ² Φ/dsdv²`. -/
def NphiS (ρ θ q a b c : ℝ) : ℝ :=
  1 + N1S ρ q a b c * (θ / dsdvS ρ q a b c) +
    (dsdvS ρ q a b c + 3 / 2) * θ ^ 2 * PhiS ρ q a b c / dsdvS ρ q a b c ^ 2

/-- `∂ₚG_M` at fixed `v⁰`, evaluated at `v⁰ = n(p)`: `−(1 + p) a′ − a + dsdv n′`. -/
def GpnS (ρ q a b c : ℝ) : ℝ :=
  -(1 + q) * slopeAS ρ q a b c - a + dsdvS ρ q a b c * v0sDS ρ q a b c

/-- **(i_θ), `Φ` cancelled**: `φ_θ′ − mixRHS(p, φ_θ) = φ_θ′ + [N(p, φ_θ)/Φ]/((1 − p) θ)`;
(i_θ) is `0 < hzIS`. -/
def hzIS (ρ θ q a b c : ℝ) : ℝ := phiThDS ρ θ q a b c + NphiS ρ θ q a b c / ((1 - q) * θ)

/-- **(ii_θ), `Φ` cancelled**: `−Ġ(p, φ_θ)/Φ = −[(1 − p) θ (∂ₚG_M(n) − dsdv′ θΦ/dsdv) +
κ N(p, φ_θ)/Φ]`; (ii_θ) is `0 < hzIIS`. -/
def hzIIS (ρ θ q a b c : ℝ) : ℝ :=
  -((1 - q) * θ * (GpnS ρ q a b c - dsdvDS ρ q a b c * (θ * PhiS ρ q a b c / dsdvS ρ q a b c)) +
    (dsdvS ρ q a b c + 1) * NphiS ρ θ q a b c)

/-! ## 2. On the branch -/

/-- `φ_θ` on the branch (`= v⁰_s + θ Φ/dsdv`, definitionally). -/
def phiTh (ρ θ q : ℝ) : ℝ := phiThS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q)

/-- `φ_θ′` on the branch. -/
def phiThD (ρ θ q : ℝ) : ℝ := phiThDS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q)

/-- (i_θ) on the branch, `Φ` cancelled. -/
def hzI (ρ θ q : ℝ) : ℝ := hzIS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q)

/-- (ii_θ)/Φ on the branch, `Φ` cancelled. -/
def hzII (ρ θ q : ℝ) : ℝ := hzIIS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q)

/-- **`∂ₚG_M` at fixed `v⁰`**: from
`G_M(p, v⁰) = (1 − a) − v⁰ − p a − dsdv (v⁰ − n)` (`N6Hazard.GM_lin`). -/
def GMpD (ρ q v : ℝ) : ℝ :=
  -(1 + q) * slopeA ρ q - E1A ρ q - dsdvD ρ q * (v - v0s ρ q) + dsdv ρ q * v0sD ρ q

/-- **The Lie derivative of the hazard** `Ġ = (1 − p) s ∂ₚG_M + κ N` (`= dg/dt` along the
planar mixing flow, since `∂_{v⁰} G_M = −κ`). -/
def hazDot (ρ q v : ℝ) : ℝ :=
  (1 - q) * slackM ρ q v * GMpD ρ q v + (dsdv ρ q + 1) * Band.numM ρ q v

/-! ## 3. The inputs -/

/-- **The standing inputs** (those of N7(a), all certified or proved for
`ρ ∈ (ρ_N, ρ_I)`; `N7a.PointFacts` contains them, `N6Hazard.PointFacts.standing`). -/
structure Standing (ρ pb : ℝ) : Prop where
  rho_pos : 0 < ρ
  /-- the mixing phase lies on the lower asymmetric branch -/
  pb_lt : pb < pStarA ρ
  /-- N4 (`Z > 0`) on `[0, p̄]` -/
  N4 : ∀ q ∈ Icc 0 pb, 0 < Zq ρ q
  /-- N5 (`Φ > 0`) on `[0, p̄]` -/
  Phi_pos : ∀ q ∈ Icc 0 pb, 0 < PhiA ρ q
  /-- H_g (`η > 0`) on `[0, p̄]` -/
  eta_pos : ∀ q ∈ Icc 0 pb, 0 < etaP ρ q

/-- **The three inputs of Theorem H′** at `(ρ, p̄, θ)`, in the form a
certificate checks: (i_θ) and (ii_θ) with `Φ` cancelled, (J3′_θ) at the junction
`J = (p̄, V⁰_S(p̄))`. -/
structure HInputs (ρ pb θ : ℝ) : Prop where
  theta_pos : 0 < θ
  /-- (i_θ): the backward orbit cannot cross `φ_θ` downward -/
  hzI_pos : ∀ q ∈ Icc 0 pb, 0 < hzI ρ θ q
  /-- (ii_θ): `φ_θ` lies above `Γ₀ = {Ġ = 0}` -/
  hzII_pos : ∀ q ∈ Icc 0 pb, 0 < hzII ρ θ q
  /-- (J3′_θ): the junction lies above `φ_θ` -/
  J3 : θ * PhiA ρ pb < slackM ρ pb (V0S ρ pb)

/-! ## 4. The target statements (Proposition 12 (ii) `prop:charmix`, Lemma F.3 (iii)
`nlem:mixing`) -/

/-- **"`G_M` decreasing", belief form** (the belief form of Lemma F.3 (iii)
`nlem:mixing`: `G_M(p)` strictly decreasing on `[0, p̄_M]` along the backward mixing
solution): for every backward solution `V` of `mixRHS` from the junction with `G_M > 0`, under the
standing inputs and the three inputs of Theorem H′. -/
def GDecBeliefStatement : Prop :=
  ∀ (ρ pb θ : ℝ) (V : ℝ → ℝ), Standing ρ pb → HInputs ρ pb θ → V pb = V0S ρ pb →
    (∀ q ∈ Icc 0 pb, HasDerivWithinAt V (mixRHS ρ q (V q)) (Icc 0 pb) q) →
    (∀ q ∈ Icc 0 pb, 0 < GM ρ q (V q)) →
    StrictAntiOn (fun q => GM ρ q (V q)) (Icc 0 pb)

/-- **"`g` decreasing over time", time form** (Proposition 12 (ii) `prop:charmix`, Lemma F.3
(iii) `nlem:mixing`): along an equilibrium path whose mixing phase ends at `T > 0` at the junction
(the data of `MainTheorem.IsEqPath.follows_mix`), the hazard `t ↦ g_t = G(p_t)` is strictly
decreasing on `[0, T)`. -/
def GDecTimeStatement : Prop :=
  ∀ (ρ pb θ T : ℝ) (V0M p E0 E1 G v0 v1 : ℝ → ℝ), Standing ρ pb → HInputs ρ pb θ →
    MixSol ρ pb V0M → IsEqPath ρ p E0 E1 G v0 v1 → 0 < T → p T = pb → v1 T = V1A ρ pb →
    v0 T = V0S ρ pb → StrictAntiOn (fun t => G (p t)) (Ico 0 T)

/-! ## 5. The certificate's form: cube inequalities on a certified asymmetric tube -/

/-- **(i_θ), (ii_θ) on the cube** (in the style of `F234.EtaIneq`): on `[0, 1/8]`, at every point
`y = Z(p, ρ) + δ`, `|δ_i| ≤ θ_A`, of the cube around the tube centre, both `Φ`-cancelled
inequalities hold (rational in `(ρ, p, y)`; the certificate encloses every denominator away from
`0`: `F^p`, `Zq`, `b − a`, `dsdv`, `1 − p`, so that Lean's `x / 0 = 0` never applies). -/
def HazIneq (K : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) (θ : ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    0 < hzIS ρ θ p (y 0) (y 1) (y 2) ∧ 0 < hzIIS ρ θ p (y 0) (y 1) (y 2)

/-- **An N6 piece**: a certified asymmetric tube on a `ρ`-piece `K` with the cube inequalities
(recommended: design (a) `F234.tubeAex` on `[0.1113, 0.1707]`, as `F234.F3Piece`). -/
structure HazPiece (K : Set ℝ) (TA : CTube 3) (θ : ℝ) : Prop where
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  haz : HazIneq K TA.c TA.θ' θ

/-- **A piece gives the pointwise inputs** (i_θ), (ii_θ) on `[0, 1/8]` (`F234.PriorInTubeA`, Lemma P
`1/8 < p*_{BA}` for `ρ ≤ 2`). -/
def HazPieceStatement : Prop :=
  ∀ (K : Set ℝ) (TA : CTube 3) (θ : ℝ), HazPiece K TA θ → ∀ ρ ∈ K, 0 < ρ → ρ ≤ 2 →
    ∀ p ∈ Icc (0 : ℝ) (1 / 8), 0 < hzI ρ θ p ∧ 0 < hzII ρ θ p

/-! ## 6. (J3′_θ) as cube inequalities on the product of a symmetric and an asymmetric tube

At a zero `p̄` of `D` (`E¹_S(p̄) = E^{1,A}_A(p̄) = a`), `V⁰_S(p̄) = 1 − a − e⁰` with
`e⁰ = E⁰_S(p̄)`, and the slack at the junction is
`s(J) = dsdv (e⁰_c − e⁰) = (e⁰_cN − (b − a) e⁰)/Z` (`N6Hazard.slack_junction`).
That expression involves the symmetric state only through `e⁰`; the certificate checks it on
`[P_lo(ρ), 1/8]` (float test: it is negative near `p = 0` on the product cube for `ρ ≳ 0.165`, so a
lower bound `P_lo ≤ p̄` is needed there), and `D > 0` on `[0, P_lo)` from the tube centres gives
`p̄ ≥ P_lo`. -/

/-- **(J3′_θ) at the junction, state form**: `(e⁰_cN − (b − a) e⁰)/Z − θ Φ` (`e⁰` from the symmetric
state, `(a, b, c)` the asymmetric state). -/
def J3JS (ρ θ q e0 a b c : ℝ) : ℝ :=
  (e0cNS ρ q a b - (b - a) * e0) / ZqS ρ q a b c - θ * PhiS ρ q a b c

/-- **`D > 0` on `[0, P_lo)`** from the two tube centres: `θ_S + θ_A < Z_{S,0} − Z_{A,0}`
(polynomial in `(p, ρ)`; vacuous where `P_lo = 0`). -/
def DPosIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA Plo : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Ico (0 : ℝ) (Plo ρ), θS ρ + θA ρ < cS.Z p ρ 0 - cA.Z p ρ 0

/-- **(J3′_θ) on the product cube** over `[P_lo(ρ), 1/8]` (rational; denominators `Z` (through
`F^p`) and `b − a` enclosed away from `0`). -/
def J3Ineq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA Plo : ℝ → ℝ) (θ : ℝ) :
    Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc (Plo ρ) (1 / 8), ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
    let x := cS.Z p ρ + δS
    let y := cA.Z p ρ + δA
    0 < J3JS ρ θ p (x 1) (y 0) (y 1) (y 2)

/-- **A (J3′) piece**: certified S and A tubes on `K`, the lower bound `P_lo ∈ [0, 1/8]`, `D > 0` on
`[0, P_lo)` and (J3′_θ) on `[P_lo, 1/8]`. -/
structure J3Piece (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (Plo : ℝ → ℝ) (θ : ℝ) : Prop where
  validS : TS.Valid symS
  validA : TA.Valid symA
  subS : K ⊆ TS.J
  subA : K ⊆ TA.J
  plo : ∀ ρ ∈ K, 0 ≤ Plo ρ ∧ Plo ρ ≤ 1 / 8
  dpos : DPosIneq K TS.c TA.c TS.θ' TA.θ' Plo
  j3 : J3Ineq K TS.c TA.c TS.θ' TA.θ' Plo θ

/-- **A (J3′) piece gives (J3′_θ)** at every zero `p̄ ∈ [0, 1/8]` of `D` with N4 at `p̄`. -/
def J3PieceStatement : Prop :=
  ∀ (K : Set ℝ) (TS : CTube 2) (TA : CTube 3) (Plo : ℝ → ℝ) (θ : ℝ), J3Piece K TS TA Plo θ →
    ∀ ρ ∈ K, 0 < ρ → ρ ≤ 2 → ∀ pb ∈ Icc (0 : ℝ) (1 / 8), D ρ pb = 0 → 0 < Zq ρ pb →
      θ * PhiA ρ pb < slackM ρ pb (V0S ρ pb)

/-! ## 7. The N6 certificate and the headline statements -/

/-- **The N6 certificate** at `θ`: every `ρ` of the mixed range `[0.1113, 0.1707]` lies in a
certified (i_θ)/(ii_θ) piece and in a certified (J3′_θ) piece. -/
structure N6Cert (θ : ℝ) : Prop where
  theta_pos : 0 < θ
  haz : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TA : CTube 3,
    ρ ∈ K ∧ HazPiece K TA θ
  j3 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∃ K : Set ℝ, ∃ TS : CTube 2, ∃ TA : CTube 3,
    ∃ Plo : ℝ → ℝ, ρ ∈ K ∧ J3Piece K TS TA Plo θ

/-- **The fields a certificate checks** (`θ = 3`), on the
already certified tubes T5 (`F234.Data_F234`, A), `Sn` (`Data_thresholds`, S, `ρ ≤ 1/7`) and
design (a) `S` (`Data_exclusive`, S, `ρ ≥ 1/7`), with a lower bound `Plo` for `p̄` on
`[1/7, 0.1707]` chosen in the certificate (`P_lo = 0` below `1/7`). -/
structure N6Data (Plo : ℝ → ℝ) : Prop where
  /-- (i_θ), (ii_θ) on `[0.1113, 0.1707] × [0, 1/8]`, T5 cube. -/
  haz : HazIneq (Icc (1113 / 10000) (1707 / 10000)) (centerT5 Data_F234.rowsT5)
    (fun _ => Data_F234.θ'T5) 3
  /-- (J3′_θ) on `[0.1113, 1/7] × [0, 1/8]`, `Sn` × T5 cube. -/
  j3lo : J3Ineq (Icc (1113 / 10000) (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5)
    (chartθ' (91 / 100000000) 0) (fun _ => Data_F234.θ'T5) (fun _ => 0) 3
  /-- `0 ≤ P_lo ≤ 1/8` on `[1/7, 0.1707]`. -/
  plo : ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), 0 ≤ Plo ρ ∧ Plo ρ ≤ 1 / 8
  /-- `D > 0` on `[0, P_lo)`, `S` × T5 centres, `ρ ∈ [1/7, 0.1707]`. -/
  dposhi : DPosIneq (Icc (1 / 7) (1707 / 10000)) Data_exclusive.centerS (centerT5 Data_F234.rowsT5)
    (chartθ' (9 / 10000) 4) (fun _ => Data_F234.θ'T5) Plo
  /-- (J3′_θ) on `[1/7, 0.1707] × [P_lo, 1/8]`, `S` × T5 cube. -/
  j3hi : J3Ineq (Icc (1 / 7) (1707 / 10000)) Data_exclusive.centerS (centerT5 Data_F234.rowsT5)
    (chartθ' (9 / 10000) 4) (fun _ => Data_F234.θ'T5) Plo 3

/-- **"`G_M` decreasing" from the N6 certificate, belief form** (Lemma F.3 (iii) `nlem:mixing`,
Proposition 12 (ii) `prop:charmix`): for `ρ ∈ [0.1113, 0.1707]`, at a zero `p̄` of `D` with the
pointwise facts of N7(a) (`N7a.PointFacts`, from the certified inputs by `N7a.pointFacts_N4z`) and the
backward mixing solution `V` (N7(a)). -/
def GDecCertStatement : Prop :=
  ∀ θ, N6Cert θ → ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ (pb : ℝ) (V : ℝ → ℝ),
    PointFacts ρ pb → D ρ pb = 0 → V pb = V0S ρ pb →
    (∀ q ∈ Icc 0 pb, HasDerivWithinAt V (mixRHS ρ q (V q)) (Icc 0 pb) q) →
    (∀ q ∈ Icc 0 pb, 0 < GM ρ q (V q)) →
    StrictAntiOn (fun q => GM ρ q (V q)) (Icc 0 pb)

end

end RevealingRR.N6
