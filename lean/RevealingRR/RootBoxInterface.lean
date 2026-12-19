import RevealingRR.RootBoxBranch

/-!
# The pair (secant) tube: the interface of its pieces

Definitions and `Prop` statements only (no theorem but one `example`; no `sorry`). They connect the
proved model-free `w` face (`RootBoxBranch.lean`: `wfaceS`, `wfaceA`, `ddAtZeroS`, `ddAtZeroA`) and
the proved extraction (`RootBoxPair.lean` §5: `hN1Pair_of_DD`, `hN3Pair_of_DD`) with polynomial
inequalities on boxes, which the certificate checks:

* P2 the parameter bridge: the true `p*(ρ₁)` and `(p*(ρ₂) − p*(ρ₁))/(ρ₂ − ρ₁)` lie in boxes,
  from rational inequalities in the long-run belief `q` (closed forms; `BridgeQS`, `BridgeQA`);
* P3 the `w`-face repulsion `hbd` from the clock-1 `C¹` cube (`C1CubeS`, `C1CubeA`: the conclusions
  of `N7bT.C1PriorStatementS`, `N7bT.C1PriorStatement` for the slope-extended systems
  `N7bT.symSE`, `N7bT.symAE`, built elsewhere), the bridge, and `PairIneqsS`, `PairIneqsA`
  (residual, repulsion by Gershgorin, coupling, constants; the exact midpoint identity of the
  quadratic `w` residual `hwS`, `hwA` is a field, discharged once per system by `ring`);
* P3a the derivative of the derived `w` centre (`ZwS`, `ZwA` from the clock-1 centre);
* P4 the limit gap at `v = 1` in closed form (`CritPairQS`, `CritPairQA`; critical points by
  `TubeMain.critS_q`, `critA_q`);
* P5 the assembly into `DDAtZero` (`DDSStatement`, `DDAStatement`).

The paper: N1, N3 (Lemma F.1 `nlem:singleCrossing`; the thresholds of Proposition 8 `nprop:alleq`).
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

noncomputable section

/-! ### P2. Parameter bridge -/

/-- The true parameters of every pair of `[a, b]` lie in the boxes (S). -/
def BridgeS (a b Plo Phi πlo πhi : ℝ) : Prop :=
  ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
    pStarS ρ₁ ∈ Icc Plo Phi ∧ (pStarS ρ₂ - pStarS ρ₁) / (ρ₂ - ρ₁) ∈ Icc πlo πhi

/-- The same for the asymmetric critical belief. -/
def BridgeA (a b Plo Phi πlo πhi : ℝ) : Prop :=
  ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
    pStarA ρ₁ ∈ Icc Plo Phi ∧ (pStarA ρ₂ - pStarA ρ₁) / (ρ₂ - ρ₁) ∈ Icc πlo πhi

/-- Certificate side (S): rational inequalities in the long-run belief `q` (closed form,
`ρ = ρ_S(q)`). -/
def BridgeQS (a b qlo qhi πlo πhi : ℝ) : Prop :=
  (∀ q ∈ Ioo (0 : ℝ) 1, rhoSq q ∈ Icc a b → q ∈ Icc qlo qhi) ∧
    ∀ q₁ ∈ Icc qlo qhi, ∀ q₂ ∈ Icc qlo qhi, q₁ ≠ q₂ →
      (q₂ - q₁) / (rhoSq q₂ - rhoSq q₁) ∈ Icc πlo πhi

/-- Certificate side (A): on the curve `x² − 2(1 + M(q))x + 2M(q) = 0`, `ρ = K(q) − x`. -/
def BridgeQA (a b qlo qhi πlo πhi : ℝ) : Prop :=
  (∀ q ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 - 2 * (1 + Mq q) * x + 2 * Mq q = 0 →
      Kq q - x ∈ Icc a b → q ∈ Icc qlo qhi) ∧
    ∀ q₁ ∈ Icc qlo qhi, ∀ x₁ ∈ Ioo (0 : ℝ) 1, ∀ q₂ ∈ Icc qlo qhi, ∀ x₂ ∈ Ioo (0 : ℝ) 1,
      x₁ ^ 2 - 2 * (1 + Mq q₁) * x₁ + 2 * Mq q₁ = 0 →
      x₂ ^ 2 - 2 * (1 + Mq q₂) * x₂ + 2 * Mq q₂ = 0 → q₁ ≠ q₂ →
      (q₂ - q₁) / ((Kq q₂ - x₂) - (Kq q₁ - x₁)) ∈ Icc πlo πhi

def BridgeSStatement : Prop :=
  ∀ a b qlo qhi πlo πhi : ℝ, 0 < a → BridgeQS a b qlo qhi πlo πhi → BridgeS a b qlo qhi πlo πhi

def BridgeAStatement : Prop :=
  ∀ a b qlo qhi πlo πhi : ℝ, 0 < a → BridgeQA a b qlo qhi πlo πhi → BridgeA a b qlo qhi πlo πhi

/-! ### P3. The `w` centre and the `w` residual -/

/-- The `w` centre derived from the clock-1 centre `c` (`TubeCenter 4`, coordinates
`(e¹, e⁰, S¹, S⁰)`), in box parameters `P₁`, `π` (`P₂ = P₁ + h π`). -/
def ZwQS (c : TubeCenter 4) (ρ₁ h P₁ π v : ℝ) : Fin 2 → ℝ :=
  ![(c.Z (v * (P₁ + h * π)) (ρ₁ + h) 0 - c.Z (v * P₁) ρ₁ 0) / h,
    (c.Z (v * (P₁ + h * π)) (ρ₁ + h) 1 - c.Z (v * P₁) ρ₁ 1) / h]

/-- Its `v`-derivative. -/
def ZwQS' (c : TubeCenter 4) (ρ₁ h P₁ π v : ℝ) : Fin 2 → ℝ :=
  ![((P₁ + h * π) * c.Zp (v * (P₁ + h * π)) (ρ₁ + h) 0 - P₁ * c.Zp (v * P₁) ρ₁ 0) / h,
    ((P₁ + h * π) * c.Zp (v * (P₁ + h * π)) (ρ₁ + h) 1 - P₁ * c.Zp (v * P₁) ρ₁ 1) / h]

/-- The `w` centre at the true parameters (the `Zw` of `ddAtZeroS`). -/
def ZwS (c : TubeCenter 4) (ρ₁ h v : ℝ) : Fin 2 → ℝ :=
  ZwQS c ρ₁ h (pStarS ρ₁) ((pStarS (ρ₁ + h) - pStarS ρ₁) / h) v

def ZwS' (c : TubeCenter 4) (ρ₁ h v : ℝ) : Fin 2 → ℝ :=
  ZwQS' c ρ₁ h (pStarS ρ₁) ((pStarS (ρ₁ + h) - pStarS ρ₁) / h) v

/-- **The `w` residual** `h̃_w = N₃ − Z_w′ F^p(e₂, p₂)` (quadratic in
`(e₁, W₁, w)` after the exact division by `h`). -/
def hwS (ρ₁ h P₁ π v : ℝ) (e₁ W₁ w zw' : Fin 2 → ℝ) : Fin 2 → ℝ := fun i =>
  ((P₁ + h * π) * FS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i - P₁ * FS ρ₁ e₁ (v * P₁) i -
      P₁ * W₁ i * (FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) - FpS ρ₁ e₁ (v * P₁))) / h -
    zw' i * FpS (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π))

/-- The type of a Jacobian block of `hwS` (parameters, midpoint state, `zw'`). -/
abbrev BlockS := ℝ → ℝ → ℝ → ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) →
  Fin 2 → Fin 2 → ℝ

/-- **Exact midpoint identity** for `hwS` (quadratic): blocks `D_e`, `D_W`, `D_w` at the
midpoint. -/
def MidpointHwS (De DW Dw : BlockS) : Prop :=
  ∀ (ρ₁ h P₁ π v : ℝ) (e₁ W₁ w zw' de dW dw : Fin 2 → ℝ), h ≠ 0 → ∀ i,
    hwS ρ₁ h P₁ π v (e₁ + de) (W₁ + dW) (w + dw) zw' i - hwS ρ₁ h P₁ π v e₁ W₁ w zw' i =
      ∑ j, (De ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * de j +
        DW ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * dW j +
        Dw ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * dw j)

/-- The clock-1 centre's state and slope parts at belief `v P₁`. -/
def ZeS (c : TubeCenter 4) (ρ₁ P₁ v : ℝ) : Fin 2 → ℝ := ![c.Z (v * P₁) ρ₁ 0, c.Z (v * P₁) ρ₁ 1]
def ZWS (c : TubeCenter 4) (ρ₁ P₁ v : ℝ) : Fin 2 → ℝ := ![c.Z (v * P₁) ρ₁ 2, c.Z (v * P₁) ρ₁ 3]

/-- **The `w`-face inequalities (S)**: polynomial inequalities on the box
`ρ₁ ∈ [a, b]`, `h ∈ (0, h_max]`, `P₁ ∈ [P_lo, P_hi]`, `π ∈ [π_lo, π_hi]`, `v ∈ [0, 1]` and cubes. -/
structure PairIneqsS (a b hmax Plo Phi πlo πhi : ℝ) (c : TubeCenter 4) (θ₁ θ₀ μ L θ : ℝ)
    (De DW Dw : BlockS) : Prop where
  midpoint : MidpointHwS De DW Dw
  residual : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1,
      ∑ i, hwS ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v) (ZWS c ρ₁ P₁ v) (ZwQS c ρ₁ h P₁ π v)
        (ZwQS' c ρ₁ h P₁ π v) i ^ 2 ≤ θ₀ ^ 2
  repulsion : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) →
      GershTest (fun i j => (Dw ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v + δe) (ZWS c ρ₁ P₁ v + δW)
          (ZwQS c ρ₁ h P₁ π v + δw) (ZwQS' c ρ₁ h P₁ π v) i j +
        Dw ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v + δe) (ZWS c ρ₁ P₁ v + δW)
          (ZwQS c ρ₁ h P₁ π v + δw) (ZwQS' c ρ₁ h P₁ π v) j i) / 2) μ
  coupling : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) → ∀ i j,
      |De ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v + δe) (ZWS c ρ₁ P₁ v + δW) (ZwQS c ρ₁ h P₁ π v + δw)
          (ZwQS' c ρ₁ h P₁ π v) i j| ≤ L ∧
      |DW ρ₁ h P₁ π v (ZeS c ρ₁ P₁ v + δe) (ZWS c ρ₁ P₁ v + δW) (ZwQS c ρ₁ h P₁ π v + δw)
          (ZwQS' c ρ₁ h P₁ π v) i j| ≤ L
  consts : 0 < θ ∧ 0 ≤ θ₀ ∧ θ₀ + 8 * L * θ₁ < μ * θ

/-- The clock-1 cube (what `N7bT.C1PriorStatementS` gives, with `stS4 = (stS, slS)`). -/
def C1CubeS (a b : ℝ) (c : TubeCenter 4) (θ₁ : ℝ) : Prop :=
  ∀ ρ ∈ Icc a b, ∀ p ∈ Ico 0 (pStarS ρ), ∀ i : Fin 4,
    |![E1S ρ p, E0S ρ p, slopeS ρ p, N7b.slope0S ρ p] i - c.Z p ρ i| ≤ θ₁

/-- **P3 (S)**: the repulsion `hbd` of `ddAtZeroS` from the clock-1 cube, the bridge and the
`w`-face inequalities. -/
def HbdSStatement : Prop :=
  ∀ (a b hmax Plo Phi πlo πhi θ₁ θ₀ μ L θ : ℝ) (c : TubeCenter 4) (De DW Dw : BlockS),
    0 < a → b - a ≤ hmax → c.IsDeriv → C1CubeS a b c θ₁ → BridgeS a b Plo Phi πlo πhi →
    PairIneqsS a b hmax Plo Phi πlo πhi c θ₁ θ₀ μ L θ De DW Dw →
    ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ → ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 2 → ℝ,
      0 < FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) →
      ∑ i, (w i - ZwS c ρ₁ (ρ₂ - ρ₁) v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - ZwS c ρ₁ (ρ₂ - ρ₁) v i) *
        ((pStarS ρ₂ * (FS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂) i /
          FpS ρ₂ (stS ρ₁ (v * pStarS ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarS ρ₂)) -
          pStarS ρ₁ * slS ρ₁ (v * pStarS ρ₁) i) / (ρ₂ - ρ₁) - ZwS' c ρ₁ (ρ₂ - ρ₁) v i)

/-! ### P4. The limit gap in closed form -/

/-- Certificate side (S): the divided difference of `e*(q) = (E1(q), q E1(q))` at `ρ = ρ_S(q)`
against the `w` centre at `v = 1`. -/
def CritPairQS (a b qlo qhi : ℝ) (c : TubeCenter 4) (θ : ℝ) : Prop :=
  ∀ q₁ ∈ Icc qlo qhi, ∀ q₂ ∈ Icc qlo qhi, rhoSq q₁ ∈ Icc a b → rhoSq q₂ ∈ Icc a b →
    rhoSq q₁ < rhoSq q₂ →
    ∑ i : Fin 2, ((![E1q q₂, q₂ * E1q q₂] i - ![E1q q₁, q₁ * E1q q₁] i) /
        (rhoSq q₂ - rhoSq q₁) -
      ZwQS c (rhoSq q₁) (rhoSq q₂ - rhoSq q₁) q₁ ((q₂ - q₁) / (rhoSq q₂ - rhoSq q₁)) 1 i) ^ 2 <
      θ ^ 2

def HlimSStatement : Prop :=
  ∀ (a b qlo qhi πlo πhi θ : ℝ) (c : TubeCenter 4), 0 < a → BridgeQS a b qlo qhi πlo πhi →
    CritPairQS a b qlo qhi c θ → ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
      ∑ i, ((critSv ρ₂ i - critSv ρ₁ i) / (ρ₂ - ρ₁) - ZwS c ρ₁ (ρ₂ - ρ₁) 1 i) ^ 2 < θ ^ 2

/-- P3a: the derivative of the derived `w` centre. -/
def ZwSDerivStatement : Prop :=
  ∀ c : TubeCenter 4, c.IsDeriv → ∀ ρ₁ h v i,
    HasDerivAt (fun x => ZwS c ρ₁ h x i) (ZwS' c ρ₁ h v i) v

/-! ### P5. Assembly (S part of N1) -/

/-- `DDAtZero eS0` from the clock-1 tube, the bridge, the `w`-face inequalities and the limit gap
(`ddAtZeroS` with P2–P4). -/
def DDSStatement : Prop :=
  ∀ (a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ : ℝ) (c : TubeCenter 4) (De DW Dw : BlockS),
    0 < a → b - a ≤ hmax → c.IsDeriv → C1CubeS a b c θ₁ → BridgeQS a b qlo qhi πlo πhi →
    PairIneqsS a b hmax qlo qhi πlo πhi c θ₁ θ₀ μ L θ De DW Dw → CritPairQS a b qlo qhi c θ →
    DDAtZero eS0 a b (fun ρ₁ h => ZwS c ρ₁ h 0) θ

/-- `ZwS` at `v = 0` is explicit (the centre in the extraction field `hext` of `hN1Pair_of_DD`). -/
example (c : TubeCenter 4) (ρ₁ h : ℝ) :
    ZwS c ρ₁ h 0 = ![(c.Z 0 (ρ₁ + h) 0 - c.Z 0 ρ₁ 0) / h, (c.Z 0 (ρ₁ + h) 1 - c.Z 0 ρ₁ 1) / h] := by
  simp [ZwS, ZwQS]

/-! ### The asymmetric system (P3–P5, A; P2 is above) -/

/-- The `w` centre derived from the clock-1 centre `c` (`TubeCenter 6`, coordinates
`(a, b, c, a′, b′, c′)`), box parameters. -/
def ZwQA (c : TubeCenter 6) (ρ₁ h P₁ π v : ℝ) : Fin 3 → ℝ := fun i =>
  (c.Z (v * (P₁ + h * π)) (ρ₁ + h) (Fin.castLE (by norm_num) i) -
    c.Z (v * P₁) ρ₁ (Fin.castLE (by norm_num) i)) / h

/-- Its `v`-derivative. -/
def ZwQA' (c : TubeCenter 6) (ρ₁ h P₁ π v : ℝ) : Fin 3 → ℝ := fun i =>
  ((P₁ + h * π) * c.Zp (v * (P₁ + h * π)) (ρ₁ + h) (Fin.castLE (by norm_num) i) -
    P₁ * c.Zp (v * P₁) ρ₁ (Fin.castLE (by norm_num) i)) / h

/-- The `w` centre at the true parameters (the `Zw` of `ddAtZeroA`). -/
def ZwA (c : TubeCenter 6) (ρ₁ h v : ℝ) : Fin 3 → ℝ :=
  ZwQA c ρ₁ h (pStarA ρ₁) ((pStarA (ρ₁ + h) - pStarA ρ₁) / h) v

def ZwA' (c : TubeCenter 6) (ρ₁ h v : ℝ) : Fin 3 → ℝ :=
  ZwQA' c ρ₁ h (pStarA ρ₁) ((pStarA (ρ₁ + h) - pStarA ρ₁) / h) v

/-- **The `w` residual (A)**, as `hwS`. -/
def hwA (ρ₁ h P₁ π v : ℝ) (e₁ W₁ w zw' : Fin 3 → ℝ) : Fin 3 → ℝ := fun i =>
  ((P₁ + h * π) * FA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) i - P₁ * FA ρ₁ e₁ (v * P₁) i -
      P₁ * W₁ i * (FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π)) - FpA ρ₁ e₁ (v * P₁))) / h -
    zw' i * FpA (ρ₁ + h) (e₁ + h • w) (v * (P₁ + h * π))

/-- The type of a Jacobian block of `hwA`. -/
abbrev BlockA := ℝ → ℝ → ℝ → ℝ → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) →
  Fin 3 → Fin 3 → ℝ

/-- **Exact midpoint identity** for `hwA`. -/
def MidpointHwA (De DW Dw : BlockA) : Prop :=
  ∀ (ρ₁ h P₁ π v : ℝ) (e₁ W₁ w zw' de dW dw : Fin 3 → ℝ), h ≠ 0 → ∀ i,
    hwA ρ₁ h P₁ π v (e₁ + de) (W₁ + dW) (w + dw) zw' i - hwA ρ₁ h P₁ π v e₁ W₁ w zw' i =
      ∑ j, (De ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * de j +
        DW ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * dW j +
        Dw ρ₁ h P₁ π v (e₁ + (1 / 2 : ℝ) • de) (W₁ + (1 / 2 : ℝ) • dW)
          (w + (1 / 2 : ℝ) • dw) zw' i j * dw j)

/-- The clock-1 centre's state and slope parts at belief `v P₁` (A). -/
def ZeA (c : TubeCenter 6) (ρ₁ P₁ v : ℝ) : Fin 3 → ℝ :=
  ![c.Z (v * P₁) ρ₁ 0, c.Z (v * P₁) ρ₁ 1, c.Z (v * P₁) ρ₁ 2]
def ZWA (c : TubeCenter 6) (ρ₁ P₁ v : ℝ) : Fin 3 → ℝ :=
  ![c.Z (v * P₁) ρ₁ 3, c.Z (v * P₁) ρ₁ 4, c.Z (v * P₁) ρ₁ 5]

/-- **The `w`-face inequalities (A)**; `∑|d_w| ≤ 3θ`, `∑|d₁| ≤ 6θ₁` give the constant `18`. -/
structure PairIneqsA (a b hmax Plo Phi πlo πhi : ℝ) (c : TubeCenter 6) (θ₁ θ₀ μ L θ : ℝ)
    (De DW Dw : BlockA) : Prop where
  midpoint : MidpointHwA De DW Dw
  residual : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1,
      ∑ i, hwA ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v) (ZWA c ρ₁ P₁ v) (ZwQA c ρ₁ h P₁ π v)
        (ZwQA' c ρ₁ h P₁ π v) i ^ 2 ≤ θ₀ ^ 2
  repulsion : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) →
      GershTest (fun i j => (Dw ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v + δe) (ZWA c ρ₁ P₁ v + δW)
          (ZwQA c ρ₁ h P₁ π v + δw) (ZwQA' c ρ₁ h P₁ π v) i j +
        Dw ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v + δe) (ZWA c ρ₁ P₁ v + δW)
          (ZwQA c ρ₁ h P₁ π v + δw) (ZwQA' c ρ₁ h P₁ π v) j i) / 2) μ
  coupling : ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc Plo Phi, ∀ π ∈ Icc πlo πhi,
    ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) → ∀ i j,
      |De ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v + δe) (ZWA c ρ₁ P₁ v + δW) (ZwQA c ρ₁ h P₁ π v + δw)
          (ZwQA' c ρ₁ h P₁ π v) i j| ≤ L ∧
      |DW ρ₁ h P₁ π v (ZeA c ρ₁ P₁ v + δe) (ZWA c ρ₁ P₁ v + δW) (ZwQA c ρ₁ h P₁ π v + δw)
          (ZwQA' c ρ₁ h P₁ π v) i j| ≤ L
  consts : 0 < θ ∧ 0 ≤ θ₀ ∧ θ₀ + 18 * L * θ₁ < μ * θ

/-- The clock-1 cube (A): what `N7bT.C1PriorStatement` gives on the lower branch (there
`tslopeA = slopeA`, …, since `p ≠ p*_{BA}`). -/
def C1CubeA (a b : ℝ) (c : TubeCenter 6) (θ₁ : ℝ) : Prop :=
  ∀ ρ ∈ Icc a b, ∀ p ∈ Ico 0 (pStarA ρ), ∀ i : Fin 6,
    |![E1A ρ p, E1B ρ p, E0B ρ p, slopeA ρ p, N7b.slopeB ρ p, N7b.slope0B ρ p] i - c.Z p ρ i| ≤ θ₁

/-- **P3 (A)**: the repulsion `hbd` of `ddAtZeroA`. -/
def HbdAStatement : Prop :=
  ∀ (a b hmax Plo Phi πlo πhi θ₁ θ₀ μ L θ : ℝ) (c : TubeCenter 6) (De DW Dw : BlockA),
    0 < a → b - a ≤ hmax → c.IsDeriv → C1CubeA a b c θ₁ → BridgeA a b Plo Phi πlo πhi →
    PairIneqsA a b hmax Plo Phi πlo πhi c θ₁ θ₀ μ L θ De DW Dw →
    ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ → ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin 3 → ℝ,
      0 < FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) →
      ∑ i, (w i - ZwA c ρ₁ (ρ₂ - ρ₁) v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - ZwA c ρ₁ (ρ₂ - ρ₁) v i) *
        ((pStarA ρ₂ * (FA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂) i /
          FpA ρ₂ (stA ρ₁ (v * pStarA ρ₁) + (ρ₂ - ρ₁) • w) (v * pStarA ρ₂)) -
          pStarA ρ₁ * slA ρ₁ (v * pStarA ρ₁) i) / (ρ₂ - ρ₁) - ZwA' c ρ₁ (ρ₂ - ρ₁) v i)

/-- Certificate side (A): the critical point `(x, E1(q), q E1(q))` at `ρ = K(q) − x` (`critA_q`). -/
def CritPairQA (a b qlo qhi : ℝ) (c : TubeCenter 6) (θ : ℝ) : Prop :=
  ∀ q₁ ∈ Icc qlo qhi, ∀ x₁ ∈ Ioo (0 : ℝ) 1, ∀ q₂ ∈ Icc qlo qhi, ∀ x₂ ∈ Ioo (0 : ℝ) 1,
    x₁ ^ 2 - 2 * (1 + Mq q₁) * x₁ + 2 * Mq q₁ = 0 →
    x₂ ^ 2 - 2 * (1 + Mq q₂) * x₂ + 2 * Mq q₂ = 0 →
    Kq q₁ - x₁ ∈ Icc a b → Kq q₂ - x₂ ∈ Icc a b → Kq q₁ - x₁ < Kq q₂ - x₂ →
    ∑ i : Fin 3, ((![x₂, E1q q₂, q₂ * E1q q₂] i - ![x₁, E1q q₁, q₁ * E1q q₁] i) /
        ((Kq q₂ - x₂) - (Kq q₁ - x₁)) -
      ZwQA c (Kq q₁ - x₁) ((Kq q₂ - x₂) - (Kq q₁ - x₁)) q₁
        ((q₂ - q₁) / ((Kq q₂ - x₂) - (Kq q₁ - x₁))) 1 i) ^ 2 < θ ^ 2

def HlimAStatement : Prop :=
  ∀ (a b qlo qhi πlo πhi θ : ℝ) (c : TubeCenter 6), 0 < a → BridgeQA a b qlo qhi πlo πhi →
    CritPairQA a b qlo qhi c θ → ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ →
      ∑ i, ((critAv ρ₂ i - critAv ρ₁ i) / (ρ₂ - ρ₁) - ZwA c ρ₁ (ρ₂ - ρ₁) 1 i) ^ 2 < θ ^ 2

/-- P3a (A). -/
def ZwADerivStatement : Prop :=
  ∀ c : TubeCenter 6, c.IsDeriv → ∀ ρ₁ h v i,
    HasDerivAt (fun x => ZwA c ρ₁ h x i) (ZwA' c ρ₁ h v i) v

/-- P5 (A). -/
def DDAStatement : Prop :=
  ∀ (a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ : ℝ) (c : TubeCenter 6) (De DW Dw : BlockA),
    0 < a → b - a ≤ hmax → c.IsDeriv → C1CubeA a b c θ₁ → BridgeQA a b qlo qhi πlo πhi →
    PairIneqsA a b hmax qlo qhi πlo πhi c θ₁ θ₀ μ L θ De DW Dw → CritPairQA a b qlo qhi c θ →
    DDAtZero eA0 a b (fun ρ₁ h => ZwA c ρ₁ h 0) θ

end

end RevealingRR.RootBox
