import RevealingRR.RootBoxBridge
import RevealingRR.RootBoxRepulsion
import RevealingRR.N7bC1TubeW

/-!
# The pair tube: assembly (P5), cube conversion (P6) and the obligations of the checks

Design (W): the clock-1 `C¹` tubes use the weighted Gershgorin test, `N7bT.symSEw`,
`N7bT.symAEw`.

* **P5** `ddS : DDSStatement`, `ddA : DDAStatement`: `ddAtZeroS`/`ddAtZeroA` with the bridge
  (P2), the repulsion (P3), the centre derivative (P3a) and the limit gap (P4).
* **P6** the clock-1 cubes `C1CubeS`, `C1CubeA` from the `C¹` prior statements
  (`c1CubeS_of_prior`, `c1CubeA_of_prior`), and from the weighted tubes (`c1CubeS_of_tube`,
  `c1CubeA_of_tube`, through `N7bT.e1Sw`, `N7bT.e1w`; `p*_{BA} ≤ p_max` from the `crit` field).
* **The obligations of the checks, Lean-checked**: `PairChecksS`, `PairChecksA` (one pair tube) and
  `RootBoxChecks` (the three pair tubes of the windows `J_N`, `J_I` and the two extractions), with
  `RootBoxChecks.hN1Pair : HN1Pair` and `RootBoxChecks.hN3Pair : HN3Pair` (through
  `hN1Pair_of_DD`, `hN3Pair_of_DD`). The data (`PairDataS`, `PairDataA`) and the proof of the
  checks for concrete rationals are in `RootBoxDataCert.lean` and `CertCheckRootbox.lean`.

Paper: the thresholds of Proposition 8 (`nprop:alleq`), N1, N3 (`nlem:singleCrossing`).
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

noncomputable section

/-! ## 1. P5: assembly -/

/-- **P5-S**: `DDAtZero eS0` on `[a, b]` around the derived centre at `v = 0` from
the clock-1 cube, the `q` bridge, the `w`-face inequalities and the limit gap (N1
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`). -/
theorem ddS : DDSStatement := by
  intro a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab hc hcube hbq hP hcp
  exact ddAtZeroS (Zw := ZwS c) (Zw' := ZwS' c) ha hP.consts.1.le (zwSDeriv c hc)
    (fun ρ₁ h1 ρ₂ h2 hlt => hbdS a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab hc
      hcube (bridgeS a b qlo qhi πlo πhi ha hbq) hP ρ₁ h1 ρ₂ h2 hlt)
    (hlimS a b qlo qhi πlo πhi θ c ha hbq hcp)

/-- **P5-A**: as `ddS` for the asymmetric pair tube (`nlem:singleCrossing`). -/
theorem ddA : DDAStatement := by
  intro a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab hc hcube hbq hP hcp
  exact ddAtZeroA (Zw := ZwA c) (Zw' := ZwA' c) ha hP.consts.1.le (zwADeriv c hc)
    (fun ρ₁ h1 ρ₂ h2 hlt => hbdA a b hmax qlo qhi πlo πhi θ₁ θ₀ μ L θ c De DW Dw ha hab hc
      hcube (bridgeA a b qlo qhi πlo πhi ha hbq) hP ρ₁ h1 ρ₂ h2 hlt)
    (hlimA a b qlo qhi πlo πhi θ c ha hbq hcp)

/-! ## 2. P6: the clock-1 cubes from the `C¹` tubes -/

/-- **P6-S**: `C1CubeS` from `N7bT.C1PriorStatementS` on `[a, b]` (`a > 0`) with
`θ′ ≤ θ₁` (Proposition 2 `prop:uniqeq`). -/
theorem c1CubeS_of_prior {a b θ₁ : ℝ} {c : TubeCenter 4} {pmax θ' : ℝ → ℝ} (ha : 0 < a)
    (h : N7bT.C1PriorStatementS (Icc a b) c pmax θ') (hθ : ∀ ρ ∈ Icc a b, θ' ρ ≤ θ₁) :
    C1CubeS a b c θ₁ := fun ρ hρ p hp i =>
  ((h ρ hρ (ha.trans_le hρ.1)).2 p hp i).trans (hθ ρ hρ)

/-- **P6-A**: `C1CubeA` from `N7bT.C1PriorStatement` on `[a, b]` with
`p*_{BA} ≤ p_max` and `θ′ ≤ θ₁` (below `p*_{BA}` the true slopes `tslope*` are `slope*`;
Proposition 4 `prop:uniqeq1p`). -/
theorem c1CubeA_of_prior {a b θ₁ : ℝ} {c : TubeCenter 6} {pmax θ' : ℝ → ℝ} (ha : 0 < a)
    (h : N7bT.C1PriorStatement (Icc a b) c pmax θ')
    (hpm : ∀ ρ ∈ Icc a b, pStarA ρ ≤ pmax ρ) (hθ : ∀ ρ ∈ Icc a b, θ' ρ ≤ θ₁) :
    C1CubeA a b c θ₁ := by
  intro ρ hρ p hp i
  have hρ0 : 0 < ρ := ha.trans_le hρ.1
  have hne : p ≠ pStarA ρ := hp.2.ne
  have h1 := h ρ hρ hρ0 p ⟨hp.1, hp.2.le.trans (hpm ρ hρ)⟩ (hp.2.trans (pStarA_lt_one hρ0)) i
  have heq : ![E1A ρ p, E1B ρ p, E0B ρ p, slopeA ρ p, N7b.slopeB ρ p, N7b.slope0B ρ p] i =
      N7bT.stA6 ρ p i := by
    fin_cases i <;> simp [N7bT.stA6, N7b.tslopeA, N7bT.tslopeB, N7bT.tslope0B, hne]
  rw [heq]
  exact h1.trans (hθ ρ hρ)

/-- **P6-S from the weighted tube** (design (W); `N7bT.e1Sw`; Proposition 2 `prop:uniqeq`). -/
theorem c1CubeS_of_tube {d : Fin 4 → ℝ} (hd : ∀ i, 0 < d i) {a b θ₁ : ℝ} {c : TubeCenter 4}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (ha : 0 < a) (hc : c.IsDeriv)
    (hT : TubeIneqs (N7bT.symSEw d) (Icc a b) c pmax θ₀ μ θ' R)
    (hθ : ∀ ρ ∈ Icc a b, θ' ρ ≤ θ₁) : C1CubeS a b c θ₁ :=
  c1CubeS_of_prior ha (N7bT.e1Sw hd _ c pmax θ₀ μ θ' R hc hT) hθ

/-- **P6-A from the weighted tube** (design (W); `N7bT.e1w`, and `p*_{BA} ≤ p_max`
from the tube's `crit` field, `N7bT.pStarA_le_pmax_t`; Proposition 4 `prop:uniqeq1p`). -/
theorem c1CubeA_of_tube {d : Fin 6 → ℝ} (hd : ∀ i, 0 < d i) {a b θ₁ : ℝ} {c : TubeCenter 6}
    {pmax θ₀ μ θ' R : ℝ → ℝ} (ha : 0 < a) (hc : c.IsDeriv)
    (hT : TubeIneqs (N7bT.symAEw d) (Icc a b) c pmax θ₀ μ θ' R)
    (hθ : ∀ ρ ∈ Icc a b, θ' ρ ≤ θ₁) : C1CubeA a b c θ₁ :=
  c1CubeA_of_prior ha (N7bT.e1w hd _ c pmax θ₀ μ θ' R hc hT)
    (fun _ hρ => N7bT.pStarA_le_pmax_t hT hρ (ha.trans_le hρ.1)) hθ

/-- The clock-1 centre at `p = 0` (first three coordinates; the `Z1` of `hN3Pair_of_DD`;
`prop:IR`). -/
def Z1A (c : TubeCenter 6) (ρ : ℝ) : Fin 3 → ℝ := ![c.Z 0 ρ 0, c.Z 0 ρ 1, c.Z 0 ρ 2]

/-- The `w` centre at `v = 0`, explicit (the `ZA` of `hN3Pair_of_DD`; `nlem:singleCrossing`). -/
def ZA0 (c : TubeCenter 6) (ρ₁ h : ℝ) : Fin 3 → ℝ :=
  ![(c.Z 0 (ρ₁ + h) 0 - c.Z 0 ρ₁ 0) / h, (c.Z 0 (ρ₁ + h) 1 - c.Z 0 ρ₁ 1) / h,
    (c.Z 0 (ρ₁ + h) 2 - c.Z 0 ρ₁ 2) / h]

/-- `ZwA` at `v = 0` is `ZA0` (`nlem:singleCrossing`). -/
theorem zwA_zero (c : TubeCenter 6) (ρ₁ h : ℝ) : ZwA c ρ₁ h 0 = ZA0 c ρ₁ h := by
  funext i
  fin_cases i <;> simp [ZwA, ZwQA, ZA0]

/-- `ZwS` at `v = 0`, first coordinate, explicit (`nlem:singleCrossing`). -/
theorem zwS_zero (c : TubeCenter 4) (ρ₁ h : ℝ) :
    ZwS c ρ₁ h 0 0 = (c.Z 0 (ρ₁ + h) 0 - c.Z 0 ρ₁ 0) / h := by
  simp [ZwS, ZwQS]

/-- The clock-1 cube at `p = 0` encloses the starting efforts `eA0` (`0 < p*_{BA}`; Proposition 4
`prop:uniqeq1p`). -/
theorem eA0_cube {a b θ₁ : ℝ} {c : TubeCenter 6} (ha : 0 < a) (h : C1CubeA a b c θ₁) :
    ∀ ρ ∈ Icc a b, ∀ i, |eA0 ρ i - Z1A c ρ i| ≤ θ₁ := by
  intro ρ hρ i
  have hp : (0 : ℝ) ∈ Ico 0 (pStarA ρ) := ⟨le_rfl, pStarA_pos (ha.trans_le hρ.1)⟩
  fin_cases i
  · simpa [eA0, Z1A] using h ρ hρ 0 hp 0
  · simpa [eA0, Z1A] using h ρ hρ 0 hp 1
  · simpa [eA0, Z1A] using h ρ hρ 0 hp 2

/-! ## 3. The checker's obligations (the field list of P7), Lean-checked -/

/-- The data of one symmetric pair tube: weights `d` and centre `c` of the clock-1 `C¹` tube
(`TubeIneqs (N7bT.symSEw d)`), its cube radius `θ₁`, the `q` boxes of the bridge, the `w`-face
constants `θ₀w, μw, L, θ` and the Jacobian blocks of `hwS` (`nlem:singleCrossing`). -/
structure PairDataS where
  d : Fin 4 → ℝ
  c : TubeCenter 4
  pmax : ℝ → ℝ
  θ₀ : ℝ → ℝ
  μ : ℝ → ℝ
  θ' : ℝ → ℝ
  R : ℝ → ℝ
  θ₁ : ℝ
  qlo : ℝ
  qhi : ℝ
  πlo : ℝ
  πhi : ℝ
  θ₀w : ℝ
  μw : ℝ
  L : ℝ
  θ : ℝ
  De : BlockS
  DW : BlockS
  Dw : BlockS

/-- The data of one asymmetric pair tube (as `PairDataS`; `TubeIneqs (N7bT.symAEw d)`;
`nlem:singleCrossing`). -/
structure PairDataA where
  d : Fin 6 → ℝ
  c : TubeCenter 6
  pmax : ℝ → ℝ
  θ₀ : ℝ → ℝ
  μ : ℝ → ℝ
  θ' : ℝ → ℝ
  R : ℝ → ℝ
  θ₁ : ℝ
  qlo : ℝ
  qhi : ℝ
  πlo : ℝ
  πhi : ℝ
  θ₀w : ℝ
  μw : ℝ
  L : ℝ
  θ : ℝ
  De : BlockA
  DW : BlockA
  Dw : BlockA

/-- **What the checker verifies for one symmetric pair tube on `[a, b]`**
(design (W)). `tube` is obtained from the box checks by `N7bT.tubeIneqsSEw_of_box` (fields
`residual`, `repulsion` = `WGershTest d` of `(N7bT.symSEw d).J`, (H4), `N7bT.CritQSE`; N1
`nlem:singleCrossing`). -/
structure PairChecksS (a b hmax : ℝ) (D : PairDataS) : Prop where
  d_pos : ∀ i, 0 < D.d i
  c_deriv : D.c.IsDeriv
  tube : TubeIneqs (N7bT.symSEw D.d) (Icc a b) D.c D.pmax D.θ₀ D.μ D.θ' D.R
  θ'_le : ∀ ρ ∈ Icc a b, D.θ' ρ ≤ D.θ₁
  bridge : BridgeQS a b D.qlo D.qhi D.πlo D.πhi
  pair : PairIneqsS a b hmax D.qlo D.qhi D.πlo D.πhi D.c D.θ₁ D.θ₀w D.μw D.L D.θ D.De D.DW D.Dw
  critPair : CritPairQS a b D.qlo D.qhi D.c D.θ

/-- **What the checker verifies for one asymmetric pair tube on `[a, b]`** (as `PairChecksS`;
`N7bT.tubeIneqsAEw_of_box`, `N7bT.CritQAE`; `nlem:singleCrossing`). -/
structure PairChecksA (a b hmax : ℝ) (D : PairDataA) : Prop where
  d_pos : ∀ i, 0 < D.d i
  c_deriv : D.c.IsDeriv
  tube : TubeIneqs (N7bT.symAEw D.d) (Icc a b) D.c D.pmax D.θ₀ D.μ D.θ' D.R
  θ'_le : ∀ ρ ∈ Icc a b, D.θ' ρ ≤ D.θ₁
  bridge : BridgeQA a b D.qlo D.qhi D.πlo D.πhi
  pair : PairIneqsA a b hmax D.qlo D.qhi D.πlo D.πhi D.c D.θ₁ D.θ₀w D.μw D.L D.θ D.De D.DW D.Dw
  critPair : CritPairQA a b D.qlo D.qhi D.c D.θ

/-- One symmetric pair tube gives `DDAtZero eS0` (P6 then P5; `nlem:singleCrossing`). -/
theorem PairChecksS.dd {a b hmax : ℝ} {D : PairDataS} (h : PairChecksS a b hmax D) (ha : 0 < a)
    (hab : b - a ≤ hmax) : DDAtZero eS0 a b (fun ρ₁ h => ZwS D.c ρ₁ h 0) D.θ :=
  ddS a b hmax D.qlo D.qhi D.πlo D.πhi D.θ₁ D.θ₀w D.μw D.L D.θ D.c D.De D.DW D.Dw ha hab
    h.c_deriv (c1CubeS_of_tube h.d_pos ha h.c_deriv h.tube h.θ'_le) h.bridge h.pair h.critPair

/-- One asymmetric pair tube gives `DDAtZero eA0` (P6 then P5; `nlem:singleCrossing`). -/
theorem PairChecksA.dd {a b hmax : ℝ} {D : PairDataA} (h : PairChecksA a b hmax D) (ha : 0 < a)
    (hab : b - a ≤ hmax) : DDAtZero eA0 a b (fun ρ₁ h => ZwA D.c ρ₁ h 0) D.θ :=
  ddA a b hmax D.qlo D.qhi D.πlo D.πhi D.θ₁ D.θ₀w D.μw D.L D.θ D.c D.De D.DW D.Dw ha hab
    h.c_deriv (c1CubeA_of_tube h.d_pos ha h.c_deriv h.tube h.θ'_le) h.bridge h.pair h.critPair

/-- **The checker's obligations for the two root windows** (`J_N = [0.1113,
0.1114]`, `J_I = [0.1706, 0.1707]`, `h_max = 10⁻⁴`): pair tubes `S` (symmetric, `J_N`), `A`
(asymmetric, `J_N`), `I` (asymmetric, `J_I`), and the extraction inequalities of
`hN1Pair_of_DD` (`ext_N`, with the `w` centres at `v = 0` written out) and `hN3Pair_of_DD`
(`σ_pos`, `ext_I` on the clock-1 cube at `p = 0` and the `w` cube). Thresholds of Proposition 8
`nprop:alleq`, N1, N3 `nlem:singleCrossing`. -/
structure RootBoxChecks (S : PairDataS) (A I : PairDataA) (mN MN mI MI : ℝ) : Prop where
  tubeS : PairChecksS (1113 / 10000) (1114 / 10000) (1 / 10000) S
  tubeA : PairChecksA (1113 / 10000) (1114 / 10000) (1 / 10000) A
  tubeI : PairChecksA (1706 / 10000) (1707 / 10000) (1 / 10000) I
  mN_pos : 0 < mN
  ext_N : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1114 / 10000 - ρ₁),
    mN + S.θ + A.θ ≤
        (S.c.Z 0 (ρ₁ + h) 0 - S.c.Z 0 ρ₁ 0) / h - (A.c.Z 0 (ρ₁ + h) 0 - A.c.Z 0 ρ₁ 0) / h ∧
      (S.c.Z 0 (ρ₁ + h) 0 - S.c.Z 0 ρ₁ 0) / h - (A.c.Z 0 (ρ₁ + h) 0 - A.c.Z 0 ρ₁ 0) / h +
        S.θ + A.θ ≤ MN
  σ_pos : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ I.θ₁) →
    0 < sigmaI ρ (I.c.Z 0 ρ 0 + δ 0) (I.c.Z 0 ρ 1 + δ 1)
  mI_pos : 0 < mI
  ext_I : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1707 / 10000 - ρ₁),
    ∀ δ δw : Fin 3 → ℝ, (∀ i, |δ i| ≤ I.θ₁) → (∀ i, |δw i| ≤ I.θ) →
      mI ≤ -PiDD ρ₁ h (Z1A I.c ρ₁ + δ) (ZA0 I.c ρ₁ h + δw) ∧
        -PiDD ρ₁ h (Z1A I.c ρ₁ + δ) (ZA0 I.c ρ₁ h + δw) ≤ MI

/-- **`HN1Pair` from the checks** (N1, `nlem:singleCrossing`; `hN1Pair_of_DD` with the
pair tubes `S`, `A` on `J_N`). -/
theorem RootBoxChecks.hN1Pair {S : PairDataS} {A I : PairDataA} {mN MN mI MI : ℝ}
    (h : RootBoxChecks S A I mN MN mI MI) : HN1Pair := by
  refine hN1Pair_of_DD (m := mN) (M := MN) (h.tubeS.dd (by norm_num) (by norm_num))
    (h.tubeA.dd (by norm_num) (by norm_num)) h.mN_pos fun ρ₁ hρ₁ k hk => ?_
  have e2 : ZwA A.c ρ₁ k 0 0 = (A.c.Z 0 (ρ₁ + k) 0 - A.c.Z 0 ρ₁ 0) / k := by
    rw [zwA_zero]; rfl
  simp only [zwS_zero, e2]
  exact h.ext_N ρ₁ hρ₁ k hk

/-- **`HN3Pair` from the checks** (N3, `prop:IR`, `nlem:singleCrossing`;
`hN3Pair_of_DD` with the pair tube `I` on `J_I`, its clock-1 cube at `p = 0` by P6). -/
theorem RootBoxChecks.hN3Pair {S : PairDataS} {A I : PairDataA} {mN MN mI MI : ℝ}
    (h : RootBoxChecks S A I mN MN mI MI) : HN3Pair := by
  have hcube := c1CubeA_of_tube h.tubeI.d_pos (by norm_num) h.tubeI.c_deriv h.tubeI.tube
    h.tubeI.θ'_le
  refine hN3Pair_of_DD (Z1 := Z1A I.c) (ZA := fun ρ₁ k => ZwA I.c ρ₁ k 0) (m := mI) (M := MI)
    (eA0_cube (by norm_num) hcube) (h.tubeI.dd (by norm_num) (by norm_num))
    (fun ρ hρ δ hδ => by simpa [Z1A] using h.σ_pos ρ hρ δ hδ) h.mI_pos ?_
  intro ρ₁ hρ₁ k hk δ δw hδ hδw
  simp only [zwA_zero]
  exact h.ext_I ρ₁ hρ₁ k hk δ δw hδ hδw

end

end RevealingRR.RootBox
