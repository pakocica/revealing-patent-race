import RevealingRR.TubeDataRootBox

/-!
# The root boxes of N1, N3 from the certified data: `RootBoxChecks`, `HN1Pair`, `HN3Pair`

Lean target `RootBox.RootBoxChecks` (`RootBoxAssembly.lean`). The thresholds of Proposition 8
(`nprop:alleq`), N1, N3 (`nlem:singleCrossing`, `prop:NR`, `prop:IR`).

* `Data_rootbox.Certificate`: the 24 inequalities of the certificate for the data of
  `TubeDataRootBox.lean`: per pair tube `SN`, `AN`, `AI` the clock-1 box checks (`tube.box`), the
  critical-point field (`tube.crit`), the bridge, the pair residual, repulsion and coupling, and
  the limit gap (`critPair`) (21); the extractions `ext_N`, `σ_pos`, `ext_I` (3).
* Proved here, not fields: the midpoint identities `midpointS : MidpointHwS DeS DWS DwS` and
  `midpointA : MidpointHwA DeA DWA DwA` (`fin_cases; simp only; field_simp; ring`), and the
  small rational fields (`d_pos`, `c_deriv` by `poly2Deriv`, the (H4) constants, `θ'_le`,
  `pair.consts`, `mN_pos`, `mI_pos`; `norm_num`).
* `Data_rootbox.toChecks : Certificate → RootBoxChecks dataSN dataAN dataAI mN MN mI MI`
  (`tube` by `N7bT.tubeIneqsSEw_of_box`, `N7bT.tubeIneqsAEw_of_box` with `N7bT.critQSE_of_nu`,
  `N7bT.critQAE_of_nu`), hence `Data_rootbox.hN1Pair : Certificate → HN1Pair` and
  `Data_rootbox.hN3Pair : Certificate → HN3Pair` (`RootBoxChecks.hN1Pair`, `.hN3Pair`).
-/

namespace RevealingRR.RootBox.Data_rootbox

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox

/-! ## 1. The midpoint identities at the data -/

set_option linter.unusedSimpArgs false in
/-- **Midpoint identity, symmetric blocks** (N1, `nlem:singleCrossing`; Proposition 8
`nprop:alleq`): the exact midpoint identity `MidpointHwS` of the generated blocks `DeS`, `DWS`,
`DwS` (`field_simp; ring` with `h ≠ 0`). -/
theorem midpointS : MidpointHwS DeS DWS DwS := by
  intro r h P k v e W w z de dW dw hh i
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, hwS, FS, FpS,
        Symmetric.F1, Symmetric.F0, Symmetric.Fp, DeS, DWS, DwS, Fin.sum_univ_two, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val',
        Matrix.cons_val_fin_one]
     field_simp
     ring)

set_option linter.unusedSimpArgs false in
/-- **Midpoint identity, asymmetric blocks** (N1, N3, `nlem:singleCrossing`;
Proposition 8 `nprop:alleq`): the exact midpoint identity `MidpointHwA` of the generated blocks `DeA`,
`DWA`, `DwA` (`field_simp; ring` with `h ≠ 0`). -/
theorem midpointA : MidpointHwA DeA DWA DwA := by
  intro r h P k v e W w z de dW dw hh i
  fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, hwA, FA, FpA,
        Asymmetric.F1A, Asymmetric.F1B, Asymmetric.F0B, Asymmetric.Fp, DeA, DWA, DwA,
        Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Matrix.empty_val', Matrix.cons_val_fin_one]
     field_simp
     ring)

/-! ## 2. The concrete data certificate -/

/-- **The root-box data certificate** (Proposition 8 `nprop:alleq`; N1, N3,
`nlem:singleCrossing`): the 24 inequalities of the certificate for the three pair
tubes and the two extractions of `TubeDataRootBox.lean`; each field is named after its entry
(`.` → `_`). The three `pair.midpoint` entries are not fields (`midpointS`,
`midpointA`). -/
structure Certificate : Prop where
  /-- `SN.tube.box`: the clock-1 `C¹` tube: residual and weighted repulsion. -/
  SN_tube_box : TubeBoxIneqs (N7bT.symSEw dSN) (Icc (1113 / 10000 : ℝ) (1114 / 10000)) cSN
    (fun _ => pmaxSN) (fun _ => θ₀SN) (fun _ => μSN) (fun _ => RSN)
  /-- `SN.tube.crit`: the clock-1 tube: the critical-point field. -/
  SN_tube_crit : N7bT.CritQSEnu (Icc (1113 / 10000 : ℝ) (1114 / 10000)) cSN (fun _ => pmaxSN)
    (fun _ => RSN)
  /-- `SN.bridge`: the `q` bridge. -/
  SN_bridge : BridgeQS (1113 / 10000) (1114 / 10000) qloSN qhiSN πloSN πhiSN
  /-- `SN.pair.residual`: the pair tube: the `w`-face residual. -/
  SN_pair_residual : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwS ρ₁ h P₁ π v
    (ZeS cSN ρ₁ P₁ v) (ZWS cSN ρ₁ P₁ v) (ZwQS cSN ρ₁ h P₁ π v) (ZwQS' cSN ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wSN ^ 2
  /-- `SN.pair.repulsion`: the pair tube: the `w`-face repulsion. -/
  SN_pair_repulsion : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ,
    (∀ i, |δe i| ≤ θ₁SN / 2) → (∀ i, |δW i| ≤ θ₁SN / 2) → (∀ i, |δw i| ≤ θSN / 2) → GershTest
    (fun i j => (DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW)
    (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j + DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe)
    (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) j i) / 2) μwSN
  /-- `SN.pair.coupling`: the pair tube: the coupling bounds. -/
  SN_pair_coupling : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ,
    (∀ i, |δe i| ≤ θ₁SN / 2) → (∀ i, |δW i| ≤ θ₁SN / 2) → (∀ i, |δw i| ≤ θSN / 2) → ∀ i j,
    |DeS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw)
    (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN ∧ |DWS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe)
    (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN
  /-- `SN.critPair`: the pair tube: the limit gap. -/
  SN_critPair : CritPairQS (1113 / 10000) (1114 / 10000) qloSN qhiSN cSN θSN
  /-- `AN.tube.box`: the clock-1 `C¹` tube: residual and weighted repulsion. -/
  AN_tube_box : TubeBoxIneqs (N7bT.symAEw dAN) (Icc (1113 / 10000 : ℝ) (1114 / 10000)) cAN
    (fun _ => pmaxAN) (fun _ => θ₀AN) (fun _ => μAN) (fun _ => RAN)
  /-- `AN.tube.crit`: the clock-1 tube: the critical-point field. -/
  AN_tube_crit : N7bT.CritQAEnu (Icc (1113 / 10000 : ℝ) (1114 / 10000)) cAN (fun _ => pmaxAN)
    (fun _ => RAN)
  /-- `AN.bridge`: the `q` bridge. -/
  AN_bridge : BridgeQA (1113 / 10000) (1114 / 10000) qloAN qhiAN πloAN πhiAN
  /-- `AN.pair.residual`: the pair tube: the `w`-face residual. -/
  AN_pair_residual : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwA ρ₁ h P₁ π v
    (ZeA cAN ρ₁ P₁ v) (ZWA cAN ρ₁ P₁ v) (ZwQA cAN ρ₁ h P₁ π v) (ZwQA' cAN ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wAN ^ 2
  /-- `AN.pair.repulsion`: the pair tube: the `w`-face repulsion. -/
  AN_pair_repulsion : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AN / 2) → (∀ i, |δW i| ≤ θ₁AN / 2) → (∀ i, |δw i| ≤ θAN / 2) → GershTest
    (fun i j => (DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW)
    (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j + DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe)
    (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) j i) / 2) μwAN
  /-- `AN.pair.coupling`: the pair tube: the coupling bounds. -/
  AN_pair_coupling : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AN / 2) → (∀ i, |δW i| ≤ θ₁AN / 2) → (∀ i, |δw i| ≤ θAN / 2) → ∀ i j,
    |DeA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw)
    (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN ∧ |DWA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe)
    (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN
  /-- `AN.critPair`: the pair tube: the limit gap. -/
  AN_critPair : CritPairQA (1113 / 10000) (1114 / 10000) qloAN qhiAN cAN θAN
  /-- `AI.tube.box`: the clock-1 `C¹` tube: residual and weighted repulsion. -/
  AI_tube_box : TubeBoxIneqs (N7bT.symAEw dAI) (Icc (1706 / 10000 : ℝ) (1707 / 10000)) cAI
    (fun _ => pmaxAI) (fun _ => θ₀AI) (fun _ => μAI) (fun _ => RAI)
  /-- `AI.tube.crit`: the clock-1 tube: the critical-point field. -/
  AI_tube_crit : N7bT.CritQAEnu (Icc (1706 / 10000 : ℝ) (1707 / 10000)) cAI (fun _ => pmaxAI)
    (fun _ => RAI)
  /-- `AI.bridge`: the `q` bridge. -/
  AI_bridge : BridgeQA (1706 / 10000) (1707 / 10000) qloAI qhiAI πloAI πhiAI
  /-- `AI.pair.residual`: the pair tube: the `w`-face residual. -/
  AI_pair_residual : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAI qhiAI, ∀ π ∈ Icc πloAI πhiAI, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwA ρ₁ h P₁ π v
    (ZeA cAI ρ₁ P₁ v) (ZWA cAI ρ₁ P₁ v) (ZwQA cAI ρ₁ h P₁ π v) (ZwQA' cAI ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wAI ^ 2
  /-- `AI.pair.repulsion`: the pair tube: the `w`-face repulsion. -/
  AI_pair_repulsion : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAI qhiAI, ∀ π ∈ Icc πloAI πhiAI, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AI / 2) → (∀ i, |δW i| ≤ θ₁AI / 2) → (∀ i, |δw i| ≤ θAI / 2) → GershTest
    (fun i j => (DwA ρ₁ h P₁ π v (ZeA cAI ρ₁ P₁ v + δe) (ZWA cAI ρ₁ P₁ v + δW)
    (ZwQA cAI ρ₁ h P₁ π v + δw) (ZwQA' cAI ρ₁ h P₁ π v) i j + DwA ρ₁ h P₁ π v (ZeA cAI ρ₁ P₁ v + δe)
    (ZWA cAI ρ₁ P₁ v + δW) (ZwQA cAI ρ₁ h P₁ π v + δw) (ZwQA' cAI ρ₁ h P₁ π v) j i) / 2) μwAI
  /-- `AI.pair.coupling`: the pair tube: the coupling bounds. -/
  AI_pair_coupling : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAI qhiAI, ∀ π ∈ Icc πloAI πhiAI, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AI / 2) → (∀ i, |δW i| ≤ θ₁AI / 2) → (∀ i, |δw i| ≤ θAI / 2) → ∀ i j,
    |DeA ρ₁ h P₁ π v (ZeA cAI ρ₁ P₁ v + δe) (ZWA cAI ρ₁ P₁ v + δW) (ZwQA cAI ρ₁ h P₁ π v + δw)
    (ZwQA' cAI ρ₁ h P₁ π v) i j| ≤ LAI ∧ |DWA ρ₁ h P₁ π v (ZeA cAI ρ₁ P₁ v + δe)
    (ZWA cAI ρ₁ P₁ v + δW) (ZwQA cAI ρ₁ h P₁ π v + δw) (ZwQA' cAI ρ₁ h P₁ π v) i j| ≤ LAI
  /-- `AI.critPair`: the pair tube: the limit gap. -/
  AI_critPair : CritPairQA (1706 / 10000) (1707 / 10000) qloAI qhiAI cAI θAI
  /-- `ext_N`: the extraction of `HN1Pair` on `J_N`. -/
  ext_N : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1114 / 10000 - ρ₁), mN +
    θSN + θAN ≤ (cSN.Z 0 (ρ₁ + h) 0 - cSN.Z 0 ρ₁ 0) / h - (cAN.Z 0 (ρ₁ + h) 0 - cAN.Z 0 ρ₁ 0) / h ∧
    (cSN.Z 0 (ρ₁ + h) 0 - cSN.Z 0 ρ₁ 0) / h - (cAN.Z 0 (ρ₁ + h) 0 - cAN.Z 0 ρ₁ 0) / h + θSN + θAN ≤
    MN
  /-- `σ_pos`: `σ > 0` on `J_I` and the clock-1 cube. -/
  σ_pos : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ₁AI) → 0 <
    sigmaI ρ (cAI.Z 0 ρ 0 + δ 0) (cAI.Z 0 ρ 1 + δ 1)
  /-- `ext_I`: the extraction of `HN3Pair` on `J_I`. -/
  ext_I : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1707 / 10000 - ρ₁), ∀ δ
    δw : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ₁AI) → (∀ i, |δw i| ≤ θAI) → mI ≤ -PiDD ρ₁ h (Z1A cAI ρ₁ + δ)
    (ZA0 cAI ρ₁ h + δw) ∧ -PiDD ρ₁ h (Z1A cAI ρ₁ + δ) (ZA0 cAI ρ₁ h + δw) ≤ MI

/-! ## 3. `RootBoxChecks` and the two-point inputs -/

/-- **The checker's obligations at the data** (Proposition 8
`nprop:alleq`; N1, N3, `nlem:singleCrossing`): `RootBoxChecks` for the three pair tubes and
the extraction constants of `TubeDataRootBox.lean`, from the 24 certified fields, the midpoint
identities `midpointS`, `midpointA`, and the small rational fields (`norm_num`; `c_deriv` by
`poly2Deriv`; `tube` by `tubeIneqsSEw_of_box`/`tubeIneqsAEw_of_box` from the box field, (H4) and
`critQSE_of_nu`/`critQAE_of_nu` of the crit field). -/
theorem toChecks (h : Certificate) : RootBoxChecks dataSN dataAN dataAI mN MN mI MI where
  tubeS :=
    { d_pos := by intro i; fin_cases i <;> norm_num [dataSN, dSN]
      c_deriv := poly2Deriv _ _ _ _ _
      tube := tubeIneqsSEw_of_box h.SN_tube_box
        (fun _ _ => by norm_num [dataSN, θ'SN, RSN, θ₀SN, μSN])
        (critQSE_of_nu h.SN_tube_crit)
      θ'_le := fun _ _ => by norm_num [dataSN, θ'SN, θ₁SN]
      bridge := h.SN_bridge
      pair :=
        { midpoint := midpointS
          residual := h.SN_pair_residual
          repulsion := h.SN_pair_repulsion
          coupling := h.SN_pair_coupling
          consts := by norm_num [dataSN, θSN, θ₀wSN, LSN, θ₁SN, μwSN] }
      critPair := h.SN_critPair }
  tubeA :=
    { d_pos := by intro i; fin_cases i <;> norm_num [dataAN, dAN]
      c_deriv := poly2Deriv _ _ _ _ _
      tube := tubeIneqsAEw_of_box h.AN_tube_box
        (fun _ _ => by norm_num [dataAN, θ'AN, RAN, θ₀AN, μAN])
        (critQAE_of_nu h.AN_tube_crit)
      θ'_le := fun _ _ => by norm_num [dataAN, θ'AN, θ₁AN]
      bridge := h.AN_bridge
      pair :=
        { midpoint := midpointA
          residual := h.AN_pair_residual
          repulsion := h.AN_pair_repulsion
          coupling := h.AN_pair_coupling
          consts := by norm_num [dataAN, θAN, θ₀wAN, LAN, θ₁AN, μwAN] }
      critPair := h.AN_critPair }
  tubeI :=
    { d_pos := by intro i; fin_cases i <;> norm_num [dataAI, dAI]
      c_deriv := poly2Deriv _ _ _ _ _
      tube := tubeIneqsAEw_of_box h.AI_tube_box
        (fun _ _ => by norm_num [dataAI, θ'AI, RAI, θ₀AI, μAI])
        (critQAE_of_nu h.AI_tube_crit)
      θ'_le := fun _ _ => by norm_num [dataAI, θ'AI, θ₁AI]
      bridge := h.AI_bridge
      pair :=
        { midpoint := midpointA
          residual := h.AI_pair_residual
          repulsion := h.AI_pair_repulsion
          coupling := h.AI_pair_coupling
          consts := by norm_num [dataAI, θAI, θ₀wAI, LAI, θ₁AI, μwAI] }
      critPair := h.AI_critPair }
  mN_pos := by norm_num [mN]
  ext_N := h.ext_N
  σ_pos := h.σ_pos
  mI_pos := by norm_num [mI]
  ext_I := h.ext_I

/-- **The N1 root box in two-point form from the data** (`HN1Pair`, the replacement of `hN1_root`;
N1, `nlem:singleCrossing`, `prop:NR`; Proposition 8 `nprop:alleq`): `RootBoxChecks.hN1Pair` at
`toChecks`. -/
theorem hN1Pair (h : Certificate) : HN1Pair := (toChecks h).hN1Pair

/-- **The N3 root box in two-point form from the data** (`HN3Pair`, the replacement of `hN3_root`;
N3, `prop:IR`, `nlem:singleCrossing`; Proposition 8 `nprop:alleq`): `RootBoxChecks.hN3Pair` at
`toChecks`. -/
theorem hN3Pair (h : Certificate) : HN3Pair := (toChecks h).hN3Pair

end RevealingRR.RootBox.Data_rootbox
