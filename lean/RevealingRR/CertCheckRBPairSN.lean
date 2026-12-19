import RevealingRR.CertCheckRBLib
import RevealingRR.CertCheckTube

/-!
# `RootBox.Data_rootbox.Certificate`: `SN_pair_repulsion`, `SN_pair_coupling` in Lean

Generated file. Do not edit.
The `w`-face repulsion (plain Gershgorin of `(Dw + Dwᵀ)/2`) and the coupling bounds
`|De|, |DW| ≤ L` of the pair tube SN (Proposition 8 `nprop:alleq`, N1,
`nlem:singleCrossing`), from one affine kernel check (`chk`, 2 leaves, scale `P = 128`) of
`RBLib.pairGoalS rowsSN … core` on the box `ρ₁ ∈ [a, b]`, `h ∈ [0, 1/10000]` (closed: the divided
differences `zwEx`, `zpEx` are exact), `P₁`, `π`, `v ∈ [0, 1]`, `η ∈ [−1, 1]` (`δ = (θ/2) η`).
`core` reifies by `rfl` to the field bodies (the generated blocks `DeS`, `DWS`, `DwS` of
`TubeDataRootBox.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBPairSN

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.RBLib
  RevealingRR.CertCheck.TubeCert RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- The core goal (env `[zp1, zp0, zw1, zw0, rho1, h, P1, pi, v, ee0, ee1, eW0, eW1, ew0, ew1]`). -/
def core : Goal :=
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsSN 0) (.add (.mul (.mul (.var 8) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 87) (.nat 100000000000)) (.nat 2)) (.var 9)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsSN 1) (.add (.mul (.mul (.var 9) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 87) (.nat 100000000000)) (.nat 2)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsSN 2) (.add (.mul (.mul (.var 10) (.var 8)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 87) (.nat 100000000000)) (.nat 2)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsSN 3) (.add (.mul (.mul (.var 11) (.var 9)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 87) (.nat 100000000000)) (.nat 2)) (.var 15)))
  (.lett (.add (.var 7) (.mul (.div (.div .one (.nat 100000)) (.nat 2)) (.var 17)))
  (.lett (.add (.var 7) (.mul (.div (.div .one (.nat 100000)) (.nat 2)) (.var 19)))
  (.lett (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.sub (.add (.sub (.add (.add (.sub (.add (.add (.add (.add (.var 12) (.mul (.var 12) (.var 1))) (.mul (.var 5) (.var 13))) (.mul (.var 11) (.var 13))) (.mul (.var 13) (.var 10))) (.mul (.mul (.mul (.nat 2) (.var 12)) (.var 13)) (.var 14))) (.mul (.mul (.var 12) (.var 14)) (.var 7))) (.mul (.mul (.mul (.nat 2) (.var 14)) (.var 1)) (.pow (.var 12) 2))) (.mul (.mul (.var 7) (.pow (.var 12) 2)) (.pow (.var 14) 2))) (.mul (.mul (.var 11) (.var 13)) (.var 1))) (.mul (.mul (.var 11) (.var 14)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.var 12) (.var 3)) (.var 13)) (.var 14))) (.mul (.mul (.mul (.mul (.nat 4) (.var 12)) (.var 5)) (.var 13)) (.var 14))) (.mul (.mul (.mul (.mul (.nat 2) (.var 3)) (.var 13)) (.pow (.var 12) 2)) (.pow (.var 14) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 5)) (.var 11)) (.var 14)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.var 11) (.var 13)) (.var 14)) (.var 7))) (.mul (.mul (.mul (.mul (.nat 2) (.var 14)) (.var 1)) (.pow (.var 11) 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.var 7) (.pow (.var 11) 2)) (.pow (.var 13) 2)) (.pow (.var 14) 2))) (.mul (.mul (.mul (.mul (.var 12) (.var 3)) (.var 11)) (.pow (.var 13) 2)) (.pow (.var 14) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 4) (.var 12)) (.var 11)) (.var 13)) (.var 14)) (.var 1))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 12)) (.var 11)) (.var 13)) (.var 7)) (.pow (.var 14) 2)))
  (.lett (.add (.add (.add (.neg (.var 8)) (.mul (.mul (.var 13) (.var 15)) (.var 8))) (.mul (.mul (.mul (.var 13) (.var 4)) (.var 14)) (.var 15))) (.mul (.mul (.mul (.var 12) (.var 14)) (.var 15)) (.var 8)))
  (.lett (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.mul (.neg (.var 14)) (.var 3)) (.mul (.var 7) (.var 15))) (.mul (.mul (.var 14) (.var 16)) (.var 8))) (.mul (.mul (.var 16) (.var 2)) (.pow (.var 14) 2))) (.mul (.mul (.var 8) (.pow (.var 14) 2)) (.pow (.var 16) 2))) (.mul (.mul (.var 13) (.var 15)) (.var 3))) (.mul (.mul (.mul (.var 14) (.var 4)) (.var 15)) (.var 16))) (.mul (.mul (.mul (.mul (.nat 2) (.var 14)) (.var 6)) (.var 15)) (.var 16))) (.mul (.mul (.mul (.mul (.nat 2) (.var 4)) (.var 15)) (.pow (.var 14) 2)) (.pow (.var 16) 2))) (.mul (.mul (.mul (.var 6) (.var 13)) (.var 16)) (.pow (.var 15) 2))) (.mul (.mul (.mul (.var 13) (.var 15)) (.var 16)) (.var 8))) (.mul (.mul (.mul (.var 16) (.var 2)) (.pow (.var 13) 2)) (.pow (.var 15) 2))) (.mul (.mul (.mul (.var 8) (.pow (.var 13) 2)) (.pow (.var 15) 2)) (.pow (.var 16) 2))) (.mul (.mul (.mul (.mul (.var 14) (.var 4)) (.var 13)) (.pow (.var 15) 2)) (.pow (.var 16) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 14)) (.var 13)) (.var 15)) (.var 16)) (.var 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 14)) (.var 13)) (.var 15)) (.var 8)) (.pow (.var 16) 2)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.var 15) (.var 9)) (.mul (.var 15) (.var 3))) (.mul (.var 7) (.var 16))) (.mul (.var 14) (.var 16))) (.mul (.var 16) (.var 13))) (.mul (.mul (.var 15) (.var 17)) (.var 9))) (.mul (.mul (.var 17) (.var 4)) (.pow (.var 15) 2))) (.mul (.mul (.var 14) (.var 16)) (.var 3))) (.mul (.mul (.mul (.var 15) (.var 5)) (.var 16)) (.var 17))) (.mul (.mul (.mul (.mul (.nat 2) (.var 15)) (.var 8)) (.var 16)) (.var 17))) (.mul (.mul (.mul (.var 8) (.var 14)) (.var 17)) (.pow (.var 16) 2))) (.mul (.mul (.mul (.var 14) (.var 16)) (.var 17)) (.var 9))) (.mul (.mul (.mul (.var 17) (.var 4)) (.pow (.var 14) 2)) (.pow (.var 16) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 15)) (.var 14)) (.var 16)) (.var 17)) (.var 4)))
  (.lett (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.neg (.var 16)) (.var 4)) (.mul (.mul (.var 18) (.var 5)) (.pow (.var 16) 2))) (.mul (.mul (.var 18) (.var 4)) (.pow (.var 16) 2))) (.mul (.mul (.var 5) (.pow (.var 16) 3)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.var 16) (.var 9)) (.var 17)) (.var 18))) (.mul (.mul (.mul (.var 16) (.var 8)) (.var 17)) (.var 18))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 17)) (.pow (.var 16) 2)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.mul (.var 16) (.var 9)) (.var 15)) (.pow (.var 17) 2)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.mul (.var 16) (.var 15)) (.var 17)) (.var 18)) (.var 5))) (.mul (.mul (.mul (.mul (.var 16) (.var 15)) (.var 17)) (.var 18)) (.var 4))) (.mul (.mul (.mul (.mul (.var 16) (.var 5)) (.pow (.var 15) 2)) (.pow (.var 17) 2)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 15)) (.var 17)) (.var 5)) (.pow (.var 16) 2)) (.pow (.var 18) 2)))
  (.lett (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.neg (.var 17)) (.var 5)) (.mul (.mul (.var 19) (.var 6)) (.pow (.var 17) 2))) (.mul (.mul (.var 19) (.var 5)) (.pow (.var 17) 2))) (.mul (.mul (.var 6) (.pow (.var 17) 3)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 17) (.var 10)) (.var 18)) (.var 19))) (.mul (.mul (.mul (.var 17) (.var 9)) (.var 18)) (.var 19))) (.mul (.mul (.mul (.mul (.nat 2) (.var 10)) (.var 18)) (.pow (.var 17) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.mul (.var 17) (.var 10)) (.var 16)) (.pow (.var 18) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.mul (.var 17) (.var 16)) (.var 18)) (.var 19)) (.var 6))) (.mul (.mul (.mul (.mul (.var 17) (.var 16)) (.var 18)) (.var 19)) (.var 5))) (.mul (.mul (.mul (.mul (.var 17) (.var 6)) (.pow (.var 16) 2)) (.pow (.var 18) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 16)) (.var 18)) (.var 6)) (.pow (.var 17) 2)) (.pow (.var 19) 2)))
  (.lett (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.add (.add (.sub (.add (.add (.mul (.var 18) (.var 11)) (.mul (.var 18) (.var 17))) (.mul (.var 18) (.var 16))) (.mul (.var 20) (.pow (.var 18) 2))) (.mul (.var 19) (.pow (.var 17) 2))) (.mul (.mul (.var 18) (.var 17)) (.var 7))) (.mul (.mul (.var 9) (.var 20)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.nat 2) (.var 11)) (.var 20)) (.pow (.var 18) 2))) (.mul (.mul (.var 9) (.pow (.var 18) 3)) (.pow (.var 20) 2))) (.mul (.mul (.var 11) (.var 17)) (.var 19))) (.mul (.mul (.var 17) (.var 19)) (.var 16))) (.mul (.mul (.var 19) (.var 7)) (.pow (.var 17) 2))) (.mul (.mul (.var 20) (.pow (.var 17) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 17)) (.var 19)) (.var 20))) (.mul (.mul (.mul (.var 18) (.var 17)) (.var 20)) (.var 13))) (.mul (.mul (.mul (.mul (.nat 2) (.var 17)) (.var 20)) (.var 7)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.var 17) (.var 13)) (.pow (.var 18) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 11)) (.var 20)) (.pow (.var 17) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 19) (.var 20)) (.var 13)) (.pow (.var 17) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 20)) (.var 7)) (.pow (.var 17) 3)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 13) (.pow (.var 17) 3)) (.pow (.var 19) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.var 18) (.var 9)) (.var 17)) (.var 19)) (.var 20))) (.mul (.mul (.mul (.mul (.var 18) (.var 9)) (.pow (.var 17) 2)) (.pow (.var 19) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 4) (.var 18)) (.var 11)) (.var 17)) (.var 19)) (.var 20))) (.mul (.mul (.mul (.mul (.mul (.nat 4) (.var 18)) (.var 19)) (.var 20)) (.var 7)) (.pow (.var 17) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 19)) (.var 13)) (.pow (.var 17) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 17)) (.var 19)) (.pow (.var 18) 2)) (.pow (.var 20) 2)))
  (.lett (.add (.add (.add (.add (.sub (.mul (.neg (.var 19)) (.var 10)) (.mul (.var 18) (.var 14))) (.mul (.mul (.var 10) (.var 21)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 19) (.var 18)) (.var 21)) (.var 14))) (.mul (.mul (.mul (.var 20) (.var 21)) (.var 14)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.mul (.var 19) (.var 10)) (.var 18)) (.var 20)) (.var 21)))
  (.lett (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.sub (.mul (.neg (.var 20)) (.var 13)) (.mul (.mul (.var 20) (.var 19)) (.var 9))) (.mul (.mul (.var 10) (.var 22)) (.pow (.var 20) 2))) (.mul (.mul (.var 12) (.var 22)) (.pow (.var 20) 2))) (.mul (.mul (.var 10) (.pow (.var 20) 3)) (.pow (.var 22) 2))) (.mul (.mul (.var 13) (.var 19)) (.var 21))) (.mul (.mul (.var 21) (.var 9)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 20) (.var 19)) (.var 22)) (.var 14))) (.mul (.mul (.mul (.var 19) (.var 22)) (.var 8)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.var 19) (.var 14)) (.pow (.var 20) 2)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.var 12) (.var 22)) (.pow (.var 19) 2)) (.pow (.var 21) 2))) (.mul (.mul (.mul (.var 21) (.var 22)) (.var 14)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 22) (.var 8)) (.pow (.var 19) 3)) (.pow (.var 21) 2))) (.mul (.mul (.mul (.var 14) (.pow (.var 19) 3)) (.pow (.var 21) 2)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.mul (.var 20) (.var 10)) (.var 19)) (.var 21)) (.var 22))) (.mul (.mul (.mul (.mul (.var 20) (.var 10)) (.pow (.var 19) 2)) (.pow (.var 21) 2)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 20)) (.var 12)) (.var 19)) (.var 21)) (.var 22))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 20)) (.var 21)) (.var 22)) (.var 8)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 20)) (.var 21)) (.var 14)) (.pow (.var 19) 2)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 10)) (.var 19)) (.var 21)) (.pow (.var 20) 2)) (.pow (.var 22) 2)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.mul (.neg (.var 21)) (.var 11)) (.mul (.var 21) (.var 13))) (.mul (.var 21) (.var 20))) (.mul (.var 21) (.var 19))) (.mul (.var 20) (.var 15))) (.mul (.var 22) (.pow (.var 20) 2))) (.mul (.mul (.var 21) (.var 20)) (.var 9))) (.mul (.mul (.var 11) (.var 23)) (.pow (.var 21) 2))) (.mul (.mul (.var 14) (.var 23)) (.pow (.var 21) 2))) (.mul (.mul (.var 13) (.var 20)) (.var 22))) (.mul (.mul (.var 20) (.var 22)) (.var 19))) (.mul (.mul (.var 22) (.var 9)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.var 21) (.var 20)) (.var 23)) (.var 15))) (.mul (.mul (.mul (.var 20) (.var 23)) (.var 10)) (.pow (.var 21) 2))) (.mul (.mul (.mul (.var 14) (.var 23)) (.pow (.var 20) 2)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.var 22) (.var 23)) (.var 15)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.var 23) (.var 10)) (.pow (.var 20) 3)) (.pow (.var 22) 2))) (.mul (.mul (.mul (.mul (.var 21) (.var 11)) (.var 20)) (.var 22)) (.var 23))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 21)) (.var 14)) (.var 20)) (.var 22)) (.var 23))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 21)) (.var 22)) (.var 23)) (.var 10)) (.pow (.var 20) 2)))
  (.and (.and (.pos (.sub (.sub (.div (.add (.var 3) (.var 3)) (.nat 2)) (.div (.nat 17) (.nat 200))) (.abs (.div (.add (.var 2) (.var 1)) (.nat 2)))))
  (.pos (.sub (.sub (.div (.add (.var 0) (.var 0)) (.nat 2)) (.div (.nat 17) (.nat 200))) (.abs (.div (.add (.var 1) (.var 2)) (.nat 2))))))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 9)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 9))))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 5)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 5))))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 8)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 8))))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 16) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 7)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 7))))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 16) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 6)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 6))))
  (.and (.pos (.sub (.div (.nat 16) (.nat 25)) (.var 4)))
  (.pos (.add (.div (.nat 16) (.nat 25)) (.var 4))))))))))))))))))))))))))))

/-- The goal: the divided differences `zwEx`, `zpEx` bound in front of `core`. -/
def G : Goal :=
  pairGoalS rowsSN (5174917 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) core

def box0 : List Ball :=
  [⟨37890441556646497906646762537527390346, 0, 17014118346046923173168730371588412, 0⟩, ⟨17014118346046923173168730371588411, 0, 17014118346046923173168730371588412, 0⟩, ⟨176085218831725838764542358189771861258, 0, 8081706214372288507255146926504497, 0⟩, ⟨0, 159965039277698566981815086080637077364, 25521177519070384759753095557382617, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

def T : Tree :=
  (.node 4 .leaf .leaf)

theorem chk : checkGA 128 G T box0 = true := by decide +kernel

/-- Both fields at once (one kernel check). -/
theorem pair_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ,
    (∀ i, |δe i| ≤ θ₁SN / 2) → (∀ i, |δW i| ≤ θ₁SN / 2) → (∀ i, |δw i| ≤ θSN / 2) →
    (GershTest (fun i j => (DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j + DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) j i) / 2) μwSN) ∧
      (∀ i j, |DeS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN ∧ |DWS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN) :=
  pairS_of rowsSN (pmax := pmaxSN) (ρa' := ρaSN) (ρb' := ρbSN) (pm := (5174917 / 10000000 : ℚ)) (ρa := (1113 / 10000 : ℚ))
    (ρb := (223 / 2000 : ℚ)) (by norm_num [pmaxSN]) (by norm_num [ρaSN]) (by norm_num [ρbSN]) (by norm_num) (by norm_num)
    (1113 / 10000) (1114 / 10000) (1 / 10000) qloSN qhiSN πloSN πhiSN θ₁SN θSN core
    (fun ρ₁ h P₁ π v δe δW δw => (GershTest (fun i j => (DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j + DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) j i) / 2) μwSN) ∧
      (∀ i j, |DeS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN ∧ |DWS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN))
    (by
      intro ρ₁ h P₁ π v ηe ηW ηw hc
      obtain ⟨⟨r0, r1⟩, c0, c1, c2, c3, c4, c5, c6, c7⟩ := hc
      exact ⟨gersh2_of r0 r1, fin2_all _ ⟨absle_of c0, absle_of c1⟩ ⟨absle_of c2, absle_of c3⟩ ⟨absle_of c4, absle_of c5⟩ ⟨absle_of c6, absle_of c7⟩⟩)
    (fun ρ₁ h P₁ π v x0 x1 x2 x3 x4 x5 hρ hh hP hπ hv hx0 hx1 hx2 hx3 hx4 hx5 =>
      checkGA_sound 128 G T box0 chk [ρ₁, h, P₁, π, v, x0, x1, x2, x3, x4, x5]
        (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hh.1 hh.2) <|
        .cons (mem_of_bounds (by norm_num [qloSN]) (by norm_num [qhiSN]) hP.1 hP.2) <|
        .cons (mem_of_bounds (by norm_num [πloSN]) (by norm_num [πhiSN]) hπ.1 hπ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hv.1 hv.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx0.1 hx0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx1.1 hx1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx2.1 hx2.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx3.1 hx3.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx4.1 hx4.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx5.1 hx5.2) <| .nil))

/-- **`SN_pair_repulsion`**, the certificate field verbatim, proved in Lean. -/
theorem repulsion_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ,
    (∀ i, |δe i| ≤ θ₁SN / 2) → (∀ i, |δW i| ≤ θ₁SN / 2) → (∀ i, |δw i| ≤ θSN / 2) →
    GershTest (fun i j => (DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j + DwS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) j i) / 2) μwSN :=
  fun ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw =>
    (pair_field ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw).1

/-- **`SN_pair_coupling`**, the certificate field verbatim, proved in Lean. -/
theorem coupling_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ,
    (∀ i, |δe i| ≤ θ₁SN / 2) → (∀ i, |δW i| ≤ θ₁SN / 2) → (∀ i, |δw i| ≤ θSN / 2) →
    ∀ i j, |DeS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN ∧ |DWS ρ₁ h P₁ π v (ZeS cSN ρ₁ P₁ v + δe) (ZWS cSN ρ₁ P₁ v + δW) (ZwQS cSN ρ₁ h P₁ π v + δw) (ZwQS' cSN ρ₁ h P₁ π v) i j| ≤ LSN :=
  fun ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw =>
    (pair_field ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw).2

end RevealingRR.CertCheck.RBPairSN
