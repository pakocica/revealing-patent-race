import RevealingRR.CertCheckRBLib
import RevealingRR.CertCheckTube

/-!
# `RootBox.Data_rootbox.Certificate`: `AN_pair_repulsion`, `AN_pair_coupling` in Lean

Generated file. Do not edit.
The `w`-face repulsion (plain Gershgorin of `(Dw + Dwᵀ)/2`) and the coupling bounds
`|De|, |DW| ≤ L` of the pair tube AN (Proposition 8 `nprop:alleq`, N1,
`nlem:singleCrossing`), from one affine kernel check (`chk`, 1 leaves, scale `P = 128`) of
`RBLib.pairGoalA rowsAN … core` on the box `ρ₁ ∈ [a, b]`, `h ∈ [0, 1/10000]` (closed: the divided
differences `zwEx`, `zpEx` are exact), `P₁`, `π`, `v ∈ [0, 1]`, `η ∈ [−1, 1]` (`δ = (θ/2) η`).
`core` reifies by `rfl` to the field bodies (the generated blocks `DeA`, `DWA`, `DwA` of
`TubeDataRootBox.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBPairAN

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.RBLib
  RevealingRR.CertCheck.TubeCert RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- The core goal (env `[zp2, zp1, zp0, zw2, zw1, zw0, rho1, h, P1, pi, v, ee0, ee1, ee2, eW0, eW1, eW2, ew0, ew1, ew2]`). -/
def core : Goal :=
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 0) (.add (.mul (.mul (.var 10) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 1) (.add (.mul (.mul (.var 11) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 2) (.add (.mul (.mul (.var 12) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 15)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 3) (.add (.mul (.mul (.var 13) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 9) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 17)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 4) (.add (.mul (.mul (.var 14) (.var 12)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 10) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 19)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAN 5) (.add (.mul (.mul (.var 15) (.var 13)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 11) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)) (.mul (.div (.div (.nat 7) (.nat 500000000000)) (.nat 2)) (.var 21)))
  (.lett (.add (.var 11) (.mul (.div (.div .one (.nat 100000)) (.nat 2)) (.var 23)))
  (.lett (.add (.var 11) (.mul (.div (.div .one (.nat 100000)) (.nat 2)) (.var 25)))
  (.lett (.add (.var 11) (.mul (.div (.div .one (.nat 100000)) (.nat 2)) (.var 27)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.var 17) (.mul (.var 17) (.var 2))) (.mul (.var 8) (.var 18))) (.mul (.var 16) (.var 18))) (.mul (.var 18) (.var 15))) (.mul (.mul (.var 19) (.var 1)) (.pow (.var 17) 2))) (.mul (.mul (.var 16) (.var 18)) (.var 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 17)) (.var 7)) (.var 18)) (.var 19))) (.mul (.mul (.mul (.var 7) (.var 16)) (.var 19)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.var 19) (.var 1)) (.pow (.var 16) 2)) (.pow (.var 18) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 17)) (.var 16)) (.var 18)) (.var 19)) (.var 1)))
  (.lett (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.add (.add (.sub (.sub (.add (.add (.mul (.mul (.mul (.neg (.nat 2)) (.var 18)) (.var 19)) (.var 20)) (.mul (.mul (.var 18) (.var 20)) (.var 12))) (.mul (.mul (.var 20) (.var 3)) (.pow (.var 18) 2))) (.mul (.mul (.var 12) (.pow (.var 18) 2)) (.pow (.var 20) 2))) (.mul (.mul (.var 17) (.var 20)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 18) (.var 6)) (.var 19)) (.var 20))) (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 9)) (.var 19)) (.var 20))) (.mul (.mul (.mul (.mul (.nat 2) (.var 6)) (.var 19)) (.pow (.var 18) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.var 9) (.var 17)) (.var 20)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 17) (.var 19)) (.var 20)) (.var 12))) (.mul (.mul (.mul (.var 20) (.var 3)) (.pow (.var 17) 2)) (.pow (.var 19) 2))) (.mul (.mul (.mul (.var 12) (.pow (.var 17) 2)) (.pow (.var 19) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.var 18) (.var 6)) (.var 17)) (.pow (.var 19) 2)) (.pow (.var 20) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 17)) (.var 19)) (.var 20)) (.var 3))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 17)) (.var 19)) (.var 12)) (.pow (.var 20) 2)))
  (.lett (.add (.add (.add (.neg (.var 13)) (.mul (.mul (.var 19) (.var 21)) (.var 13))) (.mul (.mul (.mul (.var 19) (.var 7)) (.var 20)) (.var 21))) (.mul (.mul (.mul (.var 18) (.var 20)) (.var 21)) (.var 13)))
  (.lett (.add (.add (.add (.neg (.var 21)) (.mul (.var 20) (.var 4))) (.mul (.var 10) (.var 21))) (.mul (.mul (.var 19) (.var 21)) (.var 4)))
  (.lett (.sub (.sub (.sub (.add (.sub (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.var 21) (.mul (.var 21) (.var 6))) (.mul (.var 21) (.var 5))) (.mul (.var 12) (.var 22))) (.mul (.var 11) (.var 22))) (.mul (.var 20) (.var 22))) (.mul (.var 22) (.var 19))) (.mul (.mul (.var 21) (.var 23)) (.var 14))) (.mul (.mul (.var 14) (.pow (.var 21) 2)) (.pow (.var 23) 2))) (.mul (.mul (.var 20) (.var 22)) (.var 6))) (.mul (.mul (.var 20) (.var 22)) (.var 5))) (.mul (.mul (.mul (.var 21) (.var 8)) (.var 22)) (.var 23))) (.mul (.mul (.mul (.mul (.nat 2) (.var 8)) (.var 22)) (.pow (.var 21) 2)) (.pow (.var 23) 2))) (.mul (.mul (.mul (.var 20) (.var 22)) (.var 23)) (.var 14))) (.mul (.mul (.mul (.var 14) (.pow (.var 20) 2)) (.pow (.var 22) 2)) (.pow (.var 23) 2))) (.mul (.mul (.mul (.mul (.var 21) (.var 8)) (.var 20)) (.pow (.var 22) 2)) (.pow (.var 23) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 21)) (.var 20)) (.var 22)) (.var 14)) (.pow (.var 23) 2)))
  (.lett (.add (.add (.add (.neg (.var 15)) (.mul (.mul (.var 22) (.var 24)) (.var 15))) (.mul (.mul (.mul (.var 22) (.var 9)) (.var 23)) (.var 24))) (.mul (.mul (.mul (.var 21) (.var 23)) (.var 24)) (.var 15)))
  (.lett (.add (.add (.mul (.var 23) (.var 6)) (.mul (.var 12) (.var 24))) (.mul (.mul (.var 22) (.var 24)) (.var 6)))
  (.lett (.sub (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.sub (.mul (.neg (.var 24)) (.var 8)) (.mul (.var 14) (.var 25))) (.mul (.mul (.var 24) (.var 26)) (.var 16))) (.mul (.mul (.var 16) (.pow (.var 24) 2)) (.pow (.var 26) 2))) (.mul (.mul (.var 23) (.var 25)) (.var 8))) (.mul (.mul (.mul (.var 24) (.var 10)) (.var 25)) (.var 26))) (.mul (.mul (.mul (.mul (.nat 2) (.var 10)) (.var 25)) (.pow (.var 24) 2)) (.pow (.var 26) 2))) (.mul (.mul (.mul (.var 23) (.var 25)) (.var 26)) (.var 16))) (.mul (.mul (.mul (.var 16) (.pow (.var 23) 2)) (.pow (.var 25) 2)) (.pow (.var 26) 2))) (.mul (.mul (.mul (.mul (.var 24) (.var 10)) (.var 23)) (.pow (.var 25) 2)) (.pow (.var 26) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 24)) (.var 23)) (.var 25)) (.var 16)) (.pow (.var 26) 2)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.var 25) (.var 17)) (.mul (.var 25) (.var 10))) (.mul (.var 25) (.var 8))) (.mul (.var 16) (.var 26))) (.mul (.var 14) (.var 26))) (.mul (.var 24) (.var 26))) (.mul (.var 26) (.var 23))) (.mul (.mul (.var 25) (.var 27)) (.var 17))) (.mul (.mul (.var 24) (.var 26)) (.var 10))) (.mul (.mul (.var 24) (.var 26)) (.var 8))) (.mul (.mul (.mul (.var 25) (.var 11)) (.var 26)) (.var 27))) (.mul (.mul (.mul (.var 24) (.var 26)) (.var 27)) (.var 17)))
  (.lett (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.neg (.var 26)) (.var 9)) (.mul (.mul (.var 28) (.var 10)) (.pow (.var 26) 2))) (.mul (.mul (.var 28) (.var 9)) (.pow (.var 26) 2))) (.mul (.mul (.var 10) (.pow (.var 26) 3)) (.pow (.var 28) 2))) (.mul (.mul (.mul (.var 26) (.var 16)) (.var 27)) (.var 28))) (.mul (.mul (.mul (.var 26) (.var 15)) (.var 27)) (.var 28))) (.mul (.mul (.mul (.mul (.nat 2) (.var 16)) (.var 27)) (.pow (.var 26) 2)) (.pow (.var 28) 2))) (.mul (.mul (.mul (.mul (.var 26) (.var 16)) (.var 25)) (.pow (.var 27) 2)) (.pow (.var 28) 2))) (.mul (.mul (.mul (.mul (.var 26) (.var 25)) (.var 27)) (.var 28)) (.var 10))) (.mul (.mul (.mul (.mul (.var 26) (.var 25)) (.var 27)) (.var 28)) (.var 9))) (.mul (.mul (.mul (.mul (.var 26) (.var 10)) (.pow (.var 25) 2)) (.pow (.var 27) 2)) (.pow (.var 28) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 25)) (.var 27)) (.var 10)) (.pow (.var 26) 2)) (.pow (.var 28) 2)))
  (.lett (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.neg (.var 27)) (.var 10)) (.mul (.mul (.var 29) (.var 11)) (.pow (.var 27) 2))) (.mul (.mul (.var 29) (.var 10)) (.pow (.var 27) 2))) (.mul (.mul (.var 11) (.pow (.var 27) 3)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.var 27) (.var 17)) (.var 28)) (.var 29))) (.mul (.mul (.mul (.var 27) (.var 16)) (.var 28)) (.var 29))) (.mul (.mul (.mul (.mul (.nat 2) (.var 17)) (.var 28)) (.pow (.var 27) 2)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.mul (.var 27) (.var 17)) (.var 26)) (.pow (.var 28) 2)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.mul (.var 27) (.var 26)) (.var 28)) (.var 29)) (.var 11))) (.mul (.mul (.mul (.mul (.var 27) (.var 26)) (.var 28)) (.var 29)) (.var 10))) (.mul (.mul (.mul (.mul (.var 27) (.var 11)) (.pow (.var 26) 2)) (.pow (.var 28) 2)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 26)) (.var 28)) (.var 11)) (.pow (.var 27) 2)) (.pow (.var 29) 2)))
  (.lett (.sub (.sub (.add (.add (.sub (.sub (.add (.add (.sub (.add (.add (.mul (.neg (.var 28)) (.var 11)) (.mul (.mul (.var 30) (.var 12)) (.pow (.var 28) 2))) (.mul (.mul (.var 30) (.var 11)) (.pow (.var 28) 2))) (.mul (.mul (.var 12) (.pow (.var 28) 3)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.var 28) (.var 18)) (.var 29)) (.var 30))) (.mul (.mul (.mul (.var 28) (.var 17)) (.var 29)) (.var 30))) (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 29)) (.pow (.var 28) 2)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.mul (.var 28) (.var 18)) (.var 27)) (.pow (.var 29) 2)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.mul (.var 28) (.var 27)) (.var 29)) (.var 30)) (.var 12))) (.mul (.mul (.mul (.mul (.var 28) (.var 27)) (.var 29)) (.var 30)) (.var 11))) (.mul (.mul (.mul (.mul (.var 28) (.var 12)) (.pow (.var 27) 2)) (.pow (.var 29) 2)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 27)) (.var 29)) (.var 12)) (.pow (.var 28) 2)) (.pow (.var 30) 2)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (.var 29) (.var 20)) (.mul (.var 29) (.var 28))) (.mul (.var 29) (.var 27))) (.mul (.var 30) (.pow (.var 28) 2))) (.mul (.mul (.var 29) (.var 28)) (.var 14))) (.mul (.mul (.var 19) (.var 31)) (.pow (.var 29) 2))) (.mul (.mul (.var 20) (.var 28)) (.var 30))) (.mul (.mul (.var 28) (.var 30)) (.var 27))) (.mul (.mul (.var 30) (.var 14)) (.pow (.var 28) 2))) (.mul (.mul (.mul (.var 28) (.var 31)) (.var 13)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.var 19) (.var 31)) (.pow (.var 28) 2)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.var 31) (.var 13)) (.pow (.var 28) 3)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 29)) (.var 19)) (.var 28)) (.var 30)) (.var 31))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 29)) (.var 30)) (.var 31)) (.var 13)) (.pow (.var 28) 2)))
  (.lett (.sub (.sub (.add (.add (.sub (.add (.sub (.add (.add (.add (.sub (.add (.add (.sub (.sub (.sub (.add (.add (.mul (.neg (.var 32)) (.pow (.var 30) 2)) (.mul (.mul (.var 18) (.var 32)) (.pow (.var 30) 2))) (.mul (.mul (.var 21) (.var 32)) (.pow (.var 30) 2))) (.mul (.mul (.var 18) (.pow (.var 30) 3)) (.pow (.var 32) 2))) (.mul (.mul (.var 32) (.pow (.var 29) 2)) (.pow (.var 31) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 30)) (.var 29)) (.var 31)) (.var 32))) (.mul (.mul (.mul (.var 30) (.var 29)) (.var 32)) (.var 24))) (.mul (.mul (.mul (.var 29) (.var 32)) (.var 15)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.var 29) (.var 24)) (.pow (.var 30) 2)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.var 21) (.var 32)) (.pow (.var 29) 2)) (.pow (.var 31) 2))) (.mul (.mul (.mul (.var 31) (.var 32)) (.var 24)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.var 32) (.var 15)) (.pow (.var 29) 3)) (.pow (.var 31) 2))) (.mul (.mul (.mul (.var 24) (.pow (.var 29) 3)) (.pow (.var 31) 2)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.mul (.var 30) (.var 18)) (.var 29)) (.var 31)) (.var 32))) (.mul (.mul (.mul (.mul (.var 30) (.var 18)) (.pow (.var 29) 2)) (.pow (.var 31) 2)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 30)) (.var 21)) (.var 29)) (.var 31)) (.var 32))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 30)) (.var 31)) (.var 32)) (.var 15)) (.pow (.var 29) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 30)) (.var 31)) (.var 24)) (.pow (.var 29) 2)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 18)) (.var 29)) (.var 31)) (.pow (.var 30) 2)) (.pow (.var 32) 2)))
  (.lett (.add (.add (.add (.add (.sub (.mul (.neg (.var 31)) (.var 19)) (.mul (.var 30) (.var 25))) (.mul (.mul (.var 19) (.var 33)) (.pow (.var 31) 2))) (.mul (.mul (.mul (.var 31) (.var 30)) (.var 33)) (.var 25))) (.mul (.mul (.mul (.var 32) (.var 33)) (.var 25)) (.pow (.var 30) 2))) (.mul (.mul (.mul (.mul (.var 31) (.var 19)) (.var 30)) (.var 32)) (.var 33)))
  (.lett (.add (.add (.add (.sub (.add (.neg (.var 32)) (.mul (.var 32) (.var 22))) (.mul (.var 31) (.var 33))) (.mul (.mul (.var 32) (.var 31)) (.var 16))) (.mul (.mul (.var 22) (.var 31)) (.var 33))) (.mul (.mul (.var 33) (.var 16)) (.pow (.var 31) 2)))
  (.lett (.sub (.sub (.sub (.add (.sub (.add (.sub (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.add (.add (.mul (.var 33) (.var 24)) (.mul (.var 33) (.var 23))) (.mul (.var 33) (.var 32))) (.mul (.var 33) (.var 31))) (.mul (.var 34) (.pow (.var 32) 2))) (.mul (.mul (.var 33) (.var 32)) (.var 18))) (.mul (.mul (.var 33) (.var 32)) (.var 17))) (.mul (.mul (.var 20) (.var 35)) (.pow (.var 33) 2))) (.mul (.mul (.var 20) (.pow (.var 33) 3)) (.pow (.var 35) 2))) (.mul (.mul (.var 24) (.var 32)) (.var 34))) (.mul (.mul (.var 23) (.var 32)) (.var 34))) (.mul (.mul (.var 32) (.var 34)) (.var 31))) (.mul (.mul (.var 34) (.var 18)) (.pow (.var 32) 2))) (.mul (.mul (.var 34) (.var 17)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.var 33) (.var 32)) (.var 35)) (.var 26))) (.mul (.mul (.mul (.var 32) (.var 26)) (.pow (.var 33) 2)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.var 34) (.var 35)) (.var 26)) (.pow (.var 32) 2))) (.mul (.mul (.mul (.var 26) (.pow (.var 32) 3)) (.pow (.var 34) 2)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.mul (.var 33) (.var 20)) (.var 32)) (.var 34)) (.var 35))) (.mul (.mul (.mul (.mul (.var 33) (.var 20)) (.pow (.var 32) 2)) (.pow (.var 34) 2)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 33)) (.var 34)) (.var 26)) (.pow (.var 32) 2)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 20)) (.var 32)) (.var 34)) (.pow (.var 33) 2)) (.pow (.var 35) 2)))
  (.lett (.add (.add (.add (.add (.sub (.mul (.neg (.var 34)) (.var 21)) (.mul (.var 33) (.var 27))) (.mul (.mul (.var 21) (.var 36)) (.pow (.var 34) 2))) (.mul (.mul (.mul (.var 34) (.var 33)) (.var 36)) (.var 27))) (.mul (.mul (.mul (.var 35) (.var 36)) (.var 27)) (.pow (.var 33) 2))) (.mul (.mul (.mul (.mul (.var 34) (.var 21)) (.var 33)) (.var 35)) (.var 36)))
  (.lett (.add (.add (.add (.mul (.var 35) (.var 24)) (.mul (.mul (.var 35) (.var 34)) (.var 18))) (.mul (.mul (.var 24) (.var 34)) (.var 36))) (.mul (.mul (.var 36) (.var 18)) (.pow (.var 34) 2)))
  (.lett (.sub (.sub (.sub (.add (.sub (.add (.sub (.add (.sub (.sub (.sub (.add (.sub (.mul (.neg (.var 36)) (.var 26)) (.mul (.mul (.var 36) (.var 35)) (.var 20))) (.mul (.mul (.var 22) (.var 38)) (.pow (.var 36) 2))) (.mul (.mul (.var 22) (.pow (.var 36) 3)) (.pow (.var 38) 2))) (.mul (.mul (.var 26) (.var 35)) (.var 37))) (.mul (.mul (.var 37) (.var 20)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.var 36) (.var 35)) (.var 38)) (.var 28))) (.mul (.mul (.mul (.var 35) (.var 28)) (.pow (.var 36) 2)) (.pow (.var 38) 2))) (.mul (.mul (.mul (.var 37) (.var 38)) (.var 28)) (.pow (.var 35) 2))) (.mul (.mul (.mul (.var 28) (.pow (.var 35) 3)) (.pow (.var 37) 2)) (.pow (.var 38) 2))) (.mul (.mul (.mul (.mul (.var 36) (.var 22)) (.var 35)) (.var 37)) (.var 38))) (.mul (.mul (.mul (.mul (.var 36) (.var 22)) (.pow (.var 35) 2)) (.pow (.var 37) 2)) (.pow (.var 38) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 36)) (.var 37)) (.var 28)) (.pow (.var 35) 2)) (.pow (.var 38) 2))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 22)) (.var 35)) (.var 37)) (.pow (.var 36) 2)) (.pow (.var 38) 2)))
  (.lett (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.mul (.neg (.var 37)) (.var 23)) (.mul (.var 37) (.var 28))) (.mul (.var 37) (.var 26))) (.mul (.var 37) (.var 36))) (.mul (.var 37) (.var 35))) (.mul (.var 36) (.var 29))) (.mul (.var 38) (.pow (.var 36) 2))) (.mul (.mul (.var 37) (.var 36)) (.var 22))) (.mul (.mul (.var 37) (.var 36)) (.var 20))) (.mul (.mul (.var 23) (.var 39)) (.pow (.var 37) 2))) (.mul (.mul (.var 28) (.var 36)) (.var 38))) (.mul (.mul (.var 26) (.var 36)) (.var 38))) (.mul (.mul (.var 36) (.var 38)) (.var 35))) (.mul (.mul (.var 38) (.var 22)) (.pow (.var 36) 2))) (.mul (.mul (.var 38) (.var 20)) (.pow (.var 36) 2))) (.mul (.mul (.mul (.var 37) (.var 36)) (.var 39)) (.var 29))) (.mul (.mul (.mul (.var 38) (.var 39)) (.var 29)) (.pow (.var 36) 2))) (.mul (.mul (.mul (.mul (.var 37) (.var 23)) (.var 36)) (.var 38)) (.var 39)))
  (.and (.and (.pos (.sub (.sub (.sub (.div (.add (.var 8) (.var 8)) (.nat 2)) (.div (.nat 7) (.nat 50))) (.abs (.div (.add (.var 7) (.var 5)) (.nat 2)))) (.abs (.div (.add (.var 6) (.var 2)) (.nat 2)))))
  (.and (.pos (.sub (.sub (.sub (.div (.add (.var 4) (.var 4)) (.nat 2)) (.div (.nat 7) (.nat 50))) (.abs (.div (.add (.var 5) (.var 7)) (.nat 2)))) (.abs (.div (.add (.var 3) (.var 1)) (.nat 2)))))
  (.pos (.sub (.sub (.sub (.div (.add (.var 0) (.var 0)) (.nat 2)) (.div (.nat 7) (.nat 50))) (.abs (.div (.add (.var 2) (.var 6)) (.nat 2)))) (.abs (.div (.add (.var 1) (.var 3)) (.nat 2)))))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 20)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 20))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 11)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 11))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 19)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 19))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 18)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 18))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 17)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 17))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 16)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 16))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 10)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 10))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 15)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 15))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 14)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 14))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 13)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 13))))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) .zero))
  (.pos (.add (.div (.nat 11) (.nat 25)) .zero)))
  (.and (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 12)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 12))))
  (.and (.pos (.sub (.div (.nat 11) (.nat 25)) (.var 9)))
  (.pos (.add (.div (.nat 11) (.nat 25)) (.var 9))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The goal: the divided differences `zwEx`, `zpEx` bound in front of `core`. -/
def G : Goal :=
  pairGoalA rowsAN (4083547 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) core

def box0 : List Ball :=
  [⟨37890441556646497906646762537527390346, 0, 17014118346046923173168730371588412, 0⟩, ⟨17014118346046923173168730371588411, 0, 17014118346046923173168730371588412, 0⟩, ⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩, ⟨0, 149836534626296833616827740890430496550, 27222589353675077077069968594541458, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

def T : Tree :=
  .leaf

theorem chk : checkGA 128 G T box0 = true := by decide +kernel

/-- Both fields at once (one kernel check). -/
theorem pair_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AN / 2) → (∀ i, |δW i| ≤ θ₁AN / 2) → (∀ i, |δw i| ≤ θAN / 2) →
    (GershTest (fun i j => (DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j + DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) j i) / 2) μwAN) ∧
      (∀ i j, |DeA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN ∧ |DWA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN) :=
  pairA_of rowsAN (pmax := pmaxAN) (ρa' := ρaAN) (ρb' := ρbAN) (pm := (4083547 / 10000000 : ℚ)) (ρa := (1113 / 10000 : ℚ))
    (ρb := (223 / 2000 : ℚ)) (by norm_num [pmaxAN]) (by norm_num [ρaAN]) (by norm_num [ρbAN]) (by norm_num) (by norm_num)
    (1113 / 10000) (1114 / 10000) (1 / 10000) qloAN qhiAN πloAN πhiAN θ₁AN θAN core
    (fun ρ₁ h P₁ π v δe δW δw => (GershTest (fun i j => (DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j + DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) j i) / 2) μwAN) ∧
      (∀ i j, |DeA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN ∧ |DWA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN))
    (by
      intro ρ₁ h P₁ π v ηe ηW ηw hc
      obtain ⟨⟨r0, r1, r2⟩, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17⟩ := hc
      exact ⟨gersh3_of r0 r1 r2, fin3_all _ ⟨absle_of c0, absle_of c1⟩ ⟨absle_of c2, absle_of c3⟩ ⟨absle_of c4, absle_of c5⟩ ⟨absle_of c6, absle_of c7⟩ ⟨absle_of c8, absle_of c9⟩ ⟨absle_of c10, absle_of c11⟩ ⟨absle_of c12, absle_of c13⟩ ⟨absle_of c14, absle_of c15⟩ ⟨absle_of c16, absle_of c17⟩⟩)
    (fun ρ₁ h P₁ π v x0 x1 x2 x3 x4 x5 x6 x7 x8 hρ hh hP hπ hv hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 =>
      checkGA_sound 128 G T box0 chk [ρ₁, h, P₁, π, v, x0, x1, x2, x3, x4, x5, x6, x7, x8]
        (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hh.1 hh.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN]) (by norm_num [qhiAN]) hP.1 hP.2) <|
        .cons (mem_of_bounds (by norm_num [πloAN]) (by norm_num [πhiAN]) hπ.1 hπ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hv.1 hv.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx0.1 hx0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx1.1 hx1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx2.1 hx2.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx3.1 hx3.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx4.1 hx4.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx5.1 hx5.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx6.1 hx6.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx7.1 hx7.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hx8.1 hx8.2) <| .nil))

/-- **`AN_pair_repulsion`**, the certificate field verbatim, proved in Lean. -/
theorem repulsion_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AN / 2) → (∀ i, |δW i| ≤ θ₁AN / 2) → (∀ i, |δw i| ≤ θAN / 2) →
    GershTest (fun i j => (DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j + DwA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) j i) / 2) μwAN :=
  fun ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw =>
    (pair_field ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw).1

/-- **`AN_pair_coupling`**, the certificate field verbatim, proved in Lean. -/
theorem coupling_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ,
    (∀ i, |δe i| ≤ θ₁AN / 2) → (∀ i, |δW i| ≤ θ₁AN / 2) → (∀ i, |δw i| ≤ θAN / 2) →
    ∀ i j, |DeA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN ∧ |DWA ρ₁ h P₁ π v (ZeA cAN ρ₁ P₁ v + δe) (ZWA cAN ρ₁ P₁ v + δW) (ZwQA cAN ρ₁ h P₁ π v + δw) (ZwQA' cAN ρ₁ h P₁ π v) i j| ≤ LAN :=
  fun ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw =>
    (pair_field ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw).2

end RevealingRR.CertCheck.RBPairAN
