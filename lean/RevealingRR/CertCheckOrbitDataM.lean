import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `mvtQ00`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `CMVTIneq` `mvtQ00`, sub-goal `mvt` (variables rho, t1, t2, e0, e1, e2, f0, f1, f2; 58 shared lets). -/
def GmvtQ00_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 97987119)) (.nat 1210000000)) (.mul (.div (.nat 100671) (.nat 121000)) (.var 0))) .zero)))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))
  (.lett (.add (.mul (.var 1) (.var 0)) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.pow (.var 2) 2)
  (.lett (.mul (.var 10) (.var 4))
  (.lett (.add (.var 12) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.var 1) (.var 0)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 12) (.var 10)) (.mul (.var 9) (.var 20)))
  (.lett (.sub (.var 0) (.var 4))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.div (.var 3) (.var 0))
  (.lett (.sub (.mul (.var 9) (.var 0)) (.var 10))
  (.lett (.div (.var 11) (.var 0))
  (.lett (.add .zero (.mul (.var 23) (.sub (.var 20) .zero)))
  (.lett (.add (.mul (.var 0) (.var 20)) (.neg .one))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 0) (.var 18)) (.mul (.var 17) (.var 29)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 1) (.var 19)) (.mul (.var 18) (.var 31)))
  (.lett (.mul (.var 3) (.var 0))
  (.lett (.add (.var 26) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.var 1) (.var 0)))
  (.lett (.sub (.var 4) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 9) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 9) (.var 27)) (.mul (.var 26) (.var 40)))
  (.lett (.mul (.sub .one (.var 11)) (.sub (.var 0) (.var 7)))
  (.lett (.div (.var 5) (.var 0))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 10) 2))
  (.lett (.add (.var 36) (.var 12))
  (.lett (.sub .one (.var 12))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 4))
  (.lett (.div (.sub (.mul (.add (.sub (.mul (.var 15) (.var 4)) (.mul (.add (.var 14) (.mul (.var 17) (.var 0))) (.var 11))) (.mul (.var 12) (.var 4))) (.var 9)) (.mul (.var 10) (.sub (.var 0) (.var 4)))) (.pow (.var 9) 2))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 19) (.var 6))
  (.lett (.add (.sub (.var 14) (.var 0)) (.var 2))
  (.lett (.add (.mul (.var 21) (.var 15)) (.var 12))
  (.lett (.add (.div (.nat 29281) (.nat 12100)) (.mul (.div (.neg (.nat 1000)) (.nat 121)) (.var 44)))
  (.lett (.mul (.var 44) (.var 37))
  (.lett (.sub .one (.var 39))
  (.lett (.sub (.sub (.div (.var 36) (.nat 2)) (.mul (.var 47) (.var 33))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 39))
  (.lett (.mul (.var 4) (.var 48))
  (.lett (.div (.var 0) (.var 29))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 44) 2))
  (.lett (.add (.var 52) (.var 44))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 6))) (.var 35))
  (.lett (.sub (.var 0) (.var 35))
  (.lett (.neg (.var 36))
  (.lett (.mul (.var 48) (.var 37))
  (.lett (.add (.var 50) (.mul (.var 56) (.var 3)))
  (.pos (.add (.neg (.mul (.var 37) (.sub (.sub (.add (.add (.mul (.var 26) (.var 17)) (.mul (.var 15) (.sub (.var 20) (.var 25)))) (.mul (.var 14) (.sub (.neg (.var 19)) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 25) 2)) (.var 22)) (.mul (.var 21) (.var 25))) (.var 24))))) (.mul (.add (.add (.var 15) (.var 34)) (.var 16)) (.sub (.var 30) (.var 26)))) (.mul (.add (.add (.var 58) (.var 14)) (.mul (.var 36) (.var 34))) (.sub (.neg (.var 23)) (.var 17)))))) (.mul (.var 13) (.sub (.add (.add (.sub (.add (.mul (.nat 2) (.var 9)) (.var 58)) (.div (.var 7) (.nat 2))) (.mul (.add .one (.var 37)) (.sub (.sub (.sub (.var 11) (.var 42)) (.sub (.var 44) (.var 9))) (.var 7)))) (.mul (.var 48) (.sub (.mul (.div (.div (.sub (.mul (.var 3) (.var 38)) (.mul (.var 49) (.sub (.add (.var 2) (.mul (.var 48) (.div (.sub (.mul (.sub (.add (.var 1) (.mul (.var 45) (.var 39))) (.mul (.var 0) (.var 44))) (.var 40)) (.mul (.var 43) (.add (.neg (.var 41)) (.mul (.var 48) (.sub (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 42) 2)) (.var 6)) (.mul (.var 5) (.var 42))) (.var 40)) (.var 0)))))) (.pow (.var 40) 2)))) (.var 3)))) (.pow (.var 38) 2)) (.var 37)) (.var 8)) (.mul (.var 37) (.sub (.var 2) (.div (.sub (.mul (.sub (.add (.var 1) (.mul (.var 58) (.var 39))) (.sub (.add (.mul (.var 50) (.var 11)) (.mul (.mul (.var 57) (.var 39)) (.var 11))) (.mul (.var 12) (.var 4)))) (.var 49)) (.mul (.var 10) (.var 3))) (.pow (.var 49) 2))))))) (.mul (.var 13) (.var 48))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def boxmvtQ00_0 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
