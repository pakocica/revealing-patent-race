import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeDataN7bOrbit

set_option linter.style.longLine false

/-! `CertCheckTubeT6ShiRep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT6S_hiRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))
  (.lett (.add (.mul (.var 1) (.var 0)) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 3)))) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.div (.mul (.div .one (.nat 10000)) (.div .one (.add .one (.var 4)))) (.nat 2))
  (.lett (.add (.hz (Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.mul (.var 0) (.var 7)))
  (.lett (.add (.hz (Data_orbit.rowsT6S_hi 1) (.var 3) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_hi 0) (.var 4) (.var 3)) (.var 5))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_hi 1) (.var 5) (.var 4)) (.var 6))
  (.lett (.add (.add (.sub (.add (.var 3) (.var 9)) (.var 8)) (.mul (.mul (.nat 2) (.var 8)) (.var 3))) (.mul (.mul (.var 8) (.sub .one (.var 8))) (.var 1)))
  (.lett (.div (.add (.add (.sub (.mul (.neg (.sub .one (.var 9))) (.var 2)) (.var 4)) (.mul (.var 9) (.var 3))) (.mul (.mul (.var 9) (.sub .one (.var 9))) (.var 1))) (.nat 2))
  (.lett (.sub (.add (.add (.var 4) (.var 11)) (.mul (.var 10) (.var 5))) (.mul (.sub .one (.var 10)) (.var 2)))
  (.or (.and (.pos (.sub (.sub (.var 2) (.mul (.div (.nat 9) (.nat 20)) (.add .one (.var 12)))) (.abs (.var 1))))
  (.pos (.sub (.sub (.var 0) (.mul (.div (.nat 9) (.nat 20)) (.add .one (.var 12)))) (.abs (.var 1)))))
  (.and (.pos (.sub (.var 2) (.mul (.div (.nat 9) (.nat 20)) (.add .one (.var 12)))))
  (.pos (.sub (.mul (.sub (.var 2) (.mul (.div (.nat 9) (.nat 20)) (.add .one (.var 12)))) (.sub (.var 0) (.mul (.div (.nat 9) (.nat 20)) (.add .one (.var 12))))) (.pow (.var 1) 2)))))))))))))))))

def box0 : List Ball :=
  [⟨21767158006977270907, 0, 4796153459164483422, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeT6S_hiRep
