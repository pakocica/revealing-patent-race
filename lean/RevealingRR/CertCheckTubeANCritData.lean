import RevealingRR.CertCheckTubeC1
import RevealingRR.TubeDataRootBox

set_option linter.style.longLine false

/-! `CertCheckTubeANCrit`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeANCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.sub .one (.pow (.var 1) 4))
  (.or (.pos (.sub (.pow (.var 3) 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))))
  (.or (.pos (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 3) 2)))
  (.lett (.add (.div (.pow (.sub .one (.pow (.var 2) 2)) 2) (.mul (.nat 2) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))) (.div (.mul (.var 2) (.var 1)) (.add (.var 0) (.var 3))))
  (.or (.or (.pos (.sub (.var 0) (.mul (.add .one (.div (.nat 557) (.nat 5000))) (.var 3))))
  (.pos (.sub (.mul (.add .one (.div (.nat 1113) (.nat 10000))) (.var 3)) (.var 0))))
  (.lett (.sub .one (.div (.var 2) (.add (.var 1) (.var 4))))
  (.lett (.sub (.div (.pow (.sub .one (.pow (.var 4) 2)) 2) (.mul (.mul (.nat 2) (.var 4)) (.sub (.add .one (.var 4)) (.pow (.var 4) 2)))) (.var 0))
  (.lett (.div (.sub .one (.pow (.var 5) 2)) (.sub (.add .one (.var 5)) (.pow (.var 5) 2)))
  (.lett (.add (.add (.var 2) (.var 1)) (.mul (.var 6) (.var 0)))
  (.lett (.add (.add (.var 1) (.var 2)) (.var 3))
  (.lett (.add (.add (.mul (.var 8) (.var 2)) (.var 3)) (.var 4))
  (.lett (.sub (.mul (.add (.mul (.var 2) (.sub .one (.var 11))) (.var 11)) (.add (.mul (.var 1) (.sub .one (.var 11))) (.var 11))) (.mul (.mul (.mul (.var 9) (.sub .one (.var 5))) (.sub .one (.var 3))) (.pow (.sub .one (.var 11)) 2)))
  (.lett (.sub (.mul (.mul (.neg (.var 12)) (.var 0)) (.add (.mul (.var 1) (.sub .one (.var 12))) (.var 12))) (.mul (.sub .one (.var 10)) (.sub (.sub (.sub (.mul (.mul (.mul (.pow (.var 4) 2) (.sub .one (.var 4))) (.sub .one (.var 6))) (.pow (.sub .one (.var 12)) 4)) (.mul (.mul (.mul (.mul (.var 10) (.pow (.var 4) 2)) (.sub .one (.var 6))) (.add (.mul (.var 2) (.sub .one (.var 12))) (.var 12))) (.pow (.sub .one (.var 12)) 3))) (.mul (.mul (.mul (.var 4) (.var 0)) (.add (.mul (.var 1) (.sub .one (.var 12))) (.var 12))) (.sub .one (.var 12)))) (.mul (.mul (.mul (.mul (.mul (.var 10) (.var 4)) (.sub .one (.var 4))) (.sub .one (.var 6))) (.add (.mul (.var 1) (.sub .one (.var 12))) (.var 12))) (.pow (.sub .one (.var 12)) 3)))))
  (.or (.pos (.var 0))
  (.or (.pos (.neg (.var 0)))
  (.lett (.div (.neg (.var 13)) (.sub .one (.var 13)))
  (.lett (.div (.mul (.mul (.var 6) (.sub .one (.var 8))) (.sub (.add (.add (.var 6) (.var 7)) (.var 8)) (.var 0))) (.sub (.mul (.sub (.add (.add (.var 8) (.var 7)) (.mul (.var 12) (.var 6))) (.var 0)) (.sub (.add (.add (.var 6) (.var 7)) (.var 8)) (.var 0))) (.mul (.mul (.var 12) (.sub .one (.var 8))) (.sub .one (.var 6)))))
  (.lett (.div (.mul (.sub .one (.var 7)) (.var 0)) (.sub (.add (.add (.var 7) (.var 8)) (.var 9)) (.var 1)))
  (.lett (.div (.sub (.mul (.var 8) (.var 0)) (.mul (.mul (.var 14) (.var 8)) (.var 1))) (.sub (.add (.add (.mul (.var 14) (.var 8)) (.var 9)) (.var 10)) (.var 2)))
  (.lett (.add (.mul (.var 15) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 11) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.and (.pos (.sub (.div (.nat 4083547) (.nat 10000000)) (.var 17)))
  (.pos (.sub (.pow (.div .one (.nat 10000)) 2) (.add (.add (.add (.add (.add (.pow (.sub (.var 13) (.hz (rowsAN 0) (.var 1) (.var 0))) 2) (.pow (.sub (.var 11) (.hz (rowsAN 1) (.var 1) (.var 0))) 2)) (.pow (.sub (.mul (.var 17) (.var 11)) (.hz (rowsAN 2) (.var 1) (.var 0))) 2)) (.pow (.sub (.var 4) (.hz (rowsAN 3) (.var 1) (.var 0))) 2)) (.pow (.sub (.var 3) (.hz (rowsAN 4) (.var 1) (.var 0))) 2)) (.pow (.sub (.var 2) (.hz (rowsAN 5) (.var 1) (.var 0))) 2)))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨27670116110564327424, 0, 27670116110564327425, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

end RevealingRR.CertCheck.TubeANCrit
