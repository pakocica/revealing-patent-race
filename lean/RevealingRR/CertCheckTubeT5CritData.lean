import RevealingRR.CertCheckTube
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

set_option linter.style.longLine false

/-! T5 `critQAT5`: the ball `Goal` on `[q, g]` and the box `[0, 1] × [0, 3]` (a generated file;
checked in `CertCheckTubeT5CritPart*.lean`, assembled in
`CertCheckTubeT5Crit.lean`). -/

namespace RevealingRR.CertCheck.TubeT5Crit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.sub .one (.pow (.var 1) 4))
  (.or (.pos (.sub (.pow (.var 3) 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))))
  (.or (.pos (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 3) 2)))
  (.or (.or (.pos (.sub (.add (.div (.pow (.sub .one (.pow (.var 2) 2)) 2) (.mul (.nat 2) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))) (.div (.mul (.var 2) (.var 1)) (.add (.var 0) (.var 3)))) (.mul (.add .one (.div (.nat 1707) (.nat 10000))) (.var 2))))
  (.pos (.neg (.sub (.div (.sub .one (.pow (.var 2) 2)) (.var 1)) (.div (.mul (.add .one (.pow (.var 2) 2)) (.add .one (.div (.var 0) (.add (.var 3) (.var 1))))) (.add (.var 0) (.var 3)))))))
  (.lett (.sub .one (.div (.var 1) (.add (.var 0) (.var 3))))
  (.lett (.sub (.div (.pow (.sub .one (.pow (.var 3) 2)) 2) (.mul (.mul (.nat 2) (.var 3)) (.sub (.add .one (.var 3)) (.pow (.var 3) 2)))) (.var 0))
  (.lett (.add (.mul (.var 4) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one)
  (.lett (.div (.sub .one (.pow (.var 6) 2)) (.sub (.add .one (.var 6)) (.pow (.var 6) 2)))
  (.and (.pos (.sub (.div (.nat 19) (.nat 20)) (.var 7)))
  (.pos (.sub (.pow (.div .one (.nat 1000)) 2) (.add (.add (.pow (.sub (.var 4) (.hz (Data_F234.rowsT5 0) (.var 2) (.var 1))) 2) (.pow (.sub (.var 0) (.hz (Data_F234.rowsT5 1) (.var 2) (.var 1))) 2)) (.pow (.sub (.mul (.var 7) (.var 0)) (.hz (Data_F234.rowsT5 2) (.var 2) (.var 1))) 2)))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨27670116110564327424, 0, 27670116110564327425, 0⟩]

end RevealingRR.CertCheck.TubeT5Crit
