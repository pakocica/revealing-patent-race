import RevealingRR.CertCheckTubeSplit
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-! `CertCheckTubeW1Crit`: the ball `Goal` on `[q, g]` and the box `[0, 1] × [0, 3]` (generated
file). -/

namespace RevealingRR.CertCheck.TubeW1Crit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.sub .one (.pow (.var 1) 4))
  (.or (.pos (.sub (.pow (.var 3) 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))))
  (.or (.pos (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 3) 2)))
  (.lett (.add (.div (.pow (.sub .one (.pow (.var 2) 2)) 2) (.mul (.nat 2) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))) (.div (.mul (.var 2) (.var 1)) (.add (.var 0) (.var 3))))
  (.or (.or (.pos (.sub (.var 0) (.mul (.add .one (.div .one (.nat 2))) (.var 3))))
  (.pos (.sub (.mul (.add .one (.div (.nat 853) (.nat 5000))) (.var 3)) (.var 0))))
  (.lett (.sub .one (.div (.var 2) (.add (.var 1) (.var 4))))
  (.lett (.sub (.div (.pow (.sub .one (.pow (.var 4) 2)) 2) (.mul (.mul (.nat 2) (.var 4)) (.sub (.add .one (.var 4)) (.pow (.var 4) 2)))) (.var 0))
  (.lett (.add (.mul (.var 5) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div .one (.nat 2)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.div (.sub .one (.pow (.var 7) 2)) (.sub (.add .one (.var 7)) (.pow (.var 7) 2)))
  (.and (.pos (.sub (.div (.nat 19) (.nat 20)) (.var 8)))
  (.pos (.sub (.pow (.div .one (.nat 1000)) 2) (.add (.add (.pow (.sub (.var 4) (.hz (rowsW1 0) (.var 2) (.var 1))) 2) (.pow (.sub (.var 0) (.hz (rowsW1 1) (.var 2) (.var 1))) 2)) (.pow (.sub (.mul (.var 8) (.var 0)) (.hz (rowsW1 2) (.var 2) (.var 1))) 2))))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨27670116110564327424, 0, 27670116110564327425, 0⟩]

end RevealingRR.CertCheck.TubeW1Crit
