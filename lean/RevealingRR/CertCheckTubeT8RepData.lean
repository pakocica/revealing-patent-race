import RevealingRR.CertCheckTubeChartZ
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-! `CertCheckTubeT8Rep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT8Rep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.var 1)) (.div .one (.nat 11))) .one)
  (.lett (.add (.hz (rowsT8 0) (.var 1) (.var 0)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 2)) (.nat 2)) (.var 4)))
  (.lett (.add (.hz (rowsT8 1) (.var 2) (.var 1)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 3)) (.nat 2)) (.var 6)))
  (.lett (.add (.hz (rowsT8 2) (.var 3) (.var 2)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 4)) (.nat 2)) (.var 8)))
  (.lett (.mul (.var 5) (.mul (.hzD (rowsT8 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 19) (.nat 20)))))
  (.lett (.mul (.var 6) (.mul (.hzD (rowsT8 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 19) (.nat 20)))))
  (.lett (.mul (.var 7) (.mul (.hzD (rowsT8 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 19) (.nat 20)))))
  (.lett (.add (.add (.mul (.var 8) (.var 5)) (.sub .one (.var 8))) (.mul (.var 8) (.mul (.var 9) (.var 4))))
  (.lett (.div (.sub (.add (.mul (.neg (.mul (.var 9) (.var 10))) (.sub .one (.var 6))) (.mul (.mul (.var 10) (.sub .one (.var 10))) (.var 3))) (.mul (.var 9) (.sub .one (.var 5)))) (.nat 2))
  (.lett (.div (.add (.mul (.neg (.sub .one (.var 11))) (.var 4)) (.mul (.var 10) (.var 5))) (.nat 2))
  (.lett (.add (.add (.add (.mul (.var 11) (.var 7)) (.sub .one (.var 11))) (.mul (.var 11) (.var 8))) (.mul (.mul (.var 12) (.sub .one (.var 12))) (.var 4)))
  (.lett (.div (.add (.sub (.mul (.neg (.sub .one (.var 13))) (.var 5)) (.mul (.var 12) (.var 8))) (.mul (.mul (.var 13) (.sub .one (.var 13))) (.var 4))) (.nat 2))
  (.lett (.sub (.add (.add (.mul (.var 13) (.var 8)) (.sub .one (.var 13))) (.mul (.var 13) (.var 10))) (.mul (.sub .one (.var 14)) (.var 5)))
  (.or (.and (.pos (.sub (.sub (.sub (.var 5) (.div (.nat 19) (.nat 20))) (.abs (.var 4))) (.abs (.var 3))))
  (.and (.pos (.sub (.sub (.sub (.var 2) (.div (.nat 19) (.nat 20))) (.abs (.var 4))) (.abs (.var 1))))
  (.pos (.sub (.sub (.sub (.var 0) (.div (.nat 19) (.nat 20))) (.abs (.var 3))) (.abs (.var 1))))))
  (.and (.pos (.sub (.var 5) (.div (.nat 19) (.nat 20))))
  (.and (.pos (.sub (.mul (.sub (.var 5) (.div (.nat 19) (.nat 20))) (.sub (.var 2) (.div (.nat 19) (.nat 20)))) (.pow (.var 4) 2)))
  (.pos (.add (.sub (.mul (.sub (.var 5) (.div (.nat 19) (.nat 20))) (.sub (.mul (.sub (.var 2) (.div (.nat 19) (.nat 20))) (.sub (.var 0) (.div (.nat 19) (.nat 20)))) (.pow (.var 1) 2))) (.mul (.var 4) (.sub (.mul (.var 4) (.sub (.var 0) (.div (.nat 19) (.nat 20)))) (.mul (.var 1) (.var 3))))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.sub (.var 2) (.div (.nat 19) (.nat 20))) (.var 3)))))))))))))))))))))))

def box0 : List Ball :=
  [⟨838488366986797801, 0, 838488366986797802, 0⟩, ⟨8762203435012037018, 0, 8762203435012037019, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeT8Rep
