import RevealingRR.CertCheckTubeChartZ
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-! `CertCheckTubeT7ARep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT7ARep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))
  (.lett (.mul (.var 3) (.mul (.div (.nat 3) (.nat 5)) (.var 2)))
  (.lett (.add (.hz (rowsT7A 0) (.var 2) (.var 1)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 3)) (.nat 2)) (.var 5)))
  (.lett (.add (.hz (rowsT7A 1) (.var 3) (.var 2)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 4)) (.nat 2)) (.var 7)))
  (.lett (.add (.hz (rowsT7A 2) (.var 4) (.var 3)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 5)) (.nat 2)) (.var 9)))
  (.lett (.mul (.hzD (rowsT7A 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 3) (.nat 5))))
  (.lett (.add (.add (.mul (.var 9) (.var 5)) (.sub .one (.var 9))) (.mul (.var 9) (.mul (.var 6) (.var 4))))
  (.lett (.div (.sub (.add (.mul (.neg (.mul (.var 10) (.var 7))) (.sub .one (.var 6))) (.mul (.mul (.var 7) (.sub .one (.var 7))) (.var 3))) (.mul (.var 10) (.sub .one (.var 5)))) (.nat 2))
  (.lett (.div (.add (.mul (.neg (.sub .one (.var 8))) (.var 4)) (.mul (.var 11) (.var 5))) (.nat 2))
  (.lett (.add (.add (.add (.mul (.var 12) (.var 7)) (.sub .one (.var 12))) (.mul (.var 12) (.var 8))) (.mul (.mul (.var 9) (.sub .one (.var 9))) (.var 4)))
  (.lett (.div (.add (.sub (.mul (.neg (.sub .one (.var 10))) (.var 5)) (.mul (.var 13) (.var 8))) (.mul (.mul (.var 10) (.sub .one (.var 10))) (.var 4))) (.nat 2))
  (.lett (.sub (.add (.add (.mul (.var 14) (.var 8)) (.sub .one (.var 14))) (.mul (.var 14) (.var 10))) (.mul (.sub .one (.var 11)) (.var 5)))
  (.or (.and (.pos (.sub (.sub (.sub (.var 5) (.div (.nat 4) (.nat 5))) (.abs (.var 4))) (.abs (.var 3))))
  (.and (.pos (.sub (.sub (.sub (.var 2) (.div (.nat 4) (.nat 5))) (.abs (.var 4))) (.abs (.var 1))))
  (.pos (.sub (.sub (.sub (.var 0) (.div (.nat 4) (.nat 5))) (.abs (.var 3))) (.abs (.var 1))))))
  (.and (.pos (.sub (.var 5) (.div (.nat 4) (.nat 5))))
  (.and (.pos (.sub (.mul (.sub (.var 5) (.div (.nat 4) (.nat 5))) (.sub (.var 2) (.div (.nat 4) (.nat 5)))) (.pow (.var 4) 2)))
  (.pos (.add (.sub (.mul (.sub (.var 5) (.div (.nat 4) (.nat 5))) (.sub (.mul (.sub (.var 2) (.div (.nat 4) (.nat 5))) (.sub (.var 0) (.div (.nat 4) (.nat 5)))) (.pow (.var 1) 2))) (.mul (.var 4) (.sub (.mul (.var 4) (.sub (.var 0) (.div (.nat 4) (.nat 5)))) (.mul (.var 1) (.var 3))))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.sub (.var 2) (.div (.nat 4) (.nat 5))) (.var 3))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨4611686018427387904, 0, 4611686018427387905, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeT7ARep
