import RevealingRR.CertCheckTubeChartZ
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-! `CertCheckTubeT7SRep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT7SRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))
  (.lett (.mul (.var 3) (.mul (.div (.nat 3) (.nat 5)) (.var 2)))
  (.lett (.add (.hz (rowsT7S 0) (.var 2) (.var 1)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 3)) (.nat 2)) (.var 5)))
  (.lett (.add (.hz (rowsT7S 1) (.var 3) (.var 2)) (.mul (.div (.mul (.div .one (.nat 100)) (.var 4)) (.nat 2)) (.var 7)))
  (.lett (.mul (.hzD (rowsT7S 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7S 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 3) (.nat 5))))
  (.lett (.add (.add (.sub (.add (.mul (.var 7) (.var 3)) (.sub .one (.var 7))) (.mul (.var 7) (.var 4))) (.mul (.mul (.nat 2) (.mul (.var 7) (.var 4))) (.var 3))) (.mul (.mul (.var 4) (.sub .one (.var 4))) (.var 1)))
  (.lett (.div (.add (.add (.sub (.mul (.neg (.sub .one (.var 5))) (.var 2)) (.mul (.var 8) (.var 4))) (.mul (.mul (.var 8) (.var 5)) (.var 3))) (.mul (.mul (.var 5) (.sub .one (.var 5))) (.var 1))) (.nat 2))
  (.lett (.sub (.add (.add (.mul (.var 9) (.var 4)) (.sub .one (.var 9))) (.mul (.mul (.var 9) (.var 6)) (.var 5))) (.mul (.sub .one (.var 6)) (.var 2)))
  (.or (.and (.pos (.sub (.sub (.var 2) (.div .one (.nat 2))) (.abs (.var 1))))
  (.pos (.sub (.sub (.var 0) (.div .one (.nat 2))) (.abs (.var 1)))))
  (.and (.pos (.sub (.var 2) (.div .one (.nat 2))))
  (.pos (.sub (.mul (.sub (.var 2) (.div .one (.nat 2))) (.sub (.var 0) (.div .one (.nat 2)))) (.pow (.var 1) 2)))))))))))))))

def box0 : List Ball :=
  [⟨4611686018427387904, 0, 4611686018427387905, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeT7SRep
