import RevealingRR.CertCheckTubeC1
import RevealingRR.TubeDataN7bRhoX

set_option linter.style.longLine false

/-! `CertCheckTubeSECrit`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeSECrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.or (.or (.pos (.sub (.mul (.sub .one (.pow (.var 1) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 1) 2)))) (.mul (.div (.nat 3) (.nat 2)) (.var 0))))
  (.pos (.sub (.mul (.div (.nat 7) (.nat 5)) (.var 0)) (.mul (.sub .one (.pow (.var 1) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 1) 2)))))))
  (.lett (.div (.sub .one (.pow (.var 1) 2)) (.sub (.add .one (.var 1)) (.pow (.var 1) 2)))
  (.lett (.div (.mul (.sub .one (.pow (.var 2) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 2) 2)))) (.mul (.mul (.nat 2) (.var 2)) (.sub (.add .one (.var 2)) (.pow (.var 2) 2))))
  (.lett (.add (.sub (.add (.var 1) (.var 0)) (.var 3)) (.mul (.mul (.nat 2) (.var 3)) (.var 1)))
  (.lett (.add (.add (.mul (.var 4) (.var 2)) (.var 1)) (.mul (.var 4) (.var 2)))
  (.lett (.add (.add (.add (.add (.mul (.mul (.add (.mul (.var 1) (.sub .one (.var 6))) (.var 6)) (.add (.mul (.var 0) (.sub .one (.var 6))) (.var 6))) (.neg (.var 6))) (.mul (.mul (.mul (.mul (.mul (.var 5) (.sub .one (.var 5))) (.var 3)) (.sub .one (.var 3))) (.add (.mul (.var 0) (.sub .one (.var 6))) (.var 6))) (.pow (.sub .one (.var 6)) 2))) (.mul (.mul (.sub .one (.var 5)) (.mul (.mul (.sub (.pow (.var 5) 2) .one) (.pow (.var 3) 2)) (.sub .one (.var 3)))) (.pow (.sub .one (.var 6)) 3))) (.mul (.mul (.mul (.mul (.sub .one (.var 5)) (.var 5)) (.pow (.var 3) 2)) (.add (.mul (.var 1) (.sub .one (.var 6))) (.var 6))) (.pow (.sub .one (.var 6)) 2))) (.mul (.mul (.mul (.mul (.sub .one (.var 5)) (.var 3)) (.add (.mul (.var 1) (.sub .one (.var 6))) (.var 6))) (.add (.mul (.var 0) (.sub .one (.var 6))) (.var 6))) (.sub .one (.var 6))))
  (.or (.pos (.var 0))
  (.or (.pos (.neg (.var 0)))
  (.lett (.div (.neg (.var 7)) (.sub .one (.var 7)))
  (.lett (.div (.mul (.var 5) (.sub .one (.var 5))) (.sub (.var 3) (.var 0)))
  (.lett (.div (.neg (.add (.mul (.add (.neg (.var 6)) (.mul (.var 8) (.mul (.var 8) (.var 6)))) (.var 0)) (.mul (.var 6) (.mul (.var 8) (.var 6))))) (.sub (.var 3) (.var 1)))
  (.lett (.add (.mul (.var 9) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.and (.pos (.sub (.div .one (.nat 4)) (.var 11)))
  (.pos (.sub (.pow (.div .one (.nat 1000)) 2) (.add (.add (.add (.pow (.sub (.var 9) (.hz (rowsSE 0) (.var 1) (.var 0))) 2) (.pow (.sub (.mul (.var 11) (.var 9)) (.hz (rowsSE 1) (.var 1) (.var 0))) 2)) (.pow (.sub (.var 3) (.hz (rowsSE 2) (.var 1) (.var 0))) 2)) (.pow (.sub (.var 2) (.hz (rowsSE 3) (.var 1) (.var 0))) 2)))))))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

end RevealingRR.CertCheck.TubeSECrit
