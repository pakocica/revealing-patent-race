import RevealingRR.CertCheckTubeC1Box
import RevealingRR.N7bTubeDataRhoX

set_option linter.style.longLine false

/-! `CertCheckTubeSERep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeSERep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (rowsSE 0) (.var 1) (.var 0)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 4)))
  (.lett (.add (.hz (rowsSE 1) (.var 2) (.var 1)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 6)))
  (.lett (.add (.hz (rowsSE 2) (.var 3) (.var 2)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 8)))
  (.lett (.add (.hz (rowsSE 3) (.var 4) (.var 3)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 10)))
  (.lett (.mul (.hzD (rowsSE 0) (.var 5) (.var 4)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 1) (.var 6) (.var 5)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 2) (.var 7) (.var 6)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 3) (.var 8) (.var 7)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.sub (.add (.sub (.add (.var 7) (.var 10)) (.var 11)) (.mul (.mul (.nat 2) (.var 11)) (.var 7))) (.mul (.var 3) (.mul (.neg (.var 11)) (.sub .one (.var 11)))))
  (.lett (.neg (.mul (.var 4) (.sub .one (.var 12))))
  (.lett (.sub (.add (.neg (.var 9)) (.mul (.var 13) (.var 8))) (.mul (.var 4) (.mul (.neg (.var 13)) (.sub .one (.var 13)))))
  (.lett (.sub (.add (.add (.var 9) (.var 13)) (.mul (.var 14) (.var 10))) (.mul (.var 5) (.sub .one (.var 14))))
  (.lett (.sub (.add (.sub (.mul (.nat 2) (.var 9)) .one) (.mul (.nat 2) (.var 11))) (.mul (.var 5) (.mul (.neg (.var 15)) (.sub .one (.var 15)))))
  (.lett (.sub (.var 10) (.mul (.var 6) (.sub .one (.var 16))))
  (.lett (.add (.sub (.add (.sub (.add (.var 13) (.var 16)) (.var 17)) (.mul (.mul (.nat 2) (.var 17)) (.var 13))) (.sub (.sub (.add (.mul (.mul (.neg (.var 17)) (.sub .one (.var 17))) (.var 11)) (.mul (.sub .one (.var 17)) (.var 10))) (.sub (.var 12) (.mul (.var 17) (.var 13)))) (.mul (.sub .one (.var 17)) (.var 13)))) (.mul (.mul (.var 17) (.sub .one (.var 17))) (.var 11)))
  (.lett (.mul (.neg (.sub .one (.var 18))) (.var 12))
  (.lett (.sub (.add (.add (.neg (.var 13)) (.var 14)) (.mul (.sub .one (.var 19)) (.var 12))) (.mul (.var 8) (.mul (.neg (.var 19)) (.sub .one (.var 19)))))
  (.lett (.sub (.add (.add (.mul (.var 20) (.var 14)) (.mul (.nat 2) (.var 13))) (.var 16)) (.mul (.var 9) (.sub .one (.var 20))))
  (.lett (.add (.add (.neg (.var 17)) (.mul (.var 21) (.var 16))) (.mul (.mul (.var 21) (.sub .one (.var 21))) (.var 14)))
  (.lett (.sub (.sub (.add (.add (.var 17) (.var 21)) (.mul (.var 22) (.var 18))) (.sub (.sub (.add (.mul (.mul (.neg (.var 22)) (.sub .one (.var 22))) (.var 16)) (.mul (.sub .one (.var 22)) (.var 15))) (.sub (.var 17) (.mul (.var 22) (.var 18)))) (.mul (.sub .one (.var 22)) (.var 18)))) (.mul (.sub .one (.var 22)) (.var 15)))
  (.lett (.div (.add (.var 11) (.var 11)) (.nat 2))
  (.lett (.div (.add (.var 11) (.var 10)) (.nat 2))
  (.lett (.div (.add .zero (.var 9)) (.nat 2))
  (.lett (.div (.add .zero (.var 6)) (.nat 2))
  (.lett (.div (.add (.var 13) (.var 14)) (.nat 2))
  (.lett (.div (.add (.var 13) (.var 13)) (.nat 2))
  (.lett (.div (.add .zero (.var 12)) (.nat 2))
  (.lett (.div (.add .zero (.var 9)) (.nat 2))
  (.lett (.div (.add (.var 15) .zero) (.nat 2))
  (.lett (.div (.add (.var 15) .zero) (.nat 2))
  (.lett (.div (.add (.var 15) (.var 15)) (.nat 2))
  (.lett (.div (.add (.var 15) (.var 12)) (.nat 2))
  (.lett (.div (.add (.var 15) .zero) (.nat 2))
  (.lett (.div (.add (.var 15) .zero) (.nat 2))
  (.lett (.div (.add (.var 15) (.var 18)) (.nat 2))
  (.lett (.div (.add (.var 15) (.var 15)) (.nat 2))
  (.and (.pos (.sub (.sub (.sub (.sub (.var 15) (.div (.nat 4) (.nat 5))) (.abs (.var 14))) (.abs (.var 13))) (.abs (.var 12))))
  (.and (.pos (.sub (.sub (.sub (.sub (.var 10) (.div (.nat 4) (.nat 5))) (.abs (.var 11))) (.abs (.var 9))) (.abs (.var 8))))
  (.and (.pos (.sub (.sub (.sub (.sub (.var 5) (.div (.nat 4) (.nat 5))) (.abs (.var 7))) (.abs (.var 6))) (.abs (.var 4))))
  (.pos (.sub (.sub (.sub (.sub (.var 0) (.div (.nat 4) (.nat 5))) (.abs (.var 3))) (.abs (.var 2))) (.abs (.var 1)))))))))))))))))))))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨26747778906878849844, 0, 922337203685477582, 0⟩, ⟨2305843009213693952, 0, 2305843009213693953, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeSERep
