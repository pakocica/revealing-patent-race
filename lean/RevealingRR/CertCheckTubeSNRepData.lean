import RevealingRR.CertCheckTubeC1Box
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-! `CertCheckTubeSNRep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeSNRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.add (.hz (rowsSN 0) (.var 1) (.var 0)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 4)))
  (.lett (.add (.hz (rowsSN 1) (.var 2) (.var 1)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 6)))
  (.lett (.add (.hz (rowsSN 2) (.var 3) (.var 2)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 8)))
  (.lett (.add (.hz (rowsSN 3) (.var 4) (.var 3)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 10)))
  (.lett (.mul (.hzD (rowsSN 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 3) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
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
  (.and (.pos (.sub (.sub (.sub (.sub (.var 15) (.div (.nat 23) (.nat 250))) (.mul (.abs (.var 14)) (.div (.div (.nat 110) (.nat 97)) .one))) (.mul (.abs (.var 13)) (.div (.div (.nat 31) (.nat 64)) .one))) (.mul (.abs (.var 12)) (.div (.div (.nat 31) (.nat 67)) .one))))
  (.and (.pos (.sub (.sub (.sub (.sub (.var 10) (.div (.nat 23) (.nat 250))) (.mul (.abs (.var 11)) (.div .one (.div (.nat 110) (.nat 97))))) (.mul (.abs (.var 9)) (.div (.div (.nat 31) (.nat 64)) (.div (.nat 110) (.nat 97))))) (.mul (.abs (.var 8)) (.div (.div (.nat 31) (.nat 67)) (.div (.nat 110) (.nat 97))))))
  (.and (.pos (.sub (.sub (.sub (.sub (.var 5) (.div (.nat 23) (.nat 250))) (.mul (.abs (.var 7)) (.div .one (.div (.nat 31) (.nat 64))))) (.mul (.abs (.var 6)) (.div (.div (.nat 110) (.nat 97)) (.div (.nat 31) (.nat 64))))) (.mul (.abs (.var 4)) (.div (.div (.nat 31) (.nat 67)) (.div (.nat 31) (.nat 64))))))
  (.pos (.sub (.sub (.sub (.sub (.var 0) (.div (.nat 23) (.nat 250))) (.mul (.abs (.var 3)) (.div .one (.div (.nat 31) (.nat 67))))) (.mul (.abs (.var 2)) (.div (.div (.nat 110) (.nat 97)) (.div (.nat 31) (.nat 67))))) (.mul (.abs (.var 1)) (.div (.div (.nat 31) (.nat 64)) (.div (.nat 31) (.nat 67)))))))))))))))))))))))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨2054044952607558573, 0, 922337203685479, 0⟩, ⟨4773018475084440587, 0, 4773018475084440588, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeSNRep
