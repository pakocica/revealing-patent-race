import RevealingRR.CertCheckTubeC1Box
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-! `CertCheckTubeAIRep`: the ball `Goal` and the box (generated
file). -/

namespace RevealingRR.CertCheck.TubeAIRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.add (.hz (rowsAI 0) (.var 1) (.var 0)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 4)))
  (.lett (.add (.hz (rowsAI 1) (.var 2) (.var 1)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 6)))
  (.lett (.add (.hz (rowsAI 2) (.var 3) (.var 2)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 8)))
  (.lett (.add (.hz (rowsAI 3) (.var 4) (.var 3)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 10)))
  (.lett (.add (.hz (rowsAI 4) (.var 5) (.var 4)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 12)))
  (.lett (.add (.hz (rowsAI 5) (.var 6) (.var 5)) (.mul (.div (.div .one (.nat 10000)) (.nat 2)) (.var 14)))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.add (.add (.var 11) (.var 14)) (.mul (.var 15) (.var 10)))
  (.lett (.add (.mul (.neg (.var 16)) (.sub .one (.var 12))) (.mul (.var 6) (.mul (.var 16) (.sub .one (.var 16)))))
  (.lett (.neg (.mul (.var 7) (.sub .one (.var 17))))
  (.lett (.neg (.sub .one (.var 13)))
  (.lett (.add (.add (.add (.var 14) (.var 18)) (.var 15)) (.mul (.var 8) (.mul (.var 19) (.sub .one (.var 19)))))
  (.lett (.neg (.mul (.var 9) (.sub .one (.var 20))))
  (.lett (.var 15)
  (.lett (.add (.neg (.var 17)) (.mul (.var 10) (.mul (.var 22) (.sub .one (.var 22)))))
  (.lett (.sub (.add (.add (.var 17) (.var 22)) (.var 19)) (.mul (.var 11) (.sub .one (.var 23))))
  (.lett (.add (.add (.var 17) (.var 19)) (.mul (.var 24) (.var 16)))
  (.lett (.add (.sub (.mul (.sub .one (.var 25)) (.var 18)) (.sub .one (.var 21))) (.mul (.var 12) (.mul (.var 25) (.sub .one (.var 25)))))
  (.lett (.sub (.var 19) (.mul (.var 13) (.sub .one (.var 26))))
  (.lett (.sub (.add (.add (.var 23) (.var 26)) (.mul (.var 27) (.var 22))) (.add (.neg (.sub (.var 21) (.mul (.var 27) (.var 22)))) (.mul (.sub .one (.var 27)) (.sub (.var 18) (.add (.var 22) (.mul (.var 27) (.var 19)))))))
  (.lett (.add (.mul (.neg (.var 28)) (.sub .one (.var 24))) (.mul (.mul (.var 28) (.sub .one (.var 28))) (.var 21)))
  (.lett (.neg (.mul (.var 22) (.sub .one (.var 29))))
  (.lett (.var 22)
  (.lett (.add (.add (.var 24) (.mul (.mul (.nat 2) (.sub .one (.var 31))) (.var 23))) (.mul (.var 17) (.mul (.var 31) (.sub .one (.var 31)))))
  (.lett (.sub (.var 24) (.mul (.var 18) (.sub .one (.var 32))))
  (.lett (.neg (.sub .one (.var 28)))
  (.lett (.add (.sub (.add (.add (.var 29) (.var 33)) (.var 30)) (.add (.neg (.sub (.var 28) (.mul (.var 34) (.var 29)))) (.mul (.sub .one (.var 34)) (.sub (.var 25) (.add (.var 29) (.mul (.var 34) (.var 26))))))) (.mul (.mul (.var 34) (.sub .one (.var 34))) (.var 26)))
  (.lett (.neg (.mul (.var 27) (.sub .one (.var 35))))
  (.lett (.var 27)
  (.lett (.add (.sub (.neg (.var 29)) (.mul (.var 28) (.sub (.mul (.nat 2) (.var 37)) .one))) (.mul (.var 22) (.mul (.var 37) (.sub .one (.var 37)))))
  (.lett (.sub (.add (.var 31) (.mul (.nat 2) (.var 29))) (.mul (.var 23) (.sub .one (.var 38))))
  (.lett (.var 33)
  (.lett (.add (.neg (.var 35)) (.mul (.mul (.var 40) (.sub .one (.var 40))) (.var 31)))
  (.lett (.sub (.sub (.add (.add (.var 35) (.var 40)) (.var 37)) (.add (.neg (.sub (.var 35) (.mul (.var 41) (.var 36)))) (.mul (.sub .one (.var 41)) (.sub (.var 32) (.add (.var 36) (.mul (.var 41) (.var 33))))))) (.mul (.var 32) (.sub .one (.var 41))))
  (.lett (.div (.add (.var 26) (.var 26)) (.nat 2))
  (.lett (.div (.add (.var 26) (.var 24)) (.nat 2))
  (.lett (.div (.add (.var 26) (.var 22)) (.nat 2))
  (.lett (.div (.add .zero (.var 20)) (.nat 2))
  (.lett (.div (.add .zero (.var 15)) (.nat 2))
  (.lett (.div (.add .zero (.var 10)) (.nat 2))
  (.lett (.div (.add (.var 29) (.var 31)) (.nat 2))
  (.lett (.div (.add (.var 29) (.var 29)) (.nat 2))
  (.lett (.div (.add (.var 29) (.var 27)) (.nat 2))
  (.lett (.div (.add .zero (.var 25)) (.nat 2))
  (.lett (.div (.add .zero (.var 20)) (.nat 2))
  (.lett (.div (.add .zero (.var 15)) (.nat 2))
  (.lett (.div (.add (.var 32) (.var 36)) (.nat 2))
  (.lett (.div (.add (.var 32) (.var 34)) (.nat 2))
  (.lett (.div (.add (.var 32) (.var 32)) (.nat 2))
  (.lett (.div (.add .zero (.var 30)) (.nat 2))
  (.lett (.div (.add .zero (.var 25)) (.nat 2))
  (.lett (.div (.add .zero (.var 20)) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 35)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 30)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 25)) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 40)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 35)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 30)) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) .zero) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 45)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 40)) (.nat 2))
  (.lett (.div (.add (.var 35) (.var 35)) (.nat 2))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 35) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 34)) (.div (.div (.nat 8) (.nat 19)) .one))) (.mul (.abs (.var 33)) (.div (.div (.nat 41) (.nat 96)) .one))) (.mul (.abs (.var 32)) (.div (.div (.nat 31) (.nat 58)) .one))) (.mul (.abs (.var 31)) (.div (.div (.nat 11) (.nat 74)) .one))) (.mul (.abs (.var 30)) (.div (.div (.nat 5) (.nat 39)) .one))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 28) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 29)) (.div .one (.div (.nat 8) (.nat 19))))) (.mul (.abs (.var 27)) (.div (.div (.nat 41) (.nat 96)) (.div (.nat 8) (.nat 19))))) (.mul (.abs (.var 26)) (.div (.div (.nat 31) (.nat 58)) (.div (.nat 8) (.nat 19))))) (.mul (.abs (.var 25)) (.div (.div (.nat 11) (.nat 74)) (.div (.nat 8) (.nat 19))))) (.mul (.abs (.var 24)) (.div (.div (.nat 5) (.nat 39)) (.div (.nat 8) (.nat 19))))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 21) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 23)) (.div .one (.div (.nat 41) (.nat 96))))) (.mul (.abs (.var 22)) (.div (.div (.nat 8) (.nat 19)) (.div (.nat 41) (.nat 96))))) (.mul (.abs (.var 20)) (.div (.div (.nat 31) (.nat 58)) (.div (.nat 41) (.nat 96))))) (.mul (.abs (.var 19)) (.div (.div (.nat 11) (.nat 74)) (.div (.nat 41) (.nat 96))))) (.mul (.abs (.var 18)) (.div (.div (.nat 5) (.nat 39)) (.div (.nat 41) (.nat 96))))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 14) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 17)) (.div .one (.div (.nat 31) (.nat 58))))) (.mul (.abs (.var 16)) (.div (.div (.nat 8) (.nat 19)) (.div (.nat 31) (.nat 58))))) (.mul (.abs (.var 15)) (.div (.div (.nat 41) (.nat 96)) (.div (.nat 31) (.nat 58))))) (.mul (.abs (.var 13)) (.div (.div (.nat 11) (.nat 74)) (.div (.nat 31) (.nat 58))))) (.mul (.abs (.var 12)) (.div (.div (.nat 5) (.nat 39)) (.div (.nat 31) (.nat 58))))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 7) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 11)) (.div .one (.div (.nat 11) (.nat 74))))) (.mul (.abs (.var 10)) (.div (.div (.nat 8) (.nat 19)) (.div (.nat 11) (.nat 74))))) (.mul (.abs (.var 9)) (.div (.div (.nat 41) (.nat 96)) (.div (.nat 11) (.nat 74))))) (.mul (.abs (.var 8)) (.div (.div (.nat 31) (.nat 58)) (.div (.nat 11) (.nat 74))))) (.mul (.abs (.var 6)) (.div (.div (.nat 5) (.nat 39)) (.div (.nat 11) (.nat 74))))))
  (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.var 0) (.div (.nat 8) (.nat 25))) (.mul (.abs (.var 5)) (.div .one (.div (.nat 5) (.nat 39))))) (.mul (.abs (.var 4)) (.div (.div (.nat 8) (.nat 19)) (.div (.nat 5) (.nat 39))))) (.mul (.abs (.var 3)) (.div (.div (.nat 41) (.nat 96)) (.div (.nat 5) (.nat 39))))) (.mul (.abs (.var 2)) (.div (.div (.nat 31) (.nat 58)) (.div (.nat 5) (.nat 39))))) (.mul (.abs (.var 1)) (.div (.div (.nat 11) (.nat 74)) (.div (.nat 5) (.nat 39))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨3147936876178534984, 0, 922337203685479, 0⟩, ⟨3542855841354953290, 0, 3542855841354953291, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeAIRep
