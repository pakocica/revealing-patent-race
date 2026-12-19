import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeDataN7bStage2

set_option linter.style.longLine false

/-! `CertCheckTubeTERep`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeTERep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.div (.div .one (.nat 1000)) (.nat 2))
  (.lett (.add (.hz (Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.var 0) (.var 5)))
  (.lett (.add (.hz (Data_stage2.rowsTE 1) (.var 3) (.var 2)) (.mul (.var 1) (.var 7)))
  (.lett (.add (.hz (Data_stage2.rowsTE 2) (.var 4) (.var 3)) (.mul (.var 2) (.var 9)))
  (.lett (.add (.hz (Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.var 3) (.var 11)))
  (.lett (.add (.hz (Data_stage2.rowsTE 4) (.var 6) (.var 5)) (.mul (.var 4) (.var 13)))
  (.lett (.add (.hz (Data_stage2.rowsTE 5) (.var 7) (.var 6)) (.mul (.var 5) (.var 15)))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 13) (.var 12)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.add (.neg (.sub (.var 9) (.mul (.var 16) (.var 10)))) (.mul (.sub .one (.var 16)) (.sub (.var 6) (.add (.var 10) (.mul (.var 16) (.var 7))))))
  (.lett (.mul (.var 17) (.sub .one (.var 17)))
  (.lett (.sub .one (.var 18))
  (.lett (.add (.add (.var 14) (.var 18)) (.mul (.var 19) (.var 13)))
  (.lett (.add (.mul (.neg (.var 20)) (.sub .one (.var 15))) (.mul (.var 9) (.var 2)))
  (.lett (.neg (.mul (.var 10) (.var 2)))
  (.lett (.neg (.sub .one (.var 16)))
  (.lett (.add (.add (.add (.var 17) (.var 22)) (.var 18)) (.mul (.var 11) (.var 5)))
  (.lett (.neg (.mul (.var 12) (.var 5)))
  (.lett (.var 18)
  (.lett (.add (.neg (.var 20)) (.mul (.var 13) (.var 8)))
  (.lett (.sub (.add (.add (.var 20) (.var 26)) (.var 22)) (.mul (.var 14) (.var 8)))
  (.lett (.add (.add (.var 20) (.var 22)) (.mul (.var 28) (.var 19)))
  (.lett (.add (.sub (.mul (.sub .one (.var 29)) (.var 21)) (.sub .one (.var 24))) (.mul (.var 15) (.var 11)))
  (.lett (.sub (.var 22) (.mul (.var 16) (.var 11)))
  (.lett (.sub (.add (.add (.var 26) (.var 30)) (.mul (.var 31) (.var 25))) (.var 14))
  (.lett (.add (.mul (.neg (.var 32)) (.sub .one (.var 27))) (.mul (.var 14) (.var 24)))
  (.lett (.neg (.mul (.var 25) (.var 14)))
  (.lett (.var 25)
  (.lett (.add (.add (.var 27) (.mul (.mul (.nat 2) (.sub .one (.var 35))) (.var 26))) (.mul (.var 20) (.var 17)))
  (.lett (.sub (.var 27) (.mul (.var 21) (.var 17)))
  (.lett (.neg (.sub .one (.var 31)))
  (.lett (.add (.sub (.add (.add (.var 32) (.var 37)) (.var 33)) (.var 21)) (.mul (.var 20) (.var 29)))
  (.lett (.neg (.mul (.var 30) (.var 20)))
  (.lett (.var 30)
  (.lett (.add (.sub (.neg (.var 32)) (.mul (.var 31) (.sub (.mul (.nat 2) (.var 41)) .one))) (.mul (.var 25) (.var 23)))
  (.lett (.sub (.add (.var 34) (.mul (.nat 2) (.var 32))) (.mul (.var 26) (.var 23)))
  (.lett (.var 36)
  (.lett (.add (.neg (.var 38)) (.mul (.var 26) (.var 34)))
  (.lett (.sub (.sub (.add (.add (.var 38) (.var 44)) (.var 40)) (.var 28)) (.mul (.var 35) (.var 26)))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 26) (.var 26)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 25) (.var 23)) (.nat 2)))) (.abs (.div (.add (.var 24) (.var 20)) (.nat 2)))) (.abs (.div (.add .zero (.var 17)) (.nat 2)))) (.abs (.div (.add .zero (.var 11)) (.nat 2)))) (.abs (.div (.add .zero (.var 5)) (.nat 2)))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 22) (.var 22)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 23) (.var 25)) (.nat 2)))) (.abs (.div (.add (.var 21) (.var 19)) (.nat 2)))) (.abs (.div (.add .zero (.var 16)) (.nat 2)))) (.abs (.div (.add .zero (.var 10)) (.nat 2)))) (.abs (.div (.add .zero (.var 4)) (.nat 2)))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 18) (.var 18)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 20) (.var 24)) (.nat 2)))) (.abs (.div (.add (.var 19) (.var 21)) (.nat 2)))) (.abs (.div (.add .zero (.var 15)) (.nat 2)))) (.abs (.div (.add .zero (.var 9)) (.nat 2)))) (.abs (.div (.add .zero (.var 3)) (.nat 2)))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 14) (.var 14)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 17) .zero) (.nat 2)))) (.abs (.div (.add (.var 16) .zero) (.nat 2)))) (.abs (.div (.add (.var 15) .zero) (.nat 2)))) (.abs (.div (.add (.var 13) (.var 8)) (.nat 2)))) (.abs (.div (.add (.var 12) (.var 2)) (.nat 2)))))
  (.and (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 7) (.var 7)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 11) .zero) (.nat 2)))) (.abs (.div (.add (.var 10) .zero) (.nat 2)))) (.abs (.div (.add (.var 9) .zero) (.nat 2)))) (.abs (.div (.add (.var 8) (.var 13)) (.nat 2)))) (.abs (.div (.add (.var 6) (.var 1)) (.nat 2)))))
  (.pos (.sub (.sub (.sub (.sub (.sub (.sub (.div (.add (.var 0) (.var 0)) (.nat 2)) (.div (.nat 13) (.nat 20))) (.abs (.div (.add (.var 5) .zero) (.nat 2)))) (.abs (.div (.add (.var 4) .zero) (.nat 2)))) (.abs (.div (.add (.var 3) .zero) (.nat 2)))) (.abs (.div (.add (.var 2) (.var 12)) (.nat 2)))) (.abs (.div (.add (.var 1) (.var 6)) (.nat 2)))))))))))))))))))))))))))))))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨16417602225601500939, 0, 645636042579834308, 0⟩, ⟨8762203435012037018, 0, 8762203435012037019, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.TubeTERep
