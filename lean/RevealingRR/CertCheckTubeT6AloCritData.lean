import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeDataN7bOrbit

set_option linter.style.longLine false

/-! `CertCheckTubeT6AloCrit`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT6A_loCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.sub .one (.pow (.var 1) 4))
  (.or (.pos (.sub (.pow (.var 3) 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))))
  (.or (.pos (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 3) 2)))
  (.lett (.add (.div (.pow (.sub .one (.pow (.var 2) 2)) 2) (.mul (.nat 2) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))) (.div (.mul (.var 2) (.var 1)) (.add (.var 0) (.var 3))))
  (.or (.or (.pos (.sub (.var 0) (.mul (.add .one (.div (.nat 43) (.nat 50))) (.var 3))))
  (.pos (.sub (.mul (.add .one (.div (.nat 853) (.nat 5000))) (.var 3)) (.var 0))))
  (.lett (.sub .one (.div (.var 2) (.add (.var 1) (.var 4))))
  (.lett (.div (.sub .one (.pow (.var 4) 2)) (.sub (.add .one (.var 4)) (.pow (.var 4) 2)))
  (.lett (.sub (.div (.mul (.nat 2) (.var 2)) (.div (.nat 3) (.nat 5))) .one)
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div (.var 6) (.var 3))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.and (.pos (.sub (.div (.nat 3) (.nat 5)) (.var 4)))
  (.pos (.sub (.mul (.pow (.div .one (.nat 10000)) 2) (.pow (.div (.var 7) (.var 4)) 2)) (.add (.add (.pow (.sub (.var 3) (.hz (Data_orbit.rowsT6A_lo 0) (.var 1) (.var 0))) 2) (.pow (.sub (.var 2) (.hz (Data_orbit.rowsT6A_lo 1) (.var 1) (.var 0))) 2)) (.pow (.sub (.mul (.var 7) (.var 2)) (.hz (Data_orbit.rowsT6A_lo 2) (.var 1) (.var 0))) 2)))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨27670116110564327424, 0, 27670116110564327425, 0⟩]

end RevealingRR.CertCheck.TubeT6A_loCrit
