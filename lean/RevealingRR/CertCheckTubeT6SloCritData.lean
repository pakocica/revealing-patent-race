import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeDataN7bOrbit

set_option linter.style.longLine false

/-! `CertCheckTubeT6SloCrit`: the ball `Goal` and the box (generated file). -/

namespace RevealingRR.CertCheck.TubeT6S_loCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.mul (.sub .one (.pow (.var 1) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 1) 2))))
  (.or (.or (.pos (.sub (.var 0) (.mul (.div (.nat 43) (.nat 50)) (.var 1))))
  (.pos (.sub (.mul (.div (.nat 853) (.nat 5000)) (.var 1)) (.var 0))))
  (.lett (.add (.var 1) (.var 0))
  (.lett (.div (.sub .one (.pow (.var 3) 2)) (.sub (.add .one (.var 3)) (.pow (.var 3) 2)))
  (.lett (.sub (.div (.var 1) (.mul (.sub (.add .one (.var 4)) (.pow (.var 4) 2)) (.div (.nat 3) (.nat 5)))) .one)
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div (.var 4) (.var 2))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.and (.pos (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 5)) (.mul (.var 6) (.var 3))))
  (.pos (.sub (.mul (.pow (.div .one (.nat 10000)) 2) (.pow (.div (.var 5) (.var 3)) 2)) (.add (.pow (.sub (.var 2) (.hz (Data_orbit.rowsT6S_lo 0) (.var 1) (.var 0))) 2) (.pow (.sub (.mul (.var 6) (.var 2)) (.hz (Data_orbit.rowsT6S_lo 1) (.var 1) (.var 0))) 2))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

end RevealingRR.CertCheck.TubeT6S_loCrit
