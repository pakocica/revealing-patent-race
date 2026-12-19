import RevealingRR.CertCheck
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

/-! Data of the kernel check of `F234.Data.phi`. Generated file (do not edit). The expression `E` mirrors
`NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p` at `y = Z_T5(p, ρ) + θ′ η`
(`reify` in `CertCheckPhi.lean` is `rfl`). -/

namespace RevealingRR.CertCheck.F234Phi

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck

set_option linter.style.longLine false

def E : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one)
  (.lett (.add (.hz (F234.Data_F234.rowsT5 0) (.var 1) (.var 0)) (.mul (.div (.nat 9) (.nat 100000)) (.var 4)))
  (.lett (.add (.hz (F234.Data_F234.rowsT5 1) (.var 2) (.var 1)) (.mul (.div (.nat 9) (.nat 100000)) (.var 6)))
  (.lett (.add (.hz (F234.Data_F234.rowsT5 2) (.var 3) (.var 2)) (.mul (.div (.nat 9) (.nat 100000)) (.var 8)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 5) (.mul (.var 6) (.var 1))) (.sub .one (.var 2)))) (.sub (.var 1) (.var 2)))
  (.lett (.add (.var 7) (.var 0))
  (.lett (.add (.mul (.var 8) (.sub .one (.var 4))) (.var 1))
  (.sub (.add (.div (.pow (.var 1) 2) (.nat 2)) (.mul (.var 0) (.sub (.sub .one (.var 4)) (.var 3)))) (.mul (.add (.add (.var 8) (.var 0)) (.mul (.var 9) (.var 5))) (.sub (.sub .one (.var 5)) (.var 1))))))))))))

def box0 : List Ball :=
  [⟨1574429606691110231, 0, 1574429606691110232, 0⟩, ⟨9915124939618883994, 0, 7609281930405190043, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

end RevealingRR.CertCheck.F234Phi
