import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeMain

/-!
# Exclusivity certificate (design (a)) in Lean: the goals and boxes of the bounded pointwise fields

For each bounded pointwise field of `Tube.Data_exclusive.Certificate` the `Goal`s and boxes
(fixed-point scale `P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is
the hypothesis of the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Exclusive

open Set RevealingRR.Tube RevealingRR.Tube.Data_exclusive
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `iPos` (`IPosIneq`), sub-goal `ipos` (8 shared lets; variables rho, e0, e1, e2). -/
def GIPos0 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 53) (.nat 100)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) .zero) .one) (.sub .one .zero))
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.div .one (.add .one (.var 2))) 5))
  (.lett (.add (.hz (RevealingRR.Tube.Data_exclusive.rowsA 1) (.var 2) (.var 1)) (.mul (.var 0) (.var 5)))
  (.lett (.add (.hz (RevealingRR.Tube.Data_exclusive.rowsA 0) (.var 3) (.var 2)) (.mul (.var 1) (.var 5)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 1))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 7) (.mul .zero (.var 3))) (.var 0)))
  (.and (.pos (.var 2))
  (.and (.pos (.var 0))
  (.pos (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 0) 2)) (.mul (.mul (.add (.sub (.sub (.var 3) (.var 4)) (.add (.hz (RevealingRR.Tube.Data_exclusive.rowsA 2) (.var 7) (.var 6)) (.mul (.var 5) (.var 11)))) (.var 8)) (.var 0)) (.var 2))) (.mul (.mul (.var 8) (.var 1)) (.pow (.var 2) 2))))))))))))))

/-- The initial box of `GIPos0`. -/
def boxIPos0 : List Ball :=
  [⟨24305883351495604533098186245126300819, 0, 24305883351495604533098186245126300820, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Exclusive
