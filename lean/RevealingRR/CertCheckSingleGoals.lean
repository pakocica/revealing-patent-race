import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeMain

/-!
# Point certificate (design (b)) in Lean: the goals and boxes of the pointwise fields

For each pointwise field of `Tube.Data_single.Certificate` the `Goal`s and boxes (fixed-point
scale `P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is the
hypothesis of the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Single

open Set RevealingRR.Tube RevealingRR.Tube.Data_single
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `nPos` (`NPosIneq`), sub-goal `npos` (2 shared lets; variables rho). -/
def GNPos0 : Goal :=
  (.lett (.mul (.nat 2) (.add .one (.var 0)))
  (.lett (.pow (.div .one (.add .one (.var 1))) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.Tube.Data_single.rowsS 0) (.add (.mul .zero (.div (.var 1) (.div (.nat 3) (.nat 5)))) (.neg .one)) .zero) (.hz (RevealingRR.Tube.Data_single.rowsA 0) (.add (.mul .zero (.div (.var 1) (.div .one (.nat 2)))) (.neg .one)) .zero)) (.add (.mul (.div (.nat 23) (.nat 100000)) (.var 0)) (.mul (.div (.nat 33) (.nat 100000)) (.var 0)))))))

/-- The initial box of `GNPos0`. -/
def boxNPos0 : List Ball :=
  [⟨48611766702991209066196372490252601637, 0, 2, 0⟩]

/-- `iPos` (`IPosIneq`), sub-goal `ipos` (7 shared lets; variables rho, e0, e1, e2). -/
def GIPos0 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.mul (.div (.nat 33) (.nat 100000)) (.pow (.div .one (.add .one (.var 1))) 1))
  (.lett (.add (.hz (RevealingRR.Tube.Data_single.rowsA 1) (.var 1) .zero) (.mul (.var 0) (.var 4)))
  (.lett (.add (.hz (RevealingRR.Tube.Data_single.rowsA 0) (.var 2) .zero) (.mul (.var 1) (.var 4)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 1))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 6) (.mul .zero (.var 3))) (.var 0)))
  (.and (.pos (.var 2))
  (.and (.pos (.var 0))
  (.pos (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 0) 2)) (.mul (.mul (.add (.sub (.sub (.var 3) (.var 4)) (.add (.hz (RevealingRR.Tube.Data_single.rowsA 2) (.var 6) .zero) (.mul (.var 5) (.var 10)))) (.var 7)) (.var 0)) (.var 2))) (.mul (.mul (.var 7) (.var 1)) (.pow (.var 2) 2)))))))))))))

/-- The initial box of `GIPos0`. -/
def boxIPos0 : List Ball :=
  [⟨48611766702991209066196372490252601637, 0, 2, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Single
