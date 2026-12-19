import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeThresholds

/-!
# Thresholds certificate (design (d)) in Lean: the goals and boxes of the bounded pointwise fields

For each bounded pointwise field of `Tube.Data_thresholds.Certificate` the `Goal`s and boxes
(fixed-point scale `P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is
the hypothesis of the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Thresholds

open Set RevealingRR.Tube RevealingRR.Tube.Data_thresholds
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `nNeg1` (`NNegIneq`), sub-goal `nneg` (3 shared lets; variables rho). -/
def GNNeg10 : Goal :=
  (.lett (.mul (.nat 2) (.add .one (.var 0)))
  (.lett (.div (.nat 2) (.add .one (.var 1)))
  (.lett (.div .one (.add .one (.var 2)))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.Tube.Data_thresholds.rowsSn 0) (.add (.mul .zero (.div (.var 2) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.var 1) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))) (.hz (RevealingRR.Tube.Data_exclusive.rowsA 0) (.add (.mul .zero (.div (.var 2) (.div (.nat 53) (.nat 100)))) (.neg .one)) (.div (.sub (.sub (.var 1) .zero) .one) (.sub .one .zero)))) (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.var 0) 1))) (.mul (.div (.nat 49) (.nat 100000)) (.pow (.var 0) 5))))))))

/-- The initial box of `GNNeg10`. -/
def boxNNeg10 : List Ball :=
  [⟨17014118346046923173168730371588410573, 0, 17014118346046923173168730371588410574, 0⟩]

/-- `nNeg2` (`NNegIneq`), sub-goal `nneg` (3 shared lets; variables rho). -/
def GNNeg20 : Goal :=
  (.lett (.mul (.nat 2) (.add .one (.var 0)))
  (.lett (.div (.nat 2) (.add .one (.var 1)))
  (.lett (.pow (.div .one (.add .one (.var 2))) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.Tube.Data_thresholds.rowsSn 0) (.add (.mul .zero (.div (.var 2) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.var 1) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))) (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 0) (.add (.mul .zero (.div (.var 2) (.div .one (.nat 2)))) (.neg .one)) (.div (.sub (.sub (.var 1) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119)))))) (.mul (.div (.nat 91) (.nat 100000000)) (.var 0))) (.mul (.div (.nat 3) (.nat 25000000)) (.var 0))))))))

/-- The initial box of `GNNeg20`. -/
def boxNNeg20 : List Ball :=
  [⟨35950832065197148664905527275166311541, 0, 1922595373103302318568066531989490396, 0⟩]

/-- `nPos` (`NPosIneq`), sub-goal `npos` (3 shared lets; variables rho). -/
def GNPos0 : Goal :=
  (.lett (.mul (.nat 2) (.add .one (.var 0)))
  (.lett (.div (.nat 2) (.add .one (.var 1)))
  (.lett (.pow (.div .one (.add .one (.var 2))) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.Tube.Data_thresholds.rowsSn 0) (.add (.mul .zero (.div (.var 2) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.var 1) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))) (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 0) (.add (.mul .zero (.div (.var 2) (.div .one (.nat 2)))) (.neg .one)) (.div (.sub (.sub (.var 1) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119)))))) (.add (.mul (.div (.nat 91) (.nat 100000000)) (.var 0)) (.mul (.div (.nat 3) (.nat 25000000)) (.var 0))))))))

/-- The initial box of `GNPos0`. -/
def boxNPos0 : List Ball :=
  [⟨43259611188991876948008151879075790197, 0, 5352155513999332118188220611176811442, 0⟩]

/-- `iPos` (`IPosIneq`), sub-goal `ipos` (8 shared lets; variables rho, e0, e1, e2). -/
def GIPos0 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.mul (.div (.nat 3) (.nat 25000000)) (.pow (.div .one (.add .one (.var 2))) 1))
  (.lett (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 1) (.var 2) (.var 1)) (.mul (.var 0) (.var 5)))
  (.lett (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 0) (.var 3) (.var 2)) (.mul (.var 1) (.var 5)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 1))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 7) (.mul .zero (.var 3))) (.var 0)))
  (.and (.pos (.var 2))
  (.and (.pos (.var 0))
  (.pos (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 0) 2)) (.mul (.mul (.add (.sub (.sub (.var 3) (.var 4)) (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 2) (.var 7) (.var 6)) (.mul (.var 5) (.var 11)))) (.var 8)) (.var 0)) (.var 2))) (.mul (.mul (.var 8) (.var 1)) (.pow (.var 2) 2))))))))))))))

/-- The initial box of `GIPos0`. -/
def boxIPos0 : List Ball :=
  [⟨53331969249851655466524040259056129256, 0, 4720202546860446400327667768803527620, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `iNeg1` (`INegIneq`), sub-goal `ineg` (8 shared lets; variables rho, e0, e1, e2). -/
def GINeg10 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.mul (.div (.nat 3) (.nat 25000000)) (.pow (.div .one (.add .one (.var 2))) 1))
  (.lett (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 1) (.var 2) (.var 1)) (.mul (.var 0) (.var 5)))
  (.lett (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 0) (.var 3) (.var 2)) (.mul (.var 1) (.var 5)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 1))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 7) (.mul .zero (.var 3))) (.var 0)))
  (.and (.pos (.var 2))
  (.or (.pos (.neg (.var 0)))
  (.pos (.neg (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 0) 2)) (.mul (.mul (.add (.sub (.sub (.var 3) (.var 4)) (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsAw 2) (.var 7) (.var 6)) (.mul (.var 5) (.var 11)))) (.var 8)) (.var 0)) (.var 2))) (.mul (.mul (.var 8) (.var 1)) (.pow (.var 2) 2)))))))))))))))

/-- The initial box of `GINeg10`. -/
def boxINeg10 : List Ball :=
  [⟨61369924874191251885619610450319396937, 0, 3283724840787056172421564961716563242, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Thresholds
