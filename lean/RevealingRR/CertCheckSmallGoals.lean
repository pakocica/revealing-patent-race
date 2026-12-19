import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeThresholds

/-!
# Patient-firms certificate (design (e)) in Lean: the goals and boxes of the pointwise fields

For each pointwise field of `Tube.Data_small.Certificate` the `Goal`s and boxes (fixed-point scale
`P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is the hypothesis of
the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Small

open Set RevealingRR.Tube RevealingRR.Tube.Data_small
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `nNeg` (`NNegIneq`), sub-goal `nneg` (3 shared lets; variables rho). -/
def GNNeg0 : Goal :=
  (.lett (.mul (.nat 2) (.add .one (.var 0)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 50) (.nat 51))) .one) (.sub .one (.div (.nat 50) (.nat 51))))
  (.lett (.pow (.div .one (.add .one (.var 2))) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.Tube.Data_small.rowsS0 0) (.add (.mul .zero (.div (.var 2) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.var 1)) (.hz (RevealingRR.Tube.Data_small.rowsA0 0) (.add (.mul .zero (.div (.var 2) (.div .one (.nat 2)))) (.neg .one)) (.var 1))) (.mul (.div (.nat 11) (.nat 2500)) (.var 0))) (.mul (.div (.nat 11) (.nat 10000)) (.var 0))))))))

/-- The initial box of `GNNeg0`. -/
def boxNNeg0 : List Ball :=
  [⟨3402823669209384634633746074317682115, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `iPos` (`IPosIneq`), sub-goal `ipos` (8 shared lets; variables rho, e0, e1, e2). -/
def GIPos0 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 50) (.nat 51))) .one) (.sub .one (.div (.nat 50) (.nat 51))))
  (.lett (.mul (.div (.nat 11) (.nat 10000)) (.pow (.div .one (.add .one (.var 2))) 1))
  (.lett (.add (.hz (RevealingRR.Tube.Data_small.rowsA0 1) (.var 2) (.var 1)) (.mul (.var 0) (.var 5)))
  (.lett (.add (.hz (RevealingRR.Tube.Data_small.rowsA0 0) (.var 3) (.var 2)) (.mul (.var 1) (.var 5)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 1))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 7) (.mul .zero (.var 3))) (.var 0)))
  (.and (.pos (.var 2))
  (.and (.pos (.var 0))
  (.pos (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 0) 2)) (.mul (.mul (.add (.sub (.sub (.var 3) (.var 4)) (.add (.hz (RevealingRR.Tube.Data_small.rowsA0 2) (.var 7) (.var 6)) (.mul (.var 5) (.var 11)))) (.var 8)) (.var 0)) (.var 2))) (.mul (.mul (.var 8) (.var 1)) (.pow (.var 2) 2))))))))))))))

/-- The initial box of `GIPos0`. -/
def boxIPos0 : List Ball :=
  [⟨3402823669209384634633746074317682115, 0, 3402823669209384634633746074317682116, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Small
