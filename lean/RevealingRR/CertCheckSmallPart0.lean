import RevealingRR.CertCheckSmallGoals

/-!
# Patient-firms certificate (design (e)) in Lean: chunk theorems, part 0 (2 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 100 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Small

open Set RevealingRR.Tube RevealingRR.Tube.Data_small
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GNNeg0` (1 leaves). -/
def TNNeg0 : Tree :=
  .leaf

theorem chkNNeg0 : checkGA 128 GNNeg0 TNNeg0 boxNNeg0 = true := by
  decide +kernel

/-- The tree of `GIPos0` (1 leaves). -/
def TIPos0 : Tree :=
  .leaf

theorem chkIPos0 : checkGA 128 GIPos0 TIPos0 boxIPos0 = true := by
  decide +kernel

end RevealingRR.CertInLean.Small
