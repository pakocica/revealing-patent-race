import RevealingRR.CertCheckThresholdsGoals

/-!
# Thresholds certificate (design (d)) in Lean: chunk theorems, part 0 (29 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 100 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Thresholds

open Set RevealingRR.Tube RevealingRR.Tube.Data_thresholds
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GNNeg10` (5 leaves). -/
def TNNeg10 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf .leaf)))

theorem chkNNeg10 : checkGA 128 GNNeg10 TNNeg10 boxNNeg10 = true := by
  decide +kernel

/-- The tree of `GNNeg20` (5 leaves). -/
def TNNeg20 : Tree :=
  (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))

theorem chkNNeg20 : checkGA 128 GNNeg20 TNNeg20 boxNNeg20 = true := by
  decide +kernel

/-- The tree of `GNPos0` (6 leaves). -/
def TNPos0 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) .leaf)

theorem chkNPos0 : checkGA 128 GNPos0 TNPos0 boxNPos0 = true := by
  decide +kernel

/-- The tree of `GIPos0` (8 leaves). -/
def TIPos0 : Tree :=
  (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf)))))))

theorem chkIPos0 : checkGA 128 GIPos0 TIPos0 boxIPos0 = true := by
  decide +kernel

/-- The tree of `GINeg10` (5 leaves). -/
def TINeg10 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf)

theorem chkINeg10 : checkGA 128 GINeg10 TINeg10 boxINeg10 = true := by
  decide +kernel

end RevealingRR.CertInLean.Thresholds
