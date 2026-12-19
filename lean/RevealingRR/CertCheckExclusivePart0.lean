import RevealingRR.CertCheckExclusiveGoals

/-!
# Exclusivity certificate (design (a)) in Lean: chunk theorems, part 0 (6 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 100 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Exclusive

open Set RevealingRR.Tube RevealingRR.Tube.Data_exclusive
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GIPos0` (6 leaves). -/
def TIPos0 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))

theorem chkIPos0 : checkGA 128 GIPos0 TIPos0 boxIPos0 = true := by
  decide +kernel

end RevealingRR.CertInLean.Exclusive
