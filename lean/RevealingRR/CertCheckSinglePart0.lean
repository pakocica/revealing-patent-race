import RevealingRR.CertCheckSingleGoals

/-!
# Point certificate (design (b)) in Lean: chunk theorems, part 0 (2 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 100 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Single

open Set RevealingRR.Tube RevealingRR.Tube.Data_single
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GNPos0` (1 leaves). -/
def TNPos0 : Tree :=
  .leaf

theorem chkNPos0 : checkGA 128 GNPos0 TNPos0 boxNPos0 = true := by
  decide +kernel

/-- The tree of `GIPos0` (1 leaves). -/
def TIPos0 : Tree :=
  .leaf

theorem chkIPos0 : checkGA 128 GIPos0 TIPos0 boxIPos0 = true := by
  decide +kernel

end RevealingRR.CertInLean.Single
