import RevealingRR.CertCheckSrcncGoals

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: chunk theorems, part 7 (156 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TDecW50_13 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf))

theorem cDecW50_13 : checkGA 128 GDecW50 TDecW50_13 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW50))))) = true := by
  decide +kernel

def TDecW50_14 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))))) (.node 1 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))))))

theorem cDecW50_14 : checkGA 128 GDecW50 TDecW50_14 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxDecW50)) = true := by
  decide +kernel

end RevealingRR.CertInLean.Srcnc
