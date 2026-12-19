import RevealingRR.CertCheckSrcncGoals

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: chunk theorems, part 5 (491 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TDecW50_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 1 .leaf .leaf) .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cDecW50_0 : checkGA 128 GDecW50 TDecW50_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW50)))) = true := by
  decide +kernel

def TDecW50_1 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cDecW50_1 : checkGA 128 GDecW50 TDecW50_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW50)))) = true := by
  decide +kernel

def TDecW50_2 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cDecW50_2 : checkGA 128 GDecW50 TDecW50_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW50)))) = true := by
  decide +kernel

def TDecW50_3 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))

theorem cDecW50_3 : checkGA 128 GDecW50 TDecW50_3 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW50))))) = true := by
  decide +kernel

def TDecW50_4 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)))) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) .leaf))

theorem cDecW50_4 : checkGA 128 GDecW50 TDecW50_4 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW50))))) = true := by
  decide +kernel

def TDecW50_5 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))))) (.node 1 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))))))

theorem cDecW50_5 : checkGA 128 GDecW50 TDecW50_5 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxDecW50)) = true := by
  decide +kernel

end RevealingRR.CertInLean.Srcnc
