import RevealingRR.CertCheckSrcncGoals

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: chunk theorems, part 0 (440 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TDecW10_0 : Tree :=
  (.node 1 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))))

theorem cDecW10_0 : checkGA 128 GDecW10 TDecW10_0 (modifyAt Ball.halfL 0 boxDecW10) = true := by
  decide +kernel

def TDecW10_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 .leaf .leaf)) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cDecW10_1 : checkGA 128 GDecW10 TDecW10_1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW10)) = true := by
  decide +kernel

def TDecW10_2 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))))

theorem cDecW10_2 : checkGA 128 GDecW10 TDecW10_2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxDecW10)) = true := by
  decide +kernel

def TDecW20_0 : Tree :=
  (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))

theorem cDecW20_0 : checkGA 128 GDecW20 TDecW20_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW20)))) = true := by
  decide +kernel

def TDecW20_1 : Tree :=
  (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)))))))

theorem cDecW20_1 : checkGA 128 GDecW20 TDecW20_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW20)))) = true := by
  decide +kernel

def TDecW20_2 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cDecW20_2 : checkGA 128 GDecW20 TDecW20_2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW20))) = true := by
  decide +kernel

def TDecW20_3 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))))

theorem cDecW20_3 : checkGA 128 GDecW20 TDecW20_3 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxDecW20)) = true := by
  decide +kernel

def TDecW20_4 : Tree :=
  (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))

theorem cDecW20_4 : checkGA 128 GDecW20 TDecW20_4 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))) = true := by
  decide +kernel

def TDecW20_5 : Tree :=
  (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 0 .leaf (.node 0 .leaf .leaf))) (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf)))))))

theorem cDecW20_5 : checkGA 128 GDecW20 TDecW20_5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Srcnc
