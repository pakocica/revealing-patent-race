import RevealingRR.CertCheckSrcncGoals

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: chunk theorems, part 3 (446 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TDecW30_9 : Tree :=
  (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))))))))

theorem cDecW30_9 : checkGA 128 GDecW30 TDecW30_9 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30))))) = true := by
  decide +kernel

def TDecW30_10 : Tree :=
  (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem cDecW30_10 : checkGA 128 GDecW30 TDecW30_10 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30))))) = true := by
  decide +kernel

def TDecW30_11 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf)) .leaf)) (.node 0 .leaf .leaf)))

theorem cDecW30_11 : checkGA 128 GDecW30 TDecW30_11 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30)))) = true := by
  decide +kernel

def TDecW30_12 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))))

theorem cDecW30_12 : checkGA 128 GDecW30 TDecW30_12 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxDecW30)) = true := by
  decide +kernel

def TDecW30_13 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) .leaf)))))) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf)))) (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 .leaf .leaf))))))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)))) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 .leaf .leaf))))))))

theorem cDecW30_13 : checkGA 128 GDecW30 TDecW30_13 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW30)))) = true := by
  decide +kernel

def TDecW30_14 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) .leaf))

theorem cDecW30_14 : checkGA 128 GDecW30 TDecW30_14 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW30)))) = true := by
  decide +kernel

def TDecW30_15 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 0 .leaf .leaf))))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))

theorem cDecW30_15 : checkGA 128 GDecW30 TDecW30_15 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW30))) = true := by
  decide +kernel

def TDecW30_16 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))))

theorem cDecW30_16 : checkGA 128 GDecW30 TDecW30_16 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxDecW30)) = true := by
  decide +kernel

end RevealingRR.CertInLean.Srcnc
