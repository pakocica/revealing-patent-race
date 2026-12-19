import RevealingRR.CertCheckSrcncGoals

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: chunk theorems, part 1 (481 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TDecW20_6 : Tree :=
  (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf))))) (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf)))))))

theorem cDecW20_6 : checkGA 128 GDecW20 TDecW20_6 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))) = true := by
  decide +kernel

def TDecW20_7 : Tree :=
  (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))

theorem cDecW20_7 : checkGA 128 GDecW20 TDecW20_7 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))) = true := by
  decide +kernel

def TDecW20_8 : Tree :=
  (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))))) (.node 1 .leaf (.node 1 (.node 0 (.node 0 .leaf .leaf) .leaf) (.node 0 (.node 1 (.node 1 (.node 0 (.node 0 .leaf .leaf) .leaf) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf (.node 1 .leaf .leaf))))) (.node 0 .leaf .leaf)))))))

theorem cDecW20_8 : checkGA 128 GDecW20 TDecW20_8 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))) = true := by
  decide +kernel

def TDecW20_9 : Tree :=
  (.node 0 .leaf .leaf)

theorem cDecW20_9 : checkGA 128 GDecW20 TDecW20_9 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))))) = true := by
  decide +kernel

def TDecW20_10 : Tree :=
  (.node 1 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 (.node 0 (.node 0 (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 0 (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf)))))))) (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cDecW20_10 : checkGA 128 GDecW20 TDecW20_10 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))))) = true := by
  decide +kernel

def TDecW20_11 : Tree :=
  .leaf

theorem cDecW20_11 : checkGA 128 GDecW20 TDecW20_11 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))))))) = true := by
  decide +kernel

def TDecW20_12 : Tree :=
  (.node 1 .leaf (.node 1 (.node 0 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))))) (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))))))) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)))))

theorem cDecW20_12 : checkGA 128 GDecW20 TDecW20_12 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))))))) = true := by
  decide +kernel

def TDecW20_13 : Tree :=
  .leaf

theorem cDecW20_13 : checkGA 128 GDecW20 TDecW20_13 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))))))))) = true := by
  decide +kernel

def TDecW20_14 : Tree :=
  (.node 0 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf))) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)))

theorem cDecW20_14 : checkGA 128 GDecW20 TDecW20_14 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20)))))))))))) = true := by
  decide +kernel

def TDecW20_15 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf))

theorem cDecW20_15 : checkGA 128 GDecW20 TDecW20_15 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))))))))))) = true := by
  decide +kernel

def TDecW20_16 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) .leaf) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 .leaf (.node 0 .leaf (.node 1 .leaf .leaf)))) .leaf) (.node 1 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) .leaf)) .leaf)) .leaf))

theorem cDecW20_16 : checkGA 128 GDecW20 TDecW20_16 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))))))))))))) = true := by
  decide +kernel

def TDecW20_17 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cDecW20_17 : checkGA 128 GDecW20 TDecW20_17 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxDecW20))) = true := by
  decide +kernel

def TDecW20_18 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))))))

theorem cDecW20_18 : checkGA 128 GDecW20 TDecW20_18 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxDecW20)) = true := by
  decide +kernel

def TDecW30_0 : Tree :=
  (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))

theorem cDecW30_0 : checkGA 128 GDecW30 TDecW30_0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30)))))) = true := by
  decide +kernel

def TDecW30_1 : Tree :=
  (.node 0 .leaf .leaf)

theorem cDecW30_1 : checkGA 128 GDecW30 TDecW30_1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30)))))))) = true := by
  decide +kernel

def TDecW30_2 : Tree :=
  (.node 0 .leaf .leaf)

theorem cDecW30_2 : checkGA 128 GDecW30 TDecW30_2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxDecW30)))))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Srcnc
