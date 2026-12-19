import RevealingRR.CertCheckRhoxGoals

/-!
# rho_x certificate in Lean: chunk theorems, part 4 (389 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 60 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TCoeffsX010_8 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_8 : checkGA 128 GCoeffsX010 TCoeffsX010_8 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_9 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_9 : checkGA 128 GCoeffsX010 TCoeffsX010_9 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_10 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_10 : checkGA 128 GCoeffsX010 TCoeffsX010_10 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_11 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_11 : checkGA 128 GCoeffsX010 TCoeffsX010_11 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_12 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf)))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cCoeffsX010_12 : checkGA 128 GCoeffsX010 TCoeffsX010_12 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010)))) = true := by
  decide +kernel

def TCoeffsX010_13 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 .leaf (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 .leaf (.node 1 .leaf .leaf))))))

theorem cCoeffsX010_13 : checkGA 128 GCoeffsX010 TCoeffsX010_13 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxCoeffsX010)))) = true := by
  decide +kernel

def TCoeffsX010_14 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_14 : checkGA 128 GCoeffsX010 TCoeffsX010_14 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_15 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX010_15 : checkGA 128 GCoeffsX010 TCoeffsX010_15 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_16 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_16 : checkGA 128 GCoeffsX010 TCoeffsX010_16 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_17 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX010_17 : checkGA 128 GCoeffsX010 TCoeffsX010_17 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Rhox
