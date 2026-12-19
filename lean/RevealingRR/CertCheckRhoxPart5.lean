import RevealingRR.CertCheckRhoxGoals

/-!
# rho_x certificate in Lean: chunk theorems, part 5 (369 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 60 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TCoeffsX010_18 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_18 : checkGA 128 GCoeffsX010 TCoeffsX010_18 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_19 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX010_19 : checkGA 128 GCoeffsX010 TCoeffsX010_19 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_20 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_20 : checkGA 128 GCoeffsX010 TCoeffsX010_20 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_21 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX010_21 : checkGA 128 GCoeffsX010 TCoeffsX010_21 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_22 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_22 : checkGA 128 GCoeffsX010 TCoeffsX010_22 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_23 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_23 : checkGA 128 GCoeffsX010 TCoeffsX010_23 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_24 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_24 : checkGA 128 GCoeffsX010 TCoeffsX010_24 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_25 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_25 : checkGA 128 GCoeffsX010 TCoeffsX010_25 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_26 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_26 : checkGA 128 GCoeffsX010 TCoeffsX010_26 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_27 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_27 : checkGA 128 GCoeffsX010 TCoeffsX010_27 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_28 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_28 : checkGA 128 GCoeffsX010 TCoeffsX010_28 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX010))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Rhox
