import RevealingRR.CertCheckRhoxGoals

/-!
# rho_x certificate in Lean: chunk theorems, part 3 (372 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 60 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GDDX010` (4 leaves). -/
def TDDX010 : Tree :=
  (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))

theorem chkDDX010 : checkGA 128 GDDX010 TDDX010 boxDDX010 = true := by
  decide +kernel

def TDDX011_0 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 1 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf))))))

theorem cDDX011_0 : checkGA 128 GDDX011 TDDX011_0 (modifyAt Ball.halfL 1 boxDDX011) = true := by
  decide +kernel

def TDDX011_1 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cDDX011_1 : checkGA 128 GDDX011 TDDX011_1 (modifyAt Ball.halfR 1 boxDDX011) = true := by
  decide +kernel

def TCoeffsX010_0 : Tree :=
  (.node 1 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_0 : checkGA 128 GCoeffsX010 TCoeffsX010_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_1 : Tree :=
  (.node 1 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_1 : checkGA 128 GCoeffsX010 TCoeffsX010_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_2 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_2 : checkGA 128 GCoeffsX010 TCoeffsX010_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_3 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_3 : checkGA 128 GCoeffsX010 TCoeffsX010_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_4 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_4 : checkGA 128 GCoeffsX010 TCoeffsX010_4 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_5 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_5 : checkGA 128 GCoeffsX010 TCoeffsX010_5 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_6 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_6 : checkGA 128 GCoeffsX010 TCoeffsX010_6 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

def TCoeffsX010_7 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX010_7 : checkGA 128 GCoeffsX010 TCoeffsX010_7 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX010))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Rhox
