import RevealingRR.CertCheckRhoxGoals

/-!
# rho_x certificate in Lean: chunk theorems, part 2 (400 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 60 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TCoeffsX000_17 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_17 : checkGA 128 GCoeffsX000 TCoeffsX000_17 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_18 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX000_18 : checkGA 128 GCoeffsX000 TCoeffsX000_18 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_19 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_19 : checkGA 128 GCoeffsX000 TCoeffsX000_19 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_20 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_20 : checkGA 128 GCoeffsX000 TCoeffsX000_20 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_21 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_21 : checkGA 128 GCoeffsX000 TCoeffsX000_21 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_22 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_22 : checkGA 128 GCoeffsX000 TCoeffsX000_22 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_23 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_23 : checkGA 128 GCoeffsX000 TCoeffsX000_23 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_24 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_24 : checkGA 128 GCoeffsX000 TCoeffsX000_24 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_25 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_25 : checkGA 128 GCoeffsX000 TCoeffsX000_25 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_26 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_26 : checkGA 128 GCoeffsX000 TCoeffsX000_26 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_27 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_27 : checkGA 128 GCoeffsX000 TCoeffsX000_27 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

def TCoeffsX000_28 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX000_28 : checkGA 128 GCoeffsX000 TCoeffsX000_28 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX000))))) = true := by
  decide +kernel

/-- The tree of `GPhigamX000` (2 leaves). -/
def TPhigamX000 : Tree :=
  (.node 0 .leaf .leaf)

theorem chkPhigamX000 : checkGA 128 GPhigamX000 TPhigamX000 boxPhigamX000 = true := by
  decide +kernel

/-- The tree of `GDPosLowX010` (3 leaves). -/
def TDPosLowX010 : Tree :=
  (.node 1 .leaf (.node 1 .leaf .leaf))

theorem chkDPosLowX010 : checkGA 128 GDPosLowX010 TDPosLowX010 boxDPosLowX010 = true := by
  decide +kernel

/-- The tree of `GDUPosX010` (1 leaves). -/
def TDUPosX010 : Tree :=
  .leaf

theorem chkDUPosX010 : checkGA 128 GDUPosX010 TDUPosX010 boxDUPosX010 = true := by
  decide +kernel

end RevealingRR.CertInLean.Rhox
