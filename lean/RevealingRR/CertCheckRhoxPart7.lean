import RevealingRR.CertCheckRhoxGoals

/-!
# rho_x certificate in Lean: chunk theorems, part 7 (371 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`, at most 60 leaf boxes each.
Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def TCoeffsX020_8 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cCoeffsX020_8 : checkGA 128 GCoeffsX020 TCoeffsX020_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_9 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_9 : checkGA 128 GCoeffsX020 TCoeffsX020_9 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_10 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_10 : checkGA 128 GCoeffsX020 TCoeffsX020_10 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_11 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_11 : checkGA 128 GCoeffsX020 TCoeffsX020_11 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_12 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_12 : checkGA 128 GCoeffsX020 TCoeffsX020_12 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_13 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_13 : checkGA 128 GCoeffsX020 TCoeffsX020_13 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

def TCoeffsX020_14 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX020_14 : checkGA 128 GCoeffsX020 TCoeffsX020_14 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxCoeffsX020)))) = true := by
  decide +kernel

/-- The tree of `GPhigamX020` (2 leaves). -/
def TPhigamX020 : Tree :=
  (.node 0 .leaf .leaf)

theorem chkPhigamX020 : checkGA 128 GPhigamX020 TPhigamX020 boxPhigamX020 = true := by
  decide +kernel

/-- The tree of `GDPosLowX030` (4 leaves). -/
def TDPosLowX030 : Tree :=
  (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))

theorem chkDPosLowX030 : checkGA 128 GDPosLowX030 TDPosLowX030 boxDPosLowX030 = true := by
  decide +kernel

/-- The tree of `GDUPosX030` (1 leaves). -/
def TDUPosX030 : Tree :=
  .leaf

theorem chkDUPosX030 : checkGA 128 GDUPosX030 TDUPosX030 boxDUPosX030 = true := by
  decide +kernel

/-- The tree of `GDDX030` (3 leaves). -/
def TDDX030 : Tree :=
  (.node 1 (.node 1 .leaf .leaf) .leaf)

theorem chkDDX030 : checkGA 128 GDDX030 TDDX030 boxDDX030 = true := by
  decide +kernel

def TDDX031_0 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf))))

theorem cDDX031_0 : checkGA 128 GDDX031 TDDX031_0 (modifyAt Ball.halfL 0 boxDDX031) = true := by
  decide +kernel

def TDDX031_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cDDX031_1 : checkGA 128 GDDX031 TDDX031_1 (modifyAt Ball.halfR 0 boxDDX031) = true := by
  decide +kernel

def TCoeffsX030_0 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX030_0 : checkGA 128 GCoeffsX030 TCoeffsX030_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX030)))) = true := by
  decide +kernel

def TCoeffsX030_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cCoeffsX030_1 : checkGA 128 GCoeffsX030 TCoeffsX030_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxCoeffsX030)))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Rhox
