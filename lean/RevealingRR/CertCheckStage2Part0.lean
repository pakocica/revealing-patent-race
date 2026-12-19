import RevealingRR.CertCheckStage2Goals

/-!
# Stage-2 certificate in Lean: chunk theorems, part 0 (497 leaves)

Affine-arithmetic checks (`CertCheckAA.lean`) by `decide +kernel`,
at most 100 leaf boxes each. Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Stage2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_stage2
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

/-- The tree of `GSepW000` (96 leaves). -/
def TSepW000 : Tree :=
  (.node 1 .leaf (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))))))))

theorem chkSepW000 : checkGA 128 GSepW000 TSepW000 boxSepW000 = true := by
  decide +kernel

def TSepW001_0 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)

theorem cSepW001_0 : checkGA 128 GSepW001 TSepW001_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxSepW001)) = true := by
  decide +kernel

def TSepW001_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)

theorem cSepW001_1 : checkGA 128 GSepW001 TSepW001_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxSepW001)) = true := by
  decide +kernel

def TSepW001_2 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)

theorem cSepW001_2 : checkGA 128 GSepW001 TSepW001_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxSepW001)) = true := by
  decide +kernel

def TSepW001_3 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf)) .leaf)

theorem cSepW001_3 : checkGA 128 GSepW001 TSepW001_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxSepW001)) = true := by
  decide +kernel

/-- The tree of `GJuncW000` (1 leaves). -/
def TJuncW000 : Tree :=
  .leaf

theorem chkJuncW000 : checkGA 128 GJuncW000 TJuncW000 boxJuncW000 = true := by
  decide +kernel

/-- The tree of `GRegionW000` (4 leaves). -/
def TRegionW000 : Tree :=
  (.node 1 .leaf (.node 1 .leaf (.node 1 .leaf .leaf)))

theorem chkRegionW000 : checkGA 128 GRegionW000 TRegionW000 boxRegionW000 = true := by
  decide +kernel

/-- The tree of `GSepW010` (74 leaves). -/
def TSepW010 : Tree :=
  (.node 1 .leaf (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))))))))

theorem chkSepW010 : checkGA 128 GSepW010 TSepW010 boxSepW010 = true := by
  decide +kernel

def TSepW011_0 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) .leaf))) .leaf)

theorem cSepW011_0 : checkGA 128 GSepW011 TSepW011_0 (modifyAt Ball.halfL 0 boxSepW011) = true := by
  decide +kernel

end RevealingRR.CertInLean.Stage2
