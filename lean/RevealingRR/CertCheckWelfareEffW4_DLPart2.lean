import RevealingRR.CertCheckAA
import RevealingRR.CertCheckWelfareEffW4Data

set_option maxRecDepth 100000

/-! Generated file. Do not edit. -/

namespace RevealingRR.CertCheck.WelfareEffW4.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

set_option linter.style.longLine false

def T44 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c44 : checkA 128 E T44 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T45 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c45 : checkA 128 E T45 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T46 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c46 : checkA 128 E T46 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T47 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c47 : checkA 128 E T47 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T48 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c48 : checkA 128 E T48 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T49 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c49 : checkA 128 E T49 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T50 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c50 : checkA 128 E T50 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T51 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c51 : checkA 128 E T51 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T52 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c52 : checkA 128 E T52 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T53 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c53 : checkA 128 E T53 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T54 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c54 : checkA 128 E T54 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T55 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c55 : checkA 128 E T55 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T56 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c56 : checkA 128 E T56 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T57 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c57 : checkA 128 E T57 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T58 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c58 : checkA 128 E T58 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T59 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c59 : checkA 128 E T59 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T60 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c60 : checkA 128 E T60 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T61 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c61 : checkA 128 E T61 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T62 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c62 : checkA 128 E T62 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T63 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c63 : checkA 128 E T63 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T64 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c64 : checkA 128 E T64 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

def T65 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem c65 : checkA 128 E T65 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0)))))))) = true := by
  decide +kernel

end RevealingRR.CertCheck.WelfareEffW4.F_DL
