import RevealingRR.CertCheckTubeT5CritData

/-! Generated file. Do not edit. -/

namespace RevealingRR.CertCheck.TubeT5Crit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

set_option linter.style.longLine false

def T0 : Tree :=
  (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))

theorem c0 : checkG 64 G T0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 box0)) = true := by
  decide +kernel

def T1 : Tree :=
  (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)))))))

theorem c1 : checkG 64 G T1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0)))) = true := by
  decide +kernel

def T2 : Tree :=
  .leaf

theorem c2 : checkG 64 G T2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0))))) = true := by
  decide +kernel

def T3 : Tree :=
  .leaf

theorem c3 : checkG 64 G T3 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0))))))) = true := by
  decide +kernel

def T4 : Tree :=
  .leaf

theorem c4 : checkG 64 G T4 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0))))))))) = true := by
  decide +kernel

def T5 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 .leaf (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 0 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf))))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))))) (.node 0 .leaf (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) .leaf)))) .leaf)))) .leaf)

theorem c5 : checkG 64 G T5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 box0)))))))))) = true := by
  decide +kernel

end RevealingRR.CertCheck.TubeT5Crit
