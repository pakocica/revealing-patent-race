import RevealingRR.CertCheckTubeSNRepData

/-! Generated file. Do not edit. -/

namespace RevealingRR.CertCheck.TubeSNRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

set_option linter.style.longLine false

def T0 : Tree :=
  (.node 1 (.node 1 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf))))))

theorem c0 : checkG 64 G T0 box0 = true := by
  decide +kernel

end RevealingRR.CertCheck.TubeSNRep
