import RevealingRR.CertCheckTubeSERepData

/-! Generated file. Do not edit. -/

namespace RevealingRR.CertCheck.TubeSERep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

set_option linter.style.longLine false

def T0 : Tree :=
  (.node 1 .leaf .leaf)

theorem c0 : checkG 64 G T0 box0 = true := by
  decide +kernel

end RevealingRR.CertCheck.TubeSERep
