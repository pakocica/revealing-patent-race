import RevealingRR.CertCheckTubeT7ACritData

/-! Generated file. Do not edit. -/

namespace RevealingRR.CertCheck.TubeT7ACrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

set_option linter.style.longLine false

def T0 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) .leaf)))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)))))) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))))))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))))) (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf))))

theorem c0 : checkG 64 G T0 box0 = true := by
  decide +kernel

end RevealingRR.CertCheck.TubeT7ACrit
