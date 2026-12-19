import RevealingRR.CertCheckTubeAIRes
import RevealingRR.CertCheckTubeAIRep
import RevealingRR.CertCheckTubeAICrit
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# The C¹ tube AI: the tube fields of `RootBox.Data_rootbox.Certificate`, proved in Lean

* `AI_tube_box_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeAIRes`), (H2′) ball `Goal` (`CertCheckTubeAIRep`);
* `AI_tube_crit_field` (`N7bT.CritQAEnu`): ball `Goal` on a compact box in the stable eigenvalue
  `ν = −w/(1 − w)` (`CertCheckTubeAICrit`, `CertCheckTubeC1.lean`).

No external certificate.
-/

namespace RevealingRR.CertCheck.TubeAI

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- **`RootBox.Data_rootbox.Certificate.AI_tube_box`, proved in Lean.** -/
theorem AI_tube_box_field :
    TubeBoxIneqs (N7bT.symAEw dAI) (Icc (1706 / 10000 : ℝ) (1707 / 10000)) (cAI) (fun _ => pmaxAI) (fun _ => θ₀AI) (fun _ => μAI) (fun _ => RAI) :=
  ⟨TubeAIRes.residual_field, TubeAIRep.repulsion_field⟩

/-- **`RootBox.Data_rootbox.Certificate.AI_tube_crit`, proved in Lean.** -/
theorem AI_tube_crit_field : N7bT.CritQAEnu (Icc (1706 / 10000 : ℝ) (1707 / 10000)) (cAI) (fun _ => pmaxAI) (fun _ => RAI) :=
  TubeAICrit.critQAEnu_field

end RevealingRR.CertCheck.TubeAI
