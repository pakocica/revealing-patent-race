import RevealingRR.CertCheckTubeANRes
import RevealingRR.CertCheckTubeANRep
import RevealingRR.CertCheckTubeANCrit
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# The C¹ tube AN: the tube fields of `RootBox.Data_rootbox.Certificate`, proved in Lean

* `AN_tube_box_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeANRes`), (H2′) ball `Goal` (`CertCheckTubeANRep`);
* `AN_tube_crit_field` (`N7bT.CritQAEnu`): ball `Goal` on a compact box in the stable eigenvalue
  `ν = −w/(1 − w)` (`CertCheckTubeANCrit`, `CertCheckTubeC1.lean`).

No external certificate.
-/

namespace RevealingRR.CertCheck.TubeAN

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- **`RootBox.Data_rootbox.Certificate.AN_tube_box`, proved in Lean.** -/
theorem AN_tube_box_field :
    TubeBoxIneqs (N7bT.symAEw dAN) (Icc (1113 / 10000 : ℝ) (1114 / 10000)) (cAN) (fun _ => pmaxAN) (fun _ => θ₀AN) (fun _ => μAN) (fun _ => RAN) :=
  ⟨TubeANRes.residual_field, TubeANRep.repulsion_field⟩

/-- **`RootBox.Data_rootbox.Certificate.AN_tube_crit`, proved in Lean.** -/
theorem AN_tube_crit_field : N7bT.CritQAEnu (Icc (1113 / 10000 : ℝ) (1114 / 10000)) (cAN) (fun _ => pmaxAN) (fun _ => RAN) :=
  TubeANCrit.critQAEnu_field

end RevealingRR.CertCheck.TubeAN
