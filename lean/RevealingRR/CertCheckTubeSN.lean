import RevealingRR.CertCheckTubeSNRes
import RevealingRR.CertCheckTubeSNRep
import RevealingRR.CertCheckTubeSNCrit
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# The C¹ tube SN: the tube fields of `RootBox.Data_rootbox.Certificate`, proved in Lean

* `SN_tube_box_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeSNRes`), (H2′) ball `Goal` (`CertCheckTubeSNRep`);
* `SN_tube_crit_field` (`N7bT.CritQSEnu`): ball `Goal` on a compact box in the stable eigenvalue
  `ν = −w/(1 − w)` (`CertCheckTubeSNCrit`, `CertCheckTubeC1.lean`).

No external certificate.
-/

namespace RevealingRR.CertCheck.TubeSN

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- **`RootBox.Data_rootbox.Certificate.SN_tube_box`, proved in Lean.** -/
theorem SN_tube_box_field :
    TubeBoxIneqs (N7bT.symSEw dSN) (Icc (1113 / 10000 : ℝ) (1114 / 10000)) (cSN) (fun _ => pmaxSN) (fun _ => θ₀SN) (fun _ => μSN) (fun _ => RSN) :=
  ⟨TubeSNRes.residual_field, TubeSNRep.repulsion_field⟩

/-- **`RootBox.Data_rootbox.Certificate.SN_tube_crit`, proved in Lean.** -/
theorem SN_tube_crit_field : N7bT.CritQSEnu (Icc (1113 / 10000 : ℝ) (1114 / 10000)) (cSN) (fun _ => pmaxSN) (fun _ => RSN) :=
  TubeSNCrit.critQSEnu_field

end RevealingRR.CertCheck.TubeSN
