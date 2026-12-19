import RevealingRR.CertCheckTubeSERes
import RevealingRR.CertCheckTubeSERep
import RevealingRR.CertCheckTubeSECrit
import RevealingRR.N7bTubeDataRhoX

set_option linter.style.longLine false

/-!
# The C¹ tube SE: the tube fields of `N7bT.Data_rhox.Certificate`, proved in Lean

* `boxSE_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeSERes`), (H2′) ball `Goal` (`CertCheckTubeSERep`);
* `critQSEnuSE_field` (`CritQSEnu`): ball `Goal` on a compact box in the stable eigenvalue
  `ν = −w/(1 − w)` (`CertCheckTubeSECrit`, `CertCheckTubeC1.lean`).

No external certificate.
-/

namespace RevealingRR.CertCheck.TubeSE

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox

/-- **`N7bT.Data_rhox.Certificate.boxSE`, proved in Lean.** -/
theorem boxSE_field :
    TubeBoxIneqs symSE (Icc (7 / 5 : ℝ) (3 / 2)) (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)) (fun _ => 1 / 4) (fun _ => θ₀SE) (fun _ => μSE) (fun _ => RSE) :=
  ⟨TubeSERes.residual_field, TubeSERep.repulsion_field⟩

/-- **`N7bT.Data_rhox.Certificate.critQSEnuSE`, proved in Lean.** -/
theorem critQSEnuSE_field : CritQSEnu (Icc (7 / 5 : ℝ) (3 / 2)) (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)) (fun _ => 1 / 4) (fun _ => RSE) :=
  TubeSECrit.critQSEnu_field

end RevealingRR.CertCheck.TubeSE
