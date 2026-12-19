import RevealingRR.CertCheckTubeExSRes
import RevealingRR.CertCheckTubeExSRep
import RevealingRR.CertCheckTubeExSCrit

set_option linter.style.longLine false

/-!
# The unbounded chart tube ExS is valid, proved in Lean

The tube ExS of `Tube.Data_exclusive.Certificate` (`Data_exclusive.centerS`, system S on `J = Ici (1 / 7 : ℝ)`, chart
`s = 1/(1 + ρ) ∈ (0, 7/8]`, `k = 4`, `θ₀_z = 71/500000`, `μ_z = 19/100`, `θ′_z = 9/10000`, `R_z = 1/100`), with no external certificate:

* `boxS_field` (`TubeBoxIneqs`): (H1) Laurent polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeExSRes`), (H2′) ball `Goal` on `s · J` (`CertCheckTubeExSRep`);
* `critQS_field` (`CritQS`): `z`-form ball `Goal` (`CertCheckTubeExSCrit`);
* `ExS_ineqs`: `TubeIneqs` ((H4) by `chart_consts`).
-/

namespace RevealingRR.CertCheck.TubeExS

open Set RevealingRR.Tube RevealingRR.Tube.Data_exclusive

/-- **`Tube.Data_exclusive.Certificate.boxS`, proved in Lean.** -/
theorem boxS_field :
    TubeBoxIneqs symS (Ici (1 / 7 : ℝ)) (centerS) (chartPmax (3 / 5)) (chartθ₀ (71 / 500000) 4) (chartμ (19 / 100))
      (chartR (1 / 100)) :=
  ⟨TubeExSRes.residual_field, TubeExSRep.repulsion_field⟩

/-- **`Tube.Data_exclusive.Certificate.critQS`, proved in Lean.** -/
theorem critQS_field : CritQS (Ici (1 / 7 : ℝ)) (centerS) (chartPmax (3 / 5)) (chartR (1 / 100)) :=
  TubeExSCrit.critQS_field

/-- **ExS satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem ExS_ineqs :
    TubeIneqs symS (Ici (1 / 7 : ℝ)) (centerS) (chartPmax (3 / 5)) (chartθ₀ (71 / 500000) 4) (chartμ (19 / 100))
      (chartθ' (9 / 10000) 4) (chartR (1 / 100)) :=
  boxS_field.tubeIneqsS (fun _ hρ => chart_consts 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (le_trans (by norm_num) (mem_Ici.1 hρ))) critQS_field

end RevealingRR.CertCheck.TubeExS
