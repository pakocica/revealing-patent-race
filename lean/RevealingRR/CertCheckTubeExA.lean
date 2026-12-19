import RevealingRR.CertCheckTubeExARes
import RevealingRR.CertCheckTubeExARep
import RevealingRR.CertCheckTubeExACrit

set_option linter.style.longLine false

/-!
# The unbounded chart tube ExA is valid, proved in Lean

The tube ExA of `Tube.Data_exclusive.Certificate` (`Data_exclusive.centerA`, system A on `J = Ioi (0 : ℝ)`, chart
`s = 1/(1 + ρ) ∈ (0, 1]`, `k = 4`, `θ₀_z = 111/1000000`, `μ_z = 273/1000`, `θ′_z = 49/100000`, `R_z = 1/100`), with no external certificate:

* `boxA_field` (`TubeBoxIneqs`): (H1) Laurent polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeExARes`), (H2′) ball `Goal` on `s · J` (`CertCheckTubeExARep`);
* `critQA_field` (`CritQA`): `z`-form ball `Goal` (`CertCheckTubeExACrit`);
* `ExA_ineqs`: `TubeIneqs` ((H4) by `chart_consts`).
-/

namespace RevealingRR.CertCheck.TubeExA

open Set RevealingRR.Tube RevealingRR.Tube.Data_exclusive

/-- **`Tube.Data_exclusive.Certificate.boxA`, proved in Lean.** -/
theorem boxA_field :
    TubeBoxIneqs symA (Ioi (0 : ℝ)) (centerA) (chartPmax (53 / 100)) (chartθ₀ (111 / 1000000) 4) (chartμ (273 / 1000))
      (chartR (1 / 100)) :=
  ⟨TubeExARes.residual_field, TubeExARep.repulsion_field⟩

/-- **`Tube.Data_exclusive.Certificate.critQA`, proved in Lean.** -/
theorem critQA_field : CritQA (Ioi (0 : ℝ)) (centerA) (chartPmax (53 / 100)) (chartR (1 / 100)) :=
  TubeExACrit.critQA_field

/-- **ExA satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem ExA_ineqs :
    TubeIneqs symA (Ioi (0 : ℝ)) (centerA) (chartPmax (53 / 100)) (chartθ₀ (111 / 1000000) 4) (chartμ (273 / 1000))
      (chartθ' (49 / 100000) 4) (chartR (1 / 100)) :=
  boxA_field.tubeIneqsA (fun _ hρ => chart_consts 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) ((mem_Ioi.1 hρ).le)) critQA_field

end RevealingRR.CertCheck.TubeExA
