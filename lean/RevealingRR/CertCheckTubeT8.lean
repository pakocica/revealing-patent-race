import RevealingRR.CertCheckTubeT8Res
import RevealingRR.CertCheckTubeT8Rep
import RevealingRR.CertCheckTubeT8Crit

set_option linter.style.longLine false

/-!
# The unbounded chart tube T8 is valid, proved in Lean

The tube T8 of `N7bT.Data_srcnc.Certificate` (`centerFixedP rowsT8 (1 / 11)`, system A on `J = Ici (10 : ℝ)`, chart
`s = 1/(1 + ρ) ∈ (0, 1/11]`, `k = 5`, `θ₀_z = 99/100000000`, `μ_z = 19/20`, `θ′_z = 7/5000000`, `R_z = 1/100`), with no external certificate:

* `boxT8_field` (`TubeBoxIneqs`): (H1) Laurent polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeT8Res`), (H2′) ball `Goal` on `s · J` (`CertCheckTubeT8Rep`);
* `critQAT8_field` (`CritQA`): `z`-form ball `Goal` (`CertCheckTubeT8Crit`);
* `T8_ineqs`: `TubeIneqs` ((H4) by `chart_consts`); `tubeT8_valid`: `CTube.Valid`.
-/

namespace RevealingRR.CertCheck.TubeT8

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxT8`, proved in Lean.** -/
theorem boxT8_field :
    TubeBoxIneqs symA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20) (chartθ₀ θ₀zT8 5) (chartμ μzT8)
      (chartR RzT8) :=
  ⟨TubeT8Res.residual_field, TubeT8Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAT8`, proved in Lean.** -/
theorem critQAT8_field : CritQA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20) (chartR RzT8) :=
  TubeT8Crit.critQA_field

/-- **T8 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem T8_ineqs :
    TubeIneqs symA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20) (chartθ₀ θ₀zT8 5) (chartμ μzT8)
      (chartθ' θ'zT8 5) (chartR RzT8) :=
  boxT8_field.tubeIneqsA (fun _ hρ => chart_consts_of 5 constsT8 (le_trans (by norm_num) (mem_Ici.1 hρ))) critQAT8_field

/-- **`tubeT8` is a valid tube** (`CTube.Valid symA`), with no certificate hypothesis. -/
theorem tubeT8_valid : tubeT8.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, T8_ineqs⟩

end RevealingRR.CertCheck.TubeT8
