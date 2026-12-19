import RevealingRR.CertCheckTubeT7ARes
import RevealingRR.CertCheckTubeT7ARep
import RevealingRR.CertCheckTubeT7ACrit

set_option linter.style.longLine false

/-!
# The unbounded chart tube T7A is valid, proved in Lean

The tube T7A of `N7bT.Data_srcnc.Certificate` (`centerChart rowsT7A (3 / 5) (0) (1 / 2)`, system A on `J = Ici (291 / 200 : ℝ)`, chart
`s = 1/(1 + ρ) ∈ (0, 1/2]`, `k = 4`, `θ₀_z = 13/2500000000`, `μ_z = 4/5`, `θ′_z = 41/5000000000`, `R_z = 1/100`), with no external certificate:

* `boxT7A_field` (`TubeBoxIneqs`): (H1) Laurent polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeT7ARes`), (H2′) ball `Goal` on `s · J` (`CertCheckTubeT7ARep`);
* `critQAT7A_field` (`CritQA`): `z`-form ball `Goal` (`CertCheckTubeT7ACrit`);
* `T7A_ineqs`: `TubeIneqs` ((H4) by `chart_consts`); `tubeT7A_valid`: `CTube.Valid`.
-/

namespace RevealingRR.CertCheck.TubeT7A

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxT7A`, proved in Lean.** -/
theorem boxT7A_field :
    TubeBoxIneqs symA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartθ₀ θ₀zT7A 4) (chartμ μzT7A)
      (chartR RzT7A) :=
  ⟨TubeT7ARes.residual_field, TubeT7ARep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAT7A`, proved in Lean.** -/
theorem critQAT7A_field : CritQA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartR RzT7A) :=
  TubeT7ACrit.critQA_field

/-- **T7A satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem T7A_ineqs :
    TubeIneqs symA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartθ₀ θ₀zT7A 4) (chartμ μzT7A)
      (chartθ' θ'zT7A 4) (chartR RzT7A) :=
  boxT7A_field.tubeIneqsA (fun _ hρ => chart_consts_of 4 constsT7A (le_trans (by norm_num) (mem_Ici.1 hρ))) critQAT7A_field

/-- **`tubeT7A` is a valid tube** (`CTube.Valid symA`), with no certificate hypothesis. -/
theorem tubeT7A_valid : tubeT7A.Valid symA :=
  ⟨poly2Deriv _ _ _ _ _, T7A_ineqs⟩

end RevealingRR.CertCheck.TubeT7A
