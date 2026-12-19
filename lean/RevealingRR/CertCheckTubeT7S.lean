import RevealingRR.CertCheckTubeT7SRes
import RevealingRR.CertCheckTubeT7SRep
import RevealingRR.CertCheckTubeT7SCrit

set_option linter.style.longLine false

/-!
# The unbounded chart tube T7S is valid, proved in Lean

The tube T7S of `N7bT.Data_srcnc.Certificate` (`centerChart rowsT7S (3 / 5) (0) (1 / 2)`, system S on `J = Ici (291 / 200 : ℝ)`, chart
`s = 1/(1 + ρ) ∈ (0, 1/2]`, `k = 4`, `θ₀_z = 33/10000000000`, `μ_z = 1/2`, `θ′_z = 83/10000000000`, `R_z = 1/100`), with no external certificate:

* `boxT7S_field` (`TubeBoxIneqs`): (H1) Laurent polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeT7SRes`), (H2′) ball `Goal` on `s · J` (`CertCheckTubeT7SRep`);
* `critQST7S_field` (`CritQS`): `z`-form ball `Goal` (`CertCheckTubeT7SCrit`);
* `T7S_ineqs`: `TubeIneqs` ((H4) by `chart_consts`); `tubeT7S_valid`: `CTube.Valid`.
-/

namespace RevealingRR.CertCheck.TubeT7S

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxT7S`, proved in Lean.** -/
theorem boxT7S_field :
    TubeBoxIneqs symS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartθ₀ θ₀zT7S 4) (chartμ μzT7S)
      (chartR RzT7S) :=
  ⟨TubeT7SRes.residual_field, TubeT7SRep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQST7S`, proved in Lean.** -/
theorem critQST7S_field : CritQS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartR RzT7S) :=
  TubeT7SCrit.critQS_field

/-- **T7S satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem T7S_ineqs :
    TubeIneqs symS (Ici (291 / 200 : ℝ)) (centerChart rowsT7S (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartθ₀ θ₀zT7S 4) (chartμ μzT7S)
      (chartθ' θ'zT7S 4) (chartR RzT7S) :=
  boxT7S_field.tubeIneqsS (fun _ hρ => chart_consts_of 4 constsT7S (le_trans (by norm_num) (mem_Ici.1 hρ))) critQST7S_field

/-- **`tubeT7S` is a valid tube** (`CTube.Valid symS`), with no certificate hypothesis. -/
theorem tubeT7S_valid : tubeT7S.Valid symS :=
  ⟨poly2Deriv _ _ _ _ _, T7S_ineqs⟩

end RevealingRR.CertCheck.TubeT7S
