import RevealingRR.CertCheckSingleTubeARes
import RevealingRR.CertCheckSingleTubeARep
import RevealingRR.CertCheckSingleTubeACrit

/-!
# The design-(b) tube A is valid, proved in Lean (the point `ρ = 1/7`)

The tube `A` of `Tube.Data_single` (`TubeData.lean`: system A, `ρ = 1/7`, `s = 7/8`, `v = 0`,
`q_max = 1/2`, `k = 0`) satisfies `TubeIneqs` with no external certificate: the fields `boxA`
(residual by exact polynomials in `u` with natural-number fractions, `CertCheckSingleTubeARes`;
repulsion by a ball `Goal`, `CertCheckSingleTubeARep`) and `critQA` (`CertCheckSingleTubeACrit`,
glue `CertCheckSinglePoint`) of `Data_single.Certificate`, and (H4) by `chart_consts`.
-/

namespace RevealingRR.CertCheck.SingleTubeA

open Set RevealingRR.Tube

/-- **`Data_single.Certificate.boxA`, proved in Lean.** -/
theorem boxA_field :
    TubeBoxIneqs symA ({1 / 7} : Set ℝ) Data_single.centerA (chartPmax (1 / 2))
      (chartθ₀ (119 / 1000000) 0) (chartμ (111 / 250)) (chartR (1 / 100)) :=
  ⟨SingleTubeARes.residual_field, SingleTubeARep.repulsion_field⟩

/-- **The tube A of design (b) satisfies `TubeIneqs`** (as `Data_single.Certificate.tubeA`, with
no certificate hypothesis). -/
theorem tubeA_valid :
    TubeIneqs symA ({1 / 7} : Set ℝ) Data_single.centerA (chartPmax (1 / 2))
      (chartθ₀ (119 / 1000000) 0) (chartμ (111 / 250)) (chartθ' (33 / 100000) 0)
      (chartR (1 / 100)) :=
  boxA_field.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [mem_singleton_iff.1 hρ]; norm_num)) SingleTubeACrit.critQA_field

end RevealingRR.CertCheck.SingleTubeA
