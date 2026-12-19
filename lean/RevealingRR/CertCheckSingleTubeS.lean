import RevealingRR.CertCheckSingleTubeSRes
import RevealingRR.CertCheckSingleTubeSRep
import RevealingRR.CertCheckSingleTubeSCrit

/-!
# The design-(b) tube S is valid, proved in Lean (the point `ρ = 1/7`)

The tube `S` of `Tube.Data_single` (`TubeData.lean`: system S, `ρ = 1/7`, `s = 7/8`, `v = 0`,
`q_max = 3/5`, `k = 0`) satisfies `TubeIneqs` with no external certificate: the fields `boxS`
(residual by exact polynomials in `u` with natural-number fractions, `CertCheckSingleTubeSRes`;
repulsion by a ball `Goal`, `CertCheckSingleTubeSRep`) and `critQS` (`CertCheckSingleTubeSCrit`,
glue `CertCheckSinglePoint`) of `Data_single.Certificate`, and (H4) by `chart_consts`.
-/

namespace RevealingRR.CertCheck.SingleTubeS

open Set RevealingRR.Tube

/-- **`Data_single.Certificate.boxS`, proved in Lean.** -/
theorem boxS_field :
    TubeBoxIneqs symS ({1 / 7} : Set ℝ) Data_single.centerS (chartPmax (3 / 5))
      (chartθ₀ (91 / 2500000) 0) (chartμ (19 / 100)) (chartR (1 / 100)) :=
  ⟨SingleTubeSRes.residual_field, SingleTubeSRep.repulsion_field⟩

/-- **The tube S of design (b) satisfies `TubeIneqs`** (as `Data_single.Certificate.tubeS`, with
no certificate hypothesis). -/
theorem tubeS_valid :
    TubeIneqs symS ({1 / 7} : Set ℝ) Data_single.centerS (chartPmax (3 / 5))
      (chartθ₀ (91 / 2500000) 0) (chartμ (19 / 100)) (chartθ' (23 / 100000) 0) (chartR (1 / 100)) :=
  boxS_field.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [mem_singleton_iff.1 hρ]; norm_num)) SingleTubeSCrit.critQS_field

end RevealingRR.CertCheck.SingleTubeS
