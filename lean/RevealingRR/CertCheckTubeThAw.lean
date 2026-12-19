import RevealingRR.CertCheckTubeThAwRes
import RevealingRR.CertCheckTubeThAwRep
import RevealingRR.CertCheckTubeThAwCrit

/-!
# The threshold tube Aw is valid, proved in Lean (a chart tube)

The tube `Aw` of `Tube.Data_thresholds` (`TubeDataThresholds.lean`: system A, chart
`s ∈ [100/119, 10/11]`, `ρ ∈ [1/10, 19/100]`, `q_max = 1/2`, `k = 0`) satisfies `TubeIneqs` with no
external certificate: the fields `boxA` (residual by exact Laurent polynomials,
`CertCheckTubeThAwRes`; repulsion by a ball `Goal`, `CertCheckTubeThAwRep`) and `critQA`
(`CertCheckTubeThAwCrit`) of `Data_thresholds.Certificate`, and (H4) by `chart_consts`.
-/

namespace RevealingRR.CertCheck.TubeThAw

open Set RevealingRR.Tube

/-- **`Data_thresholds.Certificate.boxA`, proved in Lean.** -/
theorem boxA_field :
    TubeBoxIneqs symA (Icc (1 / 10) (19 / 100)) Data_thresholds.centerAw (chartPmax (1 / 2))
      (chartθ₀ (99 / 2500000000) 0) (chartμ (403 / 1000)) (chartR (1 / 100)) :=
  ⟨TubeThAwRes.residual_field, TubeThAwRep.repulsion_field⟩

/-- **The tube Aw satisfies `TubeIneqs`** (as `Data_thresholds.Certificate.tubeAw`, with no
certificate hypothesis). -/
theorem tubeAw_valid :
    TubeIneqs symA (Icc (1 / 10) (19 / 100)) Data_thresholds.centerAw (chartPmax (1 / 2))
      (chartθ₀ (99 / 2500000000) 0) (chartμ (403 / 1000)) (chartθ' (3 / 25000000) 0)
      (chartR (1 / 100)) :=
  boxA_field.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (le_trans (by norm_num) (mem_Icc.1 hρ).1)) TubeThAwCrit.critQA_field

end RevealingRR.CertCheck.TubeThAw
