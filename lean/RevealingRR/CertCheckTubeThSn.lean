import RevealingRR.CertCheckTubeThSnRes
import RevealingRR.CertCheckTubeThSnRep
import RevealingRR.CertCheckTubeThSnCrit

/-!
# The threshold tube Sn is valid, proved in Lean (a bounded chart tube)

The tube `Sn` of `Tube.Data_thresholds` (`TubeDataThresholds.lean`: system S, chart
`s ∈ [7/8, 1]`, `ρ ∈ (0, 1/7]`, `q_max = 3/5`, `k = 0`) satisfies `TubeIneqs` with no external
certificate: the fields `boxS` (residual by exact Laurent polynomials with natural-number fractions,
`CertCheckTubeThSnRes`; repulsion by a ball `Goal`, `CertCheckTubeThSnRep`) and `critQS`
(`CertCheckTubeThSnCrit`) of `Data_thresholds.Certificate`, and (H4) by `chart_consts`.
-/

namespace RevealingRR.CertCheck.TubeThSn

open Set RevealingRR.Tube

/-- **`Data_thresholds.Certificate.boxS`, proved in Lean.** -/
theorem boxS_field :
    TubeBoxIneqs symS (Ioc 0 (1 / 7)) Data_thresholds.centerSn (chartPmax (3 / 5))
      (chartθ₀ (11 / 200000000) 0) (chartμ (183 / 2500)) (chartR (1 / 100)) :=
  ⟨TubeThSnRes.residual_field, TubeThSnRep.repulsion_field⟩

/-- **The tube Sn satisfies `TubeIneqs`** (as `Data_thresholds.Certificate.tubeSn`, with no
certificate hypothesis). -/
theorem tubeSn_valid :
    TubeIneqs symS (Ioc 0 (1 / 7)) Data_thresholds.centerSn (chartPmax (3 / 5))
      (chartθ₀ (11 / 200000000) 0) (chartμ (183 / 2500)) (chartθ' (91 / 100000000) 0)
      (chartR (1 / 100)) :=
  boxS_field.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) TubeThSnCrit.critQS_field

end RevealingRR.CertCheck.TubeThSn
