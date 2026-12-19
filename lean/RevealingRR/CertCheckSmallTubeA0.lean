import RevealingRR.CertCheckSmallTubeA0Res
import RevealingRR.CertCheckSmallTubeA0Rep
import RevealingRR.CertCheckSmallTubeA0Crit

/-!
# The patient-firms tube A0 is valid, proved in Lean (a bounded chart tube)

The tube `A0` of `Tube.Data_small` (`TubeDataThresholds.lean`: system A, chart `s ∈ [50/51, 1]`,
`ρ ∈ (0, 1/50]`, `q_max = 1/2`, `k = 0`) satisfies `TubeIneqs` with no external certificate: the
fields `boxA` (residual by exact polynomials with natural-number fractions,
`CertCheckSmallTubeA0Res`; repulsion by a ball `Goal`, `CertCheckSmallTubeA0Rep`) and `critQA`
(`CertCheckSmallTubeA0Crit`) of `Data_small.Certificate`, and (H4) by `chart_consts`.
Generated file.
-/

namespace RevealingRR.CertCheck.SmallTubeA0

open Set RevealingRR.Tube

/-- **`Data_small.Certificate.boxA`, proved in Lean.** -/
theorem boxA_field :
    TubeBoxIneqs symA (Ioc 0 (1 / 50)) Data_small.centerA0 (chartPmax (1 / 2))
      (chartθ₀ (119 / 500000) 0) (chartμ (273 / 1000)) (chartR (1 / 100)) :=
  ⟨SmallTubeA0Res.residual_field, SmallTubeA0Rep.repulsion_field⟩

/-- **The tube A0 satisfies `TubeIneqs`** (as `Data_small.Certificate.tubeA0`, with no
certificate hypothesis). -/
theorem tubeA0_valid :
    TubeIneqs symA (Ioc 0 (1 / 50)) Data_small.centerA0 (chartPmax (1 / 2))
      (chartθ₀ (119 / 500000) 0) (chartμ (273 / 1000)) (chartθ' (11 / 10000) 0)
      (chartR (1 / 100)) :=
  boxA_field.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) SmallTubeA0Crit.critQA_field

end RevealingRR.CertCheck.SmallTubeA0
