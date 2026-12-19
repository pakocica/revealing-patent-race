import RevealingRR.CertCheckSmallTubeS0Res
import RevealingRR.CertCheckSmallTubeS0Rep
import RevealingRR.CertCheckSmallTubeS0Crit

/-!
# The patient-firms tube S0 is valid, proved in Lean (a bounded chart tube)

The tube `S0` of `Tube.Data_small` (`TubeDataThresholds.lean`: system S, chart `s ∈ [50/51, 1]`,
`ρ ∈ (0, 1/50]`, `q_max = 3/5`, `k = 0`) satisfies `TubeIneqs` with no external certificate: the
fields `boxS` (residual by exact polynomials with natural-number fractions,
`CertCheckSmallTubeS0Res`; repulsion by a ball `Goal`, `CertCheckSmallTubeS0Rep`) and `critQS`
(`CertCheckSmallTubeS0Crit`) of `Data_small.Certificate`, and (H4) by `chart_consts`.
Generated file.
-/

namespace RevealingRR.CertCheck.SmallTubeS0

open Set RevealingRR.Tube

/-- **`Data_small.Certificate.boxS`, proved in Lean.** -/
theorem boxS_field :
    TubeBoxIneqs symS (Ioc 0 (1 / 50)) Data_small.centerS0 (chartPmax (3 / 5))
      (chartθ₀ (67 / 250000) 0) (chartμ (731 / 10000)) (chartR (1 / 100)) :=
  ⟨SmallTubeS0Res.residual_field, SmallTubeS0Rep.repulsion_field⟩

/-- **The tube S0 satisfies `TubeIneqs`** (as `Data_small.Certificate.tubeS0`, with no
certificate hypothesis). -/
theorem tubeS0_valid :
    TubeIneqs symS (Ioc 0 (1 / 50)) Data_small.centerS0 (chartPmax (3 / 5))
      (chartθ₀ (67 / 250000) 0) (chartμ (731 / 10000)) (chartθ' (11 / 2500) 0)
      (chartR (1 / 100)) :=
  boxS_field.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) SmallTubeS0Crit.critQS_field

end RevealingRR.CertCheck.SmallTubeS0
