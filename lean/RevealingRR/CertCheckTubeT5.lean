import RevealingRR.CertCheckTubeT5Res
import RevealingRR.CertCheckTubeT5Rep
import RevealingRR.CertCheckTubeT5Crit

/-!
# The three tube fields of T5 in `F234.Data`, proved in Lean

The whole-manifold tube T5 of F2–F4 (`F234Interface.lean`, data `TubeDataF234.lean`: 135 rationals,
`θ₀ = 1/40000`, `μ = 3/10`, `θ′ = 9/100000`, `R = 1/1000`) is valid with no external certificate:

* `boxT5_field` (`TubeBoxIneqs`): (H1) by exact polynomial arithmetic and the Chebyshev bound in the
  kernel (`CertCheckTubeT5Res`, `CertCheckPoly.resCheck`), (H2′) by a ball `Goal`
  (`CertCheckTubeT5Rep`);
* `constsT5_field` (H4): `norm_num`;
* `critQAT5_field` (`CritQA`): a ball `Goal` in the variables `(q, g)` (`CertCheckTubeT5Crit`,
  `CertCheckTube.critQA_of_atoms`);
* `tubeT5_valid`: hence `CTube.Valid symA` for the concrete tube `tubeT5`.
-/

namespace RevealingRR.CertCheck.TubeT5

open Set RevealingRR.Tube RevealingRR.F234

/-- **`F234.Data.boxT5`, proved in Lean.** -/
theorem boxT5_field :
    TubeBoxIneqs symA (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => 19 / 20)
      (fun _ => Data_F234.θ₀T5) (fun _ => Data_F234.μT5) (fun _ => Data_F234.RT5) :=
  ⟨TubeT5Res.residual_field, TubeT5Rep.repulsion_field⟩

/-- **`F234.Data.constsT5`, proved in Lean.** -/
theorem constsT5_field :
    0 < Data_F234.θ'T5 ∧ Data_F234.θ'T5 ≤ Data_F234.RT5 ∧ 0 ≤ Data_F234.θ₀T5 ∧
      Data_F234.θ₀T5 < Data_F234.μT5 * Data_F234.θ'T5 := by
  norm_num [Data_F234.θ'T5, Data_F234.RT5, Data_F234.θ₀T5, Data_F234.μT5]

/-- **`F234.Data.critQAT5`, proved in Lean.** -/
theorem critQAT5_field :
    CritQA (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => 19 / 20)
      (fun _ => Data_F234.RT5) :=
  TubeT5Crit.critQA_field

/-- **T5 is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeT5_valid :
    (tubeT5 Data_F234.rowsT5 Data_F234.θ₀T5 Data_F234.μT5 Data_F234.θ'T5 Data_F234.RT5).Valid
      symA :=
  ⟨poly2Deriv 3 _ _ _ _,
    TubeBoxIneqs.tubeIneqsA boxT5_field (fun _ _ => constsT5_field) critQAT5_field⟩

end RevealingRR.CertCheck.TubeT5
