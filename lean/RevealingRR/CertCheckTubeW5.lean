import RevealingRR.CertCheckTubeW5Res
import RevealingRR.CertCheckTubeW5Rep
import RevealingRR.CertCheckTubeW5Crit

set_option linter.style.longLine false

/-!
# The srcnc tube W5 is valid, proved in Lean

The plain whole-manifold source tube W5 of `N7bT.Data_srcnc.Certificate` (`TubeDataN7bSrcNc.lean`:
`centerPlain rowsW5 (19 / 20) (9 / 2) (10)`, system A on `Icc (9 / 2) (10)`, `θ₀ = 23/100000000`, `μ = 5`,
`θ′ = 29/500000000`, `R = 1/1000`), with no external certificate:

* `boxW5_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeW5Res`), (H2′) ball `Goal` (`CertCheckTubeW5Rep`);
* `critQAW5_field` (`CritQA`): ball `Goal` in `(q, g)` (`CertCheckTubeW5Crit`);
* `constsW5_field` (H4): `norm_num`; `tubeW5_ineqs` (`TubeIneqs`), `tubeW5_valid` (`CTube.Valid symA`).
-/

namespace RevealingRR.CertCheck.TubeW5

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxW5`, proved in Lean.** -/
theorem boxW5_field :
    TubeBoxIneqs symA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20)
      (fun _ => θ₀W5) (fun _ => μW5) (fun _ => RW5) :=
  ⟨TubeW5Res.residual_field, TubeW5Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAW5`, proved in Lean.** -/
theorem critQAW5_field :
    CritQA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20) (fun _ => RW5) :=
  TubeW5Crit.critQA_field

/-- The constants (H4) of W5. -/
theorem constsW5_field : 0 < θ'W5 ∧ θ'W5 ≤ RW5 ∧ 0 ≤ θ₀W5 ∧ θ₀W5 < μW5 * θ'W5 := by
  norm_num [θ'W5, RW5, θ₀W5, μW5]

/-- **W5 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem tubeW5_ineqs :
    TubeIneqs symA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20)
      (fun _ => θ₀W5) (fun _ => μW5) (fun _ => θ'W5) (fun _ => RW5) :=
  TubeBoxIneqs.tubeIneqsA boxW5_field (fun _ _ => constsW5_field) critQAW5_field

/-- **`tubeW5` is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeW5_valid : tubeW5.Valid symA :=
  ⟨poly2Deriv 3 _ _ _ _, tubeW5_ineqs⟩

end RevealingRR.CertCheck.TubeW5
