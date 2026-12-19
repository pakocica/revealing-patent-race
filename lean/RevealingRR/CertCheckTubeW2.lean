import RevealingRR.CertCheckTubeW2Res
import RevealingRR.CertCheckTubeW2Rep
import RevealingRR.CertCheckTubeW2Crit

set_option linter.style.longLine false

/-!
# The srcnc tube W2 is valid, proved in Lean

The plain whole-manifold source tube W2 of `N7bT.Data_srcnc.Certificate` (`TubeDataN7bSrcNc.lean`:
`centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)`, system A on `Icc (1 / 2) (179 / 200)`, `θ₀ = 71/10000000000`, `μ = 1`,
`θ′ = 89/10000000000`, `R = 1/1000`), with no external certificate:

* `boxW2_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeW2Res`), (H2′) ball `Goal` (`CertCheckTubeW2Rep`);
* `critQAW2_field` (`CritQA`): ball `Goal` in `(q, g)` (`CertCheckTubeW2Crit`);
* `constsW2_field` (H4): `norm_num`; `tubeW2_ineqs` (`TubeIneqs`), `tubeW2_valid` (`CTube.Valid symA`).
-/

namespace RevealingRR.CertCheck.TubeW2

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxW2`, proved in Lean.** -/
theorem boxW2_field :
    TubeBoxIneqs symA (Icc (1 / 2 : ℝ) (179 / 200)) (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20)
      (fun _ => θ₀W2) (fun _ => μW2) (fun _ => RW2) :=
  ⟨TubeW2Res.residual_field, TubeW2Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAW2`, proved in Lean.** -/
theorem critQAW2_field :
    CritQA (Icc (1 / 2 : ℝ) (179 / 200)) (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20) (fun _ => RW2) :=
  TubeW2Crit.critQA_field

/-- The constants (H4) of W2. -/
theorem constsW2_field : 0 < θ'W2 ∧ θ'W2 ≤ RW2 ∧ 0 ≤ θ₀W2 ∧ θ₀W2 < μW2 * θ'W2 := by
  norm_num [θ'W2, RW2, θ₀W2, μW2]

/-- **W2 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem tubeW2_ineqs :
    TubeIneqs symA (Icc (1 / 2 : ℝ) (179 / 200)) (centerPlain rowsW2 (19 / 20) (1 / 2) (179 / 200)) (fun _ => 19 / 20)
      (fun _ => θ₀W2) (fun _ => μW2) (fun _ => θ'W2) (fun _ => RW2) :=
  TubeBoxIneqs.tubeIneqsA boxW2_field (fun _ _ => constsW2_field) critQAW2_field

/-- **`tubeW2` is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeW2_valid : tubeW2.Valid symA :=
  ⟨poly2Deriv 3 _ _ _ _, tubeW2_ineqs⟩

end RevealingRR.CertCheck.TubeW2
