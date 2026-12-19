import RevealingRR.CertCheckTubeW1Res
import RevealingRR.CertCheckTubeW1Rep
import RevealingRR.CertCheckTubeW1Crit

set_option linter.style.longLine false

/-!
# The srcnc tube W1 is valid, proved in Lean

The plain whole-manifold source tube W1 of `N7bT.Data_srcnc.Certificate` (`TubeDataN7bSrcNc.lean`:
`centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)`, system A on `Icc (853 / 5000) (1 / 2)`, `θ₀ = 3/50000000`, `μ = 3/5`,
`θ′ = 13/100000000`, `R = 1/1000`), with no external certificate:

* `boxW1_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeW1Res`), (H2′) ball `Goal` (`CertCheckTubeW1Rep`);
* `critQAW1_field` (`CritQA`): ball `Goal` in `(q, g)` (`CertCheckTubeW1Crit`);
* `constsW1_field` (H4): `norm_num`; `tubeW1_ineqs` (`TubeIneqs`), `tubeW1_valid` (`CTube.Valid symA`).
-/

namespace RevealingRR.CertCheck.TubeW1

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxW1`, proved in Lean.** -/
theorem boxW1_field :
    TubeBoxIneqs symA (Icc (853 / 5000 : ℝ) (1 / 2)) (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20)
      (fun _ => θ₀W1) (fun _ => μW1) (fun _ => RW1) :=
  ⟨TubeW1Res.residual_field, TubeW1Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAW1`, proved in Lean.** -/
theorem critQAW1_field :
    CritQA (Icc (853 / 5000 : ℝ) (1 / 2)) (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20) (fun _ => RW1) :=
  TubeW1Crit.critQA_field

/-- The constants (H4) of W1. -/
theorem constsW1_field : 0 < θ'W1 ∧ θ'W1 ≤ RW1 ∧ 0 ≤ θ₀W1 ∧ θ₀W1 < μW1 * θ'W1 := by
  norm_num [θ'W1, RW1, θ₀W1, μW1]

/-- **W1 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem tubeW1_ineqs :
    TubeIneqs symA (Icc (853 / 5000 : ℝ) (1 / 2)) (centerPlain rowsW1 (19 / 20) (853 / 5000) (1 / 2)) (fun _ => 19 / 20)
      (fun _ => θ₀W1) (fun _ => μW1) (fun _ => θ'W1) (fun _ => RW1) :=
  TubeBoxIneqs.tubeIneqsA boxW1_field (fun _ _ => constsW1_field) critQAW1_field

/-- **`tubeW1` is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeW1_valid : tubeW1.Valid symA :=
  ⟨poly2Deriv 3 _ _ _ _, tubeW1_ineqs⟩

end RevealingRR.CertCheck.TubeW1
