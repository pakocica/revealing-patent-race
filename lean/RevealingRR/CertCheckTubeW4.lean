import RevealingRR.CertCheckTubeW4Res
import RevealingRR.CertCheckTubeW4Rep
import RevealingRR.CertCheckTubeW4Crit

set_option linter.style.longLine false

/-!
# The srcnc tube W4 is valid, proved in Lean

The plain whole-manifold source tube W4 of `N7bT.Data_srcnc.Certificate` (`TubeDataN7bSrcNc.lean`:
`centerPlain rowsW4 (19 / 20) (2) (9 / 2)`, system A on `Icc (2) (9 / 2)`, `θ₀ = 23/250000000`, `μ = 5/2`,
`θ′ = 23/500000000`, `R = 1/1000`), with no external certificate:

* `boxW4_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeW4Res`), (H2′) ball `Goal` (`CertCheckTubeW4Rep`);
* `critQAW4_field` (`CritQA`): ball `Goal` in `(q, g)` (`CertCheckTubeW4Crit`);
* `constsW4_field` (H4): `norm_num`; `tubeW4_ineqs` (`TubeIneqs`), `tubeW4_valid` (`CTube.Valid symA`).
-/

namespace RevealingRR.CertCheck.TubeW4

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxW4`, proved in Lean.** -/
theorem boxW4_field :
    TubeBoxIneqs symA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20)
      (fun _ => θ₀W4) (fun _ => μW4) (fun _ => RW4) :=
  ⟨TubeW4Res.residual_field, TubeW4Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAW4`, proved in Lean.** -/
theorem critQAW4_field :
    CritQA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20) (fun _ => RW4) :=
  TubeW4Crit.critQA_field

/-- The constants (H4) of W4. -/
theorem constsW4_field : 0 < θ'W4 ∧ θ'W4 ≤ RW4 ∧ 0 ≤ θ₀W4 ∧ θ₀W4 < μW4 * θ'W4 := by
  norm_num [θ'W4, RW4, θ₀W4, μW4]

/-- **W4 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem tubeW4_ineqs :
    TubeIneqs symA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20)
      (fun _ => θ₀W4) (fun _ => μW4) (fun _ => θ'W4) (fun _ => RW4) :=
  TubeBoxIneqs.tubeIneqsA boxW4_field (fun _ _ => constsW4_field) critQAW4_field

/-- **`tubeW4` is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeW4_valid : tubeW4.Valid symA :=
  ⟨poly2Deriv 3 _ _ _ _, tubeW4_ineqs⟩

end RevealingRR.CertCheck.TubeW4
