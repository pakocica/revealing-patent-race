import RevealingRR.CertCheckTubeW3Res
import RevealingRR.CertCheckTubeW3Rep
import RevealingRR.CertCheckTubeW3Crit

set_option linter.style.longLine false

/-!
# The srcnc tube W3 is valid, proved in Lean

The plain whole-manifold source tube W3 of `N7bT.Data_srcnc.Certificate` (`TubeDataN7bSrcNc.lean`:
`centerPlain rowsW3 (19 / 20) (91 / 100) (2)`, system A on `Icc (91 / 100) (2)`, `θ₀ = 19/1000000000`, `μ = 8/5`,
`θ′ = 3/200000000`, `R = 1/1000`), with no external certificate:

* `boxW3_field` (`TubeBoxIneqs`): (H1) exact polynomials + Chebyshev bound in the kernel
  (`CertCheckTubeW3Res`), (H2′) ball `Goal` (`CertCheckTubeW3Rep`);
* `critQAW3_field` (`CritQA`): ball `Goal` in `(q, g)` (`CertCheckTubeW3Crit`);
* `constsW3_field` (H4): `norm_num`; `tubeW3_ineqs` (`TubeIneqs`), `tubeW3_valid` (`CTube.Valid symA`).
-/

namespace RevealingRR.CertCheck.TubeW3

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- **`N7bT.Data_srcnc.Certificate.boxW3`, proved in Lean.** -/
theorem boxW3_field :
    TubeBoxIneqs symA (Icc (91 / 100 : ℝ) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20)
      (fun _ => θ₀W3) (fun _ => μW3) (fun _ => RW3) :=
  ⟨TubeW3Res.residual_field, TubeW3Rep.repulsion_field⟩

/-- **`N7bT.Data_srcnc.Certificate.critQAW3`, proved in Lean.** -/
theorem critQAW3_field :
    CritQA (Icc (91 / 100 : ℝ) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20) (fun _ => RW3) :=
  TubeW3Crit.critQA_field

/-- The constants (H4) of W3. -/
theorem constsW3_field : 0 < θ'W3 ∧ θ'W3 ≤ RW3 ∧ 0 ≤ θ₀W3 ∧ θ₀W3 < μW3 * θ'W3 := by
  norm_num [θ'W3, RW3, θ₀W3, μW3]

/-- **W3 satisfies `TubeIneqs`** (no certificate hypothesis). -/
theorem tubeW3_ineqs :
    TubeIneqs symA (Icc (91 / 100 : ℝ) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20)
      (fun _ => θ₀W3) (fun _ => μW3) (fun _ => θ'W3) (fun _ => RW3) :=
  TubeBoxIneqs.tubeIneqsA boxW3_field (fun _ _ => constsW3_field) critQAW3_field

/-- **`tubeW3` is a valid tube of the asymmetric system** (`CTube.Valid symA`), with no certificate
hypothesis. -/
theorem tubeW3_valid : tubeW3.Valid symA :=
  ⟨poly2Deriv 3 _ _ _ _, tubeW3_ineqs⟩

end RevealingRR.CertCheck.TubeW3
