import RevealingRR.CertCheckTubeSplit
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-!
# W3, field `boxW3.residual` of `N7bT.Data_srcnc.Certificate`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `p ∈ [0, 19/20]`, `ρ ∈ [91/100, 2]`, `h = symA.h ρ (Z p ρ) p (Z_p p ρ)`,
`Z = centerPlain rowsW3 (19 / 20) (91 / 100) (2)`. The kernel composes the exact residual polynomials of
`(u, v) = (40p/19 − 1, 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1)` (`Ex.toPoly`), converts them to the Chebyshev
basis and bounds them (`resCheck`, one declaration per component, `CertCheckTubeSplit`).
Component sums: 1.1678e-08, 1.3052e-08, 4.7682e-09; `Σ bᵢ / θ₀² = 0.91270`.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeW3Res

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` of W3 (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.hz (rowsW3 0) (.var 1) (.var 0))
  (.lett (.hz (rowsW3 1) (.var 2) (.var 1))
  (.lett (.hz (rowsW3 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsW3 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` of W3 (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.hz (rowsW3 0) (.var 1) (.var 0))
  (.lett (.hz (rowsW3 1) (.var 2) (.var 1))
  (.lett (.hz (rowsW3 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsW3 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` of W3 (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.hz (rowsW3 0) (.var 1) (.var 0))
  (.lett (.hz (rowsW3 1) (.var 2) (.var 1))
  (.lett (.hz (rowsW3 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsW3 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variable polynomials: `ρ = 291/200 + 109/200 v`, `p = (19/40)(1 + u)`. -/
def envP : List P2 := [[[291 / 200, 109 / 200]], [[19 / 40], [19 / 40]]]

/-- Component 0: `h0² ≤ b0` on `[−1, 1]²` (one kernel declaration). -/
theorem chk0 : resCheck [h0] envP (90643049740614580049 / 664613997892457936451903530140172288) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1` on `[−1, 1]²` (one kernel declaration). -/
theorem chk1 : resCheck [h1] envP (226455082876002653089 / 1329227995784915872903807060280344576) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2` on `[−1, 1]²` (one kernel declaration). -/
theorem chk2 : resCheck [h2] envP (15110392949849287559 / 664613997892457936451903530140172288) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheck [e] envP b = true) [h0, h1, h2] [90643049740614580049 / 664613997892457936451903530140172288, 226455082876002653089 / 1329227995784915872903807060280344576, 15110392949849287559 / 664613997892457936451903530140172288] :=
  .cons chk0 (.cons chk1 (.cons chk2 .nil))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Z p ρ) p ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Zp p ρ) i ^ 2 =
      sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / (19 / 20)) + -1) (2 * (ρ - (91 / 100)) / ((2) - (91 / 100)) - 1)) =
      [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`N7bT.Data_srcnc.Certificate.boxW3.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (91 / 100 : ℝ) (2), ∀ p ∈ Icc 0 ((fun _ => (19 / 20 : ℝ)) ρ),
    ∑ i, symA.h ρ ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Z p ρ) p ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Zp p ρ) i ^ 2 ≤ (fun _ => θ₀W3) ρ ^ 2 :=
  residual_of_resChecks [h0, h1, h2] envP _ chks (fun _ p => p * (2 / (19 / 20)) + -1)
    (fun ρ _ => 2 * (ρ - (91 / 100)) / ((2) - (91 / 100)) - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num) (by norm_num) hp)
    (fun _ hρ _ _ => abs_vPlain_le (by norm_num) hρ)
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [θ₀W3])

end RevealingRR.CertCheck.TubeW3Res
