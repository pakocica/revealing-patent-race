import RevealingRR.CertCheckTube

set_option linter.style.longLine false

/-!
# Design (a), tube A: field `boxA.residual` of `Tube.Data_exclusive.Certificate`, by the kernel

(H1) on the chart tube A of the exclusivity design (`TubeData.lean`: `J = Ioi 0`, `s ∈ (0, 1]`,
`q_max = 53/100`, `k = 4`, `θ₀ = (111/10⁶) s⁴`): `Σᵢ hᵢ² ≤ chartθ₀ (111/1000000) 4 ρ ^ 2`. The kernel
composes the residuals as Laurent polynomials in `s = D(v) = (1 + v)/2` (`Ex.toPolyD`), divides each
exactly by `s^{j + 4}` and bounds the quotients by their Chebyshev coefficients (`resCheckD`).
Generated file.
-/

namespace RevealingRR.CertCheck.TubeExARes

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (centerA.Z p ρ) p (centerA.Zp p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 53) (.nat 100)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) .zero) .one) (.sub .one .zero))
  (.lett (.hz (Data_exclusive.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_exclusive.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 53) (.nat 100))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (centerA.Z p ρ) p (centerA.Zp p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 53) (.nat 100)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) .zero) .one) (.sub .one .zero))
  (.lett (.hz (Data_exclusive.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_exclusive.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 53) (.nat 100))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (centerA.Z p ρ) p (centerA.Zp p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 53) (.nat 100)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) .zero) .one) (.sub .one .zero))
  (.lett (.hz (Data_exclusive.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_exclusive.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 53) (.nat 100))))
  (.lett (.mul (.hzD (Data_exclusive.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 53) (.nat 100))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables: `ρ = (1 − s)/s`, `p = q s = (53 / 400)(1 + u)(1 + v)`. -/
def envP : List LP := [([[1 / 2, -1 / 2]], 1), ([[53 / 400, 53 / 400], [53 / 400, 53 / 400]], 0)]

/-- **The kernel check** (exact rational arithmetic). -/
theorem chk : resCheckD (1 / 2) (1 / 2) 4 [h0, h1, h2] envP ((111 / 1000000) ^ 2) = true := by
  decide +kernel

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ (Data_exclusive.centerA.Z p ρ) p (Data_exclusive.centerA.Zp p ρ) i ^ 2 =
      sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

/-- **`Data_exclusive.Certificate.boxA.residual`, proved in Lean.** -/
theorem residual_field : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ),
    ∑ i, symA.h ρ (Data_exclusive.centerA.Z p ρ) p (Data_exclusive.centerA.Zp p ρ) i ^ 2 ≤
      chartθ₀ (111 / 1000000) 4 ρ ^ 2 := by
  refine residual_of_resCheckD (by norm_num) 4 [h0, h1, h2] envP _ (111 / 1000000) chk
    (fun ρ p => p * Data_exclusive.wA ρ + -1) (fun ρ _ => Data_exclusive.vA ρ) (fun ρ p => [ρ, p])
    (fun _ hρ => (mem_Ioi.1 hρ).le) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) (by norm_num)
  · intro ρ hρ p hp
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [mem_Ioi.1 hρ]
    have hq : 0 ≤ p * (1 + ρ) ∧ p * (1 + ρ) ≤ 53 / 100 := by
      constructor
      · exact mul_nonneg hp.1 h1.le
      · have := hp.2; unfold chartPmax sChart at this
        rw [mul_one_div, le_div_iff₀ h1] at this; linarith
    unfold Data_exclusive.wA
    rw [abs_le]
    constructor
    · have : p * (2 * (1 + ρ) / (53 / 100)) = 200 / 53 * (p * (1 + ρ)) := by ring
      rw [this]; linarith [hq.1]
    · have : p * (2 * (1 + ρ) / (53 / 100)) = 200 / 53 * (p * (1 + ρ)) := by ring
      rw [this]; linarith [hq.2]
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [mem_Ioi.1 hρ]
    unfold Data_exclusive.vA
    have h2 : 2 / (1 + ρ) ≤ 2 := by rw [div_le_iff₀ h1]; linarith [mem_Ioi.1 hρ]
    have h3 : 0 < 2 / (1 + ρ) := by positivity
    rw [abs_le]; constructor
    · have : (2 / (1 + ρ) - 0 - 1) / (1 - 0) = 2 / (1 + ρ) - 1 := by ring
      rw [this]; linarith
    · have : (2 / (1 + ρ) - 0 - 1) / (1 - 0) = 2 / (1 + ρ) - 1 := by ring
      rw [this]; linarith
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [mem_Ioi.1 hρ]
    unfold Dval Data_exclusive.vA sChart
    push_cast
    field_simp
    ring
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [mem_Ioi.1 hρ]
    simp only [envP, List.map_cons, List.map_nil, evLP, Dval, ev2_def, horner, List.cons.injEq,
      and_true]
    unfold Data_exclusive.wA Data_exclusive.vA
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring

end RevealingRR.CertCheck.TubeExARes
