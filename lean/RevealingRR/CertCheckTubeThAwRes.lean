import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeThresholds

set_option linter.style.longLine false

/-!
# `boxA.residual` (H1) of `Tube.Data_thresholds.Certificate`, by the kernel

Chart tube on `ρ ∈ [1/10, 19/100]` (`s ∈ [100/119, 10/11]`, `q_max = 1/2`, `k = 0`, `θ₀_z = 99/2500000000`): the residuals
as Laurent polynomials in `(u, s)` (`Ex.toPolyD 0 1`), divided exactly by `s^{j + k}`, composed with
`s = 1145/1309 + 45/1309 v` and bounded by their Chebyshev coefficients (`resCheckS`, one declaration per component). Generated file.
-/

namespace RevealingRR.CertCheck.TubeThAwRes

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.hz (Data_thresholds.rowsAw 0) (.var 1) (.var 0))
  (.lett (.hz (Data_thresholds.rowsAw 1) (.var 2) (.var 1))
  (.lett (.hz (Data_thresholds.rowsAw 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.hz (Data_thresholds.rowsAw 0) (.var 1) (.var 0))
  (.lett (.hz (Data_thresholds.rowsAw 1) (.var 2) (.var 1))
  (.lett (.hz (Data_thresholds.rowsAw 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.hz (Data_thresholds.rowsAw 0) (.var 1) (.var 0))
  (.lett (.hz (Data_thresholds.rowsAw 1) (.var 2) (.var 1))
  (.lett (.hz (Data_thresholds.rowsAw 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables in `(u, s)`: `ρ = (1 − s)/s`, `p = q s = (1/4)(1 + u) s`. -/
def envP : List LP := [([[1, -1]], 1), ([[0, 1 / 4], [0, 1 / 4]], 0)]

/-- Component 0: `h0² ≤ b0 s^{2k}` (one kernel declaration). -/
theorem chk0 : resCheckS (1145 / 1309) (45 / 1309) 0 [h0] envP (392479992437229 / 1267650600228229401496703205376) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1 s^{2k}` (one kernel declaration). -/
theorem chk1 : resCheckS (1145 / 1309) (45 / 1309) 0 [h1] envP (1208578730276805 / 1267650600228229401496703205376) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2 s^{2k}` (one kernel declaration). -/
theorem chk2 : resCheckS (1145 / 1309) (45 / 1309) 0 [h2] envP (384971653933361 / 1267650600228229401496703205376) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheckS (1145 / 1309) (45 / 1309) 0 [e] envP b = true)
    [h0, h1, h2] [392479992437229 / 1267650600228229401496703205376, 1208578730276805 / 1267650600228229401496703205376, 384971653933361 / 1267650600228229401496703205376] :=
  (.cons chk0 (.cons chk1 (.cons chk2 .nil)))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ (Data_thresholds.centerAw.Z p ρ) p (Data_thresholds.centerAw.Zp p ρ) i ^ 2 = sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

/-- **`boxA.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (1 / 10 : ℝ) (19 / 100), ∀ p ∈ Icc 0 (chartPmax (1 / 2) ρ),
    ∑ i, symA.h ρ (Data_thresholds.centerAw.Z p ρ) p (Data_thresholds.centerAw.Zp p ρ) i ^ 2 ≤ chartθ₀ (99 / 2500000000) 0 ρ ^ 2 := by
  refine residual_of_resChecksS (1145 / 1309) (45 / 1309) 0 [h0, h1, h2] envP [392479992437229 / 1267650600228229401496703205376, 1208578730276805 / 1267650600228229401496703205376, 384971653933361 / 1267650600228229401496703205376] (99 / 2500000000) chks
    (fun ρ p => p * Data_thresholds.wAw ρ + -1) (fun ρ _ => Data_thresholds.vAw ρ) (fun ρ p => [ρ, p])
    (fun _ hρ => by linarith [hρ.1]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) (by norm_num)
  · intro ρ hρ p hp
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    have hq : 0 ≤ p * (1 + ρ) ∧ p * (1 + ρ) ≤ 1 / 2 := by
      constructor
      · exact mul_nonneg hp.1 h1.le
      · have := hp.2; unfold chartPmax sChart at this
        rw [mul_one_div, le_div_iff₀ h1] at this; linarith
    unfold Data_thresholds.wAw
    have : p * (2 * (1 + ρ) / (1 / 2)) = 2 / (1 / 2) * (p * (1 + ρ)) := by ring
    rw [this, abs_le]
    constructor <;> nlinarith [hq.1, hq.2]
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    have hs : 2 / (1 + ρ) = 2 * (1 / (1 + ρ)) := by ring
    have hs1 : (100 / 119 : ℝ) ≤ 1 / (1 + ρ) := by rw [le_div_iff₀ h1]; nlinarith [hρ.2]
    have hs2 : 1 / (1 + ρ) ≤ (10 / 11 : ℝ) := by rw [div_le_iff₀ h1]; nlinarith [hρ.1]
    unfold Data_thresholds.vAw
    rw [hs, abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    unfold Data_thresholds.vAw sChart
    push_cast
    field_simp
    ring
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    simp only [envP, List.map_cons, List.map_nil, evLP, Dval, ev2_def, horner, List.cons.injEq,
      and_true]
    unfold Data_thresholds.wAw sChart
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring

end RevealingRR.CertCheck.TubeThAwRes
