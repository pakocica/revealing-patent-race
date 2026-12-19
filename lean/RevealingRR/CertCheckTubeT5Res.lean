import RevealingRR.CertCheckTube
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

set_option linter.style.longLine false

/-!
# T5, field `boxT5.residual` of `F234.Data`, proved by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `[0, 19/20] × (0, 0.1707]`, `h = symA.h ρ (Z p ρ) p (Z_p p ρ)`, `Z = centerT5
rowsT5`. The kernel composes the exact residual polynomials of `(u, v) = (40p/19 − 1, 20000ρ/1707 − 1)`
(`Ex.toPoly`, degree (17, 8), rational coefficients), converts them to the Chebyshev basis and checks
`Σᵢ (Σ |cᵢⱼₖ|)² ≤ 1/1600000000 = θ₀²` (`resCheck`; the sum is about `6.130611e-10`).
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT5Res

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` of T5 (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one)
  (.lett (.hz (Data_F234.rowsT5 0) (.var 1) (.var 0))
  (.lett (.hz (Data_F234.rowsT5 1) (.var 2) (.var 1))
  (.lett (.hz (Data_F234.rowsT5 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_F234.rowsT5 0) (.var 4) (.var 3)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 1) (.var 5) (.var 4)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 2) (.var 6) (.var 5)) (.div (.nat 40) (.nat 19)))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` of T5 (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one)
  (.lett (.hz (Data_F234.rowsT5 0) (.var 1) (.var 0))
  (.lett (.hz (Data_F234.rowsT5 1) (.var 2) (.var 1))
  (.lett (.hz (Data_F234.rowsT5 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_F234.rowsT5 0) (.var 4) (.var 3)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 1) (.var 5) (.var 4)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 2) (.var 6) (.var 5)) (.div (.nat 40) (.nat 19)))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` of T5 (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one)
  (.lett (.hz (Data_F234.rowsT5 0) (.var 1) (.var 0))
  (.lett (.hz (Data_F234.rowsT5 1) (.var 2) (.var 1))
  (.lett (.hz (Data_F234.rowsT5 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_F234.rowsT5 0) (.var 4) (.var 3)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 1) (.var 5) (.var 4)) (.div (.nat 40) (.nat 19)))
  (.lett (.mul (.hzD (Data_F234.rowsT5 2) (.var 6) (.var 5)) (.div (.nat 40) (.nat 19)))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variable polynomials: `ρ = (1707/20000)(1 + v)`, `p = (19/40)(1 + u)`. -/
def envP : List P2 := [[[1707 / 20000, 1707 / 20000]], [[19 / 40], [19 / 40]]]

/-- **The kernel check** (exact rational arithmetic). -/
theorem chk : resCheck [h0, h1, h2] envP (1 / 1600000000) = true := by decide +kernel

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ ((centerT5 Data_F234.rowsT5).Z p ρ) p ((centerT5 Data_F234.rowsT5).Zp p ρ) i ^ 2 =
      sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (40 / 19) + -1) (20000 * ρ / 1707 - 1)) = [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`F234.Data.boxT5.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc 0 ((fun _ => (19 / 20 : ℝ)) ρ),
    ∑ i, symA.h ρ ((centerT5 Data_F234.rowsT5).Z p ρ) p ((centerT5 Data_F234.rowsT5).Zp p ρ) i ^ 2 ≤
      (fun _ => Data_F234.θ₀T5) ρ ^ 2 :=
  residual_of_resCheck [h0, h1, h2] envP _ chk (fun _ p => p * (40 / 19) + -1)
    (fun ρ _ => 20000 * ρ / 1707 - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num) (by norm_num) hp)
    (fun _ hρ _ _ => by rw [abs_le]; constructor <;> linarith [hρ.1, hρ.2])
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [Data_F234.θ₀T5])

end RevealingRR.CertCheck.TubeT5Res
