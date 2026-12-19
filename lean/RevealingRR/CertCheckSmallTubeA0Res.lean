import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeThresholds

set_option linter.style.longLine false

/-!
# Tube A0 of `Tube.Data_small.Certificate`: field `boxA.residual`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the chart tube `A0` (system `symA`, `Data_small.centerA0`, `k = 0`,
`θ₀_z = 119/500000`) on `ρ ∈ (0, 1/50]` (`s ∈ [50/51, 1]`), `p ∈ [0, (1/2) s]`. The kernel composes each residual exactly
with natural-number fractions as a Laurent polynomial in `(u, s)`, `s = 1/(1 + ρ)` (`Ex.toPolyF`),
composes with `s = 101 / 102 + 1 / 102 v` and bounds it by the absolute sum of its Chebyshev
coefficients on `[−1, 1]²`
(`resChkF`, one declaration per component; `Σᵢ bᵢ / θ₀_z² = 0.994172`).
Generated file.
-/

namespace RevealingRR.CertCheck.SmallTubeA0Res

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 50) (.nat 51))) .one) (.sub .one (.div (.nat 50) (.nat 51))))
  (.lett (.hz (Data_small.rowsA0 0) (.var 1) (.var 0))
  (.lett (.hz (Data_small.rowsA0 1) (.var 2) (.var 1))
  (.lett (.hz (Data_small.rowsA0 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_small.rowsA0 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 50) (.nat 51))) .one) (.sub .one (.div (.nat 50) (.nat 51))))
  (.lett (.hz (Data_small.rowsA0 0) (.var 1) (.var 0))
  (.lett (.hz (Data_small.rowsA0 1) (.var 2) (.var 1))
  (.lett (.hz (Data_small.rowsA0 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_small.rowsA0 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) (.div (.nat 50) (.nat 51))) .one) (.sub .one (.div (.nat 50) (.nat 51))))
  (.lett (.hz (Data_small.rowsA0 0) (.var 1) (.var 0))
  (.lett (.hz (Data_small.rowsA0 1) (.var 2) (.var 1))
  (.lett (.hz (Data_small.rowsA0 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_small.rowsA0 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_small.rowsA0 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables in `(u, x)`, `x = s`: `ρ = (1 − s)/s`, `p = (1 / 4)(1 + u) s`. -/
def envF : List LF :=
  [([[Fz.one, Fz.neg Fz.one]], 1), ([[Fz.zero, Fz.ofQ (1 / 4)], [Fz.zero, Fz.ofQ (1 / 4)]], 0)]

/-- Component 0: `h0² ≤ 2611117702267002881043948119/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk0 : resChkF (101 / 102) (1 / 102) 0 h0 envF 2611117702267002881043948119 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 33418009457567080579120229689/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk1 : resChkF (101 / 102) (1 / 102) 0 h1 envF 33418009457567080579120229689 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- Component 2: `h2² ≤ 5406879554374133937275934913/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk2 : resChkF (101 / 102) (1 / 102) 0 h2 envF 5406879554374133937275934913 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(2611117702267002881043948119, 1329227995784915872903807060280344576), (33418009457567080579120229689, 664613997892457936451903530140172288), (5406879554374133937275934913, 1329227995784915872903807060280344576)]

theorem chks : List.Forall₂ (fun e b => resChkF (101 / 102) (1 / 102) 0 e envF b.1 b.2 = true)
    [h0, h1, h2] bs :=
  (.cons chk0 (.cons chk1 (.cons chk2 .nil)))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ (Data_small.centerA0.Z p ρ) p (Data_small.centerA0.Zp p ρ) i ^ 2 = sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

theorem x_eq {ρ : ℝ} (h1 : 0 < 1 + ρ) :
    ((101 / 102 : ℚ) : ℝ) + ((1 / 102 : ℚ) : ℝ) * Data_small.vA0 ρ = 1 / (1 + ρ) := by
  unfold Data_small.vA0
  push_cast
  field_simp
  ring

/-- **`Tube.Data_small.Certificate.boxA.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), ∀ p ∈ Icc 0 (chartPmax (1 / 2) ρ),
    ∑ i, symA.h ρ (Data_small.centerA0.Z p ρ) p (Data_small.centerA0.Zp p ρ) i ^ 2 ≤
      chartθ₀ (119 / 500000) 0 ρ ^ 2 := by
  refine residual_of_resChkF (101 / 102) (1 / 102) [h0, h1, h2] envF bs chks
    (fun ρ p => p * Data_small.wA0 ρ + -1) (fun ρ _ => Data_small.vA0 ρ)
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ (1 / 2 : ℝ) * (1 / (1 + ρ)) := hp.2
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    have hq : p * (1 + ρ) ≤ 1 / 2 := by
      rw [mul_one_div, le_div_iff₀ h1] at hp1; linarith
    have hq0 : 0 ≤ p * (1 + ρ) := mul_nonneg hp0 h1.le
    change |p * (2 * (1 + ρ) / (1 / 2 : ℝ)) + -1| ≤ 1
    rw [show p * (2 * (1 + ρ) / (1 / 2 : ℝ)) = 2 / (1 / 2) * (p * (1 + ρ)) by ring, abs_le]
    constructor <;> nlinarith
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    have hs1 : (50 / 51 : ℝ) ≤ 1 / (1 + ρ) := by rw [le_div_iff₀ h1]; nlinarith [hρ.2]
    have hs2 : 1 / (1 + ρ) ≤ (1 : ℝ) := by rw [div_le_iff₀ h1]; nlinarith [hρ.1]
    change |(2 / (1 + ρ) - (50 / 51 : ℝ) - (1 : ℝ)) / ((1 : ℝ) - (50 / 51 : ℝ))| ≤ 1
    rw [show (2 : ℝ) / (1 + ρ) = 2 * (1 / (1 + ρ)) by ring, abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    rw [x_eq h1]
    positivity
  · intro ρ hρ p _
    have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
    rw [x_eq h1]
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_zero,
      Fz.val_one, Fz.val_neg, Fz.val_ofQ, List.cons.injEq, and_true]
    unfold Data_small.wA0
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [chartθ₀]

end RevealingRR.CertCheck.SmallTubeA0Res
