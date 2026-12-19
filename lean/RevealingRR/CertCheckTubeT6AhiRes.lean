import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeDataN7bOrbit

set_option linter.style.longLine false

/-!
# T6A_hi, field `boxT6A_hi.residual` of `N7bT.Data_orbit.Certificate`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the chart tube `T6A_hi` (system `symA`, `centerChart rowsT6A_hi (3/5) (25 / 61)
(25 / 48)`, `k = 0`, `θ₀_z = 1 / 5000000000000`) on `ρ ∈ [23 / 25, 36 / 25]`, `p ∈ [0, (3/5) s]`. The kernel composes each
residual exactly with natural-number fractions as a Laurent polynomial in `(u, s)`, `s = 1/(1 + ρ)`
(`Ex.toPolyF`), composes with `s = 2725 / 5856 + 325 / 5856 v` and bounds it by the absolute sum of its
Chebyshev coefficients on `[−1, 1]²` (`resChkF`, one declaration per component;
`Σᵢ bᵢ / θ₀_z² = 0.997744`).
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6A_hiRes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (Data_orbit.rowsT6A_hi 0) (.var 1) (.var 0))
  (.lett (.hz (Data_orbit.rowsT6A_hi 1) (.var 2) (.var 1))
  (.lett (.hz (Data_orbit.rowsT6A_hi 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (Data_orbit.rowsT6A_hi 0) (.var 1) (.var 0))
  (.lett (.hz (Data_orbit.rowsT6A_hi 1) (.var 2) (.var 1))
  (.lett (.hz (Data_orbit.rowsT6A_hi 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (Data_orbit.rowsT6A_hi 0) (.var 1) (.var 0))
  (.lett (.hz (Data_orbit.rowsT6A_hi 1) (.var 2) (.var 1))
  (.lett (.hz (Data_orbit.rowsT6A_hi 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6A_hi 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables in `(u, x)`, `x = s`: `ρ = (1 − s)/s`, `p = (3 / 10)(1 + u) s`. -/
def envF : List LF :=
  [([[Fz.one, Fz.neg Fz.one]], 1), ([[Fz.zero, Fz.ofQ (3 / 10)], [Fz.zero, Fz.ofQ (3 / 10)]], 0)]

/-- Component 0: `h0² ≤ 16031306675/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk0 : resChkF (2725 / 5856) (325 / 5856) 0 h0 envF 16031306675 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 13550405853/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk1 : resChkF (2725 / 5856) (325 / 5856) 0 h1 envF 13550405853 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- Component 2: `h2² ≤ 4958531977/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk2 : resChkF (2725 / 5856) (325 / 5856) 0 h2 envF 4958531977 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(16031306675, 1329227995784915872903807060280344576), (13550405853, 664613997892457936451903530140172288), (4958531977, 664613997892457936451903530140172288)]

theorem chks : List.Forall₂ (fun e b => resChkF (2725 / 5856) (325 / 5856) 0 e envF b.1 b.2 = true)
    [h0, h1, h2] bs :=
  (.cons chk0 (.cons chk1 (.cons chk2 .nil)))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ ((centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi).Z p ρ) p ((centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

theorem x_eq {ρ : ℝ} (h1 : 0 < 1 + ρ) :
    ((2725 / 5856 : ℚ) : ℝ) + ((325 / 5856 : ℚ) : ℝ) * ((2 * sChart ρ - Data_orbit.saT6A_hi - Data_orbit.sbT6A_hi) / (Data_orbit.sbT6A_hi - Data_orbit.saT6A_hi)) = 1 / (1 + ρ) := by
  unfold Data_orbit.saT6A_hi Data_orbit.sbT6A_hi sChart
  push_cast
  field_simp
  ring

/-- **`N7bT.Data_orbit.Certificate.boxT6A_hi.residual`, proved in Lean** (no external certificate). -/
theorem residual_field :
    ∀ ρ ∈ Icc Data_orbit.ρaT6A_hi Data_orbit.ρbT6A_hi, ∀ p ∈ Icc 0 (chartPmax Data_orbit.qmaxT6A_hi ρ),
      ∑ i, symA.h ρ ((centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi).Z p ρ) p ((centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi).Zp p ρ) i ^ 2 ≤ chartθ₀ Data_orbit.θ₀zT6A_hi 0 ρ ^ 2 := by
  refine residual_of_resChkF (2725 / 5856) (325 / 5856) [h0, h1, h2] envF bs chks
    (fun ρ p => p * (2 * (1 + ρ) / Data_orbit.qmaxT6A_hi) + -1)
    (fun ρ _ => (2 * sChart ρ - Data_orbit.saT6A_hi - Data_orbit.sbT6A_hi) / (Data_orbit.sbT6A_hi - Data_orbit.saT6A_hi))
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hρ1 : (23 / 25 : ℝ) ≤ ρ := hρ.1
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ (3 / 5 : ℝ) * (1 / (1 + ρ)) := hp.2
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hq : p * (1 + ρ) ≤ 3 / 5 := by
      rw [mul_one_div, le_div_iff₀ h1] at hp1; linarith
    have hq0 : 0 ≤ p * (1 + ρ) := mul_nonneg hp0 h1.le
    change |p * (2 * (1 + ρ) / (3 / 5 : ℝ)) + -1| ≤ 1
    rw [show p * (2 * (1 + ρ) / (3 / 5 : ℝ)) = 2 / (3 / 5) * (p * (1 + ρ)) by ring, abs_le]
    constructor <;> nlinarith
  · intro ρ hρ p _
    have hρ1 : (23 / 25 : ℝ) ≤ ρ := hρ.1
    have hρ2 : ρ ≤ (36 / 25 : ℝ) := hρ.2
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hs1 : (25 / 61 : ℝ) ≤ 1 / (1 + ρ) := by rw [le_div_iff₀ h1]; nlinarith
    have hs2 : 1 / (1 + ρ) ≤ (25 / 48 : ℝ) := by rw [div_le_iff₀ h1]; nlinarith
    change |(2 * (1 / (1 + ρ)) - (25 / 61 : ℝ) - 25 / 48) / ((25 / 48 : ℝ) - 25 / 61)| ≤ 1
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · intro ρ hρ p _
    have hρ1 : (23 / 25 : ℝ) ≤ ρ := hρ.1
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    rw [x_eq h1]
    positivity
  · intro ρ hρ p _
    have hρ1 : (23 / 25 : ℝ) ≤ ρ := hρ.1
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    rw [x_eq h1]
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_zero,
      Fz.val_one, Fz.val_neg, Fz.val_ofQ, List.cons.injEq, and_true]
    unfold Data_orbit.qmaxT6A_hi
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [chartθ₀, Data_orbit.θ₀zT6A_hi]

end RevealingRR.CertCheck.TubeT6A_hiRes
