import RevealingRR.CertCheckTubeZk
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-!
# T7A, field `boxT7A.residual` of `N7bT.Data_srcnc.Certificate`, by the kernel

(H1) on the unbounded chart tube T7A (`centerChart rowsT7A (3 / 5) (0) (1 / 2)`, `J = Ici (291 / 200 : ℝ)`, `s ∈ (0, 1/2]`, `k = 4`):
`Σᵢ hᵢ² ≤ chartθ₀ θ₀_z 4 ρ ^ 2`, `θ₀_z = 13/2500000000`. Each residual is composed exactly with natural-number
fractions as a Laurent polynomial in `(u, s)` (`Ex.toPolyF`, `ρ = (1 − s)/s`), divided exactly by `s^{j + k}`,
composed with `s = 1/4(1 + v)` and bounded by its absolute Chebyshev sum on `[−1, 1]²` (`resChkF`, one
declaration per component; `Σᵢ bᵢ / θ₀_z² = 0.978287`). Generated file.
-/

namespace RevealingRR.CertCheck.TubeT7ARes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` of T7A (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))
  (.lett (.hz (rowsT7A 0) (.var 1) (.var 0))
  (.lett (.hz (rowsT7A 1) (.var 2) (.var 1))
  (.lett (.hz (rowsT7A 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsT7A 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` of T7A (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))
  (.lett (.hz (rowsT7A 0) (.var 1) (.var 0))
  (.lett (.hz (rowsT7A 1) (.var 2) (.var 1))
  (.lett (.hz (rowsT7A 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsT7A 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` of T7A (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))
  (.lett (.hz (rowsT7A 0) (.var 1) (.var 0))
  (.lett (.hz (rowsT7A 1) (.var 2) (.var 1))
  (.lett (.hz (rowsT7A 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsT7A 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (rowsT7A 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div (.nat 3) (.nat 5))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables in `(u, x)`, `x = s`: `ρ = (1 − s)/s`, `p` as in the centre. -/
def envF : List LF :=
  [([[Fz.one, Fz.neg Fz.one]], 1), ([[Fz.zero, Fz.ofQ (3 / 10)], [Fz.zero, Fz.ofQ (3 / 10)]], 0)]

/-- Component 0: `h0² ≤ b0 s^{2k}` (one kernel declaration). -/
theorem chk0 : resChkF (1 / 4) (1 / 4) 4 h0 envF 431724231021059651
    664613997892457936451903530140172288 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1 s^{2k}` (one kernel declaration). -/
theorem chk1 : resChkF (1 / 4) (1 / 4) 4 h1 envF 5370853002486772961
    332306998946228968225951765070086144 = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2 s^{2k}` (one kernel declaration). -/
theorem chk2 : resChkF (1 / 4) (1 / 4) 4 h2 envF 12815053541672078217
    1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(431724231021059651, 664613997892457936451903530140172288), (5370853002486772961, 332306998946228968225951765070086144), (12815053541672078217, 1329227995784915872903807060280344576)]

theorem chks : List.Forall₂ (fun e b => resChkF (1 / 4) (1 / 4) 4 e envF b.1 b.2 = true)
    [h0, h1, h2] bs :=
  (.cons chk0 (.cons chk1 (.cons chk2 .nil)))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Z p ρ) p ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

/-- **`N7bT.Data_srcnc.Certificate.boxT7A.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Ici (291 / 200 : ℝ), ∀ p ∈ Icc 0 ((chartPmax (3 / 5)) ρ),
    ∑ i, symA.h ρ ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Z p ρ) p ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Zp p ρ) i ^ 2 ≤ chartθ₀ θ₀zT7A 4 ρ ^ 2 := by
  refine residual_of_resChkFk (1 / 4) (1 / 4) 4 [h0, h1, h2] envF bs θ₀zT7A chks
    (fun ρ p => p * (2 * (1 + ρ) / (3 / 5)) + -1) (fun ρ _ => (2 * sChart ρ - (0) - (1 / 2)) / ((1 / 2) - (0))) (fun ρ p => [ρ, p])
    (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ)) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hρ0 : (291 / 200 : ℝ) ≤ ρ := mem_Ici.1 hρ
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hq : 0 ≤ p * (1 + ρ) ∧ p * (1 + ρ) ≤ 3 / 5 := by
      constructor
      · exact mul_nonneg hp.1 h1.le
      · have := hp.2; unfold chartPmax sChart at this
        rw [mul_one_div, le_div_iff₀ h1] at this; linarith
    have : p * (2 * (1 + ρ) / (3 / 5)) = 2 / (3 / 5) * (p * (1 + ρ)) := by ring
    rw [this, abs_le]
    constructor <;> nlinarith [hq.1, hq.2]
  · intro ρ hρ p _
    have hρ0 : (291 / 200 : ℝ) ≤ ρ := mem_Ici.1 hρ
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hs0 : (0 : ℝ) < 1 / (1 + ρ) := by positivity
    have hs1 : 1 / (1 + ρ) ≤ (1 / 2 : ℝ) := by rw [div_le_iff₀ h1]; nlinarith
    unfold sChart
    have e : 2 * (1 / (1 + ρ)) = 2 * (1 / (1 + ρ)) := rfl
    rw [e, abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · intro ρ _ p _
    unfold sChart
    push_cast
    ring
  · intro ρ hρ p _
    have hρ0 : (291 / 200 : ℝ) ≤ ρ := mem_Ici.1 hρ
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_zero,
      Fz.val_one, Fz.val_neg, Fz.val_ofQ, List.cons.injEq, and_true]
    unfold sChart
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring
  · simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [θ₀zT7A]

end RevealingRR.CertCheck.TubeT7ARes
