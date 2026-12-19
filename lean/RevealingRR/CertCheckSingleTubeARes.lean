import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeMain

set_option linter.style.longLine false

/-!
# Tube A of `Tube.Data_single.Certificate`: field `boxA.residual`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the chart tube `A` (system `symA`, `Data_single.centerA`, `k = 0`,
`θ₀_z = 119/1000000`) on `ρ = 1/7` (`s = 7/8`, `v = 0`), `p ∈ [0, (1/2) s]`. The kernel composes each residual exactly
with natural-number fractions as a polynomial in `u` (`Ex.toPolyF`; `ρ` and `s` are constants) and bounds
it by the absolute sum of its Chebyshev coefficients on `[−1, 1]`
(`resChkF`, one declaration per component; `Σᵢ bᵢ / θ₀_z² = 0.994498`).
Generated file.
-/

namespace RevealingRR.CertCheck.SingleTubeARes

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett .zero
  (.lett (.hz (Data_single.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_single.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_single.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_single.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett .zero
  (.lett (.hz (Data_single.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_single.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_single.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_single.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- `symA.h ρ (Z p ρ) p (Z_p p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div .one (.nat 2)))) (.neg .one))
  (.lett .zero
  (.lett (.hz (Data_single.rowsA 0) (.var 1) (.var 0))
  (.lett (.hz (Data_single.rowsA 1) (.var 2) (.var 1))
  (.lett (.hz (Data_single.rowsA 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (Data_single.rowsA 0) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 1) (.var 5) (.var 4)) (.div (.mul (.nat 2) (.add .one (.var 6))) (.div .one (.nat 2))))
  (.lett (.mul (.hzD (Data_single.rowsA 2) (.var 6) (.var 5)) (.div (.mul (.nat 2) (.add .one (.var 7))) (.div .one (.nat 2))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The variables in `u` (`x` unused): `ρ = 1 / 7`, `p = (7 / 32)(1 + u)`. -/
def envF : List LF :=
  [([[Fz.ofQ (1 / 7)]], 0), ([[Fz.ofQ (7 / 32)], [Fz.ofQ (7 / 32)]], 0)]

/-- Component 0: `h0² ≤ 7140794359374841/4835703278458516698824704` (one kernel declaration). -/
theorem chk0 : resChkF (7 / 8) (0) 0 h0 envF 7140794359374841 4835703278458516698824704 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 204908431391015625/19342813113834066795298816` (one kernel declaration). -/
theorem chk1 : resChkF (7 / 8) (0) 0 h1 envF 204908431391015625 19342813113834066795298816 = true := by
  decide +kernel

/-- Component 2: `h2² ≤ 2433435778237689/1208925819614629174706176` (one kernel declaration). -/
theorem chk2 : resChkF (7 / 8) (0) 0 h2 envF 2433435778237689 1208925819614629174706176 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(7140794359374841, 4835703278458516698824704), (204908431391015625, 19342813113834066795298816), (2433435778237689, 1208925819614629174706176)]

theorem chks : List.Forall₂ (fun e b => resChkF (7 / 8) (0) 0 e envF b.1 b.2 = true)
    [h0, h1, h2] bs :=
  (.cons chk0 (.cons chk1 (.cons chk2 .nil)))

theorem reify (ρ p : ℝ) :
    ∑ i, symA.h ρ (Data_single.centerA.Z p ρ) p (Data_single.centerA.Zp p ρ) i ^ 2 = sqSum [h0, h1, h2] [ρ, p] :=
  sum_three_eq_sqSum _ h0 h1 h2 [ρ, p] rfl rfl rfl

/-- **`Tube.Data_single.Certificate.boxA.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ ({1 / 7} : Set ℝ), ∀ p ∈ Icc 0 (chartPmax (1 / 2) ρ),
    ∑ i, symA.h ρ (Data_single.centerA.Z p ρ) p (Data_single.centerA.Zp p ρ) i ^ 2 ≤
      chartθ₀ (119 / 1000000) 0 ρ ^ 2 := by
  refine residual_of_resChkF (7 / 8) (0) [h0, h1, h2] envF bs chks
    (fun ρ p => p * Data_single.wA ρ + -1) (fun _ _ => 0)
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ (1 / 2 : ℝ) * (1 / (1 + ρ)) := hp.2
    have h1 : (0 : ℝ) < 1 + ρ := by rw [mem_singleton_iff.1 hρ]; norm_num
    have hq : p * (1 + ρ) ≤ 1 / 2 := by
      rw [mul_one_div, le_div_iff₀ h1] at hp1; linarith
    have hq0 : 0 ≤ p * (1 + ρ) := mul_nonneg hp0 h1.le
    change |p * (2 * (1 + ρ) / (1 / 2 : ℝ)) + -1| ≤ 1
    rw [show p * (2 * (1 + ρ) / (1 / 2 : ℝ)) = 2 / (1 / 2) * (p * (1 + ρ)) by ring, abs_le]
    constructor <;> nlinarith
  · intro _ _ _ _
    norm_num
  · intro _ _ _ _
    norm_num
  · intro ρ hρ p _
    obtain rfl := mem_singleton_iff.1 hρ
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_ofQ,
      List.cons.injEq, and_true]
    unfold Data_single.wA
    push_cast
    constructor
    · norm_num
    · field_simp; ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [chartθ₀]

end RevealingRR.CertCheck.SingleTubeARes
