import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeMain

set_option linter.style.longLine false

/-!
# Tube S of `Tube.Data_single.Certificate`: field `boxS.residual`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the chart tube `S` (system `symS`, `Data_single.centerS`, `k = 0`,
`θ₀_z = 91/2500000`) on `ρ = 1/7` (`s = 7/8`, `v = 0`), `p ∈ [0, (3/5) s]`. The kernel composes each residual exactly
with natural-number fractions as a polynomial in `u` (`Ex.toPolyF`; `ρ` and `s` are constants) and bounds
it by the absolute sum of its Chebyshev coefficients on `[−1, 1]`
(`resChkF`, one declaration per component; `Σᵢ bᵢ / θ₀_z² = 0.996989`).
Generated file.
-/

namespace RevealingRR.CertCheck.SingleTubeSRes

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symS.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett .zero
  (.lett (.hz (Data_single.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_single.rowsS 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (Data_single.rowsS 0) (.var 3) (.var 2)) (.div (.mul (.nat 2) (.add .one (.var 4))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_single.rowsS 1) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.sub .one (.var 3)))) (.mul (.var 1) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- `symS.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett .zero
  (.lett (.hz (Data_single.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_single.rowsS 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (Data_single.rowsS 0) (.var 3) (.var 2)) (.div (.mul (.nat 2) (.add .one (.var 4))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_single.rowsS 1) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 3) 2))) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.var 2))) (.mul (.var 0) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- The variables in `u` (`x` unused): `ρ = 1 / 7`, `p = (21 / 80)(1 + u)`. -/
def envF : List LF :=
  [([[Fz.ofQ (1 / 7)]], 0), ([[Fz.ofQ (21 / 80)], [Fz.ofQ (21 / 80)]], 0)]

/-- Component 0: `h0² ≤ 1556923689818091680087570587/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk0 : resChkF (7 / 8) (0) 0 h0 envF 1556923689818091680087570587 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 99473599900682249841118777/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk1 : resChkF (7 / 8) (0) 0 h1 envF 99473599900682249841118777 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(1556923689818091680087570587, 1329227995784915872903807060280344576), (99473599900682249841118777, 664613997892457936451903530140172288)]

theorem chks : List.Forall₂ (fun e b => resChkF (7 / 8) (0) 0 e envF b.1 b.2 = true)
    [h0, h1] bs :=
  (.cons chk0 (.cons chk1 .nil))

theorem reify (ρ p : ℝ) :
    ∑ i, symS.h ρ (Data_single.centerS.Z p ρ) p (Data_single.centerS.Zp p ρ) i ^ 2 = sqSum [h0, h1] [ρ, p] :=
  sum_two_eq_sqSum _ h0 h1 [ρ, p] rfl rfl

/-- **`Tube.Data_single.Certificate.boxS.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ ({1 / 7} : Set ℝ), ∀ p ∈ Icc 0 (chartPmax (3 / 5) ρ),
    ∑ i, symS.h ρ (Data_single.centerS.Z p ρ) p (Data_single.centerS.Zp p ρ) i ^ 2 ≤
      chartθ₀ (91 / 2500000) 0 ρ ^ 2 := by
  refine residual_of_resChkF (7 / 8) (0) [h0, h1] envF bs chks
    (fun ρ p => p * Data_single.wS ρ + -1) (fun _ _ => 0)
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ (3 / 5 : ℝ) * (1 / (1 + ρ)) := hp.2
    have h1 : (0 : ℝ) < 1 + ρ := by rw [mem_singleton_iff.1 hρ]; norm_num
    have hq : p * (1 + ρ) ≤ 3 / 5 := by
      rw [mul_one_div, le_div_iff₀ h1] at hp1; linarith
    have hq0 : 0 ≤ p * (1 + ρ) := mul_nonneg hp0 h1.le
    change |p * (2 * (1 + ρ) / (3 / 5 : ℝ)) + -1| ≤ 1
    rw [show p * (2 * (1 + ρ) / (3 / 5 : ℝ)) = 2 / (3 / 5) * (p * (1 + ρ)) by ring, abs_le]
    constructor <;> nlinarith
  · intro _ _ _ _
    norm_num
  · intro _ _ _ _
    norm_num
  · intro ρ hρ p _
    obtain rfl := mem_singleton_iff.1 hρ
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_ofQ,
      List.cons.injEq, and_true]
    unfold Data_single.wS
    push_cast
    constructor
    · norm_num
    · field_simp; ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [chartθ₀]

end RevealingRR.CertCheck.SingleTubeSRes
