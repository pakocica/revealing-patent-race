import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeDataN7bStage2

set_option linter.style.longLine false

/-!
# TE, field `boxTE.residual` of `N7bT.Data_stage2.Certificate`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the C¹ tube `TE` (system `symAE`, 6 components, `centerPlain rowsTE (19/20)
(171/200) (37/40)`, degree (24, 6) in `(u, v)`, `θ₀ = 49/50000000000`) on `ρ ∈ [171/200, 37/40]`,
`p ∈ [0, 19/20]`. The kernel composes each residual exactly with natural-number fractions in the
variables `(u, x)`, `x = ρ` (`Ex.toPolyF`), composes with `ρ = 89 / 100 + 7 / 200 v`, and bounds it by the
absolute sum of its Chebyshev coefficients on `[−1, 1]²` (`resChkF`, one declaration per component;
`Σᵢ bᵢ / θ₀² = 0.980594`). Generated file.
-/

namespace RevealingRR.CertCheck.TubeTERes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 11) 2)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.sub .one (.var 11)))) (.mul (.var 5) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.mul (.add (.var 14) (.var 11)) (.sub .one (.var 10)))) (.mul (.var 4) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 2` (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 9) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 10) 2))) (.mul (.add (.var 14) (.var 11)) (.var 9))) (.mul (.var 3) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 3` (environment `[ρ, p]`). -/
def h3 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.sub (.add (.mul (.var 11) (.var 8)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.var 8))) (.mul (.add (.var 10) (.mul (.var 15) (.var 7))) (.sub .one (.var 11)))) (.mul (.var 8) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 2) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 4` (environment `[ρ, p]`). -/
def h4 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.add (.mul (.neg (.sub .one (.var 10))) (.var 8)) (.mul (.add (.add (.var 10) (.var 14)) (.var 11)) (.var 7))) (.mul (.var 7) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 1) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `symAE.h ρ (Z p ρ) p (Z_p p ρ) 5` (environment `[ρ, p]`). -/
def h5 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.hz (Data_stage2.rowsTE 1) (.var 2) (.var 1))
  (.lett (.hz (Data_stage2.rowsTE 2) (.var 3) (.var 2))
  (.lett (.hz (Data_stage2.rowsTE 3) (.var 4) (.var 3))
  (.lett (.hz (Data_stage2.rowsTE 4) (.var 5) (.var 4))
  (.lett (.hz (Data_stage2.rowsTE 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (Data_stage2.rowsTE 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.sub (.sub (.add (.sub (.mul (.var 9) (.var 8)) (.mul (.var 10) (.var 7))) (.mul (.add (.add (.var 9) (.var 14)) (.var 11)) (.var 6))) (.mul (.var 6) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 0) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- The variables in `(u, x)`, `x = ρ`: `ρ = x`, `p = (19 / 40)(1 + u)`. -/
def envF : List LF := [([[Fz.zero, Fz.one]], 0), ([[Fz.ofQ (19 / 40)], [Fz.ofQ (19 / 40)]], 0)]

/-- Component 0: `h0² ≤ 5029830454203/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk0 : resChkF (89 / 100) (7 / 200) 0 h0 envF 5029830454203 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 5686663194005/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk1 : resChkF (89 / 100) (7 / 200) 0 h1 envF 5686663194005 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- Component 2: `h2² ≤ 4930990150391/41538374868278621028243970633760768` (one kernel declaration). -/
theorem chk2 : resChkF (89 / 100) (7 / 200) 0 h2 envF 4930990150391 41538374868278621028243970633760768 = true := by
  decide +kernel

/-- Component 3: `h3² ≤ 13268236945569825/664613997892457936451903530140172288` (one kernel declaration). -/
theorem chk3 : resChkF (89 / 100) (7 / 200) 0 h3 envF 13268236945569825 664613997892457936451903530140172288 = true := by
  decide +kernel

/-- Component 4: `h4² ≤ 72919826769954763/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk4 : resChkF (89 / 100) (7 / 200) 0 h4 envF 72919826769954763 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 5: `h5² ≤ 1152186425777373189/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk5 : resChkF (89 / 100) (7 / 200) 0 h5 envF 1152186425777373189 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(5029830454203, 1329227995784915872903807060280344576), (5686663194005, 664613997892457936451903530140172288), (4930990150391, 41538374868278621028243970633760768), (13268236945569825, 664613997892457936451903530140172288), (72919826769954763, 1329227995784915872903807060280344576), (1152186425777373189, 1329227995784915872903807060280344576)]

theorem chks : List.Forall₂ (fun e b => resChkF (89 / 100) (7 / 200) 0 e envF b.1 b.2 = true)
    [h0, h1, h2, h3, h4, h5] bs :=
  (.cons chk0 (.cons chk1 (.cons chk2 (.cons chk3 (.cons chk4 (.cons chk5 .nil))))))

theorem reify (ρ p : ℝ) :
    ∑ i, symAE.h ρ (Data_stage2.centerTE.Z p ρ) p (Data_stage2.centerTE.Zp p ρ) i ^ 2 = sqSum [h0, h1, h2, h3, h4, h5] [ρ, p] :=
  sum_six_eq_sqSum _ h0 h1 h2 h3 h4 h5 [ρ, p] rfl rfl rfl rfl rfl rfl

theorem x_eq (ρ : ℝ) :
    ((89 / 100 : ℚ) : ℝ) + ((7 / 200 : ℚ) : ℝ) *
      (2 * (ρ - Data_stage2.ρaTE) / (Data_stage2.ρbTE - Data_stage2.ρaTE) - 1) = ρ := by
  unfold Data_stage2.ρaTE Data_stage2.ρbTE
  push_cast
  ring

/-- **`Data_stage2.Certificate.boxTE.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Data_stage2.JTE, ∀ p ∈ Icc 0 (Data_stage2.pmaxFTE ρ),
    ∑ i, symAE.h ρ (Data_stage2.centerTE.Z p ρ) p (Data_stage2.centerTE.Zp p ρ) i ^ 2 ≤ Data_stage2.θ₀FTE ρ ^ 2 := by
  refine residual_of_resChkF (89 / 100) (7 / 200) [h0, h1, h2, h3, h4, h5] envF bs chks
    (fun _ p => p * (2 / Data_stage2.pmaxTE) + -1)
    (fun ρ _ => 2 * (ρ - Data_stage2.ρaTE) / (Data_stage2.ρbTE - Data_stage2.ρaTE) - 1)
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ _ p hp
    exact abs_u_le (by norm_num [Data_stage2.pmaxTE])
      (by norm_num [Data_stage2.pmaxFTE, Data_stage2.pmaxTE]) hp
  · intro ρ hρ p _
    have h1 : (171 / 200 : ℝ) ≤ ρ := hρ.1
    have h2 : ρ ≤ (37 / 40 : ℝ) := hρ.2
    unfold Data_stage2.ρaTE Data_stage2.ρbTE
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by norm_num)]; linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
  · intro ρ hρ p _
    have h1 : (171 / 200 : ℝ) ≤ ρ := hρ.1
    rw [x_eq]
    exact ne_of_gt (by linarith)
  · intro ρ _ p _
    rw [x_eq]
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_zero,
      Fz.val_one, Fz.val_ofQ, List.cons.injEq, and_true]
    unfold Data_stage2.pmaxTE
    push_cast
    constructor
    · ring
    · ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [Data_stage2.θ₀FTE, Data_stage2.θ₀TE]

end RevealingRR.CertCheck.TubeTERes
