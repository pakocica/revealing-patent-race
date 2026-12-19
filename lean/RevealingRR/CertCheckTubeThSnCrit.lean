import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeThresholds

set_option linter.style.longLine false

/-!
# Threshold tube Sn: field `critQS` of `Tube.Data_thresholds.Certificate`, by the kernel

`CritQS (Ioc 0 (1/7)) centerSn (chartPmax (3/5)) (chartR (1/100))` (`TubeDataThresholds.lean`, chart
`s ∈ [7/8, 1]`), by `TubeCert.critQS_chart_of_atoms` (centre in chart form by `designA_form`,
vacuity `vacSn`): a ball `Goal` on `q ∈ [0, 1]`, 88 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeThSnCrit

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.or (.or (.pos (.sub (.mul (.sub .one (.pow (.var 0) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 0) 2)))) (.mul (.div .one (.nat 7)) (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2))))))
  (.pos (.sub (.mul (.nat 3) (.pow (.var 0) 2)) .one)))
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.add (.var 0) (.mul (.sub .one (.pow (.var 1) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 1) 2)))))
  (.lett (.div (.sub .one (.pow (.var 2) 2)) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))
  (.lett (.sub (.div (.var 1) (.mul (.sub (.add .one (.var 3)) (.pow (.var 3) 2)) (.div (.nat 3) (.nat 5)))) .one)
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div (.var 3) (.var 2))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.and (.pos (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 4)) (.mul (.var 5) (.var 3))))
  (.pos (.sub (.mul (.pow (.div .one (.nat 100)) 2) (.pow (.div (.var 4) (.var 3)) 2)) (.add (.pow (.sub (.var 2) (.hz (Data_thresholds.rowsSn 0) (.var 1) (.var 0))) 2) (.pow (.sub (.mul (.var 5) (.var 2)) (.hz (Data_thresholds.rowsSn 1) (.var 1) (.var 0))) 2)))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) .leaf) .leaf)) .leaf) .leaf))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (q : ℝ) :
    G.holds [q] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - 1 / 7 * (2 * q * (1 + q - q ^ 2)) ∨
          0 < 3 * q ^ 2 - 1) ∨
        CritAtomsChartS Data_thresholds.rowsSn (3 / 5) (7 / 8) 1 (1 / 100) q) := Iff.rfl

/-- The vacuity conditions of `J = Ioc 0 (1/7)` for the symmetric critical point: `ρ_S(q) > 1/7`
(in the regular form of `vacIocS`) or `3q² > 1` (then `ρ_S(q) < 0`); the second stays strict at
`q = 1`. -/
theorem vacSn : ∀ q, 0 < q → q < 1 → rhoSq q ∈ Ioc 0 (1 / 7) →
    ¬ (0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - 1 / 7 * (2 * q * (1 + q - q ^ 2)) ∨
      0 < 3 * q ^ 2 - 1) := by
  intro q hq hq1 hρ h
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hD : 0 < 2 * q * (1 + q - q ^ 2) := by positivity
  have he : rhoSq q * (2 * q * (1 + q - q ^ 2)) = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
    unfold rhoSq; field_simp
  rcases h with h | h
  · have : rhoSq q * (2 * q * (1 + q - q ^ 2)) ≤ 1 / 7 * (2 * q * (1 + q - q ^ 2)) :=
      mul_le_mul_of_nonneg_right hρ.2 hD.le
    linarith
  · have h0 : 0 < rhoSq q * (2 * q * (1 + q - q ^ 2)) := mul_pos hρ.1 hD
    have h2 : 0 < 1 - q ^ 2 := by nlinarith
    have h3 : (1 - q ^ 2) * (1 - 3 * q ^ 2) < 0 := mul_neg_of_pos_of_neg h2 (by linarith)
    linarith

/-- **`Data_thresholds.Certificate.critQS`, proved in Lean** (no external certificate). -/
theorem critQS_field :
    CritQS (Ioc 0 (1 / 7)) Data_thresholds.centerSn (chartPmax (3 / 5)) (chartR (1 / 100)) :=
  critQS_chart_of_atoms Data_thresholds.rowsSn
    (designA_form Data_thresholds.rowsSn (3 / 5) (7 / 8) 1) (by norm_num)
    (fun _ hρ => hρ.1.le) _ vacSn fun q hq0 hq1 =>
      (reify q).1 (checkG_sound 64 G T box0 chk [q]
        (List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num [box0])
          (by norm_num [box0]) hq0 hq1) List.Forall₂.nil))

end RevealingRR.CertCheck.TubeThSnCrit
