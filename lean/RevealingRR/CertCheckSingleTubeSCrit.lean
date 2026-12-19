import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeMain
import RevealingRR.CertCheckSinglePoint

set_option linter.style.longLine false

/-!
# Tube S of `Tube.Data_single.Certificate`: field `critQS`, by the kernel

`CritQS ({1 / 7} : Set ℝ) Data_single.centerS (chartPmax (3 / 5)) (chartR (1 / 100))`
(`ρ = 1/7` (`s = 7/8`, `v = 0`)), by `TubeCert.critQS_point_of_atoms` (`CertCheckSinglePoint.lean`; centre with `v = 0`, vacuity `vacPointS`):
a ball `Goal` on `q ∈ [0, 1]`, 14 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.SingleTubeSCrit

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.or (.or (.pos (.sub (.mul (.sub .one (.pow (.var 0) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 0) 2)))) (.mul (.div .one (.nat 7)) (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2))))))
  (.pos (.sub (.mul (.div .one (.nat 7)) (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))) (.mul (.sub .one (.pow (.var 0) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 0) 2)))))))
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.add (.var 0) (.mul (.sub .one (.pow (.var 1) 2)) (.sub .one (.mul (.nat 3) (.pow (.var 1) 2)))))
  (.lett (.div (.sub .one (.pow (.var 2) 2)) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))
  (.lett (.sub (.div (.var 1) (.mul (.sub (.add .one (.var 3)) (.pow (.var 3) 2)) (.div (.nat 3) (.nat 5)))) .one)
  (.and (.pos (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 3)) (.mul (.var 4) (.var 2))))
  (.pos (.sub (.mul (.pow (.div .one (.nat 100)) 2) (.pow (.div (.var 3) (.var 2)) 2)) (.add (.pow (.sub (.var 1) (.hz (Data_single.rowsS 0) (.var 0) .zero)) 2) (.pow (.sub (.mul (.var 4) (.var 1)) (.hz (Data_single.rowsS 1) (.var 0) .zero)) 2))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) (.node 0 .leaf .leaf)))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (q : ℝ) :
    G.holds [q] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - 1 / 7 * (2 * q * (1 + q - q ^ 2)) ∨
          0 < 1 / 7 * (2 * q * (1 + q - q ^ 2)) - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        CritAtomsPointS Data_single.rowsS (3 / 5) (1 / 100) q) := Iff.rfl

/-- The centre in point-chart form (`v = 0`). -/
theorem form : ChartForm0 Data_single.centerS Data_single.rowsS (3 / 5) :=
  fun _ _ _ => rfl

/-- **`Tube.Data_single.Certificate.critQS`, proved in Lean** (no external certificate). -/
theorem critQS_field :
    CritQS ({1 / 7} : Set ℝ) Data_single.centerS (chartPmax (3 / 5)) (chartR (1 / 100)) :=
  critQS_point_of_atoms Data_single.rowsS form (by norm_num)
    (fun _ hρ => by rw [mem_singleton_iff.1 hρ]; norm_num) _ (vacPointS (1 / 7)) fun q hq0 hq1 =>
      (reify q).1 (checkG_sound 64 G T box0 chk [q]
        (List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num [box0])
          (by norm_num [box0]) hq0 hq1) List.Forall₂.nil))

end RevealingRR.CertCheck.SingleTubeSCrit
