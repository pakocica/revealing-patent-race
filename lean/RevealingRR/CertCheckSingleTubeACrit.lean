import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeMain
import RevealingRR.CertCheckSinglePoint

set_option linter.style.longLine false

/-!
# Tube A of `Tube.Data_single.Certificate`: field `critQA`, by the kernel

`CritQA ({1 / 7} : Set ℝ) Data_single.centerA (chartPmax (1 / 2)) (chartR (1 / 100))`
(`ρ = 1/7` (`s = 7/8`, `v = 0`)), by `TubeCert.critQA_point_of_atoms` (`CertCheckSinglePoint.lean`; centre with `v = 0`, vacuity `vacIcc (1/7) (1/7)`):
a ball `Goal` on `(q, g) ∈ [0, 1] × [0, 3]`, 119 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.SingleTubeACrit

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.mul (.nat 2) (.var 0)) (.sub (.add .one (.var 0)) (.pow (.var 0) 2)))
  (.lett (.sub .one (.pow (.var 1) 4))
  (.or (.pos (.sub (.pow (.var 3) 2) (.add (.pow (.var 0) 2) (.pow (.var 1) 2))))
  (.or (.pos (.sub (.add (.pow (.var 0) 2) (.pow (.var 1) 2)) (.pow (.var 3) 2)))
  (.lett (.add (.div (.pow (.sub .one (.pow (.var 2) 2)) 2) (.mul (.nat 2) (.sub (.add .one (.var 2)) (.pow (.var 2) 2)))) (.div (.mul (.var 2) (.var 1)) (.add (.var 0) (.var 3))))
  (.or (.or (.pos (.sub (.var 0) (.mul (.add .one (.div .one (.nat 7))) (.var 3))))
  (.pos (.sub (.mul (.add .one (.div .one (.nat 7))) (.var 3)) (.var 0))))
  (.lett (.sub .one (.div (.var 2) (.add (.var 1) (.var 4))))
  (.lett (.div (.sub .one (.pow (.var 4) 2)) (.sub (.add .one (.var 4)) (.pow (.var 4) 2)))
  (.lett (.sub (.div (.mul (.nat 2) (.var 2)) (.div .one (.nat 2))) .one)
  (.and (.pos (.sub (.div .one (.nat 2)) (.var 3)))
  (.pos (.sub (.mul (.pow (.div .one (.nat 100)) 2) (.pow (.div (.var 6) (.var 3)) 2)) (.add (.add (.pow (.sub (.var 2) (.hz (Data_single.rowsA 0) (.var 0) .zero)) 2) (.pow (.sub (.var 1) (.hz (Data_single.rowsA 1) (.var 0) .zero)) 2)) (.pow (.sub (.mul (.var 6) (.var 1)) (.hz (Data_single.rowsA 2) (.var 0) .zero)) 2))))))))))))))

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨27670116110564327424, 0, 27670116110564327425, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)))) .leaf) (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)))) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 1 .leaf (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)))))) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 .leaf (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 .leaf .leaf))))))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 1 / 7) * q ∨ 0 < (1 + 1 / 7) * q - P1q q g) ∨
        CritAtomsPointA Data_single.rowsA (1 / 2) (1 / 100) q g) := Iff.rfl

/-- The centre in point-chart form (`v = 0`). -/
theorem form : ChartForm0 Data_single.centerA Data_single.rowsA (1 / 2) :=
  fun _ _ _ => rfl

/-- **`Tube.Data_single.Certificate.critQA`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA ({1 / 7} : Set ℝ) Data_single.centerA (chartPmax (1 / 2)) (chartR (1 / 100)) := by
  refine critQA_point_of_atoms Data_single.rowsA form
    (fun _ hρ => by rw [mem_singleton_iff.1 hρ]; norm_num) _
    (vacIcc (1 / 7) (1 / 7) (singleton_subset_iff.2 ⟨le_rfl, le_rfl⟩))
    fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.SingleTubeACrit
