import RevealingRR.CertCheckTubeThAwCritPart0

set_option linter.style.longLine false

/-!
# Threshold tube Aw: field `critQA` of `Tube.Data_thresholds.Certificate`, by the kernel

`CritQA (Icc (1/10) (19/100)) centerAw (chartPmax (1/2)) (chartR (1/100))` (`TubeDataThresholds.lean`,
chart `s ∈ [100/119, 10/11]`), by `TubeCert.critQA_chart_of_atoms` (centre in chart form by
`designA_form`, vacuity `vacIcc`): a ball `Goal` on `(q, g) ∈ [0, 1] × [0, 3]`, 242 leaves.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeThAwCrit

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 19 / 100) * q ∨ 0 < (1 + 1 / 10) * q - P1q q g) ∨
        CritAtomsChartA Data_thresholds.rowsAw (1 / 2) (100 / 119) (10 / 11) (1 / 100) q g) := Iff.rfl

/-- **`Data_thresholds.Certificate.critQA`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Icc (1 / 10) (19 / 100)) Data_thresholds.centerAw (chartPmax (1 / 2)) (chartR (1 / 100)) := by
  refine critQA_chart_of_atoms Data_thresholds.rowsAw
    (designA_form Data_thresholds.rowsAw (1 / 2) (100 / 119) (10 / 11))
    (fun ρ hρ => by linarith [hρ.1]) _ (vacIcc (1 / 10) (19 / 100) subset_rfl)
    fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeThAwCrit
