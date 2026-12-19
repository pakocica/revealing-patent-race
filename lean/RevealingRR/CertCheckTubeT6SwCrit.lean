import RevealingRR.CertCheckTubeT6SwCritPart0

set_option linter.style.longLine false

/-!
# T6S_w: field `critQST6S_w` of `N7bT.Data_stage2.Certificate`, by the kernel

`CritQS (Icc 171 / 200 37 / 40) (centerChart rowsT6S_w (3/5) (40 / 77) (200 / 371))
(chartPmax (3/5)) (chartR (1/10000))`, by `TubeCert.critQS_chart_of_atoms` (centre in chart
form by `centerChart_form`, vacuity `vacIccS`): a ball `Goal` on
`q ∈ [0, 1]`, 776 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_wCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 T0 (.node 0 (.node 0 (.node 0 T1 (.node 0 T2 (.node 0 (.node 0 T3 T4) T5))) T6) T7)) T8)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node c0 (checkG_node (checkG_node (checkG_node c1 (checkG_node c2 (checkG_node (checkG_node c3 c4) c5))) c6) c7)) c8)

theorem reify (q : ℝ) :
    G.holds [q] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - Data_stage2.ρbT6S_w * Nq q ∨
          0 < Data_stage2.ρaT6S_w * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        CritAtomsChartS Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w Data_stage2.RzT6S_w q) := Iff.rfl

/-- **`N7bT.Data_stage2.Certificate.critQST6S_w`, proved in Lean** (no external certificate). -/
theorem crit_field :
    CritQS (Icc Data_stage2.ρaT6S_w Data_stage2.ρbT6S_w) (centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w) (chartPmax Data_stage2.qmaxT6S_w) (chartR Data_stage2.RzT6S_w) := by
  refine critQS_chart_of_atoms Data_stage2.rowsT6S_w
    (centerChart_form Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w)
    (by norm_num [Data_stage2.qmaxT6S_w]) (fun ρ hρ => by have : (171 / 200 : ℝ) ≤ ρ := hρ.1; linarith) _ (vacIccS Data_stage2.ρaT6S_w Data_stage2.ρbT6S_w subset_rfl)
    fun q hq0 hq1 => ?_
  have henv : EnvMem 64 [q] box0 := by
    simp only [box0]
    exact List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1)
      List.Forall₂.nil
  exact (reify q).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT6S_wCrit
