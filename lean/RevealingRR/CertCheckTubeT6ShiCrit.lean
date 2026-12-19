import RevealingRR.CertCheckTubeT6ShiCritPart0

set_option linter.style.longLine false

/-!
# T6S_hi: field `critQST6S_hi` of `N7bT.Data_orbit.Certificate`, by the kernel

`CritQS (Icc 23 / 25 36 / 25) (centerChart rowsT6S_hi (3/5) (25 / 61) (25 / 48))
(chartPmax (3/5)) (chartR (1/10000))`, by `TubeCert.critQS_chart_of_atoms` (centre in chart
form by `centerChart_form`, vacuity `vacIccS`): a ball `Goal` on
`q ∈ [0, 1]`, 4352 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_hiCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 (.node 0 T0 (.node 0 T1 (.node 0 T2 (.node 0 T3 (.node 0 (.node 0 T4 T5) (.node 0 T6 T7)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15))) (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) T20)) T21) T22)) T23)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node c0 (checkG_node c1 (checkG_node c2 (checkG_node c3 (checkG_node (checkG_node c4 c5) (checkG_node c6 c7)))))) (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c8 c9) (checkG_node c10 c11)) (checkG_node (checkG_node c12 c13) (checkG_node c14 c15))) (checkG_node (checkG_node (checkG_node c16 c17) (checkG_node c18 c19)) c20)) c21) c22)) c23)

theorem reify (q : ℝ) :
    G.holds [q] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - Data_orbit.ρbT6S_hi * Nq q ∨
          0 < Data_orbit.ρaT6S_hi * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        CritAtomsChartS Data_orbit.rowsT6S_hi Data_orbit.qmaxT6S_hi Data_orbit.saT6S_hi Data_orbit.sbT6S_hi Data_orbit.RzT6S_hi q) := Iff.rfl

/-- **`N7bT.Data_orbit.Certificate.critQST6S_hi`, proved in Lean** (no external certificate). -/
theorem crit_field :
    CritQS (Icc Data_orbit.ρaT6S_hi Data_orbit.ρbT6S_hi) (centerChart Data_orbit.rowsT6S_hi Data_orbit.qmaxT6S_hi Data_orbit.saT6S_hi Data_orbit.sbT6S_hi) (chartPmax Data_orbit.qmaxT6S_hi) (chartR Data_orbit.RzT6S_hi) := by
  refine critQS_chart_of_atoms Data_orbit.rowsT6S_hi
    (centerChart_form Data_orbit.rowsT6S_hi Data_orbit.qmaxT6S_hi Data_orbit.saT6S_hi Data_orbit.sbT6S_hi)
    (by norm_num [Data_orbit.qmaxT6S_hi]) (fun ρ hρ => by have : (23 / 25 : ℝ) ≤ ρ := hρ.1; linarith) _ (vacIccS Data_orbit.ρaT6S_hi Data_orbit.ρbT6S_hi subset_rfl)
    fun q hq0 hq1 => ?_
  have henv : EnvMem 64 [q] box0 := by
    simp only [box0]
    exact List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1)
      List.Forall₂.nil
  exact (reify q).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT6S_hiCrit
