import RevealingRR.CertCheckTubeT6SloCritPart0

set_option linter.style.longLine false

/-!
# T6S_lo: field `critQST6S_lo` of `N7bT.Data_orbit.Certificate`, by the kernel

`CritQS (Icc 853 / 5000 43 / 50) (centerChart rowsT6S_lo (3/5) (50 / 93) (5000 / 5853))
(chartPmax (3/5)) (chartR (1/10000))`, by `TubeCert.critQS_chart_of_atoms` (centre in chart
form by `centerChart_form`, vacuity `vacIccS`): a ball `Goal` on
`q ∈ [0, 1]`, 11956 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_loCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 T0 (.node 0 (.node 0 T1 (.node 0 (.node 0 (.node 0 (.node 0 T2 T3) (.node 0 T4 T5)) (.node 0 (.node 0 T6 T7) (.node 0 T8 T9))) (.node 0 (.node 0 (.node 0 T10 T11) (.node 0 T12 T13)) (.node 0 (.node 0 T14 T15) (.node 0 T16 T17))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T18 T19) (.node 0 T20 T21)) (.node 0 (.node 0 T22 T23) (.node 0 T24 T25))) (.node 0 (.node 0 (.node 0 T26 T27) (.node 0 T28 T29)) (.node 0 (.node 0 T30 T31) (.node 0 T32 T33)))) (.node 0 (.node 0 (.node 0 (.node 0 T34 T35) (.node 0 T36 T37)) (.node 0 (.node 0 T38 T39) (.node 0 T40 T41))) (.node 0 (.node 0 (.node 0 T42 T43) (.node 0 T44 T45)) (.node 0 (.node 0 T46 T47) T48)))))) T49)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node c0 (checkG_node (checkG_node c1 (checkG_node (checkG_node (checkG_node (checkG_node c2 c3) (checkG_node c4 c5)) (checkG_node (checkG_node c6 c7) (checkG_node c8 c9))) (checkG_node (checkG_node (checkG_node c10 c11) (checkG_node c12 c13)) (checkG_node (checkG_node c14 c15) (checkG_node c16 c17))))) (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c18 c19) (checkG_node c20 c21)) (checkG_node (checkG_node c22 c23) (checkG_node c24 c25))) (checkG_node (checkG_node (checkG_node c26 c27) (checkG_node c28 c29)) (checkG_node (checkG_node c30 c31) (checkG_node c32 c33)))) (checkG_node (checkG_node (checkG_node (checkG_node c34 c35) (checkG_node c36 c37)) (checkG_node (checkG_node c38 c39) (checkG_node c40 c41))) (checkG_node (checkG_node (checkG_node c42 c43) (checkG_node c44 c45)) (checkG_node (checkG_node c46 c47) c48)))))) c49)

theorem reify (q : ℝ) :
    G.holds [q] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - Data_orbit.ρbT6S_lo * Nq q ∨
          0 < Data_orbit.ρaT6S_lo * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        CritAtomsChartS Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo Data_orbit.RzT6S_lo q) := Iff.rfl

/-- **`N7bT.Data_orbit.Certificate.critQST6S_lo`, proved in Lean** (no external certificate). -/
theorem crit_field :
    CritQS (Icc Data_orbit.ρaT6S_lo Data_orbit.ρbT6S_lo) (centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo) (chartPmax Data_orbit.qmaxT6S_lo) (chartR Data_orbit.RzT6S_lo) := by
  refine critQS_chart_of_atoms Data_orbit.rowsT6S_lo
    (centerChart_form Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo)
    (by norm_num [Data_orbit.qmaxT6S_lo]) (fun ρ hρ => by have : (853 / 5000 : ℝ) ≤ ρ := hρ.1; linarith) _ (vacIccS Data_orbit.ρaT6S_lo Data_orbit.ρbT6S_lo subset_rfl)
    fun q hq0 hq1 => ?_
  have henv : EnvMem 64 [q] box0 := by
    simp only [box0]
    exact List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1)
      List.Forall₂.nil
  exact (reify q).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT6S_loCrit
