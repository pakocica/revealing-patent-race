import RevealingRR.CertCheckTubeT6AhiCritPart0

set_option linter.style.longLine false

/-!
# T6A_hi: field `critQAT6A_hi` of `N7bT.Data_orbit.Certificate`, by the kernel

`CritQA (Icc 23 / 25 36 / 25) (centerChart rowsT6A_hi (3/5) (25 / 61) (25 / 48))
(chartPmax (3/5)) (chartR (1/10000))`, by `TubeCert.critQA_chart_of_atoms` (centre in chart
form by `centerChart_form`, vacuity `vacIcc`): a ball `Goal` on
`(q, g) ∈ [0, 1] × [0, 3]`, 10465 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6A_hiCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 T0 (.node 1 T1 (.node 0 (.node 1 (.node 0 T2 (.node 1 T3 (.node 0 T4 (.node 1 T5 (.node 0 T6 (.node 1 T7 (.node 0 (.node 1 (.node 0 T8 (.node 1 (.node 0 T9 T10) T11)) T12) (.node 1 (.node 0 (.node 1 (.node 0 T13 T14) T15) (.node 1 (.node 0 T16 T17) T18)) T19)))))))) T20) (.node 1 (.node 0 (.node 1 T21 (.node 0 (.node 1 T22 (.node 0 (.node 1 T23 (.node 0 (.node 1 (.node 0 (.node 1 T24 T25) (.node 1 T26 (.node 0 T27 T28))) T29) (.node 1 (.node 0 (.node 1 T30 (.node 0 T31 T32)) (.node 1 T33 (.node 0 T34 T35))) T36))) (.node 1 T37 (.node 0 (.node 1 (.node 0 (.node 1 T38 (.node 0 T39 T40)) (.node 1 T41 (.node 0 T42 T43))) T44) (.node 1 T45 (.node 0 T46 (.node 1 (.node 0 T47 T48) T49))))))) (.node 1 T50 (.node 0 (.node 1 T51 (.node 0 (.node 1 T52 (.node 0 (.node 1 (.node 0 T53 T54) T55) (.node 1 (.node 0 T56 T57) T58))) (.node 1 T59 (.node 0 (.node 1 (.node 0 T60 T61) T62) (.node 1 (.node 0 T63 T64) T65))))) (.node 1 T66 (.node 0 (.node 1 T67 (.node 0 (.node 1 T68 T69) (.node 1 T70 (.node 0 T71 T72)))) (.node 1 T73 (.node 0 (.node 1 T74 (.node 0 T75 T76)) (.node 1 T77 (.node 0 T78 T79)))))))))) (.node 1 T80 (.node 0 (.node 1 T81 (.node 0 (.node 1 T82 (.node 0 (.node 1 T83 (.node 0 (.node 1 T84 (.node 0 T85 T86)) T87)) T88)) T89)) T90))) (.node 0 T91 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 T92 (.node 1 (.node 0 (.node 1 (.node 0 T93 T94) T95) T96) T97)) T98) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 T99 T100) T101) T102) T103) T104) T105)) T106) T107) T108)))))) T109) T110) T111)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node (checkG_node c0 (checkG_node c1 (checkG_node (checkG_node (checkG_node c2 (checkG_node c3 (checkG_node c4 (checkG_node c5 (checkG_node c6 (checkG_node c7 (checkG_node (checkG_node (checkG_node c8 (checkG_node (checkG_node c9 c10) c11)) c12) (checkG_node (checkG_node (checkG_node (checkG_node c13 c14) c15) (checkG_node (checkG_node c16 c17) c18)) c19)))))))) c20) (checkG_node (checkG_node (checkG_node c21 (checkG_node (checkG_node c22 (checkG_node (checkG_node c23 (checkG_node (checkG_node (checkG_node (checkG_node c24 c25) (checkG_node c26 (checkG_node c27 c28))) c29) (checkG_node (checkG_node (checkG_node c30 (checkG_node c31 c32)) (checkG_node c33 (checkG_node c34 c35))) c36))) (checkG_node c37 (checkG_node (checkG_node (checkG_node (checkG_node c38 (checkG_node c39 c40)) (checkG_node c41 (checkG_node c42 c43))) c44) (checkG_node c45 (checkG_node c46 (checkG_node (checkG_node c47 c48) c49))))))) (checkG_node c50 (checkG_node (checkG_node c51 (checkG_node (checkG_node c52 (checkG_node (checkG_node (checkG_node c53 c54) c55) (checkG_node (checkG_node c56 c57) c58))) (checkG_node c59 (checkG_node (checkG_node (checkG_node c60 c61) c62) (checkG_node (checkG_node c63 c64) c65))))) (checkG_node c66 (checkG_node (checkG_node c67 (checkG_node (checkG_node c68 c69) (checkG_node c70 (checkG_node c71 c72)))) (checkG_node c73 (checkG_node (checkG_node c74 (checkG_node c75 c76)) (checkG_node c77 (checkG_node c78 c79)))))))))) (checkG_node c80 (checkG_node (checkG_node c81 (checkG_node (checkG_node c82 (checkG_node (checkG_node c83 (checkG_node (checkG_node c84 (checkG_node c85 c86)) c87)) c88)) c89)) c90))) (checkG_node c91 (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c92 (checkG_node (checkG_node (checkG_node (checkG_node c93 c94) c95) c96) c97)) c98) (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c99 c100) c101) c102) c103) c104) c105)) c106) c107) c108)))))) c109) c110) c111)

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + Data_orbit.ρbT6A_hi) * q ∨ 0 < (1 + Data_orbit.ρaT6A_hi) * q - P1q q g) ∨
        CritAtomsChartA Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi Data_orbit.RzT6A_hi q g) := Iff.rfl

/-- **`N7bT.Data_orbit.Certificate.critQAT6A_hi`, proved in Lean** (no external certificate). -/
theorem crit_field :
    CritQA (Icc Data_orbit.ρaT6A_hi Data_orbit.ρbT6A_hi) (centerChart Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi) (chartPmax Data_orbit.qmaxT6A_hi) (chartR Data_orbit.RzT6A_hi) := by
  refine critQA_chart_of_atoms Data_orbit.rowsT6A_hi
    (centerChart_form Data_orbit.rowsT6A_hi Data_orbit.qmaxT6A_hi Data_orbit.saT6A_hi Data_orbit.sbT6A_hi)
    (fun ρ hρ => by have : (23 / 25 : ℝ) ≤ ρ := hρ.1; linarith) _ (vacIcc Data_orbit.ρaT6A_hi Data_orbit.ρbT6A_hi subset_rfl)
    fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT6A_hiCrit
