import RevealingRR.CertCheckTubeTECritPart0

set_option linter.style.longLine false

/-!
# TE, field `N7bT.Data_stage2.Certificate.critQAEnuTE`, by the kernel

The critical-point field of the C¹ tube TE (`centerTE`, `J = JTE`) by `TubeCert.critQAEnu_of_atoms`
(`CertCheckTubeC1.lean`): the stable eigenvalue as `ν = −w/(1 − w)`, `w ∈ [0, 1]`, the equation
`ν = λ(S(ν))` as the polynomial `PAw` in `w`; a ball `Goal` on the compact box
`(q, g, w) ∈ [0, 1] × [0, 3] × [0, 1]`, 2689 leaves in 28 chunk theorems
(CertCheckTubeTECritPart0). Generated file.
-/

namespace RevealingRR.CertCheck.TubeTECrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_stage2
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 2 (.node 0 (.node 1 (.node 2 T0 (.node 0 T1 (.node 1 T2 (.node 2 T3 (.node 0 T4 (.node 1 T5 (.node 2 (.node 0 T6 (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 T7 (.node 1 (.node 2 (.node 0 T8 T9) (.node 0 T10 T11)) T12)) T13) T14) (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 T15 T16) T17) T18) T19) T20)) T21) T22)) T23))))))) T24) T25) T26) T27)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c0 (checkG_node c1 (checkG_node c2 (checkG_node c3 (checkG_node c4 (checkG_node c5 (checkG_node (checkG_node c6 (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c7 (checkG_node (checkG_node (checkG_node c8 c9) (checkG_node c10 c11)) c12)) c13) c14) (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c15 c16) c17) c18) c19) c20)) c21) c22)) c23))))))) c24) c25) c26) c27)

theorem reify (q g w : ℝ) :
    G.holds [q, g, w] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 37 / 40) * q ∨ 0 < (1 + 171 / 200) * q - P1q q g) ∨
        0 < PAw q (aOf q g) (Kq q - aOf q g) w ∨ 0 < -PAw q (aOf q g) (Kq q - aOf q g) w ∨
        CritAtomsAE (centerTE) pmaxTE RTE q g (-w / (1 - w))) := Iff.rfl

/-- **`N7bT.Data_stage2.Certificate.critQAEnuTE`, proved in Lean** (no external certificate). -/
theorem critQAEnu_field : CritQAEnu (JTE) (centerTE) pmaxFTE RFTE := by
  refine critQAEnu_of_atoms _ (vacIcc (171 / 200) (37 / 40) subset_rfl)
    fun q g w hq0 hq1 hg0 hg3 hw0 hw1 => ?_
  have henv : EnvMem 64 [q, g, w] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hw0 hw1
  exact (reify q g w).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeTECrit
