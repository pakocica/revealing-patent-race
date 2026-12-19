import RevealingRR.CertCheckTubeAICritPart0

set_option linter.style.longLine false

/-!
# AI, field `RootBox.Data_rootbox.Certificate.AI_tube_crit`, by the kernel

The critical-point field of the C¹ tube AI (`cAI`, `J = Icc (1706 / 10000 : ℝ) (1707 / 10000)`) by `TubeCert.critQAEnu_of_atoms`
(`CertCheckTubeC1.lean`): the stable eigenvalue as `ν = −w/(1 − w)`, `w ∈ [0, 1]`, the equation
`ν = λ(S(ν))` as the polynomial `PAw` in `w`; a ball `Goal` on the compact box
`(q, g, w) ∈ [0, 1] × [0, 3] × [0, 1]`, 3644 leaves in 53 chunk theorems
(CertCheckTubeAICritPart0). Generated file.
-/

namespace RevealingRR.CertCheck.TubeAICrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 2 (.node 0 T0 (.node 1 (.node 2 T1 (.node 0 T2 (.node 1 T3 (.node 2 (.node 0 (.node 1 T4 (.node 2 (.node 0 (.node 1 T5 (.node 2 T6 (.node 0 (.node 1 (.node 2 T7 (.node 0 T8 (.node 1 T9 (.node 2 T10 (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 T11 (.node 0 T12 (.node 1 (.node 2 (.node 0 (.node 1 T13 (.node 2 T14 (.node 0 T15 (.node 2 T16 T17)))) T18) (.node 0 (.node 1 T19 (.node 2 (.node 0 T20 (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 T21 (.node 0 T22 (.node 2 (.node 1 T23 (.node 0 (.node 2 (.node 1 T24 (.node 0 T25 (.node 2 T26 T27))) T28) T29)) T30))) T31) T32) T33) T34)) T35)) T36)) T37))) T38) T39) T40) T41) T42))))) T43) T44))) T45) T46)) T47) T48)))) T49)) T50) (.node 2 T51 T52))

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node c0 (checkG_node (checkG_node c1 (checkG_node c2 (checkG_node c3 (checkG_node (checkG_node (checkG_node c4 (checkG_node (checkG_node (checkG_node c5 (checkG_node c6 (checkG_node (checkG_node (checkG_node c7 (checkG_node c8 (checkG_node c9 (checkG_node c10 (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c11 (checkG_node c12 (checkG_node (checkG_node (checkG_node (checkG_node c13 (checkG_node c14 (checkG_node c15 (checkG_node c16 c17)))) c18) (checkG_node (checkG_node c19 (checkG_node (checkG_node c20 (checkG_node (checkG_node (checkG_node (checkG_node (checkG_node c21 (checkG_node c22 (checkG_node (checkG_node c23 (checkG_node (checkG_node (checkG_node c24 (checkG_node c25 (checkG_node c26 c27))) c28) c29)) c30))) c31) c32) c33) c34)) c35)) c36)) c37))) c38) c39) c40) c41) c42))))) c43) c44))) c45) c46)) c47) c48)))) c49)) c50) (checkG_node c51 c52))

theorem reify (q g w : ℝ) :
    G.holds [q, g, w] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 1707 / 10000) * q ∨ 0 < (1 + 853 / 5000) * q - P1q q g) ∨
        0 < PAw q (aOf q g) (Kq q - aOf q g) w ∨ 0 < -PAw q (aOf q g) (Kq q - aOf q g) w ∨
        CritAtomsAE (cAI) pmaxAI RAI q g (-w / (1 - w))) := Iff.rfl

/-- **`RootBox.Data_rootbox.Certificate.AI_tube_crit`, proved in Lean** (no external certificate). -/
theorem critQAEnu_field : CritQAEnu (Icc (1706 / 10000 : ℝ) (1707 / 10000)) (cAI) (fun _ => pmaxAI) (fun _ => RAI) := by
  refine critQAEnu_of_atoms _ (vacIcc (853 / 5000) (1707 / 10000) fun x hx =>
      ⟨le_trans (by norm_num) (mem_Icc.1 hx).1,
        le_trans (mem_Icc.1 hx).2 (by norm_num)⟩)
    fun q g w hq0 hq1 hg0 hg3 hw0 hw1 => ?_
  have henv : EnvMem 64 [q, g, w] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hw0 hw1
  exact (reify q g w).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeAICrit
