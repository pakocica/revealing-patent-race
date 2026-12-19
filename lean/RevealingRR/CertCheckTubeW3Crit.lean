import RevealingRR.CertCheckTubeW3CritPart0

set_option linter.style.longLine false

/-!
# W3, field `critQAW3` of `N7bT.Data_srcnc.Certificate`, by the kernel

`CritQA (Icc (91 / 100) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19/20) (fun _ => RW3)`, reduced by
`TubeCert.critQA_of_atoms` to `(q, g) ∈ [0, 1] × [0, 3]` (`g = √(Dn² + N²)`, `a = 1 − N/(Dn + g)`): a ball
`Goal` (the `g`-equation atoms, the vacuity atoms `TubeCert.vacIcc` of `J`, the conclusion
`TubeCert.CritAtomsA`), 825 leaves in 8 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeW3Crit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 T0 (.node 1 T1 (.node 0 T2 (.node 1 T3 T4)))) T5) T6) T7)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node (checkG_node c0 (checkG_node c1 (checkG_node c2 (checkG_node c3 c4)))) c5) c6) c7)

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 2) * q ∨ 0 < (1 + 91 / 100) * q - P1q q g) ∨
        CritAtomsA (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (19 / 20) RW3 q g) := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.critQAW3`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Icc (91 / 100 : ℝ) (2)) (centerPlain rowsW3 (19 / 20) (91 / 100) (2)) (fun _ => 19 / 20)
      (fun _ => RW3) := by
  refine critQA_of_atoms _ (vacIcc (91 / 100) (2) subset_rfl) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeW3Crit
