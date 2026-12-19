import RevealingRR.CertCheckTubeW4CritPart0

set_option linter.style.longLine false

/-!
# W4, field `critQAW4` of `N7bT.Data_srcnc.Certificate`, by the kernel

`CritQA (Icc (2) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19/20) (fun _ => RW4)`, reduced by
`TubeCert.critQA_of_atoms` to `(q, g) ∈ [0, 1] × [0, 3]` (`g = √(Dn² + N²)`, `a = 1 − N/(Dn + g)`): a ball
`Goal` (the `g`-equation atoms, the vacuity atoms `TubeCert.vacIcc` of `J`, the conclusion
`TubeCert.CritAtomsA`), 626 leaves in 5 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeW4Crit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 T0 T1) T2) T3) T4)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node (checkG_node (checkG_node c0 c1) c2) c3) c4)

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 9 / 2) * q ∨ 0 < (1 + 2) * q - P1q q g) ∨
        CritAtomsA (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (19 / 20) RW4 q g) := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.critQAW4`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Icc (2 : ℝ) (9 / 2)) (centerPlain rowsW4 (19 / 20) (2) (9 / 2)) (fun _ => 19 / 20)
      (fun _ => RW4) := by
  refine critQA_of_atoms _ (vacIcc (2) (9 / 2) subset_rfl) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeW4Crit
