import RevealingRR.CertCheckTubeT5CritPart0
import RevealingRR.CertCheckTubeT5CritPart1
import RevealingRR.CertCheckTubeT5CritPart2

set_option linter.style.longLine false

/-!
# T5, field `critQAT5` of `F234.Data`, proved by the kernel

`CritQA (Ioc 0 (1707/10000)) (centerT5 rowsT5) (fun _ => 19/20) (fun _ => R)`, reduced by
`TubeCert.critQA_of_atoms` to the variables `(q, g) ∈ [0, 1] × [0, 3]` (`g = √(Dn² + N²)`,
`a = 1 − N/(Dn + g)`): a ball `Goal` (the `g`-equation atoms, the vacuity atoms `TubeCert.vacIoc` of
`J`, the conclusion `TubeCert.CritAtomsA`), 2005 leaves in 17 chunk theorems (≤ 400 leaves,
modules CertCheckTubeT5CritPart0, CertCheckTubeT5CritPart1, CertCheckTubeT5CritPart2). Generated file.
-/

namespace RevealingRR.CertCheck.TubeT5Crit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 0 T0 (.node 1 (.node 0 T1 (.node 1 T2 (.node 0 (.node 1 T3 (.node 0 (.node 1 T4 (.node 0 T5 T6)) (.node 1 T7 (.node 0 T8 T9)))) (.node 1 T10 (.node 0 (.node 1 T11 (.node 0 T12 T13)) T14))))) T15)) T16)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node c0 (checkG_node (checkG_node c1 (checkG_node c2 (checkG_node (checkG_node c3 (checkG_node (checkG_node c4 (checkG_node c5 c6)) (checkG_node c7 (checkG_node c8 c9)))) (checkG_node c10 (checkG_node (checkG_node c11 (checkG_node c12 c13)) c14))))) c15)) c16)

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 1707 / 10000) * q ∨ 0 < -rhoOver q g) ∨
        CritAtomsA (centerT5 Data_F234.rowsT5) (19 / 20) Data_F234.RT5 q g) := Iff.rfl

/-- **`F234.Data.critQAT5`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => 19 / 20)
      (fun _ => Data_F234.RT5) := by
  refine critQA_of_atoms _ (vacIoc (1707 / 10000)) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT5Crit
