import RevealingRR.CertCheckTubeW5CritPart0

set_option linter.style.longLine false

/-!
# W5, field `critQAW5` of `N7bT.Data_srcnc.Certificate`, by the kernel

`CritQA (Icc (9 / 2) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19/20) (fun _ => RW5)`, reduced by
`TubeCert.critQA_of_atoms` to `(q, g) ∈ [0, 1] × [0, 3]` (`g = √(Dn² + N²)`, `a = 1 − N/(Dn + g)`): a ball
`Goal` (the `g`-equation atoms, the vacuity atoms `TubeCert.vacIcc` of `J`, the conclusion
`TubeCert.CritAtomsA`), 282 leaves in 1 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeW5Crit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        (0 < P1q q g - (1 + 10) * q ∨ 0 < (1 + 9 / 2) * q - P1q q g) ∨
        CritAtomsA (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (19 / 20) RW5 q g) := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.critQAW5`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Icc (9 / 2 : ℝ) (10)) (centerPlain rowsW5 (19 / 20) (9 / 2) (10)) (fun _ => 19 / 20)
      (fun _ => RW5) := by
  refine critQA_of_atoms _ (vacIcc (9 / 2) (10) subset_rfl) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeW5Crit
