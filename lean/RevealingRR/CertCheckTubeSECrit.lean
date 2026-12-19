import RevealingRR.CertCheckTubeSECritPart0

set_option linter.style.longLine false

/-!
# SE, field `N7bT.Data_rhox.Certificate.critQSEnuSE`, by the kernel

The critical-point field of the C¹ tube SE (`centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)`, `J = Icc (7 / 5 : ℝ) (3 / 2)`) by `TubeCert.critQSEnu_of_atoms`
(`CertCheckTubeC1.lean`): the stable eigenvalue as `ν = −w/(1 − w)`, `w ∈ [0, 1]`, the equation
`ν = λ(S(ν))` as the polynomial `PSw` in `w`; a ball `Goal` on the compact box
`(q, w) ∈ [0, 1]²`, 431 leaves in 3 chunk theorems
(CertCheckTubeSECritPart0). Generated file.
-/

namespace RevealingRR.CertCheck.TubeSECrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  (.node 0 (.node 1 T0 T1) T2)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node c0 c1) c2)

theorem reify (q w : ℝ) :
    G.holds [q, w] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - 3 / 2 * Nq q ∨
          0 < 7 / 5 * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        0 < PSw q w ∨ 0 < -PSw q w ∨ CritAtomsSE (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)) (1 / 4) RSE q (-w / (1 - w))) := Iff.rfl

/-- **`N7bT.Data_rhox.Certificate.critQSEnuSE`, proved in Lean** (no external certificate). -/
theorem critQSEnu_field : CritQSEnu (Icc (7 / 5 : ℝ) (3 / 2)) (centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)) (fun _ => 1 / 4) (fun _ => RSE) := by
  refine critQSEnu_of_atoms _ (vacIccS (7 / 5) (3 / 2) subset_rfl)
    fun q w hq0 hq1 hw0 hw1 => ?_
  have henv : EnvMem 64 [q, w] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hw0 hw1
  exact (reify q w).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeSECrit
