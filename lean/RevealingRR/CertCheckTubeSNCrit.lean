import RevealingRR.CertCheckTubeSNCritPart0

set_option linter.style.longLine false

/-!
# SN, field `RootBox.Data_rootbox.Certificate.SN_tube_crit`, by the kernel

The critical-point field of the C¹ tube SN (`cSN`, `J = Icc (1113 / 10000 : ℝ) (1114 / 10000)`) by `TubeCert.critQSEnu_of_atoms`
(`CertCheckTubeC1.lean`): the stable eigenvalue as `ν = −w/(1 − w)`, `w ∈ [0, 1]`, the equation
`ν = λ(S(ν))` as the polynomial `PSw` in `w`; a ball `Goal` on the compact box
`(q, w) ∈ [0, 1]²`, 379 leaves in 1 chunk theorems
(CertCheckTubeSNCritPart0). Generated file.
-/

namespace RevealingRR.CertCheck.TubeSNCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q w : ℝ) :
    G.holds [q, w] ↔
      ((0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - 557 / 5000 * Nq q ∨
          0 < 1113 / 10000 * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2)) ∨
        0 < PSw q w ∨ 0 < -PSw q w ∨ CritAtomsSE (cSN) pmaxSN RSN q (-w / (1 - w))) := Iff.rfl

/-- **`RootBox.Data_rootbox.Certificate.SN_tube_crit`, proved in Lean** (no external certificate). -/
theorem critQSEnu_field : CritQSEnu (Icc (1113 / 10000 : ℝ) (1114 / 10000)) (cSN) (fun _ => pmaxSN) (fun _ => RSN) := by
  refine critQSEnu_of_atoms _ (vacIccS (1113 / 10000) (557 / 5000) fun x hx =>
      ⟨le_trans (by norm_num) (mem_Icc.1 hx).1,
        le_trans (mem_Icc.1 hx).2 (by norm_num)⟩)
    fun q w hq0 hq1 hw0 hw1 => ?_
  have henv : EnvMem 64 [q, w] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hw0 hw1
  exact (reify q w).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeSNCrit
