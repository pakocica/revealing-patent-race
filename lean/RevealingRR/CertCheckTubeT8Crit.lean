import RevealingRR.CertCheckTubeT8CritPart0

set_option linter.style.longLine false

/-!
# T8, field `critQAT8` of `N7bT.Data_srcnc.Certificate`, by the kernel

The critical point of the unbounded chart tube T8 (`J = Ici (10 : ℝ)`) in the `z`-form
(`TubeCert.critQA_z`): the centre is `e₀ + s Q(u, v)`, `Q` the exact quotient of `Z_e − e₀` by
`s = 1/22(1 + v)` (`chkQᵢ`: `FamChart.polyIdChk` by the kernel); the critical point is `e₀ + s A z*` with `z*`
regular, so the ball `Goal` (on `q ∈ [0, 1]`, g ∈ [0, 3]) is regular at `q = 0` (`ρ = ∞`);
48 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT8Crit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

theorem chkQ0 : polyIdChk (.sub (.hz (rowsT8 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 22) (1 / 22)) 1 Q0 = true := by
  decide +kernel

theorem chkQ1 : polyIdChk (.sub (.hz (rowsT8 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 22) (1 / 22)) 1 Q1 = true := by
  decide +kernel

theorem chkQ2 : polyIdChk (.sub (.hz (rowsT8 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
    (Dpoly (1 / 22) (1 / 22)) 1 Q2 = true := by
  decide +kernel

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        0 < (1 + 10) * q - P1q q g ∨
        (0 < 19 / 20 - q ∧
          0 < RzT8 ^ 2 - ((zA0 q g + ev2 Q0 (q * (2 / (19 / 20)) + -1) (2 * (q / P1q q g) / (1 / 11) - 1)) ^ 2 +
            (zA1 q g + ev2 Q1 (q * (2 / (19 / 20)) + -1) (2 * (q / P1q q g) / (1 / 11) - 1)) ^ 2 +
            (zA2 q g - ev2 Q2 (q * (2 / (19 / 20)) + -1) (2 * (q / P1q q g) / (1 / 11) - 1)) ^ 2))) := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.critQAT8`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Ici (10 : ℝ)) (centerFixedP rowsT8 (1 / 11)) (fun _ => 19 / 20) (chartR RzT8) := by
  have hJ : ∀ ρ ∈ Ici (10 : ℝ), 0 ≤ ρ := (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
  refine critQA_z hJ _ _ _ (vacIci (10) subset_rfl)
    (fixedPZA_of_polyId rowsT8 (sB := (1 / 11)) hJ (fun s => by push_cast; ring) ![Q0, Q1, Q2]
      chkQ0 chkQ1 chkQ2)
    (pmA_const (19 / 20)) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT8Crit
