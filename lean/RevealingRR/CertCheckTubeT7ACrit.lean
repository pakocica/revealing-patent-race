import RevealingRR.CertCheckTubeT7ACritPart0

set_option linter.style.longLine false

/-!
# T7A, field `critQAT7A` of `N7bT.Data_srcnc.Certificate`, by the kernel

The critical point of the unbounded chart tube T7A (`J = Ici (291 / 200 : ℝ)`) in the `z`-form
(`TubeCert.critQA_z`): the centre is `e₀ + s Q(u, v)`, `Q` the exact quotient of `Z_e − e₀` by
`s = 1/4(1 + v)` (`chkQᵢ`: `FamChart.polyIdChk` by the kernel); the critical point is `e₀ + s A z*` with `z*`
regular, so the ball `Goal` (on `q ∈ [0, 1]`, g ∈ [0, 3]) is regular at `q = 0` (`ρ = ∞`);
163 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT7ACrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

theorem chkQ0 : polyIdChk (.sub (.hz (rowsT7A 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 4) (1 / 4)) 1 Q0 = true := by
  decide +kernel

theorem chkQ1 : polyIdChk (.sub (.hz (rowsT7A 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 4) (1 / 4)) 1 Q1 = true := by
  decide +kernel

theorem chkQ2 : polyIdChk (.sub (.hz (rowsT7A 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
    (Dpoly (1 / 4) (1 / 4)) 1 Q2 = true := by
  decide +kernel

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        0 < (1 + 291 / 200) * q - P1q q g ∨
        (0 < (3 / 5) - P1q q g ∧
          0 < RzT7A ^ 2 - ((zA0 q g + ev2 Q0 (2 * P1q q g / (3 / 5) - 1) ((2 * (q / P1q q g) - (0) - (1 / 2)) / ((1 / 2) - (0)))) ^ 2 +
            (zA1 q g + ev2 Q1 (2 * P1q q g / (3 / 5) - 1) ((2 * (q / P1q q g) - (0) - (1 / 2)) / ((1 / 2) - (0)))) ^ 2 +
            (zA2 q g - ev2 Q2 (2 * P1q q g / (3 / 5) - 1) ((2 * (q / P1q q g) - (0) - (1 / 2)) / ((1 / 2) - (0)))) ^ 2))) := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.critQAT7A`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Ici (291 / 200 : ℝ)) (centerChart rowsT7A (3 / 5) (0) (1 / 2)) (chartPmax (3 / 5)) (chartR RzT7A) := by
  have hJ : ∀ ρ ∈ Ici (291 / 200 : ℝ), 0 ≤ ρ := (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
  refine critQA_z hJ _ _ _ (vacIci (291 / 200) subset_rfl)
    (chartZA_of_polyId rowsT7A (centerChart_form rowsT7A (3 / 5) (0) (1 / 2)) hJ (fun s => by push_cast; ring) ![Q0, Q1, Q2]
      chkQ0 chkQ1 chkQ2)
    (pmA_chart hJ) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT7ACrit
