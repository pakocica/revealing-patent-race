import RevealingRR.CertCheckTubeExACritPart0

set_option linter.style.longLine false

/-!
# ExA, field `critQA` of `Tube.Data_exclusive.Certificate`, by the kernel

The critical point of the unbounded chart tube ExA (`J = Ioi (0 : ℝ)`) in the `z`-form
(`TubeCert.critQA_z`): the centre is `e₀ + s Q(u, v)`, `Q` the exact quotient of `Z_e − e₀` by
`s = 1/2(1 + v)` (`chkQᵢ`: `FamChart.polyIdChk` by the kernel); the critical point is `e₀ + s A z*` with `z*`
regular, so the ball `Goal` (on `q ∈ [0, 1]`, g ∈ [0, 3]) is regular at `q = 0` (`ρ = ∞`);
647 leaves in 4 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeExACrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

theorem chkQ0 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q0 = true := by
  decide +kernel

theorem chkQ1 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q1 = true := by
  decide +kernel

theorem chkQ2 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q2 = true := by
  decide +kernel

def T : Tree :=
  (.node 0 (.node 0 T0 (.node 1 T1 T2)) T3)

theorem chk : checkG 64 G T box0 = true :=
  (checkG_node (checkG_node c0 (checkG_node c1 c2)) c3)

theorem reify (q g : ℝ) :
    G.holds [q, g] ↔
      (0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨
        0 < -rhoOver q g ∨
        (0 < (53 / 100) - P1q q g ∧
          0 < (1 / 100) ^ 2 - ((zA0 q g + ev2 Q0 (2 * P1q q g / (53 / 100) - 1) ((2 * (q / P1q q g) - (0) - (1)) / ((1) - (0)))) ^ 2 +
            (zA1 q g + ev2 Q1 (2 * P1q q g / (53 / 100) - 1) ((2 * (q / P1q q g) - (0) - (1)) / ((1) - (0)))) ^ 2 +
            (zA2 q g - ev2 Q2 (2 * P1q q g / (53 / 100) - 1) ((2 * (q / P1q q g) - (0) - (1)) / ((1) - (0)))) ^ 2))) := Iff.rfl

/-- **`Tube.Data_exclusive.Certificate.critQA`, proved in Lean** (no external certificate). -/
theorem critQA_field :
    CritQA (Ioi (0 : ℝ)) (Data_exclusive.centerA) (chartPmax (53 / 100)) (chartR (1 / 100)) := by
  have hJ : ∀ ρ ∈ Ioi (0 : ℝ), 0 ≤ ρ := (fun _ hρ => (mem_Ioi.1 hρ).le)
  refine critQA_z hJ _ _ _ (vacIci0 fun _ h => le_of_lt (mem_Ioi.1 h))
    (chartZA_of_polyId Data_exclusive.rowsA (designA_form Data_exclusive.rowsA (53 / 100) (0) (1)) hJ (fun s => by push_cast; ring) ![Q0, Q1, Q2]
      chkQ0 chkQ1 chkQ2)
    (pmA_chart hJ) fun q g hq0 hq1 hg0 hg3 => ?_
  have henv : EnvMem 64 [q, g] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1
    · exact mem_of_bounds (lo := 0) (hi := 3) (by norm_num) (by norm_num) hg0 hg3
  exact (reify q g).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeExACrit
