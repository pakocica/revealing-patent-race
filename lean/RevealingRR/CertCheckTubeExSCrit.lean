import RevealingRR.CertCheckTubeExSCritPart0

set_option linter.style.longLine false

/-!
# ExS, field `critQS` of `Tube.Data_exclusive.Certificate`, by the kernel

The critical point of the unbounded chart tube ExS (`J = Ici (1 / 7 : ℝ)`) in the `z`-form
(`TubeCert.critQS_z`): the centre is `e₀ + s Q(u, v)`, `Q` the exact quotient of `Z_e − e₀` by
`s = 7/16(1 + v)` (`chkQᵢ`: `FamChart.polyIdChk` by the kernel); the critical point is `e₀ + s A z*` with `z*`
regular, so the ball `Goal` (on `q ∈ [0, 1]`) is regular at `q = 0` (`ρ = ∞`);
207 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeExSCrit

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

theorem chkQ0 : polyIdChk (.sub (.hz (Data_exclusive.rowsS 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (7 / 16) (7 / 16)) 1 Q0 = true := by
  decide +kernel

theorem chkQ1 : polyIdChk (.sub (.hz (Data_exclusive.rowsS 1) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
    (Dpoly (7 / 16) (7 / 16)) 1 Q1 = true := by
  decide +kernel

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (q : ℝ) :
    G.holds [q] ↔
      (0 < 1 / 7 * Nq q - (1 - q ^ 2) * (1 - 3 * q ^ 2) ∨
        (0 < 2 * (3 / 5) * (1 + q - q ^ 2) - DSq q ∧
          0 < (1 / 100) ^ 2 - ((zS0 q + ev2 Q0 (DSq q / ((1 + q - q ^ 2) * (3 / 5)) - 1) ((2 * (Nq q / DSq q) - (0) - (7 / 8)) / ((7 / 8) - (0)))) ^ 2 +
            (zS1 q - ev2 Q1 (DSq q / ((1 + q - q ^ 2) * (3 / 5)) - 1) ((2 * (Nq q / DSq q) - (0) - (7 / 8)) / ((7 / 8) - (0)))) ^ 2))) := Iff.rfl

/-- **`Tube.Data_exclusive.Certificate.critQS`, proved in Lean** (no external certificate). -/
theorem critQS_field :
    CritQS (Ici (1 / 7 : ℝ)) (Data_exclusive.centerS) (chartPmax (3 / 5)) (chartR (1 / 100)) := by
  have hJ : ∀ ρ ∈ Ici (1 / 7 : ℝ), 0 ≤ ρ := (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
  refine critQS_z hJ _ _ _ (vacIciS (1 / 7) subset_rfl)
    (chartZS_of_polyId Data_exclusive.rowsS (designA_form Data_exclusive.rowsS (3 / 5) (0) (7 / 8)) hJ (fun s => by push_cast; ring) ![Q0, Q1]
      chkQ0 chkQ1)
    (pmS_chart hJ) fun q hq0 hq1 => ?_
  have henv : EnvMem 64 [q] box0 := by
    simp only [box0]
    exact List.Forall₂.cons (mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hq0 hq1)
      List.Forall₂.nil
  exact (reify q).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeExSCrit
