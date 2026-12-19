import RevealingRR.CertCheckSinglePart0

/-!
# Point certificate (design (b)) in Lean: the pointwise fields

The pointwise fields of `Tube.Data_single.Certificate`, each a theorem about exactly the field's
`Prop`: the goals of `CertCheckSingleGoals.lean` are checked by the kernel with affine arithmetic
(`checkGA`, `CertCheckSinglePart0.lean`), and `checkGA_sound` with the glue `Fam.<family>_of`
(`CertCheckFam.lean`) gives the field; the reification is `rfl`. Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Single

open Set RevealingRR.Tube RevealingRR.Tube.Data_single
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`nPos`** (`NPosIneq`) **of `Tube.Data_single.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem nPos_field :
    NPosIneq ({1 / 7} : Set ℝ) centerS centerA (chartθ' (23 / 100000) 0) (chartθ' (33 / 100000) 0) :=
  Fam.nPos_of (K := ({1 / 7} : Set ℝ)) (fun _ h => ⟨(mem_singleton_iff.1 h).ge, (mem_singleton_iff.1 h).le⟩) _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GNPos0 TNPos0 boxNPos0 chkNPos0 [ρ]
      (by simp only [boxNPos0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`iPos`** (`IPosIneq`) **of `Tube.Data_single.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem iPos_field :
    IPosIneq ({1 / 7} : Set ℝ) centerA (chartθ' (33 / 100000) 0) :=
  Fam.iPos_of (K := ({1 / 7} : Set ℝ)) (fun _ h => ⟨(mem_singleton_iff.1 h).ge, (mem_singleton_iff.1 h).le⟩) _ _
    (fun ρ η hρ hη => checkGA_sound 128 GIPos0 TIPos0 boxIPos0 chkIPos0 [ρ, η 0, η 1, η 2]
      (by simp only [boxIPos0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Single
