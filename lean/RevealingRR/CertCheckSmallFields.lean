import RevealingRR.CertCheckSmallPart0

/-!
# Patient-firms certificate (design (e)) in Lean: the pointwise fields

The pointwise fields of `Tube.Data_small.Certificate`, each a theorem about exactly the field's
`Prop`: the goals of `CertCheckSmallGoals.lean` are checked by the kernel with affine arithmetic
(`checkGA`, `CertCheckSmallPart0.lean`), and `checkGA_sound` with the glue `Fam.<family>_of`
(`CertCheckFam.lean`) gives the field; the reification is `rfl`. Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Small

open Set RevealingRR.Tube RevealingRR.Tube.Data_small
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`nNeg`** (`NNegIneq`) **of `Tube.Data_small.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem nNeg_field :
    NNegIneq (Ioc 0 (1 / 50)) centerS0 centerA0 (chartθ' (11 / 2500) 0) (chartθ' (11 / 10000) 0) :=
  Fam.nNeg_of (K := (Ioc 0 (1 / 50))) (fun _ h => ⟨h.1.le, h.2⟩) _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GNNeg0 TNNeg0 boxNNeg0 chkNNeg0 [ρ]
      (by simp only [boxNNeg0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`iPos`** (`IPosIneq`) **of `Tube.Data_small.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem iPos_field :
    IPosIneq (Ioc 0 (1 / 50)) centerA0 (chartθ' (11 / 10000) 0) :=
  Fam.iPos_of (K := (Ioc 0 (1 / 50))) (fun _ h => ⟨h.1.le, h.2⟩) _ _
    (fun ρ η hρ hη => checkGA_sound 128 GIPos0 TIPos0 boxIPos0 chkIPos0 [ρ, η 0, η 1, η 2]
      (by simp only [boxIPos0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Small
