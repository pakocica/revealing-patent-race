import RevealingRR.CertCheckThresholdsPart0

/-!
# Thresholds certificate (design (d)) in Lean: the bounded pointwise fields

The bounded pointwise fields of `Tube.Data_thresholds.Certificate`, each a theorem about exactly
the field's `Prop`: the goals of `CertCheckThresholdsGoals.lean` are checked by the kernel with
affine arithmetic (`checkGA`, `CertCheckThresholdsPart*.lean`, assembled here by `checkGA_node`),
and `checkGA_sound` with the glue `Fam.<family>_of` (`CertCheckFam.lean`) gives the field; the
reification is `rfl`. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Thresholds

open Set RevealingRR.Tube RevealingRR.Tube.Data_thresholds
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`nNeg1`** (`NNegIneq`) **of `Tube.Data_thresholds.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem nNeg1_field :
    NNegIneq (Ioc 0 (1 / 10)) centerSn Data_exclusive.centerA (chartθ' (91 / 100000000) 0) (chartθ' (49 / 100000) 4) :=
  Fam.nNeg_of (K := (Ioc 0 (1 / 10))) (fun _ h => ⟨h.1.le, h.2⟩) _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GNNeg10 TNNeg10 boxNNeg10 chkNNeg10 [ρ]
      (by simp only [boxNNeg10]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`nNeg2`** (`NNegIneq`) **of `Tube.Data_thresholds.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem nNeg2_field :
    NNegIneq (Icc (1 / 10) (1113 / 10000)) centerSn centerAw (chartθ' (91 / 100000000) 0) (chartθ' (3 / 25000000) 0) :=
  Fam.nNeg_of (K := (Icc (1 / 10) (1113 / 10000))) (fun _ h => h) _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GNNeg20 TNNeg20 boxNNeg20 chkNNeg20 [ρ]
      (by simp only [boxNNeg20]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`nPos`** (`NPosIneq`) **of `Tube.Data_thresholds.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem nPos_field :
    NPosIneq (Icc (1114 / 10000) (1 / 7)) centerSn centerAw (chartθ' (91 / 100000000) 0) (chartθ' (3 / 25000000) 0) :=
  Fam.nPos_of (K := (Icc (1114 / 10000) (1 / 7))) (fun _ h => h) _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GNPos0 TNPos0 boxNPos0 chkNPos0 [ρ]
      (by simp only [boxNPos0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`iPos`** (`IPosIneq`) **of `Tube.Data_thresholds.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem iPos_field :
    IPosIneq (Icc (1 / 7) (1706 / 10000)) centerAw (chartθ' (3 / 25000000) 0) :=
  Fam.iPos_of (K := (Icc (1 / 7) (1706 / 10000))) (fun _ h => h) _ _
    (fun ρ η hρ hη => checkGA_sound 128 GIPos0 TIPos0 boxIPos0 chkIPos0 [ρ, η 0, η 1, η 2]
      (by simp only [boxIPos0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`iNeg1`** (`INegIneq`) **of `Tube.Data_thresholds.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem iNeg1_field :
    INegIneq (Icc (1707 / 10000) (19 / 100)) centerAw (chartθ' (3 / 25000000) 0) :=
  Fam.iNeg_of (K := (Icc (1707 / 10000) (19 / 100))) (fun _ h => h) _ _
    (fun ρ η hρ hη => checkGA_sound 128 GINeg10 TINeg10 boxINeg10 chkINeg10 [ρ, η 0, η 1, η 2]
      (by simp only [boxINeg10]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Thresholds
