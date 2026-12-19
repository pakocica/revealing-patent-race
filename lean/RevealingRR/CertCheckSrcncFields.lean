import RevealingRR.CertCheckSrcncPart0
import RevealingRR.CertCheckSrcncPart1
import RevealingRR.CertCheckSrcncPart2
import RevealingRR.CertCheckSrcncPart3
import RevealingRR.CertCheckSrcncPart4
import RevealingRR.CertCheckSrcncPart5
import RevealingRR.CertCheckSrcncPart6
import RevealingRR.CertCheckSrcncPart7

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: the checked fields

`N7bT.Data_srcnc.Certificate` (`N7bTubeDataSrcNc.lean`): the five bounded `SourceDecIneq`
fields `decW1`–`decW5` (pieces `S_W1`–`S_W5`).

Each is a theorem about exactly the field's `Prop`: the goals of
`CertCheckSrcncGoals.lean` are checked by the kernel with affine arithmetic (`checkGA`,
`CertCheckSrcncPart*.lean`, assembled here by `checkGA_node`), and `checkGA_sound` with the glue
`Fam.<family>_of` (`CertCheckFam.lean`) gives the field; the reification is `rfl`. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- The tree of `GDecW10` (223 leaves, 3 chunks). -/
def TDecW10 : Tree :=
  (.node 0 TDecW10_0 (.node 1 TDecW10_1 TDecW10_2))

theorem chkDecW10 : checkGA 128 GDecW10 TDecW10 boxDecW10 = true :=
  (checkGA_node cDecW10_0 (checkGA_node cDecW10_1 cDecW10_2))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`decW1`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decW1_field :
    SourceDecIneq (Icc (853 / 5000 : ℝ) (1 / 2)) tubeW1.c tubeW1.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  Fam.sourceDec_of (K := (Icc (853 / 5000 : ℝ) (1 / 2))) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecW10 TDecW10 boxDecW10 chkDecW10 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxDecW10]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

/-- The tree of `GDecW20` (690 leaves, 19 chunks). -/
def TDecW20 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 TDecW20_0 TDecW20_1) TDecW20_2) TDecW20_3) (.node 1 (.node 1 (.node 0 (.node 1 TDecW20_4 (.node 0 TDecW20_5 TDecW20_6)) (.node 1 TDecW20_7 (.node 0 TDecW20_8 (.node 1 TDecW20_9 (.node 0 TDecW20_10 (.node 1 TDecW20_11 (.node 0 TDecW20_12 (.node 1 TDecW20_13 (.node 1 TDecW20_14 (.node 0 TDecW20_15 TDecW20_16)))))))))) TDecW20_17) TDecW20_18))

theorem chkDecW20 : checkGA 128 GDecW20 TDecW20 boxDecW20 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW20_0 cDecW20_1) cDecW20_2) cDecW20_3) (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW20_4 (checkGA_node cDecW20_5 cDecW20_6)) (checkGA_node cDecW20_7 (checkGA_node cDecW20_8 (checkGA_node cDecW20_9 (checkGA_node cDecW20_10 (checkGA_node cDecW20_11 (checkGA_node cDecW20_12 (checkGA_node cDecW20_13 (checkGA_node cDecW20_14 (checkGA_node cDecW20_15 cDecW20_16)))))))))) cDecW20_17) cDecW20_18))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`decW2`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decW2_field :
    SourceDecIneq (Icc (1 / 2 : ℝ) (179 / 200)) tubeW2.c tubeW2.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  Fam.sourceDec_of (K := (Icc (1 / 2 : ℝ) (179 / 200))) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecW20 TDecW20 boxDecW20 chkDecW20 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxDecW20]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

/-- The tree of `GDecW30` (935 leaves, 17 chunks). -/
def TDecW30 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 TDecW30_0 (.node 0 (.node 1 TDecW30_1 (.node 0 (.node 1 TDecW30_2 (.node 0 TDecW30_3 TDecW30_4)) TDecW30_5)) TDecW30_6)) TDecW30_7) TDecW30_8) (.node 1 (.node 0 TDecW30_9 TDecW30_10) TDecW30_11)) TDecW30_12) (.node 1 (.node 0 (.node 1 TDecW30_13 TDecW30_14) TDecW30_15) TDecW30_16))

theorem chkDecW30 : checkGA 128 GDecW30 TDecW30 boxDecW30 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW30_0 (checkGA_node (checkGA_node cDecW30_1 (checkGA_node (checkGA_node cDecW30_2 (checkGA_node cDecW30_3 cDecW30_4)) cDecW30_5)) cDecW30_6)) cDecW30_7) cDecW30_8) (checkGA_node (checkGA_node cDecW30_9 cDecW30_10) cDecW30_11)) cDecW30_12) (checkGA_node (checkGA_node (checkGA_node cDecW30_13 cDecW30_14) cDecW30_15) cDecW30_16))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`decW3`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decW3_field :
    SourceDecIneq (Icc (91 / 100 : ℝ) (2)) tubeW3.c tubeW3.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  Fam.sourceDec_of (K := (Icc (91 / 100 : ℝ) (2))) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecW30 TDecW30 boxDecW30 chkDecW30 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxDecW30]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

/-- The tree of `GDecW40` (474 leaves, 7 chunks). -/
def TDecW40 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 TDecW40_0 TDecW40_1) TDecW40_2) TDecW40_3) (.node 1 (.node 0 TDecW40_4 TDecW40_5) TDecW40_6))

theorem chkDecW40 : checkGA 128 GDecW40 TDecW40 boxDecW40 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW40_0 cDecW40_1) cDecW40_2) cDecW40_3) (checkGA_node (checkGA_node cDecW40_4 cDecW40_5) cDecW40_6))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`decW4`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decW4_field :
    SourceDecIneq (Icc (2 : ℝ) (9 / 2)) tubeW4.c tubeW4.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  Fam.sourceDec_of (K := (Icc (2 : ℝ) (9 / 2))) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecW40 TDecW40 boxDecW40 chkDecW40 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxDecW40]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

/-- The tree of `GDecW50` (1079 leaves, 15 chunks). -/
def TDecW50 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 TDecW50_0 TDecW50_1) (.node 0 TDecW50_2 (.node 0 TDecW50_3 TDecW50_4))) TDecW50_5) (.node 1 (.node 0 (.node 0 (.node 0 TDecW50_6 TDecW50_7) (.node 0 TDecW50_8 TDecW50_9)) (.node 0 (.node 0 TDecW50_10 TDecW50_11) (.node 0 TDecW50_12 TDecW50_13))) TDecW50_14))

theorem chkDecW50 : checkGA 128 GDecW50 TDecW50 boxDecW50 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW50_0 cDecW50_1) (checkGA_node cDecW50_2 (checkGA_node cDecW50_3 cDecW50_4))) cDecW50_5) (checkGA_node (checkGA_node (checkGA_node (checkGA_node cDecW50_6 cDecW50_7) (checkGA_node cDecW50_8 cDecW50_9)) (checkGA_node (checkGA_node cDecW50_10 cDecW50_11) (checkGA_node cDecW50_12 cDecW50_13))) cDecW50_14))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`decW5`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decW5_field :
    SourceDecIneq (Icc (9 / 2 : ℝ) (10)) tubeW5.c tubeW5.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  Fam.sourceDec_of (K := (Icc (9 / 2 : ℝ) (10))) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecW50 TDecW50 boxDecW50 chkDecW50 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxDecW50]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Srcnc
