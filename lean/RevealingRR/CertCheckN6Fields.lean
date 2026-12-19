import RevealingRR.CertCheckN6Part0

/-!
# The N6 certificate in Lean: the checked fields

`N6.Data_n6.Certificate` (`N6DataCert.lean`): `haz`, `j3lo`, and the pieces of `dposhi`, `j3hi`
on both sides of `ρ = 31/200`, where `P_lo = max 0 (4/5 (ρ − 31/200))` changes formula
(assembled in `CertCheckN6.lean`).

Each is a theorem about exactly the field's `Prop`: the goals of
`CertCheckN6Goals.lean` are checked by the kernel with affine arithmetic (`checkGA`,
`CertCheckN6Part*.lean`, assembled here by `checkGA_node`), and `checkGA_sound` with the glue
`Fam.<family>_of` (`CertCheckFam.lean`) gives the field; the reification is `rfl`. Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.N6Fields

open Set RevealingRR.Tube RevealingRR.F234
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- The tree of `GHaz0` (192 leaves, 3 chunks). -/
def THaz0 : Tree :=
  (.node 0 (.node 1 THaz0_0 THaz0_1) THaz0_2)

theorem chkHaz0 : checkGA 128 GHaz0 THaz0 boxHaz0 = true :=
  (checkGA_node (checkGA_node cHaz0_0 cHaz0_1) cHaz0_2)

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`haz`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`). -/
theorem haz_field :
    N6.HazIneq (Icc (1113 / 10000 : ℝ) (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => Data_F234.θ'T5) 3 :=
  Fam.haz_of (K := (Icc (1113 / 10000 : ℝ) (1707 / 10000))) (fun _ h => h) _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GHaz0 THaz0 boxHaz0 chkHaz0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxHaz0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`j3lo`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`). -/
theorem j3lo_field :
    N6.J3Ineq (Icc (1113 / 10000 : ℝ) (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5) (chartθ' (91 / 100000000) 0) (fun _ => Data_F234.θ'T5) (fun _ => 0) 3 :=
  Fam.j3_of (K := (Icc (1113 / 10000 : ℝ) (1 / 7))) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GJ3lo0 TJ3lo0 boxJ3lo0 chkJ3lo0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxJ3lo0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dposhiB`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`). -/
theorem dposhiB_field :
    N6.DPosIneq (Icc (31 / 200 : ℝ) (1707 / 10000)) Data_exclusive.centerS (centerT5 Data_F234.rowsT5) (chartθ' (9 / 10000) 4) (fun _ => Data_F234.θ'T5) (fun ρ => 4 / 5 * (ρ - 31 / 200)) :=
  Fam.n6DPos_of (K := (Icc (31 / 200 : ℝ) (1707 / 10000))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDposhiB0 TDposhiB0 boxDposhiB0 chkDposhiB0 [ρ, t]
      (by simp only [boxDposhiB0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`j3hiA`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`). -/
theorem j3hiA_field :
    N6.J3Ineq (Icc (1 / 7 : ℝ) (31 / 200)) Data_exclusive.centerS (centerT5 Data_F234.rowsT5) (chartθ' (9 / 10000) 4) (fun _ => Data_F234.θ'T5) (fun _ => 0) 3 :=
  Fam.j3_of (K := (Icc (1 / 7 : ℝ) (31 / 200))) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GJ3hiA0 TJ3hiA0 boxJ3hiA0 chkJ3hiA0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxJ3hiA0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`j3hiB`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`). -/
theorem j3hiB_field :
    N6.J3Ineq (Icc (31 / 200 : ℝ) (1707 / 10000)) Data_exclusive.centerS (centerT5 Data_F234.rowsT5) (chartθ' (9 / 10000) 4) (fun _ => Data_F234.θ'T5) (fun ρ => 4 / 5 * (ρ - 31 / 200)) 3 :=
  Fam.j3_of (K := (Icc (31 / 200 : ℝ) (1707 / 10000))) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GJ3hiB0 TJ3hiB0 boxJ3hiB0 chkJ3hiB0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxJ3hiB0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

end RevealingRR.CertInLean.N6Fields
