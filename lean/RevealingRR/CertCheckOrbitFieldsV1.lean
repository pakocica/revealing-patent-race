import RevealingRR.CertCheckOrbitPartV1_0
import RevealingRR.CertCheckOrbitPartV1_1
import RevealingRR.CertCheckOrbitPartV1_2
import RevealingRR.CertCheckOrbitPartV1_3
import RevealingRR.CertCheckOrbitPartV1_4
import RevealingRR.CertCheckOrbitPartV1_5
import RevealingRR.CertCheckOrbitPartV1_6
import RevealingRR.CertCheckOrbitPartV1_7
import RevealingRR.CertCheckOrbitPartV1_8
import RevealingRR.CertCheckOrbitPartV1_9
import RevealingRR.CertCheckOrbitPartV1_10

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V1: the field theorems

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Assembly of the chunk theorems (`checkGA_node`) and the field theorems.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepV07_0 : Tree :=
  (.node 1 TsepV07_0_0 (.node 0 (.node 1 TsepV07_0_1 TsepV07_0_2) (.node 1 TsepV07_0_3 (.node 0 TsepV07_0_4 TsepV07_0_5))))

theorem chksepV07_0 : checkGA 128 GsepV07_0 TsepV07_0 boxsepV07_0 = true :=
  (checkGA_node csepV07_0_0 (checkGA_node (checkGA_node csepV07_0_1 csepV07_0_2) (checkGA_node csepV07_0_3 (checkGA_node csepV07_0_4 csepV07_0_5))))

def TsepV07_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV07_1_0 TsepV07_1_1) (.node 0 TsepV07_1_2 TsepV07_1_3)) (.node 0 (.node 0 TsepV07_1_4 (.node 0 TsepV07_1_5 TsepV07_1_6)) (.node 0 (.node 0 TsepV07_1_7 TsepV07_1_8) (.node 0 TsepV07_1_9 TsepV07_1_10)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV07_1_11 TsepV07_1_12) TsepV07_1_13) (.node 0 TsepV07_1_14 TsepV07_1_15)) (.node 0 (.node 0 TsepV07_1_16 TsepV07_1_17) (.node 0 TsepV07_1_18 TsepV07_1_19))))

theorem chksepV07_1 : checkGA 128 GsepV07_1 TsepV07_1 boxsepV07_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV07_1_0 csepV07_1_1) (checkGA_node csepV07_1_2 csepV07_1_3)) (checkGA_node (checkGA_node csepV07_1_4 (checkGA_node csepV07_1_5 csepV07_1_6)) (checkGA_node (checkGA_node csepV07_1_7 csepV07_1_8) (checkGA_node csepV07_1_9 csepV07_1_10)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV07_1_11 csepV07_1_12) csepV07_1_13) (checkGA_node csepV07_1_14 csepV07_1_15)) (checkGA_node (checkGA_node csepV07_1_16 csepV07_1_17) (checkGA_node csepV07_1_18 csepV07_1_19))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV07`**, proved in Lean by the kernel (1599 affine leaf boxes). -/
theorem sepV07 :
    SepIneq KV07 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV07 hiV07 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV07) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV07_0 TsepV07_0 boxsepV07_0 chksepV07_0 [ρ, t]
      (by simp only [boxsepV07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV07_1 TsepV07_1 boxsepV07_1 chksepV07_1 [ρ, t]
      (by simp only [boxsepV07_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV07_0 : Tree :=
  TjuncV07_0_0

theorem chkjuncV07_0 : checkGA 128 GjuncV07_0 TjuncV07_0 boxjuncV07_0 = true :=
  cjuncV07_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV07`**, proved in Lean by the kernel (9 affine leaf boxes). -/
theorem juncV07 :
    VJuncIneq KV07 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV07 hiV07 pvV07 mV07 :=
  Fam.vJunc_of (K := KV07) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV07_0 TjuncV07_0 boxjuncV07_0 chkjuncV07_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV07_0 : Tree :=
  (.node 0 (.node 1 TregionV07_0_0 TregionV07_0_1) TregionV07_0_2)

theorem chkregionV07_0 : checkGA 128 GregionV07_0 TregionV07_0 boxregionV07_0 = true :=
  (checkGA_node (checkGA_node cregionV07_0_0 cregionV07_0_1) cregionV07_0_2)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV07`**, proved in Lean by the kernel (181 affine leaf boxes). -/
theorem regionV07 :
    VRegionIneq KV07 tubeT6A_hi.c tubeT6A_hi.θ' pvV07 mV07 hiV07 sgV07 :=
  Fam.vRegion_of (K := KV07) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV07_0 TregionV07_0 boxregionV07_0 chkregionV07_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV08_0 : Tree :=
  (.node 1 TsepV08_0_0 (.node 0 (.node 1 TsepV08_0_1 (.node 0 TsepV08_0_2 TsepV08_0_3)) (.node 1 TsepV08_0_4 (.node 0 TsepV08_0_5 TsepV08_0_6))))

theorem chksepV08_0 : checkGA 128 GsepV08_0 TsepV08_0 boxsepV08_0 = true :=
  (checkGA_node csepV08_0_0 (checkGA_node (checkGA_node csepV08_0_1 (checkGA_node csepV08_0_2 csepV08_0_3)) (checkGA_node csepV08_0_4 (checkGA_node csepV08_0_5 csepV08_0_6))))

def TsepV08_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV08_1_0 TsepV08_1_1) (.node 0 (.node 0 TsepV08_1_2 TsepV08_1_3) (.node 0 TsepV08_1_4 TsepV08_1_5))) (.node 0 (.node 0 (.node 0 TsepV08_1_6 TsepV08_1_7) (.node 0 TsepV08_1_8 TsepV08_1_9)) (.node 0 (.node 0 TsepV08_1_10 TsepV08_1_11) (.node 0 TsepV08_1_12 TsepV08_1_13)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV08_1_14 TsepV08_1_15) (.node 0 TsepV08_1_16 TsepV08_1_17)) (.node 0 (.node 0 TsepV08_1_18 TsepV08_1_19) (.node 0 TsepV08_1_20 TsepV08_1_21))) (.node 0 (.node 0 (.node 0 TsepV08_1_22 TsepV08_1_23) TsepV08_1_24) (.node 0 TsepV08_1_25 TsepV08_1_26))))

theorem chksepV08_1 : checkGA 128 GsepV08_1 TsepV08_1 boxsepV08_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV08_1_0 csepV08_1_1) (checkGA_node (checkGA_node csepV08_1_2 csepV08_1_3) (checkGA_node csepV08_1_4 csepV08_1_5))) (checkGA_node (checkGA_node (checkGA_node csepV08_1_6 csepV08_1_7) (checkGA_node csepV08_1_8 csepV08_1_9)) (checkGA_node (checkGA_node csepV08_1_10 csepV08_1_11) (checkGA_node csepV08_1_12 csepV08_1_13)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV08_1_14 csepV08_1_15) (checkGA_node csepV08_1_16 csepV08_1_17)) (checkGA_node (checkGA_node csepV08_1_18 csepV08_1_19) (checkGA_node csepV08_1_20 csepV08_1_21))) (checkGA_node (checkGA_node (checkGA_node csepV08_1_22 csepV08_1_23) csepV08_1_24) (checkGA_node csepV08_1_25 csepV08_1_26))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV08`**, proved in Lean by the kernel (1753 affine leaf boxes). -/
theorem sepV08 :
    SepIneq KV08 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV08 hiV08 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV08) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV08_0 TsepV08_0 boxsepV08_0 chksepV08_0 [ρ, t]
      (by simp only [boxsepV08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV08_1 TsepV08_1 boxsepV08_1 chksepV08_1 [ρ, t]
      (by simp only [boxsepV08_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV08_0 : Tree :=
  TjuncV08_0_0

theorem chkjuncV08_0 : checkGA 128 GjuncV08_0 TjuncV08_0 boxjuncV08_0 = true :=
  cjuncV08_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV08`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV08 :
    VJuncIneq KV08 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV08 hiV08 pvV08 mV08 :=
  Fam.vJunc_of (K := KV08) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV08_0 TjuncV08_0 boxjuncV08_0 chkjuncV08_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV08_0 : Tree :=
  (.node 0 TregionV08_0_0 TregionV08_0_1)

theorem chkregionV08_0 : checkGA 128 GregionV08_0 TregionV08_0 boxregionV08_0 = true :=
  (checkGA_node cregionV08_0_0 cregionV08_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV08`**, proved in Lean by the kernel (117 affine leaf boxes). -/
theorem regionV08 :
    VRegionIneq KV08 tubeT6A_hi.c tubeT6A_hi.θ' pvV08 mV08 hiV08 sgV08 :=
  Fam.vRegion_of (K := KV08) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV08_0 TregionV08_0 boxregionV08_0 chkregionV08_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV09_0 : Tree :=
  (.node 1 TsepV09_0_0 (.node 0 (.node 1 TsepV09_0_1 (.node 0 TsepV09_0_2 TsepV09_0_3)) (.node 1 TsepV09_0_4 (.node 0 TsepV09_0_5 TsepV09_0_6))))

theorem chksepV09_0 : checkGA 128 GsepV09_0 TsepV09_0 boxsepV09_0 = true :=
  (checkGA_node csepV09_0_0 (checkGA_node (checkGA_node csepV09_0_1 (checkGA_node csepV09_0_2 csepV09_0_3)) (checkGA_node csepV09_0_4 (checkGA_node csepV09_0_5 csepV09_0_6))))

def TsepV09_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV09_1_0 TsepV09_1_1) (.node 0 (.node 0 TsepV09_1_2 TsepV09_1_3) (.node 0 TsepV09_1_4 TsepV09_1_5))) (.node 0 (.node 0 (.node 0 TsepV09_1_6 TsepV09_1_7) (.node 0 TsepV09_1_8 TsepV09_1_9)) (.node 0 (.node 0 TsepV09_1_10 TsepV09_1_11) (.node 0 TsepV09_1_12 TsepV09_1_13)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV09_1_14 TsepV09_1_15) (.node 0 TsepV09_1_16 TsepV09_1_17)) (.node 0 (.node 0 TsepV09_1_18 TsepV09_1_19) (.node 0 TsepV09_1_20 TsepV09_1_21))) (.node 0 (.node 0 (.node 0 TsepV09_1_22 TsepV09_1_23) TsepV09_1_24) (.node 0 TsepV09_1_25 TsepV09_1_26))))

theorem chksepV09_1 : checkGA 128 GsepV09_1 TsepV09_1 boxsepV09_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV09_1_0 csepV09_1_1) (checkGA_node (checkGA_node csepV09_1_2 csepV09_1_3) (checkGA_node csepV09_1_4 csepV09_1_5))) (checkGA_node (checkGA_node (checkGA_node csepV09_1_6 csepV09_1_7) (checkGA_node csepV09_1_8 csepV09_1_9)) (checkGA_node (checkGA_node csepV09_1_10 csepV09_1_11) (checkGA_node csepV09_1_12 csepV09_1_13)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV09_1_14 csepV09_1_15) (checkGA_node csepV09_1_16 csepV09_1_17)) (checkGA_node (checkGA_node csepV09_1_18 csepV09_1_19) (checkGA_node csepV09_1_20 csepV09_1_21))) (checkGA_node (checkGA_node (checkGA_node csepV09_1_22 csepV09_1_23) csepV09_1_24) (checkGA_node csepV09_1_25 csepV09_1_26))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV09`**, proved in Lean by the kernel (1855 affine leaf boxes). -/
theorem sepV09 :
    SepIneq KV09 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV09 hiV09 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV09) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV09_0 TsepV09_0 boxsepV09_0 chksepV09_0 [ρ, t]
      (by simp only [boxsepV09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV09_1 TsepV09_1 boxsepV09_1 chksepV09_1 [ρ, t]
      (by simp only [boxsepV09_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV09_0 : Tree :=
  TjuncV09_0_0

theorem chkjuncV09_0 : checkGA 128 GjuncV09_0 TjuncV09_0 boxjuncV09_0 = true :=
  cjuncV09_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV09`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV09 :
    VJuncIneq KV09 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV09 hiV09 pvV09 mV09 :=
  Fam.vJunc_of (K := KV09) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV09_0 TjuncV09_0 boxjuncV09_0 chkjuncV09_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV09_0 : Tree :=
  TregionV09_0_0

theorem chkregionV09_0 : checkGA 128 GregionV09_0 TregionV09_0 boxregionV09_0 = true :=
  cregionV09_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV09`**, proved in Lean by the kernel (64 affine leaf boxes). -/
theorem regionV09 :
    VRegionIneq KV09 tubeT6A_hi.c tubeT6A_hi.θ' pvV09 mV09 hiV09 sgV09 :=
  Fam.vRegion_of (K := KV09) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV09_0 TregionV09_0 boxregionV09_0 chkregionV09_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV10_0 : Tree :=
  (.node 1 TsepV10_0_0 (.node 0 (.node 1 TsepV10_0_1 (.node 0 TsepV10_0_2 TsepV10_0_3)) (.node 1 TsepV10_0_4 (.node 0 TsepV10_0_5 TsepV10_0_6))))

theorem chksepV10_0 : checkGA 128 GsepV10_0 TsepV10_0 boxsepV10_0 = true :=
  (checkGA_node csepV10_0_0 (checkGA_node (checkGA_node csepV10_0_1 (checkGA_node csepV10_0_2 csepV10_0_3)) (checkGA_node csepV10_0_4 (checkGA_node csepV10_0_5 csepV10_0_6))))

def TsepV10_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV10_1_0 TsepV10_1_1) (.node 0 TsepV10_1_2 (.node 0 TsepV10_1_3 TsepV10_1_4))) (.node 0 (.node 0 (.node 0 TsepV10_1_5 TsepV10_1_6) (.node 0 TsepV10_1_7 TsepV10_1_8)) (.node 0 (.node 0 TsepV10_1_9 TsepV10_1_10) (.node 0 TsepV10_1_11 TsepV10_1_12)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV10_1_13 TsepV10_1_14) (.node 0 TsepV10_1_15 TsepV10_1_16)) (.node 0 (.node 0 TsepV10_1_17 TsepV10_1_18) (.node 0 TsepV10_1_19 TsepV10_1_20))) (.node 0 (.node 0 (.node 0 TsepV10_1_21 TsepV10_1_22) TsepV10_1_23) (.node 0 TsepV10_1_24 TsepV10_1_25))))

theorem chksepV10_1 : checkGA 128 GsepV10_1 TsepV10_1 boxsepV10_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV10_1_0 csepV10_1_1) (checkGA_node csepV10_1_2 (checkGA_node csepV10_1_3 csepV10_1_4))) (checkGA_node (checkGA_node (checkGA_node csepV10_1_5 csepV10_1_6) (checkGA_node csepV10_1_7 csepV10_1_8)) (checkGA_node (checkGA_node csepV10_1_9 csepV10_1_10) (checkGA_node csepV10_1_11 csepV10_1_12)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV10_1_13 csepV10_1_14) (checkGA_node csepV10_1_15 csepV10_1_16)) (checkGA_node (checkGA_node csepV10_1_17 csepV10_1_18) (checkGA_node csepV10_1_19 csepV10_1_20))) (checkGA_node (checkGA_node (checkGA_node csepV10_1_21 csepV10_1_22) csepV10_1_23) (checkGA_node csepV10_1_24 csepV10_1_25))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV10`**, proved in Lean by the kernel (1846 affine leaf boxes). -/
theorem sepV10 :
    SepIneq KV10 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV10 hiV10 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV10) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV10_0 TsepV10_0 boxsepV10_0 chksepV10_0 [ρ, t]
      (by simp only [boxsepV10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV10_1 TsepV10_1 boxsepV10_1 chksepV10_1 [ρ, t]
      (by simp only [boxsepV10_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV10_0 : Tree :=
  TjuncV10_0_0

theorem chkjuncV10_0 : checkGA 128 GjuncV10_0 TjuncV10_0 boxjuncV10_0 = true :=
  cjuncV10_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV10`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV10 :
    VJuncIneq KV10 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV10 hiV10 pvV10 mV10 :=
  Fam.vJunc_of (K := KV10) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV10_0 TjuncV10_0 boxjuncV10_0 chkjuncV10_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV10_0 : Tree :=
  (.node 0 TregionV10_0_0 TregionV10_0_1)

theorem chkregionV10_0 : checkGA 128 GregionV10_0 TregionV10_0 boxregionV10_0 = true :=
  (checkGA_node cregionV10_0_0 cregionV10_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV10`**, proved in Lean by the kernel (134 affine leaf boxes). -/
theorem regionV10 :
    VRegionIneq KV10 tubeT6A_hi.c tubeT6A_hi.θ' pvV10 mV10 hiV10 sgV10 :=
  Fam.vRegion_of (K := KV10) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV10_0 TregionV10_0 boxregionV10_0 chkregionV10_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV11_0 : Tree :=
  (.node 1 TsepV11_0_0 (.node 0 (.node 1 TsepV11_0_1 (.node 0 TsepV11_0_2 TsepV11_0_3)) (.node 1 TsepV11_0_4 (.node 0 TsepV11_0_5 TsepV11_0_6))))

theorem chksepV11_0 : checkGA 128 GsepV11_0 TsepV11_0 boxsepV11_0 = true :=
  (checkGA_node csepV11_0_0 (checkGA_node (checkGA_node csepV11_0_1 (checkGA_node csepV11_0_2 csepV11_0_3)) (checkGA_node csepV11_0_4 (checkGA_node csepV11_0_5 csepV11_0_6))))

def TsepV11_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV11_1_0 TsepV11_1_1) (.node 0 TsepV11_1_2 (.node 0 TsepV11_1_3 TsepV11_1_4))) (.node 0 (.node 0 (.node 0 TsepV11_1_5 TsepV11_1_6) (.node 0 TsepV11_1_7 TsepV11_1_8)) (.node 0 (.node 0 TsepV11_1_9 TsepV11_1_10) (.node 0 TsepV11_1_11 TsepV11_1_12)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV11_1_13 TsepV11_1_14) (.node 0 TsepV11_1_15 TsepV11_1_16)) (.node 0 (.node 0 TsepV11_1_17 TsepV11_1_18) (.node 0 TsepV11_1_19 TsepV11_1_20))) (.node 0 (.node 0 TsepV11_1_21 TsepV11_1_22) (.node 0 TsepV11_1_23 TsepV11_1_24))))

theorem chksepV11_1 : checkGA 128 GsepV11_1 TsepV11_1 boxsepV11_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV11_1_0 csepV11_1_1) (checkGA_node csepV11_1_2 (checkGA_node csepV11_1_3 csepV11_1_4))) (checkGA_node (checkGA_node (checkGA_node csepV11_1_5 csepV11_1_6) (checkGA_node csepV11_1_7 csepV11_1_8)) (checkGA_node (checkGA_node csepV11_1_9 csepV11_1_10) (checkGA_node csepV11_1_11 csepV11_1_12)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV11_1_13 csepV11_1_14) (checkGA_node csepV11_1_15 csepV11_1_16)) (checkGA_node (checkGA_node csepV11_1_17 csepV11_1_18) (checkGA_node csepV11_1_19 csepV11_1_20))) (checkGA_node (checkGA_node csepV11_1_21 csepV11_1_22) (checkGA_node csepV11_1_23 csepV11_1_24))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV11`**, proved in Lean by the kernel (2020 affine leaf boxes). -/
theorem sepV11 :
    SepIneq KV11 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV11 hiV11 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV11) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV11_0 TsepV11_0 boxsepV11_0 chksepV11_0 [ρ, t]
      (by simp only [boxsepV11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV11_1 TsepV11_1 boxsepV11_1 chksepV11_1 [ρ, t]
      (by simp only [boxsepV11_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV11_0 : Tree :=
  TjuncV11_0_0

theorem chkjuncV11_0 : checkGA 128 GjuncV11_0 TjuncV11_0 boxjuncV11_0 = true :=
  cjuncV11_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV11`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV11 :
    VJuncIneq KV11 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV11 hiV11 pvV11 mV11 :=
  Fam.vJunc_of (K := KV11) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV11_0 TjuncV11_0 boxjuncV11_0 chkjuncV11_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV11_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 TregionV11_0_0 TregionV11_0_1) TregionV11_0_2) (.node 1 (.node 0 TregionV11_0_3 TregionV11_0_4) TregionV11_0_5)) TregionV11_0_6) (.node 1 (.node 0 (.node 1 (.node 0 TregionV11_0_7 TregionV11_0_8) TregionV11_0_9) (.node 1 (.node 0 TregionV11_0_10 TregionV11_0_11) TregionV11_0_12)) TregionV11_0_13))

theorem chkregionV11_0 : checkGA 128 GregionV11_0 TregionV11_0 boxregionV11_0 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node cregionV11_0_0 cregionV11_0_1) cregionV11_0_2) (checkGA_node (checkGA_node cregionV11_0_3 cregionV11_0_4) cregionV11_0_5)) cregionV11_0_6) (checkGA_node (checkGA_node (checkGA_node (checkGA_node cregionV11_0_7 cregionV11_0_8) cregionV11_0_9) (checkGA_node (checkGA_node cregionV11_0_10 cregionV11_0_11) cregionV11_0_12)) cregionV11_0_13))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV11`**, proved in Lean by the kernel (579 affine leaf boxes). -/
theorem regionV11 :
    VRegionIneq KV11 tubeT6A_hi.c tubeT6A_hi.θ' pvV11 mV11 hiV11 sgV11 :=
  Fam.vRegion_of (K := KV11) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV11_0 TregionV11_0 boxregionV11_0 chkregionV11_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV12_0 : Tree :=
  (.node 1 TsepV12_0_0 (.node 0 (.node 1 TsepV12_0_1 (.node 0 TsepV12_0_2 TsepV12_0_3)) (.node 1 TsepV12_0_4 (.node 0 TsepV12_0_5 TsepV12_0_6))))

theorem chksepV12_0 : checkGA 128 GsepV12_0 TsepV12_0 boxsepV12_0 = true :=
  (checkGA_node csepV12_0_0 (checkGA_node (checkGA_node csepV12_0_1 (checkGA_node csepV12_0_2 csepV12_0_3)) (checkGA_node csepV12_0_4 (checkGA_node csepV12_0_5 csepV12_0_6))))

def TsepV12_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV12_1_0 TsepV12_1_1) (.node 0 TsepV12_1_2 TsepV12_1_3)) (.node 0 (.node 0 TsepV12_1_4 (.node 0 TsepV12_1_5 TsepV12_1_6)) (.node 0 (.node 0 TsepV12_1_7 TsepV12_1_8) (.node 0 TsepV12_1_9 TsepV12_1_10)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV12_1_11 TsepV12_1_12) (.node 0 TsepV12_1_13 TsepV12_1_14)) (.node 0 TsepV12_1_15 TsepV12_1_16)) (.node 0 (.node 0 TsepV12_1_17 TsepV12_1_18) (.node 0 TsepV12_1_19 TsepV12_1_20))))

theorem chksepV12_1 : checkGA 128 GsepV12_1 TsepV12_1 boxsepV12_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV12_1_0 csepV12_1_1) (checkGA_node csepV12_1_2 csepV12_1_3)) (checkGA_node (checkGA_node csepV12_1_4 (checkGA_node csepV12_1_5 csepV12_1_6)) (checkGA_node (checkGA_node csepV12_1_7 csepV12_1_8) (checkGA_node csepV12_1_9 csepV12_1_10)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV12_1_11 csepV12_1_12) (checkGA_node csepV12_1_13 csepV12_1_14)) (checkGA_node csepV12_1_15 csepV12_1_16)) (checkGA_node (checkGA_node csepV12_1_17 csepV12_1_18) (checkGA_node csepV12_1_19 csepV12_1_20))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV12`**, proved in Lean by the kernel (2069 affine leaf boxes). -/
theorem sepV12 :
    SepIneq KV12 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV12 hiV12 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV12) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV12_0 TsepV12_0 boxsepV12_0 chksepV12_0 [ρ, t]
      (by simp only [boxsepV12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV12_1 TsepV12_1 boxsepV12_1 chksepV12_1 [ρ, t]
      (by simp only [boxsepV12_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV12_0 : Tree :=
  TjuncV12_0_0

theorem chkjuncV12_0 : checkGA 128 GjuncV12_0 TjuncV12_0 boxjuncV12_0 = true :=
  cjuncV12_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV12`**, proved in Lean by the kernel (36 affine leaf boxes). -/
theorem juncV12 :
    VJuncIneq KV12 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV12 hiV12 pvV12 mV12 :=
  Fam.vJunc_of (K := KV12) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV12_0 TjuncV12_0 boxjuncV12_0 chkjuncV12_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV12_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 TregionV12_0_0 TregionV12_0_1) TregionV12_0_2) TregionV12_0_3) TregionV12_0_4) TregionV12_0_5) TregionV12_0_6) (.node 1 TregionV12_0_7 (.node 0 TregionV12_0_8 TregionV12_0_9)))

theorem chkregionV12_0 : checkGA 128 GregionV12_0 TregionV12_0 boxregionV12_0 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node cregionV12_0_0 cregionV12_0_1) cregionV12_0_2) cregionV12_0_3) cregionV12_0_4) cregionV12_0_5) cregionV12_0_6) (checkGA_node cregionV12_0_7 (checkGA_node cregionV12_0_8 cregionV12_0_9)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV12`**, proved in Lean by the kernel (442 affine leaf boxes). -/
theorem regionV12 :
    VRegionIneq KV12 tubeT6A_hi.c tubeT6A_hi.θ' pvV12 mV12 hiV12 sgV12 :=
  Fam.vRegion_of (K := KV12) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV12_0 TregionV12_0 boxregionV12_0 chkregionV12_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Orbit
