import RevealingRR.CertCheckOrbitPartV0_0
import RevealingRR.CertCheckOrbitPartV0_1
import RevealingRR.CertCheckOrbitPartV0_2
import RevealingRR.CertCheckOrbitPartV0_3
import RevealingRR.CertCheckOrbitPartV0_4
import RevealingRR.CertCheckOrbitPartV0_5
import RevealingRR.CertCheckOrbitPartV0_6
import RevealingRR.CertCheckOrbitPartV0_7
import RevealingRR.CertCheckOrbitPartV0_8
import RevealingRR.CertCheckOrbitPartV0_9

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V0: the field theorems

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Assembly of the chunk theorems (`checkGA_node`) and the field theorems.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepV00_0 : Tree :=
  (.node 1 TsepV00_0_0 (.node 0 TsepV00_0_1 TsepV00_0_2))

theorem chksepV00_0 : checkGA 128 GsepV00_0 TsepV00_0 boxsepV00_0 = true :=
  (checkGA_node csepV00_0_0 (checkGA_node csepV00_0_1 csepV00_0_2))

def TsepV00_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV00_1_0 TsepV00_1_1) (.node 0 TsepV00_1_2 TsepV00_1_3)) (.node 0 (.node 0 TsepV00_1_4 TsepV00_1_5) (.node 0 TsepV00_1_6 TsepV00_1_7))) (.node 0 (.node 0 (.node 0 TsepV00_1_8 TsepV00_1_9) (.node 0 TsepV00_1_10 TsepV00_1_11)) (.node 0 (.node 0 TsepV00_1_12 TsepV00_1_13) TsepV00_1_14)))

theorem chksepV00_1 : checkGA 128 GsepV00_1 TsepV00_1 boxsepV00_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV00_1_0 csepV00_1_1) (checkGA_node csepV00_1_2 csepV00_1_3)) (checkGA_node (checkGA_node csepV00_1_4 csepV00_1_5) (checkGA_node csepV00_1_6 csepV00_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV00_1_8 csepV00_1_9) (checkGA_node csepV00_1_10 csepV00_1_11)) (checkGA_node (checkGA_node csepV00_1_12 csepV00_1_13) csepV00_1_14)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV00`**, proved in Lean by the kernel (1208 affine leaf boxes). -/
theorem sepV00 :
    SepIneq KV00 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV00 hiV00 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV00) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV00_0 TsepV00_0 boxsepV00_0 chksepV00_0 [ρ, t]
      (by simp only [boxsepV00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV00_1 TsepV00_1 boxsepV00_1 chksepV00_1 [ρ, t]
      (by simp only [boxsepV00_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV00_0 : Tree :=
  TjuncV00_0_0

theorem chkjuncV00_0 : checkGA 128 GjuncV00_0 TjuncV00_0 boxjuncV00_0 = true :=
  cjuncV00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV00`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV00 :
    VJuncIneq KV00 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV00 hiV00 pvV00 mV00 :=
  Fam.vJunc_of (K := KV00) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV00_0 TjuncV00_0 boxjuncV00_0 chkjuncV00_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV00_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 TregionV00_0_0 TregionV00_0_1) TregionV00_0_2) (.node 0 TregionV00_0_3 TregionV00_0_4)) (.node 1 (.node 0 TregionV00_0_5 TregionV00_0_6) TregionV00_0_7))

theorem chkregionV00_0 : checkGA 128 GregionV00_0 TregionV00_0 boxregionV00_0 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cregionV00_0_0 cregionV00_0_1) cregionV00_0_2) (checkGA_node cregionV00_0_3 cregionV00_0_4)) (checkGA_node (checkGA_node cregionV00_0_5 cregionV00_0_6) cregionV00_0_7))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV00`**, proved in Lean by the kernel (513 affine leaf boxes). -/
theorem regionV00 :
    VRegionIneq KV00 tubeT6A_hi.c tubeT6A_hi.θ' pvV00 mV00 hiV00 sgV00 :=
  Fam.vRegion_of (K := KV00) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV00_0 TregionV00_0 boxregionV00_0 chkregionV00_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV01_0 : Tree :=
  (.node 1 TsepV01_0_0 (.node 0 TsepV01_0_1 TsepV01_0_2))

theorem chksepV01_0 : checkGA 128 GsepV01_0 TsepV01_0 boxsepV01_0 = true :=
  (checkGA_node csepV01_0_0 (checkGA_node csepV01_0_1 csepV01_0_2))

def TsepV01_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV01_1_0 TsepV01_1_1) (.node 0 TsepV01_1_2 TsepV01_1_3)) (.node 0 (.node 0 TsepV01_1_4 TsepV01_1_5) (.node 0 TsepV01_1_6 (.node 0 TsepV01_1_7 TsepV01_1_8)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepV01_1_9 TsepV01_1_10) TsepV01_1_11) (.node 0 TsepV01_1_12 TsepV01_1_13)) (.node 0 (.node 0 TsepV01_1_14 TsepV01_1_15) TsepV01_1_16)))

theorem chksepV01_1 : checkGA 128 GsepV01_1 TsepV01_1 boxsepV01_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV01_1_0 csepV01_1_1) (checkGA_node csepV01_1_2 csepV01_1_3)) (checkGA_node (checkGA_node csepV01_1_4 csepV01_1_5) (checkGA_node csepV01_1_6 (checkGA_node csepV01_1_7 csepV01_1_8)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV01_1_9 csepV01_1_10) csepV01_1_11) (checkGA_node csepV01_1_12 csepV01_1_13)) (checkGA_node (checkGA_node csepV01_1_14 csepV01_1_15) csepV01_1_16)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV01`**, proved in Lean by the kernel (1293 affine leaf boxes). -/
theorem sepV01 :
    SepIneq KV01 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV01 hiV01 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV01) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV01_0 TsepV01_0 boxsepV01_0 chksepV01_0 [ρ, t]
      (by simp only [boxsepV01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV01_1 TsepV01_1 boxsepV01_1 chksepV01_1 [ρ, t]
      (by simp only [boxsepV01_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV01_0 : Tree :=
  TjuncV01_0_0

theorem chkjuncV01_0 : checkGA 128 GjuncV01_0 TjuncV01_0 boxjuncV01_0 = true :=
  cjuncV01_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV01`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncV01 :
    VJuncIneq KV01 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV01 hiV01 pvV01 mV01 :=
  Fam.vJunc_of (K := KV01) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV01_0 TjuncV01_0 boxjuncV01_0 chkjuncV01_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV01_0 : Tree :=
  (.node 0 (.node 1 TregionV01_0_0 TregionV01_0_1) (.node 1 TregionV01_0_2 TregionV01_0_3))

theorem chkregionV01_0 : checkGA 128 GregionV01_0 TregionV01_0 boxregionV01_0 = true :=
  (checkGA_node (checkGA_node cregionV01_0_0 cregionV01_0_1) (checkGA_node cregionV01_0_2 cregionV01_0_3))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV01`**, proved in Lean by the kernel (297 affine leaf boxes). -/
theorem regionV01 :
    VRegionIneq KV01 tubeT6A_hi.c tubeT6A_hi.θ' pvV01 mV01 hiV01 sgV01 :=
  Fam.vRegion_of (K := KV01) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV01_0 TregionV01_0 boxregionV01_0 chkregionV01_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV02_0 : Tree :=
  (.node 1 TsepV02_0_0 (.node 0 TsepV02_0_1 TsepV02_0_2))

theorem chksepV02_0 : checkGA 128 GsepV02_0 TsepV02_0 boxsepV02_0 = true :=
  (checkGA_node csepV02_0_0 (checkGA_node csepV02_0_1 csepV02_0_2))

def TsepV02_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV02_1_0 TsepV02_1_1) (.node 0 TsepV02_1_2 TsepV02_1_3)) (.node 0 (.node 0 TsepV02_1_4 TsepV02_1_5) (.node 0 TsepV02_1_6 TsepV02_1_7))) (.node 0 (.node 0 (.node 0 TsepV02_1_8 TsepV02_1_9) (.node 0 TsepV02_1_10 TsepV02_1_11)) (.node 0 (.node 0 TsepV02_1_12 TsepV02_1_13) (.node 0 TsepV02_1_14 TsepV02_1_15))))

theorem chksepV02_1 : checkGA 128 GsepV02_1 TsepV02_1 boxsepV02_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV02_1_0 csepV02_1_1) (checkGA_node csepV02_1_2 csepV02_1_3)) (checkGA_node (checkGA_node csepV02_1_4 csepV02_1_5) (checkGA_node csepV02_1_6 csepV02_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV02_1_8 csepV02_1_9) (checkGA_node csepV02_1_10 csepV02_1_11)) (checkGA_node (checkGA_node csepV02_1_12 csepV02_1_13) (checkGA_node csepV02_1_14 csepV02_1_15))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV02`**, proved in Lean by the kernel (1308 affine leaf boxes). -/
theorem sepV02 :
    SepIneq KV02 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV02 hiV02 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV02) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV02_0 TsepV02_0 boxsepV02_0 chksepV02_0 [ρ, t]
      (by simp only [boxsepV02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV02_1 TsepV02_1 boxsepV02_1 chksepV02_1 [ρ, t]
      (by simp only [boxsepV02_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV02_0 : Tree :=
  TjuncV02_0_0

theorem chkjuncV02_0 : checkGA 128 GjuncV02_0 TjuncV02_0 boxjuncV02_0 = true :=
  cjuncV02_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV02`**, proved in Lean by the kernel (11 affine leaf boxes). -/
theorem juncV02 :
    VJuncIneq KV02 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV02 hiV02 pvV02 mV02 :=
  Fam.vJunc_of (K := KV02) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV02_0 TjuncV02_0 boxjuncV02_0 chkjuncV02_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV02_0 : Tree :=
  (.node 0 (.node 1 TregionV02_0_0 TregionV02_0_1) (.node 1 TregionV02_0_2 TregionV02_0_3))

theorem chkregionV02_0 : checkGA 128 GregionV02_0 TregionV02_0 boxregionV02_0 = true :=
  (checkGA_node (checkGA_node cregionV02_0_0 cregionV02_0_1) (checkGA_node cregionV02_0_2 cregionV02_0_3))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV02`**, proved in Lean by the kernel (223 affine leaf boxes). -/
theorem regionV02 :
    VRegionIneq KV02 tubeT6A_hi.c tubeT6A_hi.θ' pvV02 mV02 hiV02 sgV02 :=
  Fam.vRegion_of (K := KV02) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV02_0 TregionV02_0 boxregionV02_0 chkregionV02_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV03_0 : Tree :=
  (.node 1 TsepV03_0_0 (.node 0 TsepV03_0_1 TsepV03_0_2))

theorem chksepV03_0 : checkGA 128 GsepV03_0 TsepV03_0 boxsepV03_0 = true :=
  (checkGA_node csepV03_0_0 (checkGA_node csepV03_0_1 csepV03_0_2))

def TsepV03_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV03_1_0 TsepV03_1_1) (.node 0 TsepV03_1_2 TsepV03_1_3)) (.node 0 (.node 0 TsepV03_1_4 TsepV03_1_5) (.node 0 TsepV03_1_6 TsepV03_1_7))) (.node 0 (.node 0 (.node 0 TsepV03_1_8 TsepV03_1_9) (.node 0 TsepV03_1_10 TsepV03_1_11)) (.node 0 (.node 0 TsepV03_1_12 TsepV03_1_13) (.node 0 TsepV03_1_14 TsepV03_1_15))))

theorem chksepV03_1 : checkGA 128 GsepV03_1 TsepV03_1 boxsepV03_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV03_1_0 csepV03_1_1) (checkGA_node csepV03_1_2 csepV03_1_3)) (checkGA_node (checkGA_node csepV03_1_4 csepV03_1_5) (checkGA_node csepV03_1_6 csepV03_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV03_1_8 csepV03_1_9) (checkGA_node csepV03_1_10 csepV03_1_11)) (checkGA_node (checkGA_node csepV03_1_12 csepV03_1_13) (checkGA_node csepV03_1_14 csepV03_1_15))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV03`**, proved in Lean by the kernel (1364 affine leaf boxes). -/
theorem sepV03 :
    SepIneq KV03 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV03 hiV03 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV03) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV03_0 TsepV03_0 boxsepV03_0 chksepV03_0 [ρ, t]
      (by simp only [boxsepV03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV03_1 TsepV03_1 boxsepV03_1 chksepV03_1 [ρ, t]
      (by simp only [boxsepV03_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV03_0 : Tree :=
  TjuncV03_0_0

theorem chkjuncV03_0 : checkGA 128 GjuncV03_0 TjuncV03_0 boxjuncV03_0 = true :=
  cjuncV03_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV03`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncV03 :
    VJuncIneq KV03 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV03 hiV03 pvV03 mV03 :=
  Fam.vJunc_of (K := KV03) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV03_0 TjuncV03_0 boxjuncV03_0 chkjuncV03_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV03_0 : Tree :=
  (.node 0 TregionV03_0_0 TregionV03_0_1)

theorem chkregionV03_0 : checkGA 128 GregionV03_0 TregionV03_0 boxregionV03_0 = true :=
  (checkGA_node cregionV03_0_0 cregionV03_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV03`**, proved in Lean by the kernel (109 affine leaf boxes). -/
theorem regionV03 :
    VRegionIneq KV03 tubeT6A_hi.c tubeT6A_hi.θ' pvV03 mV03 hiV03 sgV03 :=
  Fam.vRegion_of (K := KV03) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV03_0 TregionV03_0 boxregionV03_0 chkregionV03_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV04_0 : Tree :=
  (.node 1 TsepV04_0_0 (.node 0 TsepV04_0_1 TsepV04_0_2))

theorem chksepV04_0 : checkGA 128 GsepV04_0 TsepV04_0 boxsepV04_0 = true :=
  (checkGA_node csepV04_0_0 (checkGA_node csepV04_0_1 csepV04_0_2))

def TsepV04_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV04_1_0 TsepV04_1_1) (.node 0 TsepV04_1_2 TsepV04_1_3)) (.node 0 (.node 0 TsepV04_1_4 TsepV04_1_5) (.node 0 TsepV04_1_6 TsepV04_1_7))) (.node 0 (.node 0 (.node 0 TsepV04_1_8 TsepV04_1_9) (.node 0 TsepV04_1_10 TsepV04_1_11)) (.node 0 (.node 0 TsepV04_1_12 TsepV04_1_13) (.node 0 TsepV04_1_14 TsepV04_1_15))))

theorem chksepV04_1 : checkGA 128 GsepV04_1 TsepV04_1 boxsepV04_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV04_1_0 csepV04_1_1) (checkGA_node csepV04_1_2 csepV04_1_3)) (checkGA_node (checkGA_node csepV04_1_4 csepV04_1_5) (checkGA_node csepV04_1_6 csepV04_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV04_1_8 csepV04_1_9) (checkGA_node csepV04_1_10 csepV04_1_11)) (checkGA_node (checkGA_node csepV04_1_12 csepV04_1_13) (checkGA_node csepV04_1_14 csepV04_1_15))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV04`**, proved in Lean by the kernel (1476 affine leaf boxes). -/
theorem sepV04 :
    SepIneq KV04 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV04 hiV04 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV04) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV04_0 TsepV04_0 boxsepV04_0 chksepV04_0 [ρ, t]
      (by simp only [boxsepV04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV04_1 TsepV04_1 boxsepV04_1 chksepV04_1 [ρ, t]
      (by simp only [boxsepV04_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV04_0 : Tree :=
  TjuncV04_0_0

theorem chkjuncV04_0 : checkGA 128 GjuncV04_0 TjuncV04_0 boxjuncV04_0 = true :=
  cjuncV04_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV04`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncV04 :
    VJuncIneq KV04 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV04 hiV04 pvV04 mV04 :=
  Fam.vJunc_of (K := KV04) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV04_0 TjuncV04_0 boxjuncV04_0 chkjuncV04_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV04_0 : Tree :=
  (.node 0 TregionV04_0_0 TregionV04_0_1)

theorem chkregionV04_0 : checkGA 128 GregionV04_0 TregionV04_0 boxregionV04_0 = true :=
  (checkGA_node cregionV04_0_0 cregionV04_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV04`**, proved in Lean by the kernel (107 affine leaf boxes). -/
theorem regionV04 :
    VRegionIneq KV04 tubeT6A_hi.c tubeT6A_hi.θ' pvV04 mV04 hiV04 sgV04 :=
  Fam.vRegion_of (K := KV04) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV04_0 TregionV04_0 boxregionV04_0 chkregionV04_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV05_0 : Tree :=
  (.node 1 TsepV05_0_0 (.node 0 TsepV05_0_1 TsepV05_0_2))

theorem chksepV05_0 : checkGA 128 GsepV05_0 TsepV05_0 boxsepV05_0 = true :=
  (checkGA_node csepV05_0_0 (checkGA_node csepV05_0_1 csepV05_0_2))

def TsepV05_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV05_1_0 TsepV05_1_1) (.node 0 TsepV05_1_2 TsepV05_1_3)) (.node 0 (.node 0 TsepV05_1_4 TsepV05_1_5) (.node 0 TsepV05_1_6 TsepV05_1_7))) (.node 0 (.node 0 (.node 0 TsepV05_1_8 TsepV05_1_9) (.node 0 TsepV05_1_10 TsepV05_1_11)) (.node 0 (.node 0 TsepV05_1_12 TsepV05_1_13) (.node 0 TsepV05_1_14 TsepV05_1_15))))

theorem chksepV05_1 : checkGA 128 GsepV05_1 TsepV05_1 boxsepV05_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV05_1_0 csepV05_1_1) (checkGA_node csepV05_1_2 csepV05_1_3)) (checkGA_node (checkGA_node csepV05_1_4 csepV05_1_5) (checkGA_node csepV05_1_6 csepV05_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV05_1_8 csepV05_1_9) (checkGA_node csepV05_1_10 csepV05_1_11)) (checkGA_node (checkGA_node csepV05_1_12 csepV05_1_13) (checkGA_node csepV05_1_14 csepV05_1_15))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV05`**, proved in Lean by the kernel (1471 affine leaf boxes). -/
theorem sepV05 :
    SepIneq KV05 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV05 hiV05 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV05) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV05_0 TsepV05_0 boxsepV05_0 chksepV05_0 [ρ, t]
      (by simp only [boxsepV05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV05_1 TsepV05_1 boxsepV05_1 chksepV05_1 [ρ, t]
      (by simp only [boxsepV05_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV05_0 : Tree :=
  TjuncV05_0_0

theorem chkjuncV05_0 : checkGA 128 GjuncV05_0 TjuncV05_0 boxjuncV05_0 = true :=
  cjuncV05_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV05`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncV05 :
    VJuncIneq KV05 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV05 hiV05 pvV05 mV05 :=
  Fam.vJunc_of (K := KV05) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV05_0 TjuncV05_0 boxjuncV05_0 chkjuncV05_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV05_0 : Tree :=
  (.node 0 TregionV05_0_0 TregionV05_0_1)

theorem chkregionV05_0 : checkGA 128 GregionV05_0 TregionV05_0 boxregionV05_0 = true :=
  (checkGA_node cregionV05_0_0 cregionV05_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV05`**, proved in Lean by the kernel (115 affine leaf boxes). -/
theorem regionV05 :
    VRegionIneq KV05 tubeT6A_hi.c tubeT6A_hi.θ' pvV05 mV05 hiV05 sgV05 :=
  Fam.vRegion_of (K := KV05) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV05_0 TregionV05_0 boxregionV05_0 chkregionV05_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepV06_0 : Tree :=
  (.node 1 TsepV06_0_0 (.node 0 TsepV06_0_1 (.node 1 TsepV06_0_2 TsepV06_0_3)))

theorem chksepV06_0 : checkGA 128 GsepV06_0 TsepV06_0 boxsepV06_0 = true :=
  (checkGA_node csepV06_0_0 (checkGA_node csepV06_0_1 (checkGA_node csepV06_0_2 csepV06_0_3)))

def TsepV06_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 TsepV06_1_0 TsepV06_1_1) (.node 0 TsepV06_1_2 TsepV06_1_3)) (.node 0 (.node 0 TsepV06_1_4 TsepV06_1_5) (.node 0 TsepV06_1_6 TsepV06_1_7))) (.node 0 (.node 0 (.node 0 TsepV06_1_8 TsepV06_1_9) (.node 0 TsepV06_1_10 TsepV06_1_11)) (.node 0 (.node 0 TsepV06_1_12 TsepV06_1_13) (.node 0 TsepV06_1_14 TsepV06_1_15))))

theorem chksepV06_1 : checkGA 128 GsepV06_1 TsepV06_1 boxsepV06_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepV06_1_0 csepV06_1_1) (checkGA_node csepV06_1_2 csepV06_1_3)) (checkGA_node (checkGA_node csepV06_1_4 csepV06_1_5) (checkGA_node csepV06_1_6 csepV06_1_7))) (checkGA_node (checkGA_node (checkGA_node csepV06_1_8 csepV06_1_9) (checkGA_node csepV06_1_10 csepV06_1_11)) (checkGA_node (checkGA_node csepV06_1_12 csepV06_1_13) (checkGA_node csepV06_1_14 csepV06_1_15))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepV06`**, proved in Lean by the kernel (1526 affine leaf boxes). -/
theorem sepV06 :
    SepIneq KV06 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV06 hiV06 tubeT6S_hi.pmax :=
  Fam.sep_of (K := KV06) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepV06_0 TsepV06_0 boxsepV06_0 chksepV06_0 [ρ, t]
      (by simp only [boxsepV06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepV06_1 TsepV06_1 boxsepV06_1 chksepV06_1 [ρ, t]
      (by simp only [boxsepV06_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncV06_0 : Tree :=
  TjuncV06_0_0

theorem chkjuncV06_0 : checkGA 128 GjuncV06_0 TjuncV06_0 boxjuncV06_0 = true :=
  cjuncV06_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncV06`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncV06 :
    VJuncIneq KV06 tubeT6S_hi.c tubeT6A_hi.c tubeT6S_hi.θ' tubeT6A_hi.θ' loV06 hiV06 pvV06 mV06 :=
  Fam.vJunc_of (K := KV06) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncV06_0 TjuncV06_0 boxjuncV06_0 chkjuncV06_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncV06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionV06_0 : Tree :=
  TregionV06_0_0

theorem chkregionV06_0 : checkGA 128 GregionV06_0 TregionV06_0 boxregionV06_0 = true :=
  cregionV06_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionV06`**, proved in Lean by the kernel (49 affine leaf boxes). -/
theorem regionV06 :
    VRegionIneq KV06 tubeT6A_hi.c tubeT6A_hi.θ' pvV06 mV06 hiV06 sgV06 :=
  Fam.vRegion_of (K := KV06) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionV06_0 TregionV06_0 boxregionV06_0 chkregionV06_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionV06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Orbit
