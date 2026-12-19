import RevealingRR.CertCheckOrbitPartC0_0
import RevealingRR.CertCheckOrbitPartC0_1
import RevealingRR.CertCheckOrbitPartC0_2

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C0: the field theorems

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Assembly of the chunk theorems (`checkGA_node`) and the field theorems.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepC00_0 : Tree :=
  (.node 0 TsepC00_0_0 TsepC00_0_1)

theorem chksepC00_0 : checkGA 128 GsepC00_0 TsepC00_0 boxsepC00_0 = true :=
  (checkGA_node csepC00_0_0 csepC00_0_1)

def TsepC00_1 : Tree :=
  (.node 0 (.node 1 (.node 0 TsepC00_1_0 TsepC00_1_1) TsepC00_1_2) (.node 1 (.node 0 TsepC00_1_3 TsepC00_1_4) TsepC00_1_5))

theorem chksepC00_1 : checkGA 128 GsepC00_1 TsepC00_1 boxsepC00_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC00_1_0 csepC00_1_1) csepC00_1_2) (checkGA_node (checkGA_node csepC00_1_3 csepC00_1_4) csepC00_1_5))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC00`**, proved in Lean by the kernel (370 affine leaf boxes). -/
theorem sepC00 :
    SepIneq KC00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC00 hiC00 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC00) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC00_0 TsepC00_0 boxsepC00_0 chksepC00_0 [ρ, t]
      (by simp only [boxsepC00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC00_1 TsepC00_1 boxsepC00_1 chksepC00_1 [ρ, t]
      (by simp only [boxsepC00_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC00_0 : Tree :=
  TjuncC00_0_0

theorem chkjuncC00_0 : checkGA 128 GjuncC00_0 TjuncC00_0 boxjuncC00_0 = true :=
  cjuncC00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC00`**, proved in Lean by the kernel (2 affine leaf boxes). -/
theorem juncC00 :
    VJuncIneq KC00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC00 hiC00 pvC00 mC00 :=
  Fam.vJunc_of (K := KC00) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC00_0 TjuncC00_0 boxjuncC00_0 chkjuncC00_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC00_0 : Tree :=
  TregionC00_0_0

theorem chkregionC00_0 : checkGA 128 GregionC00_0 TregionC00_0 boxregionC00_0 = true :=
  cregionC00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC00`**, proved in Lean by the kernel (35 affine leaf boxes). -/
theorem regionC00 :
    VRegionIneq KC00 tubeT6A_lo.c tubeT6A_lo.θ' pvC00 mC00 hiC00 sgC00 :=
  Fam.vRegion_of (K := KC00) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC00_0 TregionC00_0 boxregionC00_0 chkregionC00_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC01_0 : Tree :=
  (.node 0 TsepC01_0_0 TsepC01_0_1)

theorem chksepC01_0 : checkGA 128 GsepC01_0 TsepC01_0 boxsepC01_0 = true :=
  (checkGA_node csepC01_0_0 csepC01_0_1)

def TsepC01_1 : Tree :=
  (.node 0 (.node 1 (.node 0 TsepC01_1_0 TsepC01_1_1) TsepC01_1_2) (.node 1 (.node 0 TsepC01_1_3 TsepC01_1_4) TsepC01_1_5))

theorem chksepC01_1 : checkGA 128 GsepC01_1 TsepC01_1 boxsepC01_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC01_1_0 csepC01_1_1) csepC01_1_2) (checkGA_node (checkGA_node csepC01_1_3 csepC01_1_4) csepC01_1_5))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC01`**, proved in Lean by the kernel (380 affine leaf boxes). -/
theorem sepC01 :
    SepIneq KC01 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC01 hiC01 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC01) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC01_0 TsepC01_0 boxsepC01_0 chksepC01_0 [ρ, t]
      (by simp only [boxsepC01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC01_1 TsepC01_1 boxsepC01_1 chksepC01_1 [ρ, t]
      (by simp only [boxsepC01_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC01_0 : Tree :=
  TjuncC01_0_0

theorem chkjuncC01_0 : checkGA 128 GjuncC01_0 TjuncC01_0 boxjuncC01_0 = true :=
  cjuncC01_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC01`**, proved in Lean by the kernel (2 affine leaf boxes). -/
theorem juncC01 :
    VJuncIneq KC01 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC01 hiC01 pvC01 mC01 :=
  Fam.vJunc_of (K := KC01) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC01_0 TjuncC01_0 boxjuncC01_0 chkjuncC01_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC01_0 : Tree :=
  TregionC01_0_0

theorem chkregionC01_0 : checkGA 128 GregionC01_0 TregionC01_0 boxregionC01_0 = true :=
  cregionC01_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC01`**, proved in Lean by the kernel (23 affine leaf boxes). -/
theorem regionC01 :
    VRegionIneq KC01 tubeT6A_lo.c tubeT6A_lo.θ' pvC01 mC01 hiC01 sgC01 :=
  Fam.vRegion_of (K := KC01) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC01_0 TregionC01_0 boxregionC01_0 chkregionC01_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC01_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC02_0 : Tree :=
  TsepC02_0_0

theorem chksepC02_0 : checkGA 128 GsepC02_0 TsepC02_0 boxsepC02_0 = true :=
  csepC02_0_0

def TsepC02_1 : Tree :=
  (.node 0 (.node 1 (.node 0 TsepC02_1_0 TsepC02_1_1) TsepC02_1_2) (.node 1 (.node 0 TsepC02_1_3 TsepC02_1_4) TsepC02_1_5))

theorem chksepC02_1 : checkGA 128 GsepC02_1 TsepC02_1 boxsepC02_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC02_1_0 csepC02_1_1) csepC02_1_2) (checkGA_node (checkGA_node csepC02_1_3 csepC02_1_4) csepC02_1_5))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC02`**, proved in Lean by the kernel (365 affine leaf boxes). -/
theorem sepC02 :
    SepIneq KC02 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC02 hiC02 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC02) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC02_0 TsepC02_0 boxsepC02_0 chksepC02_0 [ρ, t]
      (by simp only [boxsepC02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC02_1 TsepC02_1 boxsepC02_1 chksepC02_1 [ρ, t]
      (by simp only [boxsepC02_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC02_0 : Tree :=
  TjuncC02_0_0

theorem chkjuncC02_0 : checkGA 128 GjuncC02_0 TjuncC02_0 boxjuncC02_0 = true :=
  cjuncC02_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC02`**, proved in Lean by the kernel (2 affine leaf boxes). -/
theorem juncC02 :
    VJuncIneq KC02 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC02 hiC02 pvC02 mC02 :=
  Fam.vJunc_of (K := KC02) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC02_0 TjuncC02_0 boxjuncC02_0 chkjuncC02_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC02_0 : Tree :=
  TregionC02_0_0

theorem chkregionC02_0 : checkGA 128 GregionC02_0 TregionC02_0 boxregionC02_0 = true :=
  cregionC02_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC02`**, proved in Lean by the kernel (20 affine leaf boxes). -/
theorem regionC02 :
    VRegionIneq KC02 tubeT6A_lo.c tubeT6A_lo.θ' pvC02 mC02 hiC02 sgC02 :=
  Fam.vRegion_of (K := KC02) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC02_0 TregionC02_0 boxregionC02_0 chkregionC02_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC02_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC03_0 : Tree :=
  TsepC03_0_0

theorem chksepC03_0 : checkGA 128 GsepC03_0 TsepC03_0 boxsepC03_0 = true :=
  csepC03_0_0

def TsepC03_1 : Tree :=
  (.node 0 (.node 1 (.node 0 TsepC03_1_0 (.node 0 TsepC03_1_1 TsepC03_1_2)) TsepC03_1_3) (.node 1 (.node 0 TsepC03_1_4 TsepC03_1_5) TsepC03_1_6))

theorem chksepC03_1 : checkGA 128 GsepC03_1 TsepC03_1 boxsepC03_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC03_1_0 (checkGA_node csepC03_1_1 csepC03_1_2)) csepC03_1_3) (checkGA_node (checkGA_node csepC03_1_4 csepC03_1_5) csepC03_1_6))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC03`**, proved in Lean by the kernel (428 affine leaf boxes). -/
theorem sepC03 :
    SepIneq KC03 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC03 hiC03 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC03) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC03_0 TsepC03_0 boxsepC03_0 chksepC03_0 [ρ, t]
      (by simp only [boxsepC03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC03_1 TsepC03_1 boxsepC03_1 chksepC03_1 [ρ, t]
      (by simp only [boxsepC03_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC03_0 : Tree :=
  TjuncC03_0_0

theorem chkjuncC03_0 : checkGA 128 GjuncC03_0 TjuncC03_0 boxjuncC03_0 = true :=
  cjuncC03_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC03`**, proved in Lean by the kernel (2 affine leaf boxes). -/
theorem juncC03 :
    VJuncIneq KC03 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC03 hiC03 pvC03 mC03 :=
  Fam.vJunc_of (K := KC03) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC03_0 TjuncC03_0 boxjuncC03_0 chkjuncC03_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC03_0 : Tree :=
  TregionC03_0_0

theorem chkregionC03_0 : checkGA 128 GregionC03_0 TregionC03_0 boxregionC03_0 = true :=
  cregionC03_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC03`**, proved in Lean by the kernel (19 affine leaf boxes). -/
theorem regionC03 :
    VRegionIneq KC03 tubeT6A_lo.c tubeT6A_lo.θ' pvC03 mC03 hiC03 sgC03 :=
  Fam.vRegion_of (K := KC03) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC03_0 TregionC03_0 boxregionC03_0 chkregionC03_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC03_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC04_0 : Tree :=
  TsepC04_0_0

theorem chksepC04_0 : checkGA 128 GsepC04_0 TsepC04_0 boxsepC04_0 = true :=
  csepC04_0_0

def TsepC04_1 : Tree :=
  (.node 0 (.node 0 TsepC04_1_0 (.node 1 (.node 0 TsepC04_1_1 TsepC04_1_2) TsepC04_1_3)) (.node 0 (.node 1 (.node 0 TsepC04_1_4 TsepC04_1_5) TsepC04_1_6) TsepC04_1_7))

theorem chksepC04_1 : checkGA 128 GsepC04_1 TsepC04_1 boxsepC04_1 = true :=
  (checkGA_node (checkGA_node csepC04_1_0 (checkGA_node (checkGA_node csepC04_1_1 csepC04_1_2) csepC04_1_3)) (checkGA_node (checkGA_node (checkGA_node csepC04_1_4 csepC04_1_5) csepC04_1_6) csepC04_1_7))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC04`**, proved in Lean by the kernel (481 affine leaf boxes). -/
theorem sepC04 :
    SepIneq KC04 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC04 hiC04 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC04) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC04_0 TsepC04_0 boxsepC04_0 chksepC04_0 [ρ, t]
      (by simp only [boxsepC04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC04_1 TsepC04_1 boxsepC04_1 chksepC04_1 [ρ, t]
      (by simp only [boxsepC04_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC04_0 : Tree :=
  TjuncC04_0_0

theorem chkjuncC04_0 : checkGA 128 GjuncC04_0 TjuncC04_0 boxjuncC04_0 = true :=
  cjuncC04_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC04`**, proved in Lean by the kernel (4 affine leaf boxes). -/
theorem juncC04 :
    VJuncIneq KC04 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC04 hiC04 pvC04 mC04 :=
  Fam.vJunc_of (K := KC04) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC04_0 TjuncC04_0 boxjuncC04_0 chkjuncC04_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC04_0 : Tree :=
  TregionC04_0_0

theorem chkregionC04_0 : checkGA 128 GregionC04_0 TregionC04_0 boxregionC04_0 = true :=
  cregionC04_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC04`**, proved in Lean by the kernel (29 affine leaf boxes). -/
theorem regionC04 :
    VRegionIneq KC04 tubeT6A_lo.c tubeT6A_lo.θ' pvC04 mC04 hiC04 sgC04 :=
  Fam.vRegion_of (K := KC04) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC04_0 TregionC04_0 boxregionC04_0 chkregionC04_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC04_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC05_0 : Tree :=
  (.node 0 TsepC05_0_0 TsepC05_0_1)

theorem chksepC05_0 : checkGA 128 GsepC05_0 TsepC05_0 boxsepC05_0 = true :=
  (checkGA_node csepC05_0_0 csepC05_0_1)

def TsepC05_1 : Tree :=
  (.node 0 (.node 0 TsepC05_1_0 (.node 1 (.node 0 TsepC05_1_1 (.node 0 TsepC05_1_2 TsepC05_1_3)) TsepC05_1_4)) (.node 0 (.node 1 (.node 0 TsepC05_1_5 TsepC05_1_6) TsepC05_1_7) TsepC05_1_8))

theorem chksepC05_1 : checkGA 128 GsepC05_1 TsepC05_1 boxsepC05_1 = true :=
  (checkGA_node (checkGA_node csepC05_1_0 (checkGA_node (checkGA_node csepC05_1_1 (checkGA_node csepC05_1_2 csepC05_1_3)) csepC05_1_4)) (checkGA_node (checkGA_node (checkGA_node csepC05_1_5 csepC05_1_6) csepC05_1_7) csepC05_1_8))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC05`**, proved in Lean by the kernel (547 affine leaf boxes). -/
theorem sepC05 :
    SepIneq KC05 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC05 hiC05 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC05) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC05_0 TsepC05_0 boxsepC05_0 chksepC05_0 [ρ, t]
      (by simp only [boxsepC05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC05_1 TsepC05_1 boxsepC05_1 chksepC05_1 [ρ, t]
      (by simp only [boxsepC05_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC05_0 : Tree :=
  TjuncC05_0_0

theorem chkjuncC05_0 : checkGA 128 GjuncC05_0 TjuncC05_0 boxjuncC05_0 = true :=
  cjuncC05_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC05`**, proved in Lean by the kernel (4 affine leaf boxes). -/
theorem juncC05 :
    VJuncIneq KC05 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC05 hiC05 pvC05 mC05 :=
  Fam.vJunc_of (K := KC05) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC05_0 TjuncC05_0 boxjuncC05_0 chkjuncC05_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC05_0 : Tree :=
  TregionC05_0_0

theorem chkregionC05_0 : checkGA 128 GregionC05_0 TregionC05_0 boxregionC05_0 = true :=
  cregionC05_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC05`**, proved in Lean by the kernel (35 affine leaf boxes). -/
theorem regionC05 :
    VRegionIneq KC05 tubeT6A_lo.c tubeT6A_lo.θ' pvC05 mC05 hiC05 sgC05 :=
  Fam.vRegion_of (K := KC05) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC05_0 TregionC05_0 boxregionC05_0 chkregionC05_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC05_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC06_0 : Tree :=
  (.node 0 TsepC06_0_0 TsepC06_0_1)

theorem chksepC06_0 : checkGA 128 GsepC06_0 TsepC06_0 boxsepC06_0 = true :=
  (checkGA_node csepC06_0_0 csepC06_0_1)

def TsepC06_1 : Tree :=
  (.node 0 (.node 0 TsepC06_1_0 (.node 0 TsepC06_1_1 (.node 1 (.node 0 TsepC06_1_2 TsepC06_1_3) TsepC06_1_4))) (.node 0 (.node 0 (.node 1 (.node 0 TsepC06_1_5 TsepC06_1_6) TsepC06_1_7) TsepC06_1_8) TsepC06_1_9))

theorem chksepC06_1 : checkGA 128 GsepC06_1 TsepC06_1 boxsepC06_1 = true :=
  (checkGA_node (checkGA_node csepC06_1_0 (checkGA_node csepC06_1_1 (checkGA_node (checkGA_node csepC06_1_2 csepC06_1_3) csepC06_1_4))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepC06_1_5 csepC06_1_6) csepC06_1_7) csepC06_1_8) csepC06_1_9))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC06`**, proved in Lean by the kernel (644 affine leaf boxes). -/
theorem sepC06 :
    SepIneq KC06 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC06 hiC06 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC06) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC06_0 TsepC06_0 boxsepC06_0 chksepC06_0 [ρ, t]
      (by simp only [boxsepC06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC06_1 TsepC06_1 boxsepC06_1 chksepC06_1 [ρ, t]
      (by simp only [boxsepC06_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC06_0 : Tree :=
  TjuncC06_0_0

theorem chkjuncC06_0 : checkGA 128 GjuncC06_0 TjuncC06_0 boxjuncC06_0 = true :=
  cjuncC06_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC06`**, proved in Lean by the kernel (4 affine leaf boxes). -/
theorem juncC06 :
    VJuncIneq KC06 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC06 hiC06 pvC06 mC06 :=
  Fam.vJunc_of (K := KC06) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC06_0 TjuncC06_0 boxjuncC06_0 chkjuncC06_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC06_0 : Tree :=
  TregionC06_0_0

theorem chkregionC06_0 : checkGA 128 GregionC06_0 TregionC06_0 boxregionC06_0 = true :=
  cregionC06_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC06`**, proved in Lean by the kernel (46 affine leaf boxes). -/
theorem regionC06 :
    VRegionIneq KC06 tubeT6A_lo.c tubeT6A_lo.θ' pvC06 mC06 hiC06 sgC06 :=
  Fam.vRegion_of (K := KC06) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC06_0 TregionC06_0 boxregionC06_0 chkregionC06_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC06_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Orbit
