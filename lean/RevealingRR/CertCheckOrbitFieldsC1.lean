import RevealingRR.CertCheckOrbitPartC1_0
import RevealingRR.CertCheckOrbitPartC1_1
import RevealingRR.CertCheckOrbitPartC1_2
import RevealingRR.CertCheckOrbitPartC1_3
import RevealingRR.CertCheckOrbitPartC1_4
import RevealingRR.CertCheckOrbitPartC1_5
import RevealingRR.CertCheckOrbitPartC1_6
import RevealingRR.CertCheckOrbitPartC1_7
import RevealingRR.CertCheckOrbitPartC1_8
import RevealingRR.CertCheckOrbitPartC1_9
import RevealingRR.CertCheckOrbitPartC1_10
import RevealingRR.CertCheckOrbitPartC1_11

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C1: the field theorems

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Assembly of the chunk theorems (`checkGA_node`) and the field theorems.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepC07_0 : Tree :=
  (.node 0 TsepC07_0_0 TsepC07_0_1)

theorem chksepC07_0 : checkGA 128 GsepC07_0 TsepC07_0 boxsepC07_0 = true :=
  (checkGA_node csepC07_0_0 csepC07_0_1)

def TsepC07_1 : Tree :=
  (.node 0 (.node 0 TsepC07_1_0 (.node 0 TsepC07_1_1 (.node 1 (.node 0 TsepC07_1_2 TsepC07_1_3) TsepC07_1_4))) (.node 0 (.node 0 (.node 1 (.node 0 TsepC07_1_5 TsepC07_1_6) TsepC07_1_7) TsepC07_1_8) TsepC07_1_9))

theorem chksepC07_1 : checkGA 128 GsepC07_1 TsepC07_1 boxsepC07_1 = true :=
  (checkGA_node (checkGA_node csepC07_1_0 (checkGA_node csepC07_1_1 (checkGA_node (checkGA_node csepC07_1_2 csepC07_1_3) csepC07_1_4))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepC07_1_5 csepC07_1_6) csepC07_1_7) csepC07_1_8) csepC07_1_9))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC07`**, proved in Lean by the kernel (774 affine leaf boxes). -/
theorem sepC07 :
    SepIneq KC07 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC07 hiC07 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC07) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC07_0 TsepC07_0 boxsepC07_0 chksepC07_0 [ρ, t]
      (by simp only [boxsepC07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC07_1 TsepC07_1 boxsepC07_1 chksepC07_1 [ρ, t]
      (by simp only [boxsepC07_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC07_0 : Tree :=
  TjuncC07_0_0

theorem chkjuncC07_0 : checkGA 128 GjuncC07_0 TjuncC07_0 boxjuncC07_0 = true :=
  cjuncC07_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC07`**, proved in Lean by the kernel (4 affine leaf boxes). -/
theorem juncC07 :
    VJuncIneq KC07 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC07 hiC07 pvC07 mC07 :=
  Fam.vJunc_of (K := KC07) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC07_0 TjuncC07_0 boxjuncC07_0 chkjuncC07_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC07_0 : Tree :=
  TregionC07_0_0

theorem chkregionC07_0 : checkGA 128 GregionC07_0 TregionC07_0 boxregionC07_0 = true :=
  cregionC07_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC07`**, proved in Lean by the kernel (59 affine leaf boxes). -/
theorem regionC07 :
    VRegionIneq KC07 tubeT6A_lo.c tubeT6A_lo.θ' pvC07 mC07 hiC07 sgC07 :=
  Fam.vRegion_of (K := KC07) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC07_0 TregionC07_0 boxregionC07_0 chkregionC07_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC07_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC08_0 : Tree :=
  (.node 0 TsepC08_0_0 TsepC08_0_1)

theorem chksepC08_0 : checkGA 128 GsepC08_0 TsepC08_0 boxsepC08_0 = true :=
  (checkGA_node csepC08_0_0 csepC08_0_1)

def TsepC08_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC08_1_0 TsepC08_1_1) (.node 0 (.node 0 TsepC08_1_2 TsepC08_1_3) (.node 0 TsepC08_1_4 TsepC08_1_5))) (.node 0 (.node 0 (.node 0 TsepC08_1_6 TsepC08_1_7) TsepC08_1_8) TsepC08_1_9))

theorem chksepC08_1 : checkGA 128 GsepC08_1 TsepC08_1 boxsepC08_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC08_1_0 csepC08_1_1) (checkGA_node (checkGA_node csepC08_1_2 csepC08_1_3) (checkGA_node csepC08_1_4 csepC08_1_5))) (checkGA_node (checkGA_node (checkGA_node csepC08_1_6 csepC08_1_7) csepC08_1_8) csepC08_1_9))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC08`**, proved in Lean by the kernel (854 affine leaf boxes). -/
theorem sepC08 :
    SepIneq KC08 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC08 hiC08 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC08) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC08_0 TsepC08_0 boxsepC08_0 chksepC08_0 [ρ, t]
      (by simp only [boxsepC08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC08_1 TsepC08_1 boxsepC08_1 chksepC08_1 [ρ, t]
      (by simp only [boxsepC08_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC08_0 : Tree :=
  TjuncC08_0_0

theorem chkjuncC08_0 : checkGA 128 GjuncC08_0 TjuncC08_0 boxjuncC08_0 = true :=
  cjuncC08_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC08`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncC08 :
    VJuncIneq KC08 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC08 hiC08 pvC08 mC08 :=
  Fam.vJunc_of (K := KC08) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC08_0 TjuncC08_0 boxjuncC08_0 chkjuncC08_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC08_0 : Tree :=
  TregionC08_0_0

theorem chkregionC08_0 : checkGA 128 GregionC08_0 TregionC08_0 boxregionC08_0 = true :=
  cregionC08_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC08`**, proved in Lean by the kernel (89 affine leaf boxes). -/
theorem regionC08 :
    VRegionIneq KC08 tubeT6A_lo.c tubeT6A_lo.θ' pvC08 mC08 hiC08 sgC08 :=
  Fam.vRegion_of (K := KC08) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC08_0 TregionC08_0 boxregionC08_0 chkregionC08_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC08_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC09_0 : Tree :=
  (.node 0 TsepC09_0_0 TsepC09_0_1)

theorem chksepC09_0 : checkGA 128 GsepC09_0 TsepC09_0 boxsepC09_0 = true :=
  (checkGA_node csepC09_0_0 csepC09_0_1)

def TsepC09_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC09_1_0 TsepC09_1_1) (.node 0 (.node 0 TsepC09_1_2 TsepC09_1_3) (.node 0 (.node 1 TsepC09_1_4 TsepC09_1_5) (.node 1 (.node 0 TsepC09_1_6 TsepC09_1_7) TsepC09_1_8)))) (.node 0 (.node 0 (.node 0 TsepC09_1_9 TsepC09_1_10) (.node 0 TsepC09_1_11 TsepC09_1_12)) (.node 0 TsepC09_1_13 TsepC09_1_14)))

theorem chksepC09_1 : checkGA 128 GsepC09_1 TsepC09_1 boxsepC09_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC09_1_0 csepC09_1_1) (checkGA_node (checkGA_node csepC09_1_2 csepC09_1_3) (checkGA_node (checkGA_node csepC09_1_4 csepC09_1_5) (checkGA_node (checkGA_node csepC09_1_6 csepC09_1_7) csepC09_1_8)))) (checkGA_node (checkGA_node (checkGA_node csepC09_1_9 csepC09_1_10) (checkGA_node csepC09_1_11 csepC09_1_12)) (checkGA_node csepC09_1_13 csepC09_1_14)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC09`**, proved in Lean by the kernel (994 affine leaf boxes). -/
theorem sepC09 :
    SepIneq KC09 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC09 hiC09 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC09) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC09_0 TsepC09_0 boxsepC09_0 chksepC09_0 [ρ, t]
      (by simp only [boxsepC09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC09_1 TsepC09_1 boxsepC09_1 chksepC09_1 [ρ, t]
      (by simp only [boxsepC09_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC09_0 : Tree :=
  TjuncC09_0_0

theorem chkjuncC09_0 : checkGA 128 GjuncC09_0 TjuncC09_0 boxjuncC09_0 = true :=
  cjuncC09_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC09`**, proved in Lean by the kernel (8 affine leaf boxes). -/
theorem juncC09 :
    VJuncIneq KC09 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC09 hiC09 pvC09 mC09 :=
  Fam.vJunc_of (K := KC09) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC09_0 TjuncC09_0 boxjuncC09_0 chkjuncC09_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC09_0 : Tree :=
  (.node 0 TregionC09_0_0 TregionC09_0_1)

theorem chkregionC09_0 : checkGA 128 GregionC09_0 TregionC09_0 boxregionC09_0 = true :=
  (checkGA_node cregionC09_0_0 cregionC09_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC09`**, proved in Lean by the kernel (107 affine leaf boxes). -/
theorem regionC09 :
    VRegionIneq KC09 tubeT6A_lo.c tubeT6A_lo.θ' pvC09 mC09 hiC09 sgC09 :=
  Fam.vRegion_of (K := KC09) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC09_0 TregionC09_0 boxregionC09_0 chkregionC09_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC09_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC10_0 : Tree :=
  (.node 0 TsepC10_0_0 TsepC10_0_1)

theorem chksepC10_0 : checkGA 128 GsepC10_0 TsepC10_0 boxsepC10_0 = true :=
  (checkGA_node csepC10_0_0 csepC10_0_1)

def TsepC10_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC10_1_0 TsepC10_1_1) (.node 0 (.node 0 TsepC10_1_2 TsepC10_1_3) (.node 0 (.node 1 (.node 0 TsepC10_1_4 TsepC10_1_5) TsepC10_1_6) (.node 1 (.node 0 TsepC10_1_7 TsepC10_1_8) TsepC10_1_9)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 TsepC10_1_10 TsepC10_1_11) TsepC10_1_12) TsepC10_1_13) (.node 0 TsepC10_1_14 TsepC10_1_15)) (.node 0 TsepC10_1_16 TsepC10_1_17)))

theorem chksepC10_1 : checkGA 128 GsepC10_1 TsepC10_1 boxsepC10_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC10_1_0 csepC10_1_1) (checkGA_node (checkGA_node csepC10_1_2 csepC10_1_3) (checkGA_node (checkGA_node (checkGA_node csepC10_1_4 csepC10_1_5) csepC10_1_6) (checkGA_node (checkGA_node csepC10_1_7 csepC10_1_8) csepC10_1_9)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepC10_1_10 csepC10_1_11) csepC10_1_12) csepC10_1_13) (checkGA_node csepC10_1_14 csepC10_1_15)) (checkGA_node csepC10_1_16 csepC10_1_17)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC10`**, proved in Lean by the kernel (1135 affine leaf boxes). -/
theorem sepC10 :
    SepIneq KC10 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC10 hiC10 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC10) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC10_0 TsepC10_0 boxsepC10_0 chksepC10_0 [ρ, t]
      (by simp only [boxsepC10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC10_1 TsepC10_1 boxsepC10_1 chksepC10_1 [ρ, t]
      (by simp only [boxsepC10_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC10_0 : Tree :=
  TjuncC10_0_0

theorem chkjuncC10_0 : checkGA 128 GjuncC10_0 TjuncC10_0 boxjuncC10_0 = true :=
  cjuncC10_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC10`**, proved in Lean by the kernel (13 affine leaf boxes). -/
theorem juncC10 :
    VJuncIneq KC10 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC10 hiC10 pvC10 mC10 :=
  Fam.vJunc_of (K := KC10) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC10_0 TjuncC10_0 boxjuncC10_0 chkjuncC10_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC10_0 : Tree :=
  (.node 0 TregionC10_0_0 TregionC10_0_1)

theorem chkregionC10_0 : checkGA 128 GregionC10_0 TregionC10_0 boxregionC10_0 = true :=
  (checkGA_node cregionC10_0_0 cregionC10_0_1)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC10`**, proved in Lean by the kernel (163 affine leaf boxes). -/
theorem regionC10 :
    VRegionIneq KC10 tubeT6A_lo.c tubeT6A_lo.θ' pvC10 mC10 hiC10 sgC10 :=
  Fam.vRegion_of (K := KC10) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC10_0 TregionC10_0 boxregionC10_0 chkregionC10_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC10_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC11_0 : Tree :=
  (.node 0 TsepC11_0_0 TsepC11_0_1)

theorem chksepC11_0 : checkGA 128 GsepC11_0 TsepC11_0 boxsepC11_0 = true :=
  (checkGA_node csepC11_0_0 csepC11_0_1)

def TsepC11_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC11_1_0 TsepC11_1_1) (.node 0 (.node 0 TsepC11_1_2 TsepC11_1_3) (.node 0 (.node 0 TsepC11_1_4 TsepC11_1_5) (.node 0 TsepC11_1_6 TsepC11_1_7)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepC11_1_8 TsepC11_1_9) TsepC11_1_10) (.node 0 TsepC11_1_11 TsepC11_1_12)) (.node 0 TsepC11_1_13 TsepC11_1_14)))

theorem chksepC11_1 : checkGA 128 GsepC11_1 TsepC11_1 boxsepC11_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC11_1_0 csepC11_1_1) (checkGA_node (checkGA_node csepC11_1_2 csepC11_1_3) (checkGA_node (checkGA_node csepC11_1_4 csepC11_1_5) (checkGA_node csepC11_1_6 csepC11_1_7)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepC11_1_8 csepC11_1_9) csepC11_1_10) (checkGA_node csepC11_1_11 csepC11_1_12)) (checkGA_node csepC11_1_13 csepC11_1_14)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC11`**, proved in Lean by the kernel (1287 affine leaf boxes). -/
theorem sepC11 :
    SepIneq KC11 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC11 hiC11 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC11) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC11_0 TsepC11_0 boxsepC11_0 chksepC11_0 [ρ, t]
      (by simp only [boxsepC11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC11_1 TsepC11_1 boxsepC11_1 chksepC11_1 [ρ, t]
      (by simp only [boxsepC11_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC11_0 : Tree :=
  TjuncC11_0_0

theorem chkjuncC11_0 : checkGA 128 GjuncC11_0 TjuncC11_0 boxjuncC11_0 = true :=
  cjuncC11_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC11`**, proved in Lean by the kernel (16 affine leaf boxes). -/
theorem juncC11 :
    VJuncIneq KC11 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC11 hiC11 pvC11 mC11 :=
  Fam.vJunc_of (K := KC11) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC11_0 TjuncC11_0 boxjuncC11_0 chkjuncC11_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC11_0 : Tree :=
  (.node 0 (.node 1 TregionC11_0_0 (.node 0 TregionC11_0_1 TregionC11_0_2)) (.node 1 TregionC11_0_3 (.node 0 TregionC11_0_4 TregionC11_0_5)))

theorem chkregionC11_0 : checkGA 128 GregionC11_0 TregionC11_0 boxregionC11_0 = true :=
  (checkGA_node (checkGA_node cregionC11_0_0 (checkGA_node cregionC11_0_1 cregionC11_0_2)) (checkGA_node cregionC11_0_3 (checkGA_node cregionC11_0_4 cregionC11_0_5)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC11`**, proved in Lean by the kernel (268 affine leaf boxes). -/
theorem regionC11 :
    VRegionIneq KC11 tubeT6A_lo.c tubeT6A_lo.θ' pvC11 mC11 hiC11 sgC11 :=
  Fam.vRegion_of (K := KC11) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC11_0 TregionC11_0 boxregionC11_0 chkregionC11_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC11_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC12_0 : Tree :=
  (.node 0 TsepC12_0_0 TsepC12_0_1)

theorem chksepC12_0 : checkGA 128 GsepC12_0 TsepC12_0 boxsepC12_0 = true :=
  (checkGA_node csepC12_0_0 csepC12_0_1)

def TsepC12_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC12_1_0 (.node 0 TsepC12_1_1 TsepC12_1_2)) (.node 0 (.node 0 TsepC12_1_3 TsepC12_1_4) (.node 0 (.node 0 TsepC12_1_5 TsepC12_1_6) (.node 0 TsepC12_1_7 TsepC12_1_8)))) (.node 0 (.node 0 (.node 0 (.node 0 TsepC12_1_9 TsepC12_1_10) TsepC12_1_11) (.node 0 TsepC12_1_12 TsepC12_1_13)) (.node 0 (.node 0 TsepC12_1_14 TsepC12_1_15) TsepC12_1_16)))

theorem chksepC12_1 : checkGA 128 GsepC12_1 TsepC12_1 boxsepC12_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC12_1_0 (checkGA_node csepC12_1_1 csepC12_1_2)) (checkGA_node (checkGA_node csepC12_1_3 csepC12_1_4) (checkGA_node (checkGA_node csepC12_1_5 csepC12_1_6) (checkGA_node csepC12_1_7 csepC12_1_8)))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node csepC12_1_9 csepC12_1_10) csepC12_1_11) (checkGA_node csepC12_1_12 csepC12_1_13)) (checkGA_node (checkGA_node csepC12_1_14 csepC12_1_15) csepC12_1_16)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC12`**, proved in Lean by the kernel (1366 affine leaf boxes). -/
theorem sepC12 :
    SepIneq KC12 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC12 hiC12 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC12) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC12_0 TsepC12_0 boxsepC12_0 chksepC12_0 [ρ, t]
      (by simp only [boxsepC12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC12_1 TsepC12_1 boxsepC12_1 chksepC12_1 [ρ, t]
      (by simp only [boxsepC12_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC12_0 : Tree :=
  TjuncC12_0_0

theorem chkjuncC12_0 : checkGA 128 GjuncC12_0 TjuncC12_0 boxjuncC12_0 = true :=
  cjuncC12_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC12`**, proved in Lean by the kernel (19 affine leaf boxes). -/
theorem juncC12 :
    VJuncIneq KC12 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC12 hiC12 pvC12 mC12 :=
  Fam.vJunc_of (K := KC12) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC12_0 TjuncC12_0 boxjuncC12_0 chkjuncC12_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC12_0 : Tree :=
  (.node 0 (.node 1 TregionC12_0_0 (.node 0 TregionC12_0_1 (.node 1 TregionC12_0_2 (.node 0 TregionC12_0_3 TregionC12_0_4)))) (.node 1 TregionC12_0_5 (.node 0 (.node 1 TregionC12_0_6 (.node 0 TregionC12_0_7 TregionC12_0_8)) (.node 1 TregionC12_0_9 (.node 0 TregionC12_0_10 TregionC12_0_11)))))

theorem chkregionC12_0 : checkGA 128 GregionC12_0 TregionC12_0 boxregionC12_0 = true :=
  (checkGA_node (checkGA_node cregionC12_0_0 (checkGA_node cregionC12_0_1 (checkGA_node cregionC12_0_2 (checkGA_node cregionC12_0_3 cregionC12_0_4)))) (checkGA_node cregionC12_0_5 (checkGA_node (checkGA_node cregionC12_0_6 (checkGA_node cregionC12_0_7 cregionC12_0_8)) (checkGA_node cregionC12_0_9 (checkGA_node cregionC12_0_10 cregionC12_0_11)))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC12`**, proved in Lean by the kernel (479 affine leaf boxes). -/
theorem regionC12 :
    VRegionIneq KC12 tubeT6A_lo.c tubeT6A_lo.θ' pvC12 mC12 hiC12 sgC12 :=
  Fam.vRegion_of (K := KC12) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC12_0 TregionC12_0 boxregionC12_0 chkregionC12_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC12_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsepC13_0 : Tree :=
  (.node 0 (.node 1 TsepC13_0_0 (.node 0 TsepC13_0_1 TsepC13_0_2)) (.node 1 TsepC13_0_3 (.node 0 TsepC13_0_4 TsepC13_0_5)))

theorem chksepC13_0 : checkGA 128 GsepC13_0 TsepC13_0 boxsepC13_0 = true :=
  (checkGA_node (checkGA_node csepC13_0_0 (checkGA_node csepC13_0_1 csepC13_0_2)) (checkGA_node csepC13_0_3 (checkGA_node csepC13_0_4 csepC13_0_5)))

def TsepC13_1 : Tree :=
  (.node 0 (.node 0 (.node 0 TsepC13_1_0 (.node 0 TsepC13_1_1 TsepC13_1_2)) (.node 0 (.node 0 TsepC13_1_3 TsepC13_1_4) (.node 0 TsepC13_1_5 (.node 0 TsepC13_1_6 TsepC13_1_7)))) (.node 0 (.node 0 (.node 0 TsepC13_1_8 TsepC13_1_9) (.node 0 TsepC13_1_10 TsepC13_1_11)) (.node 0 (.node 0 TsepC13_1_12 TsepC13_1_13) TsepC13_1_14)))

theorem chksepC13_1 : checkGA 128 GsepC13_1 TsepC13_1 boxsepC13_1 = true :=
  (checkGA_node (checkGA_node (checkGA_node csepC13_1_0 (checkGA_node csepC13_1_1 csepC13_1_2)) (checkGA_node (checkGA_node csepC13_1_3 csepC13_1_4) (checkGA_node csepC13_1_5 (checkGA_node csepC13_1_6 csepC13_1_7)))) (checkGA_node (checkGA_node (checkGA_node csepC13_1_8 csepC13_1_9) (checkGA_node csepC13_1_10 csepC13_1_11)) (checkGA_node (checkGA_node csepC13_1_12 csepC13_1_13) csepC13_1_14)))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepC13`**, proved in Lean by the kernel (1346 affine leaf boxes). -/
theorem sepC13 :
    SepIneq KC13 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC13 hiC13 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KC13) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepC13_0 TsepC13_0 boxsepC13_0 chksepC13_0 [ρ, t]
      (by simp only [boxsepC13_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepC13_1 TsepC13_1 boxsepC13_1 chksepC13_1 [ρ, t]
      (by simp only [boxsepC13_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncC13_0 : Tree :=
  TjuncC13_0_0

theorem chkjuncC13_0 : checkGA 128 GjuncC13_0 TjuncC13_0 boxjuncC13_0 = true :=
  cjuncC13_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncC13`**, proved in Lean by the kernel (70 affine leaf boxes). -/
theorem juncC13 :
    VJuncIneq KC13 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loC13 hiC13 pvC13 mC13 :=
  Fam.vJunc_of (K := KC13) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncC13_0 TjuncC13_0 boxjuncC13_0 chkjuncC13_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncC13_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionC13_0 : Tree :=
  (.node 0 (.node 1 TregionC13_0_0 (.node 0 (.node 1 TregionC13_0_1 (.node 0 TregionC13_0_2 TregionC13_0_3)) (.node 1 TregionC13_0_4 (.node 0 (.node 1 TregionC13_0_5 (.node 0 TregionC13_0_6 TregionC13_0_7)) (.node 1 TregionC13_0_8 (.node 0 TregionC13_0_9 TregionC13_0_10)))))) (.node 1 TregionC13_0_11 (.node 0 (.node 1 TregionC13_0_12 (.node 0 (.node 1 TregionC13_0_13 (.node 0 TregionC13_0_14 TregionC13_0_15)) (.node 1 TregionC13_0_16 (.node 0 TregionC13_0_17 (.node 1 TregionC13_0_18 TregionC13_0_19))))) (.node 1 TregionC13_0_20 (.node 0 (.node 1 TregionC13_0_21 (.node 0 (.node 1 TregionC13_0_22 (.node 0 TregionC13_0_23 TregionC13_0_24)) (.node 1 TregionC13_0_25 (.node 0 TregionC13_0_26 TregionC13_0_27)))) (.node 1 TregionC13_0_28 (.node 0 (.node 1 TregionC13_0_29 (.node 0 TregionC13_0_30 TregionC13_0_31)) (.node 1 TregionC13_0_32 (.node 0 (.node 1 TregionC13_0_33 (.node 0 TregionC13_0_34 TregionC13_0_35)) (.node 1 TregionC13_0_36 (.node 0 TregionC13_0_37 TregionC13_0_38)))))))))))

theorem chkregionC13_0 : checkGA 128 GregionC13_0 TregionC13_0 boxregionC13_0 = true :=
  (checkGA_node (checkGA_node cregionC13_0_0 (checkGA_node (checkGA_node cregionC13_0_1 (checkGA_node cregionC13_0_2 cregionC13_0_3)) (checkGA_node cregionC13_0_4 (checkGA_node (checkGA_node cregionC13_0_5 (checkGA_node cregionC13_0_6 cregionC13_0_7)) (checkGA_node cregionC13_0_8 (checkGA_node cregionC13_0_9 cregionC13_0_10)))))) (checkGA_node cregionC13_0_11 (checkGA_node (checkGA_node cregionC13_0_12 (checkGA_node (checkGA_node cregionC13_0_13 (checkGA_node cregionC13_0_14 cregionC13_0_15)) (checkGA_node cregionC13_0_16 (checkGA_node cregionC13_0_17 (checkGA_node cregionC13_0_18 cregionC13_0_19))))) (checkGA_node cregionC13_0_20 (checkGA_node (checkGA_node cregionC13_0_21 (checkGA_node (checkGA_node cregionC13_0_22 (checkGA_node cregionC13_0_23 cregionC13_0_24)) (checkGA_node cregionC13_0_25 (checkGA_node cregionC13_0_26 cregionC13_0_27)))) (checkGA_node cregionC13_0_28 (checkGA_node (checkGA_node cregionC13_0_29 (checkGA_node cregionC13_0_30 cregionC13_0_31)) (checkGA_node cregionC13_0_32 (checkGA_node (checkGA_node cregionC13_0_33 (checkGA_node cregionC13_0_34 cregionC13_0_35)) (checkGA_node cregionC13_0_36 (checkGA_node cregionC13_0_37 cregionC13_0_38)))))))))))

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionC13`**, proved in Lean by the kernel (1585 affine leaf boxes). -/
theorem regionC13 :
    VRegionIneq KC13 tubeT6A_lo.c tubeT6A_lo.θ' pvC13 mC13 hiC13 sgC13 :=
  Fam.vRegion_of (K := KC13) (fun _ h => h) _ _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionC13_0 TregionC13_0 boxregionC13_0 chkregionC13_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionC13_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Orbit
