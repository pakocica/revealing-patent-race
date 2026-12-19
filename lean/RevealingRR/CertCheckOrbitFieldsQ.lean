import RevealingRR.CertCheckOrbitPartQ_0

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group Q: the field theorems

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Assembly of the chunk theorems (`checkGA_node`) and the field theorems.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepQ00_0 : Tree :=
  TsepQ00_0_0

theorem chksepQ00_0 : checkGA 128 GsepQ00_0 TsepQ00_0 boxsepQ00_0 = true :=
  csepQ00_0_0

def TsepQ00_1 : Tree :=
  (.node 1 (.node 0 TsepQ00_1_0 TsepQ00_1_1) TsepQ00_1_2)

theorem chksepQ00_1 : checkGA 128 GsepQ00_1 TsepQ00_1 boxsepQ00_1 = true :=
  (checkGA_node (checkGA_node csepQ00_1_0 csepQ00_1_1) csepQ00_1_2)

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sepQ00`**, proved in Lean by the kernel (255 affine leaf boxes). -/
theorem sepQ00 :
    SepIneq KQ00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loQ00 hiQ00 tubeT6S_lo.pmax :=
  Fam.sep_of (K := KQ00) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GsepQ00_0 TsepQ00_0 boxsepQ00_0 chksepQ00_0 [ρ, t]
      (by simp only [boxsepQ00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GsepQ00_1 TsepQ00_1 boxsepQ00_1 chksepQ00_1 [ρ, t]
      (by simp only [boxsepQ00_1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

def TjuncQ00_0 : Tree :=
  TjuncQ00_0_0

theorem chkjuncQ00_0 : checkGA 128 GjuncQ00_0 TjuncQ00_0 boxjuncQ00_0 = true :=
  cjuncQ00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.juncQ00`**, proved in Lean by the kernel (4 affine leaf boxes). -/
theorem juncQ00 :
    CJuncIneq KQ00 tubeT6S_lo.c tubeT6A_lo.c tubeT6S_lo.θ' tubeT6A_lo.θ' loQ00 hiQ00 mQ00 :=
  Fam.cJunc_of (K := KQ00) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GjuncQ00_0 TjuncQ00_0 boxjuncQ00_0 chkjuncQ00_0 [ρ, t, ηS 1, ηA 0, ηA 1, ηA 2]
      (by simp only [boxjuncQ00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

def TregionQ00_0 : Tree :=
  TregionQ00_0_0

theorem chkregionQ00_0 : checkGA 128 GregionQ00_0 TregionQ00_0 boxregionQ00_0 = true :=
  cregionQ00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.regionQ00`**, proved in Lean by the kernel (1 affine leaf boxes). -/
theorem regionQ00 :
    CRegionIneq KQ00 tubeT6A_lo.c tubeT6A_lo.θ' mQ00 hiQ00 :=
  Fam.cRegion_of (K := KQ00) (fun _ h => h) _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GregionQ00_0 TregionQ00_0 boxregionQ00_0 chkregionQ00_0 [ρ, t, η 0, η 1, η 2]
      (by simp only [boxregionQ00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

def TsigmaQ00_0 : Tree :=
  TsigmaQ00_0_0

theorem chksigmaQ00_0 : checkGA 128 GsigmaQ00_0 TsigmaQ00_0 boxsigmaQ00_0 = true :=
  csigmaQ00_0_0

set_option maxHeartbeats 4000000 in
-- the reification `rfl` of the large goals (`CMVTIneq`: about 15 s) exceeds the default budget
/-- **`Data_orbit.Certificate.sigmaQ00`**, proved in Lean by the kernel (1 affine leaf boxes). -/
theorem sigmaQ00 :
    SigmaZeroIneq KQ00 tubeT6A_lo.c tubeT6A_lo.θ' :=
  Fam.sigmaZero_of (K := KQ00) (fun _ h => h) _ _
    (fun ρ η hρ hη => checkGA_sound 128 GsigmaQ00_0 TsigmaQ00_0 boxsigmaQ00_0 chksigmaQ00_0 [ρ, η 0, η 1]
      (by simp only [boxsigmaQ00_0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <| .nil))

end RevealingRR.CertInLean.Orbit
