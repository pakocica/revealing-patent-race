import RevealingRR.CertCheckStage2Part0
import RevealingRR.CertCheckStage2Part1
import RevealingRR.CertCheckStage2Part2
import RevealingRR.CertCheckStage2Part3

/-!
# Stage-2 certificate in Lean: the 19 pointwise fields

The pointwise fields of
`N7bT.Data_stage2.Certificate` (`N7bTubeDataStage2.lean`: `SepIneq`, `VJuncIneq1`, `VRegionIneq1`
of the pieces `W00`–`W05`,
`SourceDecIneq1` of `SW0`), each a theorem about exactly the field's `Prop`: the goals of
`CertCheckStage2Goals.lean` are checked by the kernel with affine arithmetic (`checkGA`,
`CertCheckStage2Part*.lean`, assembled here by `checkGA_node`), and `checkGA_sound` with the glue
`Fam.<family>_of` (`CertCheckFam.lean`) gives the field; the reification is `rfl`. Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Stage2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_stage2
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

/-- The tree of `GSepW001` (224 leaves, 4 chunks). -/
def TSepW001 : Tree :=
  (.node 0 (.node 0 TSepW001_0 TSepW001_1) (.node 0 TSepW001_2 TSepW001_3))

theorem chkSepW001 : checkGA 128 GSepW001 TSepW001 boxSepW001 = true :=
  (checkGA_node (checkGA_node cSepW001_0 cSepW001_1) (checkGA_node cSepW001_2 cSepW001_3))

/-- **`Data_stage2.Certificate.sepW00`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW00_field :
    SepIneq KW00 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW00 hiW00 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW00) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW000 TSepW000 boxSepW000 chkSepW000 [ρ, t]
      (by simp only [boxSepW000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW001 TSepW001 boxSepW001 chkSepW001 [ρ, t]
      (by simp only [boxSepW001]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW00`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW00_field :
    VJuncIneq1 KW00 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW00 hiW00 pvW00 mW00 :=
  Fam.vJunc1_of (K := KW00) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW000 TJuncW000 boxJuncW000 chkJuncW000 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW00`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW00_field :
    VRegionIneq1 KW00 centerTE θFTE pvW00 mW00 hiW00 :=
  Fam.vRegion1_of (K := KW00) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW000 TRegionW000 boxRegionW000 chkRegionW000 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- The tree of `GSepW011` (188 leaves, 2 chunks). -/
def TSepW011 : Tree :=
  (.node 0 TSepW011_0 TSepW011_1)

theorem chkSepW011 : checkGA 128 GSepW011 TSepW011 boxSepW011 = true :=
  (checkGA_node cSepW011_0 cSepW011_1)

/-- **`Data_stage2.Certificate.sepW01`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW01_field :
    SepIneq KW01 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW01 hiW01 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW01) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW010 TSepW010 boxSepW010 chkSepW010 [ρ, t]
      (by simp only [boxSepW010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW011 TSepW011 boxSepW011 chkSepW011 [ρ, t]
      (by simp only [boxSepW011]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW01`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW01_field :
    VJuncIneq1 KW01 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW01 hiW01 pvW01 mW01 :=
  Fam.vJunc1_of (K := KW01) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW010 TJuncW010 boxJuncW010 chkJuncW010 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW01`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW01_field :
    VRegionIneq1 KW01 centerTE θFTE pvW01 mW01 hiW01 :=
  Fam.vRegion1_of (K := KW01) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW010 TRegionW010 boxRegionW010 chkRegionW010 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- The tree of `GSepW021` (195 leaves, 4 chunks). -/
def TSepW021 : Tree :=
  (.node 0 (.node 1 (.node 0 TSepW021_0 TSepW021_1) TSepW021_2) TSepW021_3)

theorem chkSepW021 : checkGA 128 GSepW021 TSepW021 boxSepW021 = true :=
  (checkGA_node (checkGA_node (checkGA_node cSepW021_0 cSepW021_1) cSepW021_2) cSepW021_3)

/-- **`Data_stage2.Certificate.sepW02`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW02_field :
    SepIneq KW02 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW02 hiW02 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW02) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW020 TSepW020 boxSepW020 chkSepW020 [ρ, t]
      (by simp only [boxSepW020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW021 TSepW021 boxSepW021 chkSepW021 [ρ, t]
      (by simp only [boxSepW021]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW02`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW02_field :
    VJuncIneq1 KW02 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW02 hiW02 pvW02 mW02 :=
  Fam.vJunc1_of (K := KW02) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW020 TJuncW020 boxJuncW020 chkJuncW020 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW02`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW02_field :
    VRegionIneq1 KW02 centerTE θFTE pvW02 mW02 hiW02 :=
  Fam.vRegion1_of (K := KW02) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW020 TRegionW020 boxRegionW020 chkRegionW020 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- The tree of `GSepW031` (193 leaves, 4 chunks). -/
def TSepW031 : Tree :=
  (.node 0 (.node 1 (.node 0 TSepW031_0 TSepW031_1) TSepW031_2) TSepW031_3)

theorem chkSepW031 : checkGA 128 GSepW031 TSepW031 boxSepW031 = true :=
  (checkGA_node (checkGA_node (checkGA_node cSepW031_0 cSepW031_1) cSepW031_2) cSepW031_3)

/-- **`Data_stage2.Certificate.sepW03`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW03_field :
    SepIneq KW03 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW03 hiW03 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW03) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW030 TSepW030 boxSepW030 chkSepW030 [ρ, t]
      (by simp only [boxSepW030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW031 TSepW031 boxSepW031 chkSepW031 [ρ, t]
      (by simp only [boxSepW031]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW03`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW03_field :
    VJuncIneq1 KW03 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW03 hiW03 pvW03 mW03 :=
  Fam.vJunc1_of (K := KW03) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW030 TJuncW030 boxJuncW030 chkJuncW030 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW03`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW03_field :
    VRegionIneq1 KW03 centerTE θFTE pvW03 mW03 hiW03 :=
  Fam.vRegion1_of (K := KW03) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW030 TRegionW030 boxRegionW030 chkRegionW030 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- The tree of `GSepW041` (190 leaves, 4 chunks). -/
def TSepW041 : Tree :=
  (.node 0 (.node 1 (.node 0 TSepW041_0 TSepW041_1) TSepW041_2) TSepW041_3)

theorem chkSepW041 : checkGA 128 GSepW041 TSepW041 boxSepW041 = true :=
  (checkGA_node (checkGA_node (checkGA_node cSepW041_0 cSepW041_1) cSepW041_2) cSepW041_3)

/-- **`Data_stage2.Certificate.sepW04`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW04_field :
    SepIneq KW04 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW04 hiW04 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW04) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW040 TSepW040 boxSepW040 chkSepW040 [ρ, t]
      (by simp only [boxSepW040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW041 TSepW041 boxSepW041 chkSepW041 [ρ, t]
      (by simp only [boxSepW041]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW04`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW04_field :
    VJuncIneq1 KW04 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW04 hiW04 pvW04 mW04 :=
  Fam.vJunc1_of (K := KW04) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW040 TJuncW040 boxJuncW040 chkJuncW040 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW04`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW04_field :
    VRegionIneq1 KW04 centerTE θFTE pvW04 mW04 hiW04 :=
  Fam.vRegion1_of (K := KW04) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW040 TRegionW040 boxRegionW040 chkRegionW040 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- The tree of `GSepW051` (238 leaves, 4 chunks). -/
def TSepW051 : Tree :=
  (.node 0 (.node 0 TSepW051_0 TSepW051_1) (.node 0 TSepW051_2 TSepW051_3))

theorem chkSepW051 : checkGA 128 GSepW051 TSepW051 boxSepW051 = true :=
  (checkGA_node (checkGA_node cSepW051_0 cSepW051_1) (checkGA_node cSepW051_2 cSepW051_3))

/-- **`Data_stage2.Certificate.sepW05`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem sepW05_field :
    SepIneq KW05 tubeT6S_w.c (state3 centerTE) tubeT6S_w.θ' θFTE loW05 hiW05 tubeT6S_w.pmax :=
  Fam.sep_of (K := KW05) (fun _ h => h) _ _ _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GSepW050 TSepW050 boxSepW050 chkSepW050 [ρ, t]
      (by simp only [boxSepW050]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))
    (fun ρ t hρ ht => checkGA_sound 128 GSepW051 TSepW051 boxSepW051 chkSepW051 [ρ, t]
      (by simp only [boxSepW051]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

/-- **`Data_stage2.Certificate.juncW05`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem juncW05_field :
    VJuncIneq1 KW05 tubeT6S_w.c centerTE tubeT6S_w.θ' θFTE loW05 hiW05 pvW05 mW05 :=
  Fam.vJunc1_of (K := KW05) (fun _ h => h) _ _ _ _ _ _ _ _
    (fun ρ t ηS η hρ ht hηS hη => checkGA_sound 128 GJuncW050 TJuncW050 boxJuncW050 chkJuncW050 [ρ, t, ηS 1, η 0, η 1, η 3]
      (by simp only [boxJuncW050]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <| .nil))

/-- **`Data_stage2.Certificate.regionW05`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem regionW05_field :
    VRegionIneq1 KW05 centerTE θFTE pvW05 mW05 hiW05 :=
  Fam.vRegion1_of (K := KW05) (fun _ h => h) _ _ _ _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GRegionW050 TRegionW050 boxRegionW050 chkRegionW050 [ρ, t, η 0, η 1, η 2, η 3, η 4]
      (by simp only [boxRegionW050]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <| .nil))

/-- **`Data_stage2.Certificate.decSW0`, proved in Lean** (affine arithmetic in the kernel; no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decSW0_field :
    SourceDecIneq1 KSW0 centerTE θFTE :=
  Fam.sourceDec1_of (K := KSW0) (fun _ h => h) _ _
    (fun ρ t η hρ ht hη => checkGA_sound 128 GDecSW00 TDecSW00 boxDecSW00 chkDecSW00 [ρ, t, η 0, η 1, η 2, η 3, η 4, η 5]
      (by simp only [boxDecSW00]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 3).1 (hη 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 4).1 (hη 4).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 5).1 (hη 5).2) <| .nil))

end RevealingRR.CertInLean.Stage2
