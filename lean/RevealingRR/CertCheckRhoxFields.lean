import RevealingRR.CertCheckRhoxPart0
import RevealingRR.CertCheckRhoxPart1
import RevealingRR.CertCheckRhoxPart2
import RevealingRR.CertCheckRhoxPart3
import RevealingRR.CertCheckRhoxPart4
import RevealingRR.CertCheckRhoxPart5
import RevealingRR.CertCheckRhoxPart6
import RevealingRR.CertCheckRhoxPart7
import RevealingRR.CertCheckRhoxPart8
import RevealingRR.CertCheckRhoxPart9
import RevealingRR.CertCheckRhoxPart10

/-!
# rho_x certificate in Lean: the bounded pointwise fields

The bounded pointwise fields of `N7bT.Data_rhox.Certificate`, each a theorem about exactly the
field's `Prop`: the goals of `CertCheckRhoxGoals.lean` are checked by the kernel with affine
arithmetic (`checkGA`, `CertCheckRhoxPart*.lean`, assembled here by `checkGA_node`), and
`checkGA_sound` with the glue `Fam.<family>_of` (`CertCheckFam.lean`) gives the field; the
reification is `rfl`. Generated file; do not
edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false
set_option maxRecDepth 20000

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dPosLowX00`** (`RhoX.D_pos_low`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dPosLowX00_field :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ p ∈ Icc 0 (u0X00 ρ), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z p ρ 0 - Data_srcnc.tubeW3.c.Z p ρ 0 :=
  Fam.rhoX_DPosLow_of (K := (Icc (7 / 5 : ℝ) (71 / 50))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDPosLowX000 TDPosLowX000 boxDPosLowX000 chkDPosLowX000 [ρ, t]
      (by simp only [boxDPosLowX000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dUPosX00`** (`RhoX.D_u_pos`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dUPosX00_field :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z (uX00 ρ) ρ 0 - Data_srcnc.tubeW3.c.Z (uX00 ρ) ρ 0 :=
  Fam.rhoX_DuPos_of (K := (Icc (7 / 5 : ℝ) (71 / 50))) (fun _ h => h) _ _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GDUPosX000 TDUPosX000 boxDUPosX000 chkDUPosX000 [ρ]
      (by simp only [boxDUPosX000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

/-- The tree of `GDDX001` (95 leaves, 2 chunks). -/
def TDDX001 : Tree :=
  (.node 1 TDDX001_0 TDDX001_1)

theorem chkDDX001 : checkGA 128 GDDX001 TDDX001 boxDDX001 = true :=
  (checkGA_node cDDX001_0 cDDX001_1)

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dDX00`** (`RhoX.dD`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dDX00_field :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ p ∈ Icc (u0X00 ρ) (phiX00 ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ (fun _ => θ'SE) ρ) → (∀ i, |δA i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let x := cSE.Z p ρ + δS
    let y := Data_srcnc.tubeW3.c.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (uX00 ρ ≤ p → (fun _ => dlX00) ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => dhX00) ρ ∧
        (fun _ => σlX00) ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ (fun _ => σhX00) ρ ∧
        (fun _ => QlX00) ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ (fun _ => QhX00) ρ) :=
  Fam.rhoX_dD_of (K := (Icc (7 / 5 : ℝ) (71 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX000 TDDX000 boxDDX000 chkDDX000 [ρ, t, ηS 2, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX001 TDDX001 boxDDX001 chkDDX001 [ρ, t, ηS 0, ηS 2, ηS 3, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX001]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 3).1 (hηS 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

/-- The tree of `GCoeffsX000` (1029 leaves, 29 chunks). -/
def TCoeffsX000 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 1 (.node 0 TCoeffsX000_0 TCoeffsX000_1) (.node 0 TCoeffsX000_2 TCoeffsX000_3)) (.node 1 (.node 0 TCoeffsX000_4 TCoeffsX000_5) (.node 0 TCoeffsX000_6 TCoeffsX000_7))) (.node 1 (.node 1 (.node 0 TCoeffsX000_8 TCoeffsX000_9) TCoeffsX000_10) (.node 1 TCoeffsX000_11 TCoeffsX000_12))) (.node 1 (.node 1 (.node 1 (.node 0 TCoeffsX000_13 TCoeffsX000_14) (.node 0 TCoeffsX000_15 TCoeffsX000_16)) (.node 1 (.node 0 TCoeffsX000_17 TCoeffsX000_18) (.node 0 TCoeffsX000_19 TCoeffsX000_20))) (.node 1 (.node 1 (.node 0 TCoeffsX000_21 TCoeffsX000_22) (.node 0 TCoeffsX000_23 TCoeffsX000_24)) (.node 1 (.node 0 TCoeffsX000_25 TCoeffsX000_26) (.node 0 TCoeffsX000_27 TCoeffsX000_28)))))

theorem chkCoeffsX000 : checkGA 128 GCoeffsX000 TCoeffsX000 boxCoeffsX000 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX000_0 cCoeffsX000_1) (checkGA_node cCoeffsX000_2 cCoeffsX000_3)) (checkGA_node (checkGA_node cCoeffsX000_4 cCoeffsX000_5) (checkGA_node cCoeffsX000_6 cCoeffsX000_7))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX000_8 cCoeffsX000_9) cCoeffsX000_10) (checkGA_node cCoeffsX000_11 cCoeffsX000_12))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX000_13 cCoeffsX000_14) (checkGA_node cCoeffsX000_15 cCoeffsX000_16)) (checkGA_node (checkGA_node cCoeffsX000_17 cCoeffsX000_18) (checkGA_node cCoeffsX000_19 cCoeffsX000_20))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX000_21 cCoeffsX000_22) (checkGA_node cCoeffsX000_23 cCoeffsX000_24)) (checkGA_node (checkGA_node cCoeffsX000_25 cCoeffsX000_26) (checkGA_node cCoeffsX000_27 cCoeffsX000_28)))))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`coeffsX00`** (`RhoX.coeffs`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem coeffsX00_field :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ p ∈ Icc (pKX00 ρ) (phiX00 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      (fun _ => klX00) ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => khX00) ρ ∧
      (fun _ => flX00) ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => fhX00) ρ ∧
      (fun _ => glX00) ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => ghX00) ρ ∧
      ∀ S ∈ Icc 0 ((phiX00 ρ - uX00 ρ) * (-(fun _ => dlX00) ρ) * hX00),
        (fun _ => HlX00) ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ (fun _ => HhX00) ρ :=
  Fam.rhoX_coeffs_of (K := (Icc (7 / 5 : ℝ) (71 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t t₂ η hρ ht ht₂ hη => checkGA_sound 128 GCoeffsX000 TCoeffsX000 boxCoeffsX000 chkCoeffsX000 [ρ, t, t₂, η 0, η 1, η 2]
      (by simp only [boxCoeffsX000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht₂.1 ht₂.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`phigamX00`** (`RhoX.phigam`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem phigamX00_field :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ p ∈ Icc (ploX00 ρ) (phiX00 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    ∀ a ∈ Icc (min (cSE.Z p ρ 0 - (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 - Data_srcnc.tubeW3.θ' ρ))
        (max (cSE.Z p ρ 0 + (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 + Data_srcnc.tubeW3.θ' ρ)),
      0 < y 1 - a ∧ (fun _ => φlX00) ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ (fun _ => φhX00) ρ ∧
        (fun _ => γlX00) ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ (fun _ => γhX00) ρ :=
  Fam.rhoX_phigam_of (K := (Icc (7 / 5 : ℝ) (71 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _
    (fun ρ t ta η hρ ht hta hη => checkGA_sound 128 GPhigamX000 TPhigamX000 boxPhigamX000 chkPhigamX000 [ρ, t, ta, η 1, η 2]
      (by simp only [boxPhigamX000]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hta.1 hta.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dPosLowX01`** (`RhoX.D_pos_low`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dPosLowX01_field :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ p ∈ Icc 0 (u0X01 ρ), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z p ρ 0 - Data_srcnc.tubeW3.c.Z p ρ 0 :=
  Fam.rhoX_DPosLow_of (K := (Icc (71 / 50 : ℝ) (36 / 25))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDPosLowX010 TDPosLowX010 boxDPosLowX010 chkDPosLowX010 [ρ, t]
      (by simp only [boxDPosLowX010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dUPosX01`** (`RhoX.D_u_pos`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dUPosX01_field :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z (uX01 ρ) ρ 0 - Data_srcnc.tubeW3.c.Z (uX01 ρ) ρ 0 :=
  Fam.rhoX_DuPos_of (K := (Icc (71 / 50 : ℝ) (36 / 25))) (fun _ h => h) _ _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GDUPosX010 TDUPosX010 boxDUPosX010 chkDUPosX010 [ρ]
      (by simp only [boxDUPosX010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

/-- The tree of `GDDX011` (98 leaves, 2 chunks). -/
def TDDX011 : Tree :=
  (.node 1 TDDX011_0 TDDX011_1)

theorem chkDDX011 : checkGA 128 GDDX011 TDDX011 boxDDX011 = true :=
  (checkGA_node cDDX011_0 cDDX011_1)

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dDX01`** (`RhoX.dD`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dDX01_field :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ p ∈ Icc (u0X01 ρ) (phiX01 ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ (fun _ => θ'SE) ρ) → (∀ i, |δA i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let x := cSE.Z p ρ + δS
    let y := Data_srcnc.tubeW3.c.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (uX01 ρ ≤ p → (fun _ => dlX01) ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => dhX01) ρ ∧
        (fun _ => σlX01) ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ (fun _ => σhX01) ρ ∧
        (fun _ => QlX01) ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ (fun _ => QhX01) ρ) :=
  Fam.rhoX_dD_of (K := (Icc (71 / 50 : ℝ) (36 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX010 TDDX010 boxDDX010 chkDDX010 [ρ, t, ηS 2, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX011 TDDX011 boxDDX011 chkDDX011 [ρ, t, ηS 0, ηS 2, ηS 3, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX011]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 3).1 (hηS 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

/-- The tree of `GCoeffsX010` (1060 leaves, 30 chunks). -/
def TCoeffsX010 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 1 (.node 0 TCoeffsX010_0 TCoeffsX010_1) (.node 0 TCoeffsX010_2 TCoeffsX010_3)) (.node 1 (.node 0 TCoeffsX010_4 TCoeffsX010_5) (.node 0 TCoeffsX010_6 TCoeffsX010_7))) (.node 1 (.node 1 (.node 0 TCoeffsX010_8 TCoeffsX010_9) (.node 0 TCoeffsX010_10 TCoeffsX010_11)) (.node 1 TCoeffsX010_12 TCoeffsX010_13))) (.node 1 (.node 1 (.node 1 (.node 0 TCoeffsX010_14 TCoeffsX010_15) (.node 0 TCoeffsX010_16 TCoeffsX010_17)) (.node 1 (.node 0 TCoeffsX010_18 TCoeffsX010_19) (.node 0 TCoeffsX010_20 TCoeffsX010_21))) (.node 1 (.node 1 (.node 0 TCoeffsX010_22 TCoeffsX010_23) (.node 0 TCoeffsX010_24 TCoeffsX010_25)) (.node 1 (.node 0 TCoeffsX010_26 TCoeffsX010_27) (.node 0 TCoeffsX010_28 TCoeffsX010_29)))))

theorem chkCoeffsX010 : checkGA 128 GCoeffsX010 TCoeffsX010 boxCoeffsX010 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX010_0 cCoeffsX010_1) (checkGA_node cCoeffsX010_2 cCoeffsX010_3)) (checkGA_node (checkGA_node cCoeffsX010_4 cCoeffsX010_5) (checkGA_node cCoeffsX010_6 cCoeffsX010_7))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX010_8 cCoeffsX010_9) (checkGA_node cCoeffsX010_10 cCoeffsX010_11)) (checkGA_node cCoeffsX010_12 cCoeffsX010_13))) (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX010_14 cCoeffsX010_15) (checkGA_node cCoeffsX010_16 cCoeffsX010_17)) (checkGA_node (checkGA_node cCoeffsX010_18 cCoeffsX010_19) (checkGA_node cCoeffsX010_20 cCoeffsX010_21))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX010_22 cCoeffsX010_23) (checkGA_node cCoeffsX010_24 cCoeffsX010_25)) (checkGA_node (checkGA_node cCoeffsX010_26 cCoeffsX010_27) (checkGA_node cCoeffsX010_28 cCoeffsX010_29)))))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`coeffsX01`** (`RhoX.coeffs`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem coeffsX01_field :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ p ∈ Icc (pKX01 ρ) (phiX01 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      (fun _ => klX01) ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => khX01) ρ ∧
      (fun _ => flX01) ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => fhX01) ρ ∧
      (fun _ => glX01) ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => ghX01) ρ ∧
      ∀ S ∈ Icc 0 ((phiX01 ρ - uX01 ρ) * (-(fun _ => dlX01) ρ) * hX01),
        (fun _ => HlX01) ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ (fun _ => HhX01) ρ :=
  Fam.rhoX_coeffs_of (K := (Icc (71 / 50 : ℝ) (36 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t t₂ η hρ ht ht₂ hη => checkGA_sound 128 GCoeffsX010 TCoeffsX010 boxCoeffsX010 chkCoeffsX010 [ρ, t, t₂, η 0, η 1, η 2]
      (by simp only [boxCoeffsX010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht₂.1 ht₂.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`phigamX01`** (`RhoX.phigam`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem phigamX01_field :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ p ∈ Icc (ploX01 ρ) (phiX01 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    ∀ a ∈ Icc (min (cSE.Z p ρ 0 - (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 - Data_srcnc.tubeW3.θ' ρ))
        (max (cSE.Z p ρ 0 + (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 + Data_srcnc.tubeW3.θ' ρ)),
      0 < y 1 - a ∧ (fun _ => φlX01) ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ (fun _ => φhX01) ρ ∧
        (fun _ => γlX01) ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ (fun _ => γhX01) ρ :=
  Fam.rhoX_phigam_of (K := (Icc (71 / 50 : ℝ) (36 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _
    (fun ρ t ta η hρ ht hta hη => checkGA_sound 128 GPhigamX010 TPhigamX010 boxPhigamX010 chkPhigamX010 [ρ, t, ta, η 1, η 2]
      (by simp only [boxPhigamX010]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hta.1 hta.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dPosLowX02`** (`RhoX.D_pos_low`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dPosLowX02_field :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ p ∈ Icc 0 (u0X02 ρ), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z p ρ 0 - Data_srcnc.tubeW3.c.Z p ρ 0 :=
  Fam.rhoX_DPosLow_of (K := (Icc (36 / 25 : ℝ) (73 / 50))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDPosLowX020 TDPosLowX020 boxDPosLowX020 chkDPosLowX020 [ρ, t]
      (by simp only [boxDPosLowX020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dUPosX02`** (`RhoX.D_u_pos`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dUPosX02_field :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z (uX02 ρ) ρ 0 - Data_srcnc.tubeW3.c.Z (uX02 ρ) ρ 0 :=
  Fam.rhoX_DuPos_of (K := (Icc (36 / 25 : ℝ) (73 / 50))) (fun _ h => h) _ _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GDUPosX020 TDUPosX020 boxDUPosX020 chkDUPosX020 [ρ]
      (by simp only [boxDUPosX020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dDX02`** (`RhoX.dD`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dDX02_field :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ p ∈ Icc (u0X02 ρ) (phiX02 ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ (fun _ => θ'SE) ρ) → (∀ i, |δA i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let x := cSE.Z p ρ + δS
    let y := Data_srcnc.tubeW3.c.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (uX02 ρ ≤ p → (fun _ => dlX02) ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => dhX02) ρ ∧
        (fun _ => σlX02) ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ (fun _ => σhX02) ρ ∧
        (fun _ => QlX02) ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ (fun _ => QhX02) ρ) :=
  Fam.rhoX_dD_of (K := (Icc (36 / 25 : ℝ) (73 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX020 TDDX020 boxDDX020 chkDDX020 [ρ, t, ηS 2, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX021 TDDX021 boxDDX021 chkDDX021 [ρ, t, ηS 0, ηS 2, ηS 3, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX021]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 3).1 (hηS 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

/-- The tree of `GCoeffsX020` (518 leaves, 15 chunks). -/
def TCoeffsX020 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 TCoeffsX020_0 TCoeffsX020_1) (.node 0 TCoeffsX020_2 TCoeffsX020_3)) (.node 1 (.node 0 TCoeffsX020_4 TCoeffsX020_5) TCoeffsX020_6)) (.node 1 (.node 1 (.node 0 TCoeffsX020_7 TCoeffsX020_8) (.node 0 TCoeffsX020_9 TCoeffsX020_10)) (.node 1 (.node 0 TCoeffsX020_11 TCoeffsX020_12) (.node 0 TCoeffsX020_13 TCoeffsX020_14))))

theorem chkCoeffsX020 : checkGA 128 GCoeffsX020 TCoeffsX020 boxCoeffsX020 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX020_0 cCoeffsX020_1) (checkGA_node cCoeffsX020_2 cCoeffsX020_3)) (checkGA_node (checkGA_node cCoeffsX020_4 cCoeffsX020_5) cCoeffsX020_6)) (checkGA_node (checkGA_node (checkGA_node cCoeffsX020_7 cCoeffsX020_8) (checkGA_node cCoeffsX020_9 cCoeffsX020_10)) (checkGA_node (checkGA_node cCoeffsX020_11 cCoeffsX020_12) (checkGA_node cCoeffsX020_13 cCoeffsX020_14))))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`coeffsX02`** (`RhoX.coeffs`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem coeffsX02_field :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ p ∈ Icc (pKX02 ρ) (phiX02 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      (fun _ => klX02) ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => khX02) ρ ∧
      (fun _ => flX02) ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => fhX02) ρ ∧
      (fun _ => glX02) ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => ghX02) ρ ∧
      ∀ S ∈ Icc 0 ((phiX02 ρ - uX02 ρ) * (-(fun _ => dlX02) ρ) * hX02),
        (fun _ => HlX02) ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ (fun _ => HhX02) ρ :=
  Fam.rhoX_coeffs_of (K := (Icc (36 / 25 : ℝ) (73 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t t₂ η hρ ht ht₂ hη => checkGA_sound 128 GCoeffsX020 TCoeffsX020 boxCoeffsX020 chkCoeffsX020 [ρ, t, t₂, η 0, η 1, η 2]
      (by simp only [boxCoeffsX020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht₂.1 ht₂.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`phigamX02`** (`RhoX.phigam`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem phigamX02_field :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ p ∈ Icc (ploX02 ρ) (phiX02 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    ∀ a ∈ Icc (min (cSE.Z p ρ 0 - (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 - Data_srcnc.tubeW3.θ' ρ))
        (max (cSE.Z p ρ 0 + (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 + Data_srcnc.tubeW3.θ' ρ)),
      0 < y 1 - a ∧ (fun _ => φlX02) ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ (fun _ => φhX02) ρ ∧
        (fun _ => γlX02) ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ (fun _ => γhX02) ρ :=
  Fam.rhoX_phigam_of (K := (Icc (36 / 25 : ℝ) (73 / 50))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _
    (fun ρ t ta η hρ ht hta hη => checkGA_sound 128 GPhigamX020 TPhigamX020 boxPhigamX020 chkPhigamX020 [ρ, t, ta, η 1, η 2]
      (by simp only [boxPhigamX020]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hta.1 hta.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dPosLowX03`** (`RhoX.D_pos_low`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dPosLowX03_field :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ p ∈ Icc 0 (u0X03 ρ), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z p ρ 0 - Data_srcnc.tubeW3.c.Z p ρ 0 :=
  Fam.rhoX_DPosLow_of (K := (Icc (73 / 50 : ℝ) (37 / 25))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDPosLowX030 TDPosLowX030 boxDPosLowX030 chkDPosLowX030 [ρ, t]
      (by simp only [boxDPosLowX030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dUPosX03`** (`RhoX.D_u_pos`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dUPosX03_field :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z (uX03 ρ) ρ 0 - Data_srcnc.tubeW3.c.Z (uX03 ρ) ρ 0 :=
  Fam.rhoX_DuPos_of (K := (Icc (73 / 50 : ℝ) (37 / 25))) (fun _ h => h) _ _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GDUPosX030 TDUPosX030 boxDUPosX030 chkDUPosX030 [ρ]
      (by simp only [boxDUPosX030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

/-- The tree of `GDDX031` (62 leaves, 2 chunks). -/
def TDDX031 : Tree :=
  (.node 0 TDDX031_0 TDDX031_1)

theorem chkDDX031 : checkGA 128 GDDX031 TDDX031 boxDDX031 = true :=
  (checkGA_node cDDX031_0 cDDX031_1)

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dDX03`** (`RhoX.dD`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dDX03_field :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ p ∈ Icc (u0X03 ρ) (phiX03 ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ (fun _ => θ'SE) ρ) → (∀ i, |δA i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let x := cSE.Z p ρ + δS
    let y := Data_srcnc.tubeW3.c.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (uX03 ρ ≤ p → (fun _ => dlX03) ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => dhX03) ρ ∧
        (fun _ => σlX03) ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ (fun _ => σhX03) ρ ∧
        (fun _ => QlX03) ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ (fun _ => QhX03) ρ) :=
  Fam.rhoX_dD_of (K := (Icc (73 / 50 : ℝ) (37 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX030 TDDX030 boxDDX030 chkDDX030 [ρ, t, ηS 2, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX031 TDDX031 boxDDX031 chkDDX031 [ρ, t, ηS 0, ηS 2, ηS 3, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX031]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 3).1 (hηS 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

/-- The tree of `GCoeffsX030` (529 leaves, 16 chunks). -/
def TCoeffsX030 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 TCoeffsX030_0 TCoeffsX030_1) (.node 0 TCoeffsX030_2 TCoeffsX030_3)) (.node 1 (.node 0 TCoeffsX030_4 TCoeffsX030_5) (.node 0 TCoeffsX030_6 TCoeffsX030_7))) (.node 1 (.node 1 (.node 0 TCoeffsX030_8 TCoeffsX030_9) (.node 0 TCoeffsX030_10 TCoeffsX030_11)) (.node 1 (.node 0 TCoeffsX030_12 TCoeffsX030_13) (.node 0 TCoeffsX030_14 TCoeffsX030_15))))

theorem chkCoeffsX030 : checkGA 128 GCoeffsX030 TCoeffsX030 boxCoeffsX030 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX030_0 cCoeffsX030_1) (checkGA_node cCoeffsX030_2 cCoeffsX030_3)) (checkGA_node (checkGA_node cCoeffsX030_4 cCoeffsX030_5) (checkGA_node cCoeffsX030_6 cCoeffsX030_7))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX030_8 cCoeffsX030_9) (checkGA_node cCoeffsX030_10 cCoeffsX030_11)) (checkGA_node (checkGA_node cCoeffsX030_12 cCoeffsX030_13) (checkGA_node cCoeffsX030_14 cCoeffsX030_15))))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`coeffsX03`** (`RhoX.coeffs`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem coeffsX03_field :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ p ∈ Icc (pKX03 ρ) (phiX03 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      (fun _ => klX03) ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => khX03) ρ ∧
      (fun _ => flX03) ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => fhX03) ρ ∧
      (fun _ => glX03) ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => ghX03) ρ ∧
      ∀ S ∈ Icc 0 ((phiX03 ρ - uX03 ρ) * (-(fun _ => dlX03) ρ) * hX03),
        (fun _ => HlX03) ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ (fun _ => HhX03) ρ :=
  Fam.rhoX_coeffs_of (K := (Icc (73 / 50 : ℝ) (37 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t t₂ η hρ ht ht₂ hη => checkGA_sound 128 GCoeffsX030 TCoeffsX030 boxCoeffsX030 chkCoeffsX030 [ρ, t, t₂, η 0, η 1, η 2]
      (by simp only [boxCoeffsX030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht₂.1 ht₂.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`phigamX03`** (`RhoX.phigam`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem phigamX03_field :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ p ∈ Icc (ploX03 ρ) (phiX03 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    ∀ a ∈ Icc (min (cSE.Z p ρ 0 - (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 - Data_srcnc.tubeW3.θ' ρ))
        (max (cSE.Z p ρ 0 + (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 + Data_srcnc.tubeW3.θ' ρ)),
      0 < y 1 - a ∧ (fun _ => φlX03) ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ (fun _ => φhX03) ρ ∧
        (fun _ => γlX03) ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ (fun _ => γhX03) ρ :=
  Fam.rhoX_phigam_of (K := (Icc (73 / 50 : ℝ) (37 / 25))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _
    (fun ρ t ta η hρ ht hta hη => checkGA_sound 128 GPhigamX030 TPhigamX030 boxPhigamX030 chkPhigamX030 [ρ, t, ta, η 1, η 2]
      (by simp only [boxPhigamX030]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hta.1 hta.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dPosLowX04`** (`RhoX.D_pos_low`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dPosLowX04_field :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ p ∈ Icc 0 (u0X04 ρ), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z p ρ 0 - Data_srcnc.tubeW3.c.Z p ρ 0 :=
  Fam.rhoX_DPosLow_of (K := (Icc (37 / 25 : ℝ) (3 / 2))) (fun _ h => h) _ _ _ _ _
    (fun ρ t hρ ht => checkGA_sound 128 GDPosLowX040 TDPosLowX040 boxDPosLowX040 chkDPosLowX040 [ρ, t]
      (by simp only [boxDPosLowX040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dUPosX04`** (`RhoX.D_u_pos`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dUPosX04_field :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), (fun _ => θ'SE) ρ + Data_srcnc.tubeW3.θ' ρ < cSE.Z (uX04 ρ) ρ 0 - Data_srcnc.tubeW3.c.Z (uX04 ρ) ρ 0 :=
  Fam.rhoX_DuPos_of (K := (Icc (37 / 25 : ℝ) (3 / 2))) (fun _ h => h) _ _ _ _ _
    (fun ρ hρ => checkGA_sound 128 GDUPosX040 TDUPosX040 boxDUPosX040 chkDUPosX040 [ρ]
      (by simp only [boxDUPosX040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))

/-- The tree of `GDDX041` (62 leaves, 2 chunks). -/
def TDDX041 : Tree :=
  (.node 0 TDDX041_0 TDDX041_1)

theorem chkDDX041 : checkGA 128 GDDX041 TDDX041 boxDDX041 = true :=
  (checkGA_node cDDX041_0 cDDX041_1)

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`dDX04`** (`RhoX.dD`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem dDX04_field :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ p ∈ Icc (u0X04 ρ) (phiX04 ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ (fun _ => θ'SE) ρ) → (∀ i, |δA i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let x := cSE.Z p ρ + δS
    let y := Data_srcnc.tubeW3.c.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (uX04 ρ ≤ p → (fun _ => dlX04) ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => dhX04) ρ ∧
        (fun _ => σlX04) ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ (fun _ => σhX04) ρ ∧
        (fun _ => QlX04) ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ (fun _ => QhX04) ρ) :=
  Fam.rhoX_dD_of (K := (Icc (37 / 25 : ℝ) (3 / 2))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX040 TDDX040 boxDDX040 chkDDX040 [ρ, t, ηS 2, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))
    (fun ρ t ηS ηA hρ ht hηS hηA => checkGA_sound 128 GDDX041 TDDX041 boxDDX041 chkDDX041 [ρ, t, ηS 0, ηS 2, ηS 3, ηA 0, ηA 1, ηA 2]
      (by simp only [boxDDX041]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 2).1 (hηS 2).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηS 3).1 (hηS 3).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2) <| .nil))

/-- The tree of `GCoeffsX040` (545 leaves, 16 chunks). -/
def TCoeffsX040 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 0 TCoeffsX040_0 TCoeffsX040_1) (.node 0 TCoeffsX040_2 TCoeffsX040_3)) (.node 1 (.node 0 TCoeffsX040_4 TCoeffsX040_5) (.node 0 TCoeffsX040_6 TCoeffsX040_7))) (.node 1 (.node 1 (.node 0 TCoeffsX040_8 TCoeffsX040_9) (.node 0 TCoeffsX040_10 TCoeffsX040_11)) (.node 1 (.node 0 TCoeffsX040_12 TCoeffsX040_13) (.node 0 TCoeffsX040_14 TCoeffsX040_15))))

theorem chkCoeffsX040 : checkGA 128 GCoeffsX040 TCoeffsX040 boxCoeffsX040 = true :=
  (checkGA_node (checkGA_node (checkGA_node (checkGA_node cCoeffsX040_0 cCoeffsX040_1) (checkGA_node cCoeffsX040_2 cCoeffsX040_3)) (checkGA_node (checkGA_node cCoeffsX040_4 cCoeffsX040_5) (checkGA_node cCoeffsX040_6 cCoeffsX040_7))) (checkGA_node (checkGA_node (checkGA_node cCoeffsX040_8 cCoeffsX040_9) (checkGA_node cCoeffsX040_10 cCoeffsX040_11)) (checkGA_node (checkGA_node cCoeffsX040_12 cCoeffsX040_13) (checkGA_node cCoeffsX040_14 cCoeffsX040_15))))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`coeffsX04`** (`RhoX.coeffs`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem coeffsX04_field :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ p ∈ Icc (pKX04 ρ) (phiX04 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      (fun _ => klX04) ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => khX04) ρ ∧
      (fun _ => flX04) ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => fhX04) ρ ∧
      (fun _ => glX04) ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ (fun _ => ghX04) ρ ∧
      ∀ S ∈ Icc 0 ((phiX04 ρ - uX04 ρ) * (-(fun _ => dlX04) ρ) * hX04),
        (fun _ => HlX04) ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ (fun _ => HhX04) ρ :=
  Fam.rhoX_coeffs_of (K := (Icc (37 / 25 : ℝ) (3 / 2))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ρ t t₂ η hρ ht ht₂ hη => checkGA_sound 128 GCoeffsX040 TCoeffsX040 boxCoeffsX040 chkCoeffsX040 [ρ, t, t₂, η 0, η 1, η 2]
      (by simp only [boxCoeffsX040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht₂.1 ht₂.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 0).1 (hη 0).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of goals with many shared `let`s needs more than the default budget
/-- **`phigamX04`** (`RhoX.phigam`) **of `N7bT.Data_rhox.Certificate`, proved in Lean** (affine arithmetic
in the kernel; no external certificate). -/
theorem phigamX04_field :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ p ∈ Icc (ploX04 ρ) (phiX04 ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ Data_srcnc.tubeW3.θ' ρ) →
    let y := Data_srcnc.tubeW3.c.Z p ρ + δ
    ∀ a ∈ Icc (min (cSE.Z p ρ 0 - (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 - Data_srcnc.tubeW3.θ' ρ))
        (max (cSE.Z p ρ 0 + (fun _ => θ'SE) ρ) (Data_srcnc.tubeW3.c.Z p ρ 0 + Data_srcnc.tubeW3.θ' ρ)),
      0 < y 1 - a ∧ (fun _ => φlX04) ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ (fun _ => φhX04) ρ ∧
        (fun _ => γlX04) ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ (fun _ => γhX04) ρ :=
  Fam.rhoX_phigam_of (K := (Icc (37 / 25 : ℝ) (3 / 2))) (fun _ h => h) _ _ _ _ _ _ _ _ _ _
    (fun ρ t ta η hρ ht hta hη => checkGA_sound 128 GPhigamX040 TPhigamX040 boxPhigamX040 chkPhigamX040 [ρ, t, ta, η 1, η 2]
      (by simp only [boxPhigamX040]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hta.1 hta.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 1).1 (hη 1).2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (hη 2).1 (hη 2).2) <| .nil))

end RevealingRR.CertInLean.Rhox
