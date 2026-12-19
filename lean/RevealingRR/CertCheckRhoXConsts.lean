import RevealingRR.CertCheckFamRhoX
import RevealingRR.CertCheckAA
import RevealingRR.N7bTubeDataRhoX

/-!
# The constant sub-fields of `RhoXIneqs` for the pieces `X00`–`X04`, in Lean

Generated file. Do not edit.
Each theorem is the sub-field of `Data_rhox.Certificate.ineqsX0k` verbatim (glue
`CertCheckFamRhoX.lean`; `pS_loc` with an affine-arithmetic kernel check of its `rhoSq` part).
-/

set_option autoImplicit false
set_option linter.style.longLine false
-- generated proofs unfold every datum of the piece; most are unused in each proof
set_option linter.unusedSimpArgs false

namespace RevealingRR.CertCheck.RhoXConsts

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.FamRhoX RevealingRR.N7bT RevealingRR.N7bT.Data_rhox

/-! ### Piece X00: K = (Icc (7 / 5 : ℝ) (71 / 50)) -/
/-- The goal of the `rhoSq` part of `pS_loc`, piece X00. -/
def GpSX00 : Goal := pSlocGoal (381466349 / 1000000000 : ℚ) (-2060773 / 20000000 : ℚ) (95370753 / 250000000 : ℚ) (-2060773 / 20000000 : ℚ)

def boxpSX00 : List Ball :=
  [⟨26009909143930467779, 0, 184467440737095518, 0⟩]

def TpSX00 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) .leaf)

theorem chkpSX00 : checkGA 64 GpSX00 TpSX00 boxpSX00 = true := by decide +kernel

/-- `pS_loc`, piece X00. -/
theorem pSlocX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), 0 < ploX00 ρ ∧ ploX00 ρ < phiX00 ρ ∧ phiX00 ρ < 1 ∧ ρ < Tube.rhoSq (ploX00 ρ) ∧
    Tube.rhoSq (phiX00 ρ) ≤ ρ := by
  intro ρ hρ
  have hr := pSloc_of (fun _ h => h) ploX00 phiX00 (381466349 / 1000000000 : ℚ) (-2060773 / 20000000 : ℚ) (95370753 / 250000000 : ℚ) (-2060773 / 20000000 : ℚ)
    (fun ρ => by simp only [ploX00]; push_cast; ring)
    (fun ρ => by simp only [phiX00]; push_cast; ring)
    (fun ρ hρ => checkGA_sound 64 GpSX00 TpSX00 boxpSX00 chkpSX00 [ρ]
      (by simp only [boxpSX00]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))
    ρ hρ
  refine ⟨?_, ?_, ?_, hr.1, hr.2⟩ <;> simp only [ploX00, phiX00] <;>
    linarith [hρ.1, hρ.2]

/-- `pts`, piece X00. -/
theorem ptsX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), 0 < u0X00 ρ ∧ u0X00 ρ < uX00 ρ ∧ uX00 ρ < ploX00 ρ ∧ pKX00 ρ ≤ uX00 ρ ∧
    pKX00 ρ ≤ ploX00 ρ - (phiX00 ρ - uX00 ρ) * (-(fun _ => dlX00) ρ) * (-XLX00) := by
  intro ρ hρ
  simp only [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- `poly_shape`, piece X00. -/
theorem polyShapeX00 :
    XLX00 < XtlX00 ∧ XtlX00 < XRX00 ∧ XRX00 < 0 ∧ 0 < hX00 ∧ 0 < ℓX00 ∧ XtlX00 = XLX00 + hX00 / ℓX00 := by
  norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]

/-- `signs`, piece X00. -/
theorem signsX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), 0 < (fun _ => klX00) ρ ∧ 0 < (fun _ => flX00) ρ ∧ (fun _ => dhX00) ρ < 0 :=
  fun _ _ => by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]

/-- `top`, piece X00 (`FamRhoX.top_of`). -/
theorem topX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ k ∈ Icc ((fun _ => klX00) ρ) ((fun _ => khX00) ρ), ∀ φ ∈ Icc ((fun _ => φlX00) ρ) ((fun _ => φhX00) ρ), ∀ f ∈ Icc ((fun _ => flX00) ρ) ((fun _ => fhX00) ρ),
    ∀ X ∈ Icc XtlX00 XRX00, ∀ H ∈ Icc ((fun _ => HlX00) ρ) ((fun _ => HhX00) ρ), 0 < -k * (φ + f * X) + H * hX00 :=
  fun _ _ => top_of (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])
    (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])

/-- `left1`, piece X00. -/
theorem left1X00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ φ ∈ Icc ((fun _ => φlX00) ρ) ((fun _ => φhX00) ρ), ∀ f ∈ Icc ((fun _ => flX00) ρ) ((fun _ => fhX00) ρ), φ + f * XtlX00 < 0 := by
  intro ρ _ φ hφ f hf
  simp only [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00] at hφ hf ⊢
  linarith [hφ.2, hf.1]

/-- `right`, piece X00. -/
theorem rightX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ φ ∈ Icc ((fun _ => φlX00) ρ) ((fun _ => φhX00) ρ), ∀ f ∈ Icc ((fun _ => flX00) ρ) ((fun _ => fhX00) ρ), 0 < φ + f * XRX00 := by
  intro ρ _ φ hφ f hf
  simp only [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00] at hφ hf ⊢
  linarith [hφ.1, hf.2]

/-- `left2`, piece X00. -/
theorem left2X00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ q ∈ Icc (pKX00 ρ) (phiX00 ρ), ∀ H ∈ Icc ((fun _ => HlX00) ρ) ((fun _ => HhX00) ρ), 0 < H - ℓX00 * (1 - q) := by
  intro ρ hρ q hq H hH
  simp only [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00] at hρ hq hH ⊢
  linarith [hρ.1, hρ.2, hq.1, hH.1]

/-- `GMc`, piece X00 (`FamRhoX.gmc_of`). -/
theorem GMcX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ γ ∈ Icc ((fun _ => γlX00) ρ) ((fun _ => γhX00) ρ), ∀ g ∈ Icc ((fun _ => glX00) ρ) ((fun _ => ghX00) ρ), ∀ X ∈ Icc XLX00 XRX00,
    ∀ k ∈ Icc ((fun _ => klX00) ρ) ((fun _ => khX00) ρ), 0 < γ + g * X - hX00 * (1 + 1 / k) :=
  fun _ _ => gmc_of (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])
    (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])

/-- `J`, piece X00 (`FamRhoX.j_of`). -/
theorem JX00 :
    ∀ ρ ∈ (Icc (7 / 5 : ℝ) (71 / 50)), ∀ d ∈ Icc ((fun _ => dlX00) ρ) ((fun _ => dhX00) ρ), ∀ σ ∈ Icc ((fun _ => σlX00) ρ) ((fun _ => σhX00) ρ), ∀ Q ∈ Icc ((fun _ => QlX00) ρ) ((fun _ => QhX00) ρ),
    XtlX00 < 1 / d ∧ 1 / d < XRX00 ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < hX00 :=
  fun _ _ => j_of (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])
    (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00]) (by norm_num [u0X00, uX00, pKX00, ploX00, phiX00, XLX00, XtlX00, XRX00, hX00, ℓX00, klX00, khX00, flX00, fhX00, glX00, ghX00, HlX00, HhX00, φlX00, φhX00, γlX00, γhX00, dlX00, dhX00, σlX00, σhX00, QlX00, QhX00])

/-! ### Piece X01: K = (Icc (71 / 50 : ℝ) (36 / 25)) -/
/-- The goal of the `rhoSq` part of `pS_loc`, piece X01. -/
def GpSX01 : Goal := pSlocGoal (379096941 / 1000000000 : ℚ) (-2027399 / 20000000 : ℚ) (11847291 / 31250000 : ℚ) (-2027399 / 20000000 : ℚ)

def boxpSX01 : List Ball :=
  [⟨26378844025404658811, 0, 184467440737095518, 0⟩]

def TpSX01 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) .leaf)

theorem chkpSX01 : checkGA 64 GpSX01 TpSX01 boxpSX01 = true := by decide +kernel

/-- `pS_loc`, piece X01. -/
theorem pSlocX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), 0 < ploX01 ρ ∧ ploX01 ρ < phiX01 ρ ∧ phiX01 ρ < 1 ∧ ρ < Tube.rhoSq (ploX01 ρ) ∧
    Tube.rhoSq (phiX01 ρ) ≤ ρ := by
  intro ρ hρ
  have hr := pSloc_of (fun _ h => h) ploX01 phiX01 (379096941 / 1000000000 : ℚ) (-2027399 / 20000000 : ℚ) (11847291 / 31250000 : ℚ) (-2027399 / 20000000 : ℚ)
    (fun ρ => by simp only [ploX01]; push_cast; ring)
    (fun ρ => by simp only [phiX01]; push_cast; ring)
    (fun ρ hρ => checkGA_sound 64 GpSX01 TpSX01 boxpSX01 chkpSX01 [ρ]
      (by simp only [boxpSX01]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))
    ρ hρ
  refine ⟨?_, ?_, ?_, hr.1, hr.2⟩ <;> simp only [ploX01, phiX01] <;>
    linarith [hρ.1, hρ.2]

/-- `pts`, piece X01. -/
theorem ptsX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), 0 < u0X01 ρ ∧ u0X01 ρ < uX01 ρ ∧ uX01 ρ < ploX01 ρ ∧ pKX01 ρ ≤ uX01 ρ ∧
    pKX01 ρ ≤ ploX01 ρ - (phiX01 ρ - uX01 ρ) * (-(fun _ => dlX01) ρ) * (-XLX01) := by
  intro ρ hρ
  simp only [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- `poly_shape`, piece X01. -/
theorem polyShapeX01 :
    XLX01 < XtlX01 ∧ XtlX01 < XRX01 ∧ XRX01 < 0 ∧ 0 < hX01 ∧ 0 < ℓX01 ∧ XtlX01 = XLX01 + hX01 / ℓX01 := by
  norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]

/-- `signs`, piece X01. -/
theorem signsX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), 0 < (fun _ => klX01) ρ ∧ 0 < (fun _ => flX01) ρ ∧ (fun _ => dhX01) ρ < 0 :=
  fun _ _ => by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]

/-- `top`, piece X01 (`FamRhoX.top_of`). -/
theorem topX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ k ∈ Icc ((fun _ => klX01) ρ) ((fun _ => khX01) ρ), ∀ φ ∈ Icc ((fun _ => φlX01) ρ) ((fun _ => φhX01) ρ), ∀ f ∈ Icc ((fun _ => flX01) ρ) ((fun _ => fhX01) ρ),
    ∀ X ∈ Icc XtlX01 XRX01, ∀ H ∈ Icc ((fun _ => HlX01) ρ) ((fun _ => HhX01) ρ), 0 < -k * (φ + f * X) + H * hX01 :=
  fun _ _ => top_of (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])
    (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])

/-- `left1`, piece X01. -/
theorem left1X01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ φ ∈ Icc ((fun _ => φlX01) ρ) ((fun _ => φhX01) ρ), ∀ f ∈ Icc ((fun _ => flX01) ρ) ((fun _ => fhX01) ρ), φ + f * XtlX01 < 0 := by
  intro ρ _ φ hφ f hf
  simp only [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01] at hφ hf ⊢
  linarith [hφ.2, hf.1]

/-- `right`, piece X01. -/
theorem rightX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ φ ∈ Icc ((fun _ => φlX01) ρ) ((fun _ => φhX01) ρ), ∀ f ∈ Icc ((fun _ => flX01) ρ) ((fun _ => fhX01) ρ), 0 < φ + f * XRX01 := by
  intro ρ _ φ hφ f hf
  simp only [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01] at hφ hf ⊢
  linarith [hφ.1, hf.2]

/-- `left2`, piece X01. -/
theorem left2X01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ q ∈ Icc (pKX01 ρ) (phiX01 ρ), ∀ H ∈ Icc ((fun _ => HlX01) ρ) ((fun _ => HhX01) ρ), 0 < H - ℓX01 * (1 - q) := by
  intro ρ hρ q hq H hH
  simp only [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01] at hρ hq hH ⊢
  linarith [hρ.1, hρ.2, hq.1, hH.1]

/-- `GMc`, piece X01 (`FamRhoX.gmc_of`). -/
theorem GMcX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ γ ∈ Icc ((fun _ => γlX01) ρ) ((fun _ => γhX01) ρ), ∀ g ∈ Icc ((fun _ => glX01) ρ) ((fun _ => ghX01) ρ), ∀ X ∈ Icc XLX01 XRX01,
    ∀ k ∈ Icc ((fun _ => klX01) ρ) ((fun _ => khX01) ρ), 0 < γ + g * X - hX01 * (1 + 1 / k) :=
  fun _ _ => gmc_of (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])
    (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])

/-- `J`, piece X01 (`FamRhoX.j_of`). -/
theorem JX01 :
    ∀ ρ ∈ (Icc (71 / 50 : ℝ) (36 / 25)), ∀ d ∈ Icc ((fun _ => dlX01) ρ) ((fun _ => dhX01) ρ), ∀ σ ∈ Icc ((fun _ => σlX01) ρ) ((fun _ => σhX01) ρ), ∀ Q ∈ Icc ((fun _ => QlX01) ρ) ((fun _ => QhX01) ρ),
    XtlX01 < 1 / d ∧ 1 / d < XRX01 ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < hX01 :=
  fun _ _ => j_of (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])
    (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01]) (by norm_num [u0X01, uX01, pKX01, ploX01, phiX01, XLX01, XtlX01, XRX01, hX01, ℓX01, klX01, khX01, flX01, fhX01, glX01, ghX01, HlX01, HhX01, φlX01, φhX01, γlX01, γhX01, dlX01, dhX01, σlX01, σhX01, QlX01, QhX01])

/-! ### Piece X02: K = (Icc (36 / 25 : ℝ) (73 / 50)) -/
/-- The goal of the `rhoSq` part of `pS_loc`, piece X02. -/
def GpSX02 : Goal := pSlocGoal (376749523 / 1000000000 : ℚ) (-997397 / 10000000 : ℚ) (37676561 / 100000000 : ℚ) (-997397 / 10000000 : ℚ)

def boxpSX02 : List Ball :=
  [⟨26747778906878849844, 0, 184467440737095518, 0⟩]

def TpSX02 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) .leaf)

theorem chkpSX02 : checkGA 64 GpSX02 TpSX02 boxpSX02 = true := by decide +kernel

/-- `pS_loc`, piece X02. -/
theorem pSlocX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), 0 < ploX02 ρ ∧ ploX02 ρ < phiX02 ρ ∧ phiX02 ρ < 1 ∧ ρ < Tube.rhoSq (ploX02 ρ) ∧
    Tube.rhoSq (phiX02 ρ) ≤ ρ := by
  intro ρ hρ
  have hr := pSloc_of (fun _ h => h) ploX02 phiX02 (376749523 / 1000000000 : ℚ) (-997397 / 10000000 : ℚ) (37676561 / 100000000 : ℚ) (-997397 / 10000000 : ℚ)
    (fun ρ => by simp only [ploX02]; push_cast; ring)
    (fun ρ => by simp only [phiX02]; push_cast; ring)
    (fun ρ hρ => checkGA_sound 64 GpSX02 TpSX02 boxpSX02 chkpSX02 [ρ]
      (by simp only [boxpSX02]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))
    ρ hρ
  refine ⟨?_, ?_, ?_, hr.1, hr.2⟩ <;> simp only [ploX02, phiX02] <;>
    linarith [hρ.1, hρ.2]

/-- `pts`, piece X02. -/
theorem ptsX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), 0 < u0X02 ρ ∧ u0X02 ρ < uX02 ρ ∧ uX02 ρ < ploX02 ρ ∧ pKX02 ρ ≤ uX02 ρ ∧
    pKX02 ρ ≤ ploX02 ρ - (phiX02 ρ - uX02 ρ) * (-(fun _ => dlX02) ρ) * (-XLX02) := by
  intro ρ hρ
  simp only [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- `poly_shape`, piece X02. -/
theorem polyShapeX02 :
    XLX02 < XtlX02 ∧ XtlX02 < XRX02 ∧ XRX02 < 0 ∧ 0 < hX02 ∧ 0 < ℓX02 ∧ XtlX02 = XLX02 + hX02 / ℓX02 := by
  norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]

/-- `signs`, piece X02. -/
theorem signsX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), 0 < (fun _ => klX02) ρ ∧ 0 < (fun _ => flX02) ρ ∧ (fun _ => dhX02) ρ < 0 :=
  fun _ _ => by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]

/-- `top`, piece X02 (`FamRhoX.top_of`). -/
theorem topX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ k ∈ Icc ((fun _ => klX02) ρ) ((fun _ => khX02) ρ), ∀ φ ∈ Icc ((fun _ => φlX02) ρ) ((fun _ => φhX02) ρ), ∀ f ∈ Icc ((fun _ => flX02) ρ) ((fun _ => fhX02) ρ),
    ∀ X ∈ Icc XtlX02 XRX02, ∀ H ∈ Icc ((fun _ => HlX02) ρ) ((fun _ => HhX02) ρ), 0 < -k * (φ + f * X) + H * hX02 :=
  fun _ _ => top_of (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])
    (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])

/-- `left1`, piece X02. -/
theorem left1X02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ φ ∈ Icc ((fun _ => φlX02) ρ) ((fun _ => φhX02) ρ), ∀ f ∈ Icc ((fun _ => flX02) ρ) ((fun _ => fhX02) ρ), φ + f * XtlX02 < 0 := by
  intro ρ _ φ hφ f hf
  simp only [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02] at hφ hf ⊢
  linarith [hφ.2, hf.1]

/-- `right`, piece X02. -/
theorem rightX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ φ ∈ Icc ((fun _ => φlX02) ρ) ((fun _ => φhX02) ρ), ∀ f ∈ Icc ((fun _ => flX02) ρ) ((fun _ => fhX02) ρ), 0 < φ + f * XRX02 := by
  intro ρ _ φ hφ f hf
  simp only [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02] at hφ hf ⊢
  linarith [hφ.1, hf.2]

/-- `left2`, piece X02. -/
theorem left2X02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ q ∈ Icc (pKX02 ρ) (phiX02 ρ), ∀ H ∈ Icc ((fun _ => HlX02) ρ) ((fun _ => HhX02) ρ), 0 < H - ℓX02 * (1 - q) := by
  intro ρ hρ q hq H hH
  simp only [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02] at hρ hq hH ⊢
  linarith [hρ.1, hρ.2, hq.1, hH.1]

/-- `GMc`, piece X02 (`FamRhoX.gmc_of`). -/
theorem GMcX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ γ ∈ Icc ((fun _ => γlX02) ρ) ((fun _ => γhX02) ρ), ∀ g ∈ Icc ((fun _ => glX02) ρ) ((fun _ => ghX02) ρ), ∀ X ∈ Icc XLX02 XRX02,
    ∀ k ∈ Icc ((fun _ => klX02) ρ) ((fun _ => khX02) ρ), 0 < γ + g * X - hX02 * (1 + 1 / k) :=
  fun _ _ => gmc_of (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])
    (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])

/-- `J`, piece X02 (`FamRhoX.j_of`). -/
theorem JX02 :
    ∀ ρ ∈ (Icc (36 / 25 : ℝ) (73 / 50)), ∀ d ∈ Icc ((fun _ => dlX02) ρ) ((fun _ => dhX02) ρ), ∀ σ ∈ Icc ((fun _ => σlX02) ρ) ((fun _ => σhX02) ρ), ∀ Q ∈ Icc ((fun _ => QlX02) ρ) ((fun _ => QhX02) ρ),
    XtlX02 < 1 / d ∧ 1 / d < XRX02 ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < hX02 :=
  fun _ _ => j_of (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])
    (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02]) (by norm_num [u0X02, uX02, pKX02, ploX02, phiX02, XLX02, XtlX02, XRX02, hX02, ℓX02, klX02, khX02, flX02, fhX02, glX02, ghX02, HlX02, HhX02, φlX02, φhX02, γlX02, γhX02, dlX02, dhX02, σlX02, σhX02, QlX02, QhX02])

/-! ### Piece X03: K = (Icc (73 / 50 : ℝ) (37 / 25)) -/
/-- The goal of the `rhoSq` part of `pS_loc`, piece X03. -/
def GpSX03 : Goal := pSlocGoal (187211977 / 500000000 : ℚ) (-392587 / 4000000 : ℚ) (74887953 / 200000000 : ℚ) (-392587 / 4000000 : ℚ)

def boxpSX03 : List Ball :=
  [⟨27116713788353040876, 0, 184467440737095518, 0⟩]

def TpSX03 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) .leaf)

theorem chkpSX03 : checkGA 64 GpSX03 TpSX03 boxpSX03 = true := by decide +kernel

/-- `pS_loc`, piece X03. -/
theorem pSlocX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), 0 < ploX03 ρ ∧ ploX03 ρ < phiX03 ρ ∧ phiX03 ρ < 1 ∧ ρ < Tube.rhoSq (ploX03 ρ) ∧
    Tube.rhoSq (phiX03 ρ) ≤ ρ := by
  intro ρ hρ
  have hr := pSloc_of (fun _ h => h) ploX03 phiX03 (187211977 / 500000000 : ℚ) (-392587 / 4000000 : ℚ) (74887953 / 200000000 : ℚ) (-392587 / 4000000 : ℚ)
    (fun ρ => by simp only [ploX03]; push_cast; ring)
    (fun ρ => by simp only [phiX03]; push_cast; ring)
    (fun ρ hρ => checkGA_sound 64 GpSX03 TpSX03 boxpSX03 chkpSX03 [ρ]
      (by simp only [boxpSX03]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))
    ρ hρ
  refine ⟨?_, ?_, ?_, hr.1, hr.2⟩ <;> simp only [ploX03, phiX03] <;>
    linarith [hρ.1, hρ.2]

/-- `pts`, piece X03. -/
theorem ptsX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), 0 < u0X03 ρ ∧ u0X03 ρ < uX03 ρ ∧ uX03 ρ < ploX03 ρ ∧ pKX03 ρ ≤ uX03 ρ ∧
    pKX03 ρ ≤ ploX03 ρ - (phiX03 ρ - uX03 ρ) * (-(fun _ => dlX03) ρ) * (-XLX03) := by
  intro ρ hρ
  simp only [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- `poly_shape`, piece X03. -/
theorem polyShapeX03 :
    XLX03 < XtlX03 ∧ XtlX03 < XRX03 ∧ XRX03 < 0 ∧ 0 < hX03 ∧ 0 < ℓX03 ∧ XtlX03 = XLX03 + hX03 / ℓX03 := by
  norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]

/-- `signs`, piece X03. -/
theorem signsX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), 0 < (fun _ => klX03) ρ ∧ 0 < (fun _ => flX03) ρ ∧ (fun _ => dhX03) ρ < 0 :=
  fun _ _ => by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]

/-- `top`, piece X03 (`FamRhoX.top_of`). -/
theorem topX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ k ∈ Icc ((fun _ => klX03) ρ) ((fun _ => khX03) ρ), ∀ φ ∈ Icc ((fun _ => φlX03) ρ) ((fun _ => φhX03) ρ), ∀ f ∈ Icc ((fun _ => flX03) ρ) ((fun _ => fhX03) ρ),
    ∀ X ∈ Icc XtlX03 XRX03, ∀ H ∈ Icc ((fun _ => HlX03) ρ) ((fun _ => HhX03) ρ), 0 < -k * (φ + f * X) + H * hX03 :=
  fun _ _ => top_of (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])
    (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])

/-- `left1`, piece X03. -/
theorem left1X03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ φ ∈ Icc ((fun _ => φlX03) ρ) ((fun _ => φhX03) ρ), ∀ f ∈ Icc ((fun _ => flX03) ρ) ((fun _ => fhX03) ρ), φ + f * XtlX03 < 0 := by
  intro ρ _ φ hφ f hf
  simp only [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03] at hφ hf ⊢
  linarith [hφ.2, hf.1]

/-- `right`, piece X03. -/
theorem rightX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ φ ∈ Icc ((fun _ => φlX03) ρ) ((fun _ => φhX03) ρ), ∀ f ∈ Icc ((fun _ => flX03) ρ) ((fun _ => fhX03) ρ), 0 < φ + f * XRX03 := by
  intro ρ _ φ hφ f hf
  simp only [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03] at hφ hf ⊢
  linarith [hφ.1, hf.2]

/-- `left2`, piece X03. -/
theorem left2X03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ q ∈ Icc (pKX03 ρ) (phiX03 ρ), ∀ H ∈ Icc ((fun _ => HlX03) ρ) ((fun _ => HhX03) ρ), 0 < H - ℓX03 * (1 - q) := by
  intro ρ hρ q hq H hH
  simp only [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03] at hρ hq hH ⊢
  linarith [hρ.1, hρ.2, hq.1, hH.1]

/-- `GMc`, piece X03 (`FamRhoX.gmc_of`). -/
theorem GMcX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ γ ∈ Icc ((fun _ => γlX03) ρ) ((fun _ => γhX03) ρ), ∀ g ∈ Icc ((fun _ => glX03) ρ) ((fun _ => ghX03) ρ), ∀ X ∈ Icc XLX03 XRX03,
    ∀ k ∈ Icc ((fun _ => klX03) ρ) ((fun _ => khX03) ρ), 0 < γ + g * X - hX03 * (1 + 1 / k) :=
  fun _ _ => gmc_of (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])
    (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])

/-- `J`, piece X03 (`FamRhoX.j_of`). -/
theorem JX03 :
    ∀ ρ ∈ (Icc (73 / 50 : ℝ) (37 / 25)), ∀ d ∈ Icc ((fun _ => dlX03) ρ) ((fun _ => dhX03) ρ), ∀ σ ∈ Icc ((fun _ => σlX03) ρ) ((fun _ => σhX03) ρ), ∀ Q ∈ Icc ((fun _ => QlX03) ρ) ((fun _ => QhX03) ρ),
    XtlX03 < 1 / d ∧ 1 / d < XRX03 ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < hX03 :=
  fun _ _ => j_of (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])
    (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03]) (by norm_num [u0X03, uX03, pKX03, ploX03, phiX03, XLX03, XtlX03, XRX03, hX03, ℓX03, klX03, khX03, flX03, fhX03, glX03, ghX03, HlX03, HhX03, φlX03, φhX03, γlX03, γhX03, dlX03, dhX03, σlX03, σhX03, QlX03, QhX03])

/-! ### Piece X04: K = (Icc (37 / 25 : ℝ) (3 / 2)) -/
/-- The goal of the `rhoSq` part of `pS_loc`, piece X04. -/
def GpSX04 : Goal := pSlocGoal (186060049 / 500000000 : ℚ) (-9659 / 100000 : ℚ) (372135641 / 1000000000 : ℚ) (-9659 / 100000 : ℚ)

def boxpSX04 : List Ball :=
  [⟨27485648669827231908, 0, 184467440737095518, 0⟩]

def TpSX04 : Tree :=
  (.node 0 .leaf .leaf)

theorem chkpSX04 : checkGA 64 GpSX04 TpSX04 boxpSX04 = true := by decide +kernel

/-- `pS_loc`, piece X04. -/
theorem pSlocX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), 0 < ploX04 ρ ∧ ploX04 ρ < phiX04 ρ ∧ phiX04 ρ < 1 ∧ ρ < Tube.rhoSq (ploX04 ρ) ∧
    Tube.rhoSq (phiX04 ρ) ≤ ρ := by
  intro ρ hρ
  have hr := pSloc_of (fun _ h => h) ploX04 phiX04 (186060049 / 500000000 : ℚ) (-9659 / 100000 : ℚ) (372135641 / 1000000000 : ℚ) (-9659 / 100000 : ℚ)
    (fun ρ => by simp only [ploX04]; push_cast; ring)
    (fun ρ => by simp only [phiX04]; push_cast; ring)
    (fun ρ hρ => checkGA_sound 64 GpSX04 TpSX04 boxpSX04 chkpSX04 [ρ]
      (by simp only [boxpSX04]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <| .nil))
    ρ hρ
  refine ⟨?_, ?_, ?_, hr.1, hr.2⟩ <;> simp only [ploX04, phiX04] <;>
    linarith [hρ.1, hρ.2]

/-- `pts`, piece X04. -/
theorem ptsX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), 0 < u0X04 ρ ∧ u0X04 ρ < uX04 ρ ∧ uX04 ρ < ploX04 ρ ∧ pKX04 ρ ≤ uX04 ρ ∧
    pKX04 ρ ≤ ploX04 ρ - (phiX04 ρ - uX04 ρ) * (-(fun _ => dlX04) ρ) * (-XLX04) := by
  intro ρ hρ
  simp only [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith [hρ.1, hρ.2]

/-- `poly_shape`, piece X04. -/
theorem polyShapeX04 :
    XLX04 < XtlX04 ∧ XtlX04 < XRX04 ∧ XRX04 < 0 ∧ 0 < hX04 ∧ 0 < ℓX04 ∧ XtlX04 = XLX04 + hX04 / ℓX04 := by
  norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]

/-- `signs`, piece X04. -/
theorem signsX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), 0 < (fun _ => klX04) ρ ∧ 0 < (fun _ => flX04) ρ ∧ (fun _ => dhX04) ρ < 0 :=
  fun _ _ => by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]

/-- `top`, piece X04 (`FamRhoX.top_of`). -/
theorem topX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ k ∈ Icc ((fun _ => klX04) ρ) ((fun _ => khX04) ρ), ∀ φ ∈ Icc ((fun _ => φlX04) ρ) ((fun _ => φhX04) ρ), ∀ f ∈ Icc ((fun _ => flX04) ρ) ((fun _ => fhX04) ρ),
    ∀ X ∈ Icc XtlX04 XRX04, ∀ H ∈ Icc ((fun _ => HlX04) ρ) ((fun _ => HhX04) ρ), 0 < -k * (φ + f * X) + H * hX04 :=
  fun _ _ => top_of (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])
    (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])

/-- `left1`, piece X04. -/
theorem left1X04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ φ ∈ Icc ((fun _ => φlX04) ρ) ((fun _ => φhX04) ρ), ∀ f ∈ Icc ((fun _ => flX04) ρ) ((fun _ => fhX04) ρ), φ + f * XtlX04 < 0 := by
  intro ρ _ φ hφ f hf
  simp only [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04] at hφ hf ⊢
  linarith [hφ.2, hf.1]

/-- `right`, piece X04. -/
theorem rightX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ φ ∈ Icc ((fun _ => φlX04) ρ) ((fun _ => φhX04) ρ), ∀ f ∈ Icc ((fun _ => flX04) ρ) ((fun _ => fhX04) ρ), 0 < φ + f * XRX04 := by
  intro ρ _ φ hφ f hf
  simp only [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04] at hφ hf ⊢
  linarith [hφ.1, hf.2]

/-- `left2`, piece X04. -/
theorem left2X04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ q ∈ Icc (pKX04 ρ) (phiX04 ρ), ∀ H ∈ Icc ((fun _ => HlX04) ρ) ((fun _ => HhX04) ρ), 0 < H - ℓX04 * (1 - q) := by
  intro ρ hρ q hq H hH
  simp only [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04] at hρ hq hH ⊢
  linarith [hρ.1, hρ.2, hq.1, hH.1]

/-- `GMc`, piece X04 (`FamRhoX.gmc_of`). -/
theorem GMcX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ γ ∈ Icc ((fun _ => γlX04) ρ) ((fun _ => γhX04) ρ), ∀ g ∈ Icc ((fun _ => glX04) ρ) ((fun _ => ghX04) ρ), ∀ X ∈ Icc XLX04 XRX04,
    ∀ k ∈ Icc ((fun _ => klX04) ρ) ((fun _ => khX04) ρ), 0 < γ + g * X - hX04 * (1 + 1 / k) :=
  fun _ _ => gmc_of (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])
    (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])

/-- `J`, piece X04 (`FamRhoX.j_of`). -/
theorem JX04 :
    ∀ ρ ∈ (Icc (37 / 25 : ℝ) (3 / 2)), ∀ d ∈ Icc ((fun _ => dlX04) ρ) ((fun _ => dhX04) ρ), ∀ σ ∈ Icc ((fun _ => σlX04) ρ) ((fun _ => σhX04) ρ), ∀ Q ∈ Icc ((fun _ => QlX04) ρ) ((fun _ => QhX04) ρ),
    XtlX04 < 1 / d ∧ 1 / d < XRX04 ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < hX04 :=
  fun _ _ => j_of (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])
    (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04]) (by norm_num [u0X04, uX04, pKX04, ploX04, phiX04, XLX04, XtlX04, XRX04, hX04, ℓX04, klX04, khX04, flX04, fhX04, glX04, ghX04, HlX04, HhX04, φlX04, φhX04, γlX04, γhX04, dlX04, dhX04, σlX04, σhX04, QlX04, QhX04])

end RevealingRR.CertCheck.RhoXConsts
