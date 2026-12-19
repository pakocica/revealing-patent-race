import RevealingRR.RootBoxDataCert

/-!
# The divided difference `PiDD` as a polynomial (root-box field `ext_I`)

`PiDD ρ₁ h x w = (PiI(ρ₁ + h, x + h w) − PiI(ρ₁, x))/h` (`RootBoxPair.lean`; N3,
`prop:IR`, `nlem:singleCrossing`; Proposition 8 `nprop:alleq`) is, for `h ≠ 0`, the polynomial `piQ`
(131 terms, computed with sympy): `piDD_eq`, by
`field_simp; ring`. So the field `ext_I` of `RootBox.Data_rootbox.Certificate` is a polynomial
inequality on a closed box containing `h = 0` (`CertCheckRBExt.lean`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBExt

open RevealingRR.Tube RevealingRR.RootBox

/-- The exact quotient `(PiI(ρ + h, x + h w) − PiI(ρ, x))/h` (generated). -/
noncomputable def piQ (ρ h : ℝ) (x w : Fin 3 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * h ^ 3 * (w 0) ^ 2 * (w 1) * (w 2) - (1 / 2 : ℝ) * h ^ 3 * (w 0) ^ 2 * (w 1) ^ 2 + (1 / 2 : ℝ) * h ^ 3 * (w 0) ^ 3 * (w 2) + h ^ 3 * (w 0) ^ 3 * (w 1) - (1 / 8 : ℝ) * h ^ 3 * (w 0) ^ 4 - (1 / 2 : ℝ) * h ^ 2 * (x 2) * (w 0) ^ 2 * (w 1) + (1 / 2 : ℝ) * h ^ 2 * (x 2) * (w 0) ^ 3 - (1 / 2 : ℝ) * h ^ 2 * (x 1) * (w 0) ^ 2 * (w 2) - h ^ 2 * (x 1) * (w 0) ^ 2 * (w 1) + h ^ 2 * (x 1) * (w 0) ^ 3 - h ^ 2 * (x 0) * (w 0) * (w 1) * (w 2) - h ^ 2 * (x 0) * (w 0) * (w 1) ^ 2 + (3 / 2 : ℝ) * h ^ 2 * (x 0) * (w 0) ^ 2 * (w 2) + 3 * h ^ 2 * (x 0) * (w 0) ^ 2 * (w 1) - (1 / 2 : ℝ) * h ^ 2 * (x 0) * (w 0) ^ 3 - h ^ 3 * (w 0) * (w 1) * (w 2) + h ^ 3 * (w 0) ^ 2 * (w 2) + (1 / 2 : ℝ) * h ^ 3 * (w 0) ^ 2 * (w 1) + h ^ 3 * (w 0) ^ 3 - ρ * h ^ 2 * (w 0) * (w 1) * (w 2) + ρ * h ^ 2 * (w 0) ^ 2 * (w 2) + (1 / 2 : ℝ) * ρ * h ^ 2 * (w 0) ^ 2 * (w 1) + ρ * h ^ 2 * (w 0) ^ 3 - (1 / 2 : ℝ) * h * (x 1) * (x 2) * (w 0) ^ 2 - (1 / 2 : ℝ) * h * (x 1) ^ 2 * (w 0) ^ 2 - h * (x 0) * (x 2) * (w 0) * (w 1) + (3 / 2 : ℝ) * h * (x 0) * (x 2) * (w 0) ^ 2 - h * (x 0) * (x 1) * (w 0) * (w 2) - 2 * h * (x 0) * (x 1) * (w 0) * (w 1) + 3 * h * (x 0) * (x 1) * (w 0) ^ 2 - (1 / 2 : ℝ) * h * (x 0) ^ 2 * (w 1) * (w 2) - (1 / 2 : ℝ) * h * (x 0) ^ 2 * (w 1) ^ 2 + (3 / 2 : ℝ) * h * (x 0) ^ 2 * (w 0) * (w 2) + 3 * h * (x 0) ^ 2 * (w 0) * (w 1) - (3 / 4 : ℝ) * h * (x 0) ^ 2 * (w 0) ^ 2 - h ^ 2 * (x 2) * (w 0) * (w 1) + h ^ 2 * (x 2) * (w 0) ^ 2 - h ^ 2 * (x 1) * (w 0) * (w 2) + (1 / 2 : ℝ) * h ^ 2 * (x 1) * (w 0) ^ 2 - h ^ 2 * (x 0) * (w 1) * (w 2) + 2 * h ^ 2 * (x 0) * (w 0) * (w 2) + h ^ 2 * (x 0) * (w 0) * (w 1) + 3 * h ^ 2 * (x 0) * (w 0) ^ 2 + h ^ 3 * (w 0) * (w 1) + (1 / 2 : ℝ) * h ^ 3 * (w 0) ^ 2 - ρ * h * (x 2) * (w 0) * (w 1) + ρ * h * (x 2) * (w 0) ^ 2 - ρ * h * (x 1) * (w 0) * (w 2) + (1 / 2 : ℝ) * ρ * h * (x 1) * (w 0) ^ 2 - ρ * h * (x 0) * (w 1) * (w 2) + 2 * ρ * h * (x 0) * (w 0) * (w 2) + ρ * h * (x 0) * (w 0) * (w 1) + 3 * ρ * h * (x 0) * (w 0) ^ 2 + 2 * ρ * h ^ 2 * (w 0) * (w 1) + ρ * h ^ 2 * (w 0) ^ 2 + ρ ^ 2 * h * (w 0) * (w 1) + (1 / 2 : ℝ) * ρ ^ 2 * h * (w 0) ^ 2 - (x 0) * (x 1) * (x 2) * (w 0) - (x 0) * (x 1) ^ 2 * (w 0) - (1 / 2 : ℝ) * (x 0) ^ 2 * (x 2) * (w 1) + (3 / 2 : ℝ) * (x 0) ^ 2 * (x 2) * (w 0) - (1 / 2 : ℝ) * (x 0) ^ 2 * (x 1) * (w 2) - (x 0) ^ 2 * (x 1) * (w 1) + 3 * (x 0) ^ 2 * (x 1) * (w 0) + (1 / 2 : ℝ) * (x 0) ^ 3 * (w 2) + (x 0) ^ 3 * (w 1) - (1 / 2 : ℝ) * (x 0) ^ 3 * (w 0) - h * (x 1) * (x 2) * (w 0) - h * (x 0) * (x 2) * (w 1) + 2 * h * (x 0) * (x 2) * (w 0) - h * (x 0) * (x 1) * (w 2) + h * (x 0) * (x 1) * (w 0) + h * (x 0) ^ 2 * (w 2) + (1 / 2 : ℝ) * h * (x 0) ^ 2 * (w 1) + 3 * h * (x 0) ^ 2 * (w 0) + h ^ 2 * (w 1) * (w 2) - h ^ 2 * (w 0) * (w 2) - (3 / 2 : ℝ) * h ^ 2 * (w 0) ^ 2 + h ^ 2 * (x 1) * (w 0) + h ^ 2 * (x 0) * (w 1) + h ^ 2 * (x 0) * (w 0) - ρ * (x 1) * (x 2) * (w 0) - ρ * (x 0) * (x 2) * (w 1) + 2 * ρ * (x 0) * (x 2) * (w 0) - ρ * (x 0) * (x 1) * (w 2) + ρ * (x 0) * (x 1) * (w 0) + ρ * (x 0) ^ 2 * (w 2) + (1 / 2 : ℝ) * ρ * (x 0) ^ 2 * (w 1) + 3 * ρ * (x 0) ^ 2 * (w 0) + ρ * h * (w 1) * (w 2) - ρ * h * (w 0) * (w 2) - (3 / 2 : ℝ) * ρ * h * (w 0) ^ 2 + 2 * ρ * h * (x 1) * (w 0) + 2 * ρ * h * (x 0) * (w 1) + 2 * ρ * h * (x 0) * (w 0) + ρ ^ 2 * (x 1) * (w 0) + ρ ^ 2 * (x 0) * (w 1) + ρ ^ 2 * (x 0) * (w 0) - (x 0) * (x 1) * (x 2) + (x 0) ^ 2 * (x 2) + (1 / 2 : ℝ) * (x 0) ^ 2 * (x 1) + (x 0) ^ 3 + h * (x 2) * (w 1) - h * (x 2) * (w 0) + h * (x 1) * (w 2) - h * (x 0) * (w 2) - 3 * h * (x 0) * (w 0) + h * (x 0) * (x 1) + (1 / 2 : ℝ) * h * (x 0) ^ 2 - h ^ 2 * (w 1) - 2 * h ^ 2 * (w 0) + ρ * (x 2) * (w 1) - ρ * (x 2) * (w 0) + ρ * (x 1) * (w 2) - ρ * (x 0) * (w 2) - 3 * ρ * (x 0) * (w 0) + 2 * ρ * (x 0) * (x 1) + ρ * (x 0) ^ 2 - 2 * ρ * h * (w 1) - 4 * ρ * h * (w 0) - ρ ^ 2 * (w 1) - 2 * ρ ^ 2 * (w 0) + (x 1) * (x 2) - (x 0) * (x 2) - (3 / 2 : ℝ) * (x 0) ^ 2 - h * (x 1) - 2 * h * (x 0) - 2 * ρ * (x 1) - 4 * ρ * (x 0) + (3 / 2 : ℝ) * h + 3 * ρ

/-- **`PiDD` is the polynomial `piQ`** for `h ≠ 0` (N3, `prop:IR`). -/
theorem piDD_eq {ρ h : ℝ} (x w : Fin 3 → ℝ) (hh : h ≠ 0) : PiDD ρ h x w = piQ ρ h x w := by
  unfold PiDD piQ PiI sigmaI Asymmetric.F1A
  field_simp
  ring

end RevealingRR.CertCheck.RBExt
