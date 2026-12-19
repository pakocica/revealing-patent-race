import RevealingRR.CertCheckChartDecT8Glue

set_option linter.style.longLine false

/-!
# `decT8`: the exact identities (I1), (I2), by the kernel

The ring-level factorisations of the T8 decision (`CertCheckChartDecT8Data.lean`; Proposition 8 `nprop:alleq`):

* (I1) `Q₁ − Q₀ = s Mc` (`X − Y = s Mc`), by `FamChart.polyIdChk` (exact `ℚ` polynomials in `(u, v)`);
* (I2) `N(X, Y, p, s) = s³ (X Mc − K₀(p) − 22 s V)`, by `polyIdChkF` (natural-number fractions,
  `CertCheckPolyZ.lean`, polynomials in `(u, s)`): the factor `s³` of `N = F1A + p (B − A)` at the centre,
  which makes the rescaled decision regular at `s = 0` (`ρ = ∞`).

`idM`, `idN` are the real identities in the atoms `cX … cV` of `CertCheckChartDecT8Glue.lean` (the hypotheses
`hI1`, `hI2` of `decT8_of`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.ChartDecT8

open RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ
open RevealingRR.CertCheck.FamChart RevealingRR.CertCheck.TubeT8Crit

set_option maxRecDepth 20000 in
/-- (I1) by the kernel. -/
theorem chkM : polyIdChk I1E [X2, Y2] (Dpoly (1 / 22) (1 / 22)) 1 McT8 = true := by
  decide +kernel

set_option maxRecDepth 20000 in
/-- (I2) by the kernel. -/
theorem chkN : polyIdChkF I2E envUS = true := by
  decide +kernel

/-- **(I1)** in the atoms: `X − Y = s Mc`. -/
theorem idM (s p : ℝ) : cX s p - cY s p = s * cM s p := by
  have h := polyIdChk_sound2 chkM (40 / 19 * p - 1) (22 * s - 1)
  rw [ev2_Dpoly, pow_one] at h
  have hd : Dval (1 / 22) (1 / 22) (22 * s - 1) = s := by unfold Dval; push_cast; ring
  rw [hd] at h
  change ev2 Q1 (40 / 19 * p - 1) (22 * s - 1) - ev2 Q0 (40 / 19 * p - 1) (22 * s - 1) = _ at h
  unfold cX cY cM
  linarith

/-- **(I2)** in the atoms: `N(X, Y, p, s) = s³ (X Mc − K₀(p) − 22 s V)` (`s ≠ 0`). -/
theorem idN (s p : ℝ) (hs : s ≠ 0) :
    NN (cX s p) (cY s p) p s = s ^ 3 * (cX s p * cM s p - -(p * (1 - p) / 4) - 22 * s * cV s p) := by
  have h := polyIdChkF_sound chkN (u := 40 / 19 * p - 1) hs
  rw [envUS_map] at h
  have hP : ((19 / 40 : ℚ) : ℝ) * (1 + (40 / 19 * p - 1)) = p := by push_cast; ring
  change ((1 / 2 : ℚ) : ℝ) - -ev2 Q0 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1) +
        s ^ 2 * (-ev2 Q0 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1)) ^ 2 / ((2 : ℕ) : ℝ) -
      ((19 / 40 : ℚ) : ℝ) * (1 + (40 / 19 * p - 1)) * s * -ev2 Q1 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1) +
      ((19 / 40 : ℚ) : ℝ) * (1 + (40 / 19 * p - 1)) * s ^ 2 *
        (-ev2 Q0 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1) * -ev2 Q1 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1)) -
      s ^ 3 * (-ev2 Q0 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1) *
          ev2 McT8 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1) -
        -(((19 / 40 : ℚ) : ℝ) * (1 + (40 / 19 * p - 1)) * (1 - ((19 / 40 : ℚ) : ℝ) * (1 + (40 / 19 * p - 1))) /
          ((4 : ℕ) : ℝ)) -
        ((22 : ℕ) : ℝ) * s * ev2 VT8 (40 / 19 * p - 1) (((22 : ℕ) : ℝ) * s - 1)) = 0 at h
  rw [hP] at h
  push_cast at h
  unfold NN cX cY cM cV
  linear_combination h

end RevealingRR.CertCheck.ChartDecT8
