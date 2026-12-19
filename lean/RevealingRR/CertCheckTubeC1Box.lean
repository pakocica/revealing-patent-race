import RevealingRR.CertCheckTubeSplit

/-!
# CertCheckTubeC1Box: glue for the box fields of the C¹ tubes

The C¹ tubes `SE` (`TubeDataN7bRhoX.lean`, system `N7bT.symSE`) and `SN`, `AN`, `AI`
(`TubeDataRootBox.lean`, systems `N7bT.symSEw`, `N7bT.symAEw`, weighted Gershgorin) have 4 and 6
coordinates. Their residual (H1) is checked as for the plain tubes (`CertCheckTubeSplit`), with the
sums over `Fin 4`, `Fin 6` (`sum_four_eq_sqSum`, `sum_six_eq_sqSum`); their repulsion (H2′) is a
ball `Goal` whose atoms are the strict Gershgorin rows (`Gersh4Atoms`, weighted `WGersh4Atoms`,
`WGersh6Atoms`), turned into the tests by `gersh4_of_atoms`, `wgersh4_of_atoms`,
`wgersh6_of_atoms`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-- `Σ` over `Fin 4` as `Poly.sqSum`. -/
theorem sum_four_eq_sqSum (f : Fin 4 → ℝ) (e0 e1 e2 e3 : Ex) (env : List ℝ)
    (h0 : f 0 = e0.eval env) (h1 : f 1 = e1.eval env) (h2 : f 2 = e2.eval env)
    (h3 : f 3 = e3.eval env) :
    ∑ i, f i ^ 2 = sqSum [e0, e1, e2, e3] env := by
  rw [Fin.sum_univ_four, h0, h1, h2, h3]
  change _ = e0.eval env ^ 2 + (e1.eval env ^ 2 + (e2.eval env ^ 2 + (e3.eval env ^ 2 + 0)))
  ring

/-- `Σ` over `Fin 6` as `Poly.sqSum`. -/
theorem sum_six_eq_sqSum (f : Fin 6 → ℝ) (e0 e1 e2 e3 e4 e5 : Ex) (env : List ℝ)
    (h0 : f 0 = e0.eval env) (h1 : f 1 = e1.eval env) (h2 : f 2 = e2.eval env)
    (h3 : f 3 = e3.eval env) (h4 : f 4 = e4.eval env) (h5 : f 5 = e5.eval env) :
    ∑ i, f i ^ 2 = sqSum [e0, e1, e2, e3, e4, e5] env := by
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  change _ = e0.eval env ^ 2 + (e1.eval env ^ 2 + (e2.eval env ^ 2 + (e3.eval env ^ 2 +
    (e4.eval env ^ 2 + (e5.eval env ^ 2 + 0)))))
  ring

/-- The strict Gershgorin rows of a `4 × 4` matrix (what the ball `Goal` checks). -/
def Gersh4Atoms (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) : Prop :=
  0 < M 0 0 - μ - |M 0 1| - |M 0 2| - |M 0 3| ∧ 0 < M 1 1 - μ - |M 1 0| - |M 1 2| - |M 1 3| ∧
    0 < M 2 2 - μ - |M 2 0| - |M 2 1| - |M 2 3| ∧ 0 < M 3 3 - μ - |M 3 0| - |M 3 1| - |M 3 2|

theorem gersh4_of_atoms {M : Fin 4 → Fin 4 → ℝ} {μ : ℝ} (h : Gersh4Atoms M μ) :
    GershTest M μ :=
  gersh4_of h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The strict weighted Gershgorin rows of a `4 × 4` matrix (`wgersh4_of`). -/
def WGersh4Atoms (d : Fin 4 → ℝ) (M : Fin 4 → Fin 4 → ℝ) (μ : ℝ) : Prop :=
  0 < M 0 0 - μ - |M 0 1| * (d 1 / d 0) - |M 0 2| * (d 2 / d 0) - |M 0 3| * (d 3 / d 0) ∧
    0 < M 1 1 - μ - |M 1 0| * (d 0 / d 1) - |M 1 2| * (d 2 / d 1) - |M 1 3| * (d 3 / d 1) ∧
    0 < M 2 2 - μ - |M 2 0| * (d 0 / d 2) - |M 2 1| * (d 1 / d 2) - |M 2 3| * (d 3 / d 2) ∧
    0 < M 3 3 - μ - |M 3 0| * (d 0 / d 3) - |M 3 1| * (d 1 / d 3) - |M 3 2| * (d 2 / d 3)

theorem wgersh4_of_atoms {d : Fin 4 → ℝ} {M : Fin 4 → Fin 4 → ℝ} {μ : ℝ}
    (h : WGersh4Atoms d M μ) : WGershTest d M μ :=
  wgersh4_of h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The strict weighted Gershgorin rows of a `6 × 6` matrix, written out. -/
def WGersh6Atoms (d : Fin 6 → ℝ) (M : Fin 6 → Fin 6 → ℝ) (μ : ℝ) : Prop :=
  0 < M 0 0 - μ - |M 0 1| * (d 1 / d 0) - |M 0 2| * (d 2 / d 0) - |M 0 3| * (d 3 / d 0) -
      |M 0 4| * (d 4 / d 0) - |M 0 5| * (d 5 / d 0) ∧
    0 < M 1 1 - μ - |M 1 0| * (d 0 / d 1) - |M 1 2| * (d 2 / d 1) - |M 1 3| * (d 3 / d 1) -
      |M 1 4| * (d 4 / d 1) - |M 1 5| * (d 5 / d 1) ∧
    0 < M 2 2 - μ - |M 2 0| * (d 0 / d 2) - |M 2 1| * (d 1 / d 2) - |M 2 3| * (d 3 / d 2) -
      |M 2 4| * (d 4 / d 2) - |M 2 5| * (d 5 / d 2) ∧
    0 < M 3 3 - μ - |M 3 0| * (d 0 / d 3) - |M 3 1| * (d 1 / d 3) - |M 3 2| * (d 2 / d 3) -
      |M 3 4| * (d 4 / d 3) - |M 3 5| * (d 5 / d 3) ∧
    0 < M 4 4 - μ - |M 4 0| * (d 0 / d 4) - |M 4 1| * (d 1 / d 4) - |M 4 2| * (d 2 / d 4) -
      |M 4 3| * (d 3 / d 4) - |M 4 5| * (d 5 / d 4) ∧
    0 < M 5 5 - μ - |M 5 0| * (d 0 / d 5) - |M 5 1| * (d 1 / d 5) - |M 5 2| * (d 2 / d 5) -
      |M 5 3| * (d 3 / d 5) - |M 5 4| * (d 4 / d 5)

theorem wgersh6_of_atoms {d : Fin 6 → ℝ} {M : Fin 6 → Fin 6 → ℝ} {μ : ℝ}
    (h : WGersh6Atoms d M μ) : WGershTest d M μ := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_succ] <;> linarith

end RevealingRR.CertCheck.TubeCert
