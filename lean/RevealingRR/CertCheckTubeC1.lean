import RevealingRR.CertCheckTubeChart

/-!
# CertCheckTubeC1: the critical-point fields `CritQSEnu`, `CritQAEnu` of the C¹ tubes

The `crit` fields of the extended systems (`N7bC1TubeS.lean`: `CritQSEnu`; `N7bC1Tube.lean`:
`CritQAEnu`; used by the C¹ tubes `SE` (`N7bTubeDataRhoX.lean`), `SN`, `AN`, `AI`
(`RootBoxDataCert.lean`), `TE` (`N7bTubeDataStage2.lean`)) quantify over the stable eigenvalue
`ν ∈ (−∞, 0)` with the rational equation `ν = λ(S(ν))`. Here they become statements on a
**compact** box, checked by a ball `Goal`:

* `ν = −w/(1 − w)`, `w ∈ [0, 1]` (`w = 1` is `ν = −∞`);
* the equation, multiplied by its denominators, is the cubic `PS q ν` (system S, identity (C1S))
  or the quartic `PA q a ρ ν` (system A, identity (E1)); `PS_root`, `PA_root` prove
  that every solution is a root;
* `(1 − w)³ PS(q, ν(w)) = PSw q w` and `(1 − w)⁴ PA(…, ν(w)) = PAw … w` are polynomials in `w`
  (`PSw_eq`, `PAw_eq`), so the box statement is "`PSw ≠ 0` or the conclusion holds", regular on
  the whole box;
* `critQSEnu_of_qw` (box `(q, w) ∈ [0, 1]²`), `critQAEnu_of_qgw` (box `(q, g, w) ∈ [0, 1] × [0, 3]
  × [0, 1]`, the root `a` as in `CertCheckTube.critA_g`), with the conclusions as strict atoms for
  constant `p_max`, `R` (`CritAtomsSE`, `CritAtomsAE`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.N7bT

/-! ## 1. System S: the cubic in `ν` -/

/-- `A₁₁ = E1 + ρ_S − q + 2q E1` at the symmetric critical point. -/
noncomputable def A11S (q : ℝ) : ℝ := E1q q + rhoSq q - q + 2 * q * E1q q
/-- `A₂₂ = q E1 + ρ_S + q E1`. -/
noncomputable def A22S (q : ℝ) : ℝ := q * E1q q + rhoSq q + q * E1q q

/-- The cubic of identity (C1S): `PS = (A₁₁ − ν)(A₂₂ − ν)(ν − λ(S(ν)))`. -/
noncomputable def PS (q ν : ℝ) : ℝ :=
  (A11S q - ν) * (A22S q - ν) * ν + q * (1 - q) * E1q q * (1 - E1q q) * (A22S q - ν) +
    (1 - q) * ((q ^ 2 - 1) * E1q q ^ 2 * (1 - E1q q)) + (1 - q) * q * E1q q ^ 2 * (A11S q - ν) +
    (1 - q) * E1q q * (A11S q - ν) * (A22S q - ν)

/-- `(1 − w)³ PS(q, −w/(1 − w))`, a polynomial in `w`. -/
noncomputable def PSw (q w : ℝ) : ℝ :=
  (A11S q * (1 - w) + w) * (A22S q * (1 - w) + w) * -w +
    q * (1 - q) * E1q q * (1 - E1q q) * (A22S q * (1 - w) + w) * (1 - w) ^ 2 +
    (1 - q) * ((q ^ 2 - 1) * E1q q ^ 2 * (1 - E1q q)) * (1 - w) ^ 3 +
    (1 - q) * q * E1q q ^ 2 * (A11S q * (1 - w) + w) * (1 - w) ^ 2 +
    (1 - q) * E1q q * (A11S q * (1 - w) + w) * (A22S q * (1 - w) + w) * (1 - w)

theorem PSw_eq {q w : ℝ} (hw : w ≠ 1) : PSw q w = (1 - w) ^ 3 * PS q (-w / (1 - w)) := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold PSw PS
  field_simp
  ring

/-- Every solution of the `CritQSEnu` equation is a root of the cubic. -/
theorem PS_root {q ν : ℝ} (hA11 : A11S q - ν ≠ 0) (hA22 : A22S q - ν ≠ 0)
    (h : ν = lamS q (E1q q) (q * E1q q) (slope1Nu q ν) (slope0Nu q ν)) : PS q ν = 0 := by
  have hS1 : slope1Nu q ν * (A11S q - ν) = E1q q * (1 - E1q q) := by
    unfold slope1Nu; unfold A11S at hA11 ⊢; exact div_mul_cancel₀ _ hA11
  have hS0 : slope0Nu q ν * (A22S q - ν) =
      -((-E1q q + q * (q * E1q q)) * slope1Nu q ν + E1q q * (q * E1q q)) := by
    unfold slope0Nu; unfold A22S at hA22 ⊢; exact div_mul_cancel₀ _ hA22
  unfold lamS at h
  unfold PS
  linear_combination (A11S q - ν) * (A22S q - ν) * h -
    (q * (1 - q) * (A22S q - ν) + (1 - q) * (-E1q q + q ^ 2 * E1q q)) * hS1 +
    (1 - q) * (A11S q - ν) * hS0

/-- `ν < 0` as `ν = −w/(1 − w)` with `w = ν/(ν − 1) ∈ [0, 1)`. -/
theorem nu_as_w {ν : ℝ} (hν : ν < 0) :
    0 ≤ ν / (ν - 1) ∧ ν / (ν - 1) < 1 ∧ -(ν / (ν - 1)) / (1 - ν / (ν - 1)) = ν := by
  have h1 : ν - 1 < 0 := by linarith
  refine ⟨div_nonneg_of_nonpos hν.le h1.le, ?_, ?_⟩
  · rw [div_lt_one_of_neg h1]; linarith
  · have h2 : ν - 1 ≠ 0 := h1.ne
    have h3 : 1 - ν / (ν - 1) = -1 / (ν - 1) := by field_simp; ring
    rw [h3]; field_simp

theorem sqDist_four (x y : Fin 4 → ℝ) :
    sqDist x y = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
  unfold sqDist; rw [Fin.sum_univ_four]

theorem sqDist_six (x y : Fin 6 → ℝ) :
    sqDist x y = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 +
      (x 4 - y 4) ^ 2 + (x 5 - y 5) ^ 2 := by
  unfold sqDist; rw [Fin.sum_univ_six]

/-- **`CritQSEnu` from a statement on the compact box `(q, w) ∈ [0, 1]²`** (`ν = −w/(1 − w)`):
vacuity `V q` (no `ρ_S(q) ∈ J`), or `PSw ≠ 0` (no eigenvalue there), or the conclusion. -/
theorem critQSEnu_of_qw {J : Set ℝ} {c : TubeCenter 4} {pmax R : ℝ → ℝ} (V : ℝ → Prop)
    (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (h : ∀ q w, 0 ≤ q → q ≤ 1 → 0 ≤ w → w ≤ 1 → V q ∨ 0 < PSw q w ∨ 0 < -PSw q w ∨
      (q ≤ pmax (rhoSq q) ∧
        sqDist ![E1q q, q * E1q q, slope1Nu q (-w / (1 - w)), slope0Nu q (-w / (1 - w))]
          (c.Z q (rhoSq q)) ≤ R (rhoSq q) ^ 2)) :
    CritQSEnu J c pmax R := by
  intro q hq hρ ν hν hA11 heq
  obtain ⟨hq0, hq1⟩ := hq
  have hA22 : A22S q - ν ≠ 0 := by
    have : A22S q = (1 - q ^ 4) / (2 * q * (1 + q - q ^ 2)) := by
      unfold A22S E1q rhoSq
      have : 0 < 1 + q - q ^ 2 := by nlinarith
      field_simp; ring
    have hpos : 0 < A22S q := by
      rw [this]; apply div_pos
      · nlinarith [pow_pos hq0 2, pow_pos hq0 4, pow_lt_one₀ hq0.le hq1 (by norm_num : 4 ≠ 0)]
      · have : 0 < 1 + q - q ^ 2 := by nlinarith
        positivity
    linarith
  obtain ⟨hw0, hw1, hνw⟩ := nu_as_w hν
  have hP : PSw q (ν / (ν - 1)) = 0 := by
    rw [PSw_eq hw1.ne, hνw, PS_root hA11 hA22 heq, mul_zero]
  rcases h q (ν / (ν - 1)) hq0.le hq1.le hw0 hw1.le with h1 | h1 | h1 | h1
  · exact absurd h1 (hV q hq0 hq1 hρ)
  · rw [hP] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [hP, neg_zero] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [hνw] at h1; exact h1

/-- The conclusion of `CritQSEnu` for constant `p_max = pm`, `R = Rv`, as strict atoms. -/
def CritAtomsSE (c : TubeCenter 4) (pm Rv q ν : ℝ) : Prop :=
  0 < pm - q ∧ 0 < Rv ^ 2 - ((E1q q - c.Z q (rhoSq q) 0) ^ 2 + (q * E1q q - c.Z q (rhoSq q) 1) ^ 2 +
    (slope1Nu q ν - c.Z q (rhoSq q) 2) ^ 2 + (slope0Nu q ν - c.Z q (rhoSq q) 3) ^ 2)

/-- `critQSEnu_of_qw` for constant `p_max`, `R`, with the conclusion as atoms. -/
theorem critQSEnu_of_atoms {J : Set ℝ} {c : TubeCenter 4} {pm Rv : ℝ} (V : ℝ → Prop)
    (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (h : ∀ q w, 0 ≤ q → q ≤ 1 → 0 ≤ w → w ≤ 1 → V q ∨ 0 < PSw q w ∨ 0 < -PSw q w ∨
      CritAtomsSE c pm Rv q (-w / (1 - w))) :
    CritQSEnu J c (fun _ => pm) (fun _ => Rv) := by
  refine critQSEnu_of_qw V hV fun q w h0 h1 h2 h3 => ?_
  rcases h q w h0 h1 h2 h3 with h | h | h | ⟨hp, hR⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨by linarith, ?_⟩))
    rw [sqDist_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linarith

/-! ## 2. System A: the quartic in `ν` -/

/-- `A₁₁ = a + ρ + q b`, `b = E1(q)`. -/
noncomputable def A11A (q a ρ : ℝ) : ℝ := a + ρ + q * E1q q
/-- `A₂₂ = b + ρ + a`. -/
noncomputable def A22A (q a ρ : ℝ) : ℝ := E1q q + ρ + a
/-- `A₃₃ = q b + ρ + a`. -/
noncomputable def A33A (q a ρ : ℝ) : ℝ := q * E1q q + ρ + a
/-- `D(ν) = (A₁₁ − ν)(A₂₂ − ν) − q(1 − a)(1 − b)` (the denominator of `a1Nu`). -/
noncomputable def DA (q a ρ ν : ℝ) : ℝ :=
  (A11A q a ρ - ν) * (A22A q a ρ - ν) - q * (1 - a) * (1 - E1q q)

/-- The quartic of identity (E1): `PA = D(ν)(A₃₃ − ν)(ν − λ(S(ν)))`. -/
noncomputable def PA (q a ρ ν : ℝ) : ℝ :=
  ν * DA q a ρ ν * (A33A q a ρ - ν) - (1 - q) * (E1q q ^ 2 * (1 - E1q q) * (1 - a) -
    q * E1q q ^ 2 * (1 - a) * (A22A q a ρ - ν) - E1q q * DA q a ρ ν * (A33A q a ρ - ν) -
    q * E1q q * (1 - E1q q) * (1 - a) * (A33A q a ρ - ν))

/-- `D(ν(w)) (1 − w)²`. -/
noncomputable def DAw (q a ρ w : ℝ) : ℝ :=
  (A11A q a ρ * (1 - w) + w) * (A22A q a ρ * (1 - w) + w) - q * (1 - a) * (1 - E1q q) * (1 - w) ^ 2

/-- `(1 − w)⁴ PA(q, a, ρ, −w/(1 − w))`, a polynomial in `w`. -/
noncomputable def PAw (q a ρ w : ℝ) : ℝ :=
  -w * DAw q a ρ w * (A33A q a ρ * (1 - w) + w) - (1 - q) * (E1q q ^ 2 * (1 - E1q q) * (1 - a) *
    (1 - w) ^ 4 - q * E1q q ^ 2 * (1 - a) * (A22A q a ρ * (1 - w) + w) * (1 - w) ^ 3 -
    E1q q * DAw q a ρ w * (A33A q a ρ * (1 - w) + w) * (1 - w) -
    q * E1q q * (1 - E1q q) * (1 - a) * (A33A q a ρ * (1 - w) + w) * (1 - w) ^ 3)

theorem PAw_eq {q a ρ w : ℝ} (hw : w ≠ 1) :
    PAw q a ρ w = (1 - w) ^ 4 * PA q a ρ (-w / (1 - w)) := by
  have h1 : (1 - w) ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  unfold PAw PA DAw DA
  field_simp
  ring

/-- Every solution of the `CritQAEnu` equation is a root of the quartic. -/
theorem PA_root {q a ρ ν : ℝ} (hD : DA q a ρ ν ≠ 0) (hA22 : A22A q a ρ - ν ≠ 0)
    (hA33 : A33A q a ρ - ν ≠ 0)
    (h : ν = lamA q (E1q q) (q * E1q q) (b1Nu ρ q a (E1q q) ν)
      (c1Nu ρ q a (E1q q) (q * E1q q) ν)) : PA q a ρ ν = 0 := by
  have hD' : (a + ρ + q * E1q q - ν) * (E1q q + ρ + a - ν) - q * (1 - a) * (1 - E1q q) ≠ 0 := hD
  have hA22' : E1q q + ρ + a - ν ≠ 0 := hA22
  have hA33' : q * E1q q + ρ + a - ν ≠ 0 := hA33
  have ha1 : a1Nu ρ q a (E1q q) ν * DA q a ρ ν = E1q q * (1 - a) * (A22A q a ρ - ν) := by
    unfold a1Nu DA A11A A22A; exact div_mul_cancel₀ _ hD'
  have hb1 : b1Nu ρ q a (E1q q) ν * DA q a ρ ν = (1 - E1q q) * E1q q * (1 - a) := by
    unfold b1Nu
    rw [div_mul_eq_mul_div, mul_assoc, ha1, div_eq_iff hA22']
    unfold A22A; ring
  have hc1 : c1Nu ρ q a (E1q q) (q * E1q q) ν * (A33A q a ρ - ν) =
      E1q q * b1Nu ρ q a (E1q q) ν - q * E1q q * a1Nu ρ q a (E1q q) ν := by
    unfold c1Nu A33A; exact div_mul_cancel₀ _ hA33'
  unfold lamA at h
  unfold PA
  linear_combination DA q a ρ ν * (A33A q a ρ - ν) * h +
    (1 - q) * (E1q q - q * (A33A q a ρ - ν)) * hb1 - (1 - q) * (q * E1q q) * ha1 +
    (1 - q) * DA q a ρ ν * hc1

/-- **`CritQAEnu` from a statement on the compact box `(q, g, w) ∈ [0, 1] × [0, 3] × [0, 1]`**
(`g = √(Dn² + N²)`, `a = aOf q g`, `ρ = K(q) − a`, `ν = −w/(1 − w)`): the `g`-equation atoms, the
vacuity `V q g`, `PAw ≠ 0`, or the conclusion. -/
theorem critQAEnu_of_qgw {J : Set ℝ} {c : TubeCenter 6} {pmax R : ℝ → ℝ} (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g w, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 → 0 ≤ w → w ≤ 1 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        0 < PAw q (aOf q g) (Kq q - aOf q g) w ∨ 0 < -PAw q (aOf q g) (Kq q - aOf q g) w ∨
        (q ≤ pmax (Kq q - aOf q g) ∧
          sqDist ![aOf q g, E1q q, q * E1q q,
            a1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) (-w / (1 - w)),
            b1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) (-w / (1 - w)),
            c1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) (q * E1q q) (-w / (1 - w))]
            (c.Z q (Kq q - aOf q g)) ≤ R (Kq q - aOf q g) ^ 2)) :
    CritQAEnu J c pmax R := by
  intro q hq a ha hf hρ ν hν hD heq
  obtain ⟨hg0, hg3, hgsq, hA, hP1, hro⟩ := critA_g hq ha hf
  set g := Nq q / (1 - a) - Dnq q
  obtain ⟨hq0, hq1⟩ := hq
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hDn : 0 < Dnq q := by unfold Dnq; nlinarith
  have hden : 0 < 1 + q - q ^ 2 := by nlinarith
  have hb0 : 0 < E1q q := by unfold E1q; apply div_pos <;> nlinarith
  have hK : 0 < Kq q := by
    unfold Kq; apply div_pos
    · have : 0 < 1 - q ^ 2 := by nlinarith
      positivity
    · positivity
  have hA22 : A22A q a (Kq q - a) - ν ≠ 0 := by unfold A22A; intro h0; linarith
  have hA33 : A33A q a (Kq q - a) - ν ≠ 0 := by
    unfold A33A; intro h0; nlinarith
  obtain ⟨hw0, hw1, hνw⟩ := nu_as_w hν
  have hP : PAw q a (Kq q - a) (ν / (ν - 1)) = 0 := by
    rw [PAw_eq hw1.ne, hνw, PA_root hD hA22 hA33 heq, mul_zero]
  rcases h q g (ν / (ν - 1)) hq0.le hq1.le hg0 hg3 hw0 hw1.le with h1 | h1 | h1 | h1 | h1 | h1
  · rw [hgsq] at h1; linarith
  · rw [hgsq] at h1; linarith
  · exact absurd h1 (hV q g (Kq q - a) hq0 hq1 (by linarith) hP1 hro hρ)
  · rw [← hA, hP] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [← hA, hP, neg_zero] at h1; exact absurd h1 (lt_irrefl 0)
  · rw [← hA, hνw] at h1; exact h1

/-- The conclusion of `CritQAEnu` for constant `p_max = pm`, `R = Rv`, as strict atoms, at
`a = aOf q g`, `ρ = K(q) − a`. -/
def CritAtomsAE (c : TubeCenter 6) (pm Rv q g ν : ℝ) : Prop :=
  0 < pm - q ∧ 0 < Rv ^ 2 - ((aOf q g - c.Z q (Kq q - aOf q g) 0) ^ 2 +
    (E1q q - c.Z q (Kq q - aOf q g) 1) ^ 2 + (q * E1q q - c.Z q (Kq q - aOf q g) 2) ^ 2 +
    (a1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) ν - c.Z q (Kq q - aOf q g) 3) ^ 2 +
    (b1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) ν - c.Z q (Kq q - aOf q g) 4) ^ 2 +
    (c1Nu (Kq q - aOf q g) q (aOf q g) (E1q q) (q * E1q q) ν - c.Z q (Kq q - aOf q g) 5) ^ 2)

/-- `critQAEnu_of_qgw` for constant `p_max`, `R`, with the conclusion as atoms. -/
theorem critQAEnu_of_atoms {J : Set ℝ} {c : TubeCenter 6} {pm Rv : ℝ} (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g w, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 → 0 ≤ w → w ≤ 1 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        0 < PAw q (aOf q g) (Kq q - aOf q g) w ∨ 0 < -PAw q (aOf q g) (Kq q - aOf q g) w ∨
        CritAtomsAE c pm Rv q g (-w / (1 - w))) :
    CritQAEnu J c (fun _ => pm) (fun _ => Rv) := by
  refine critQAEnu_of_qgw V hV fun q g w h0 h1 h2 h3 h4 h5 => ?_
  rcases h q g w h0 h1 h2 h3 h4 h5 with h | h | h | h | h | ⟨hp, hR⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith, ?_⟩))))
    rw [sqDist_six]
    exact (sub_pos.1 hR).le

end RevealingRR.CertCheck.TubeCert
