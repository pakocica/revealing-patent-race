import RevealingRR.CertCheckChartDecT8Data

set_option linter.style.longLine false

/-!
# `decT8` (field 11 of `N7bT.Data_srcnc.Certificate`): the chart glue

The last unbounded field: `SourceDecIneq (Ici 10)` on the fixed-`p`
tube T8 (`centerFixedP rowsT8 (1/11)`, `θ′ = chartθ′ (7/5000000) 5`; Proposition 8 `nprop:alleq`), in the rescaled form of
its identities (L1)–(L4); here those identities are Lean theorems, and the rescaled bounded goals are the hypotheses
`HT1`, `HA`, `HB` of `decT8_of` (checked by affine arithmetic in the kernel, `CertCheckChartDecT8.lean`).

* §1 the rescaled forms: at `y = (1 − s X̂, 1 − s Ŷ, s Ŵ)` with `X̂ − Ŷ = s m̂` and `N(X̂, Ŷ) = s³ n̂`,
  `Gcrit = (s n̂ − p(1 − s X̂) m̂)/m̂` (`gcrit_eq`, (L3)) and `PhiN5 = Φnum/m̂²` (`phiN5_eq`, (L4));
* §2 the chart quantities `X̂ … n̂` at `(s, p, η)` (`δᵢ = θ′_z s⁶ ηᵢ`), with the centre polynomials as atoms
  (`cX` … `cV`), and the three regions' rescaled quantities: `Φ₁ = Φnum/s`, `G₁ = Gcrit m̂/s` (`p = s q`),
  `G_A = Gcrit m̂`, `G_B = Gcrit m̂/p` (`s = w p`), each a `ring` identity (`phinum_T1`, `gA_T1`, `gA_B`);
* §3 `core`: the case split `p ≤ 3s/2` (T1, `q = p/s ∈ [0, 3/2]`), `p ≥ 3/22` (A), else (B, `w = s/p ∈ [0, 2/3]`);
* §4 `decT8_of`: the field from (I1), (I2) (as real identities) and the three bounded goals.

No kernel computation here.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.ChartDecT8

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamChart RevealingRR.CertCheck.TubeT8Crit

/-! ## 1. The rescaled forms (L1)–(L4) -/

/-- `N` of (L1): `F1A ρ y₀ y₁ 0 p + p (y₁ − y₀)` at `y₀ = 1 − s X`, `y₁ = 1 − s Y`, `ρ s = 1 − s`. -/
noncomputable def NN (X Y p s : ℝ) : ℝ :=
  1 / 2 - X + s ^ 2 * X ^ 2 / 2 - p * s * Y + p * s ^ 2 * X * Y

/-- `Φnum` of (L4) (`snc_t8.Phinum`). -/
noncomputable def Phinum (n m X Y W p s : ℝ) : ℝ :=
  s ^ 2 * n ^ 2 / 2 + s * (s * n - p * (1 - s * X) * m) * (Y - W) * m -
    ((1 - s) * m + s ^ 2 * n) * (X * m - n)

theorem rho_eq {ρ s : ℝ} (hs : s ≠ 0) (hρ : (1 + ρ) * s = 1) : ρ = (1 - s) / s := by
  field_simp
  linarith

/-- (L2), (L1): `B − A = s² m` and `F1A ρ A B 0 p = s³ n − p s² m`. -/
theorem f1a_eq {ρ s p X Y m n : ℝ} (hρ : (1 + ρ) * s = 1) (hXY : X - Y = s * m)
    (hN : NN X Y p s = s ^ 3 * n) :
    (1 - s * Y) - (1 - s * X) = s ^ 2 * m ∧
      Asymmetric.F1A ρ (1 - s * X) (1 - s * Y) 0 p = s ^ 3 * n - p * (s ^ 2 * m) := by
  refine ⟨by linear_combination s * hXY, ?_⟩
  unfold Asymmetric.F1A
  unfold NN at hN
  linear_combination (-X) * hρ + hN - p * s * hXY

/-- **(L3)**: `Gcrit` in the rescaled form. -/
theorem gcrit_eq {ρ s p X Y m n : ℝ} (hs : s ≠ 0) (hm : m ≠ 0) (hρ : (1 + ρ) * s = 1)
    (hXY : X - Y = s * m) (hN : NN X Y p s = s ^ 3 * n) :
    NumericalReductions.Gcrit ρ (1 - s * X) (1 - s * Y) p = (s * n - p * (1 - s * X) * m) / m := by
  obtain ⟨hBA, hF⟩ := f1a_eq hρ hXY hN
  unfold NumericalReductions.Gcrit
  rw [hBA, hF]
  field_simp
  ring

/-- **(L4)**: `PhiN5` in the rescaled form. -/
theorem phiN5_eq {ρ s p X Y W m n : ℝ} (hs : s ≠ 0) (hm : m ≠ 0) (hρ : (1 + ρ) * s = 1)
    (hXY : X - Y = s * m) (hN : NN X Y p s = s ^ 3 * n) :
    NumericalReductions.PhiN5 ρ (1 - s * X) (1 - s * Y) (s * W) p = Phinum n m X Y W p s / m ^ 2 := by
  obtain ⟨hBA, hF⟩ := f1a_eq hρ hXY hN
  have hY : Y = X - s * m := by linarith
  rw [rho_eq hs hρ] at hF ⊢
  unfold NumericalReductions.PhiN5 NumericalReductions.e0crit NumericalReductions.Gcrit
  rw [hBA, hF, hY]
  unfold Phinum
  field_simp
  ring

/-! ## 2. The chart quantities -/

/-- The centre atoms at `u = 40/19 p − 1`, `v = 22 s − 1`: `X = −Q₀`, `Y = −Q₁`, `W = Q₂`, `Mc`, `V`. -/
noncomputable def cX (s p : ℝ) : ℝ := -ev2 Q0 (40 / 19 * p - 1) (22 * s - 1)
noncomputable def cY (s p : ℝ) : ℝ := -ev2 Q1 (40 / 19 * p - 1) (22 * s - 1)
noncomputable def cW (s p : ℝ) : ℝ := ev2 Q2 (40 / 19 * p - 1) (22 * s - 1)
noncomputable def cM (s p : ℝ) : ℝ := ev2 McT8 (40 / 19 * p - 1) (22 * s - 1)
noncomputable def cV (s p : ℝ) : ℝ := ev2 VT8 (40 / 19 * p - 1) (22 * s - 1)

/-- `X̂ = X − θ s⁵ η₀` (`θ = θ′_z = 7/5000000`). -/
noncomputable def Xh (s p e0 : ℝ) : ℝ := cX s p - 7 / 5000000 * s ^ 5 * e0
/-- `Ŷ = Y − θ s⁵ η₁`. -/
noncomputable def Yh (s p e1 : ℝ) : ℝ := cY s p - 7 / 5000000 * s ^ 5 * e1
/-- `Ŵ = W + θ s⁵ η₂`. -/
noncomputable def Wh (s p e2 : ℝ) : ℝ := cW s p + 7 / 5000000 * s ^ 5 * e2
/-- `m̂ = (X̂ − Ŷ)/s = Mc + θ s⁴ (η₁ − η₀)`. -/
noncomputable def mh (s p e0 e1 : ℝ) : ℝ := cM s p + 7 / 5000000 * s ^ 4 * (e1 - e0)

/-- `D_n = (N(X̂, Ŷ) − N(X, Y))/(θ s⁵)`. -/
noncomputable def Dn (s p e0 e1 : ℝ) : ℝ :=
  e0 - s ^ 2 * e0 * cX s p + s ^ 2 / 2 * (7 / 5000000 * s ^ 5) * e0 ^ 2 + p * s * e1 -
    p * s ^ 2 * (e0 * cY s p + cX s p * e1) + p * s ^ 2 * (7 / 5000000 * s ^ 5) * (e0 * e1)

/-- `n̂ = N(X̂, Ŷ)/s³ = X Mc − K₀(p) − 22 s V + θ s² D_n`. -/
noncomputable def nh (s p e0 e1 : ℝ) : ℝ :=
  cX s p * cM s p - -(p * (1 - p) / 4) - 22 * s * cV s p + 7 / 5000000 * s ^ 2 * Dn s p e0 e1

/-- T1 (`p = s q`): `R̂ = (X̂ m̂ − n̂)/s`. -/
noncomputable def Rh (s q e0 e1 : ℝ) : ℝ :=
  7 / 5000000 * s ^ 3 * (cX s (s * q) * (e1 - e0)) - 7 / 5000000 * s ^ 4 * (e0 * cM s (s * q)) -
    (7 / 5000000) ^ 2 * s ^ 8 * (e0 * (e1 - e0)) - q * (1 - s * q) / 4 + 22 * cV s (s * q) -
    7 / 5000000 * s * Dn s (s * q) e0 e1

/-- T1: `G₁ = Gcrit m̂/s`. -/
noncomputable def G1 (s q e0 e1 : ℝ) : ℝ :=
  nh s (s * q) e0 e1 - q * (1 - s * Xh s (s * q) e0) * mh s (s * q) e0 e1

/-- T1: `Φ₁ = Φnum/s`. -/
noncomputable def Phi1 (s q e0 e1 e2 : ℝ) : ℝ :=
  s * nh s (s * q) e0 e1 ^ 2 / 2 + s * G1 s q e0 e1 * (Yh s (s * q) e1 - Wh s (s * q) e2) * mh s (s * q) e0 e1 -
    ((1 - s) * mh s (s * q) e0 e1 + s ^ 2 * nh s (s * q) e0 e1) * Rh s q e0 e1

/-- A: `G_A = Gcrit m̂`. -/
noncomputable def GA (s p e0 e1 : ℝ) : ℝ := s * nh s p e0 e1 - p * (1 - s * Xh s p e0) * mh s p e0 e1

/-- B (`s = w p`): `G_B = Gcrit m̂/p`. -/
noncomputable def GB (p w e0 e1 : ℝ) : ℝ :=
  w * nh (w * p) p e0 e1 - (1 - w * p * Xh (w * p) p e0) * mh (w * p) p e0 e1

/-- The bounded goal of region T1 (`s ∈ [0, 1/11]`, `q ∈ [0, 3/2]`, `η ∈ [−1, 1]³`). -/
def PropT1 (s q e0 e1 e2 : ℝ) : Prop :=
  0 < mh s (s * q) e0 e1 ∧ (0 < Phi1 s q e0 e1 e2 ∨ 0 < -Phi1 s q e0 e1 e2 ∨ 0 < -G1 s q e0 e1)

/-- The bounded goal of region A (`s ∈ [0, 1/11]`, `p ∈ [3/22, 19/20]`). -/
def PropA (s p e0 e1 : ℝ) : Prop := 0 < mh s p e0 e1 ∧ 0 < -GA s p e0 e1

/-- The bounded goal of region B (`p ∈ [0, 3/22]`, `w ∈ [0, 2/3]`). -/
def PropB (p w e0 e1 : ℝ) : Prop := 0 < mh (w * p) p e0 e1 ∧ 0 < -GB p w e0 e1

/-- T1: `Φnum = s Φ₁` (a `ring` identity in the atoms). -/
theorem phinum_T1 (s q e0 e1 e2 : ℝ) :
    Phinum (nh s (s * q) e0 e1) (mh s (s * q) e0 e1) (Xh s (s * q) e0) (Yh s (s * q) e1) (Wh s (s * q) e2)
      (s * q) s = s * Phi1 s q e0 e1 e2 := by
  unfold Phinum Phi1 G1 Rh nh Dn Xh Yh Wh mh
  ring

/-- T1: `G_A = s G₁`. -/
theorem gA_T1 (s q e0 e1 : ℝ) : GA s (s * q) e0 e1 = s * G1 s q e0 e1 := by
  unfold GA G1
  ring

/-- B: `G_A = p G_B`. -/
theorem gA_B (p w e0 e1 : ℝ) : GA (w * p) p e0 e1 = p * GB p w e0 e1 := by
  unfold GA GB
  ring

/-! ## 3. The three regions -/

/-- **The rescaled decision at every chart point** `s ∈ (0, 1/11]`, `p ∈ [0, 19/20]`, `η ∈ [−1, 1]³`. -/
theorem core
    (HT1 : ∀ s q e0 e1 e2 : ℝ, s ∈ Icc (0 : ℝ) (1 / 11) → q ∈ Icc (0 : ℝ) (3 / 2) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → PropT1 s q e0 e1 e2)
    (HA : ∀ s p e0 e1 : ℝ, s ∈ Icc (0 : ℝ) (1 / 11) → p ∈ Icc (3 / 22 : ℝ) (19 / 20) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → PropA s p e0 e1)
    (HB : ∀ p w e0 e1 : ℝ, p ∈ Icc (0 : ℝ) (3 / 22) → w ∈ Icc (0 : ℝ) (2 / 3) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → PropB p w e0 e1)
    {s p e0 e1 e2 : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 11) (hp : p ∈ Icc (0 : ℝ) (19 / 20))
    (h0 : e0 ∈ Icc (-1 : ℝ) 1) (h1 : e1 ∈ Icc (-1 : ℝ) 1) (h2 : e2 ∈ Icc (-1 : ℝ) 1) :
    0 < mh s p e0 e1 ∧
      (Phinum (nh s p e0 e1) (mh s p e0 e1) (Xh s p e0) (Yh s p e1) (Wh s p e2) p s ≠ 0 ∨ GA s p e0 e1 < 0) := by
  rcases le_or_gt p (3 / 2 * s) with hT1 | hT2
  · -- T1: `p = s q`
    obtain ⟨q, hq, rfl⟩ : ∃ q ∈ Icc (0 : ℝ) (3 / 2), p = s * q := by
      refine ⟨p / s, ⟨div_nonneg hp.1 hs0.le, ?_⟩, by field_simp⟩
      rw [div_le_iff₀ hs0]
      linarith
    obtain ⟨hm, hd⟩ := HT1 s q e0 e1 e2 ⟨hs0.le, hs1⟩ hq h0 h1 h2
    refine ⟨hm, ?_⟩
    rw [phinum_T1, gA_T1]
    rcases hd with h | h | h
    · exact Or.inl (mul_ne_zero hs0.ne' h.ne')
    · exact Or.inl (mul_ne_zero hs0.ne' (by linarith))
    · exact Or.inr (mul_neg_of_pos_of_neg hs0 (by linarith))
  rcases le_or_gt (3 / 22) p with hA | hB
  · -- A
    obtain ⟨hm, hd⟩ := HA s p e0 e1 ⟨hs0.le, hs1⟩ ⟨hA, hp.2⟩ h0 h1
    exact ⟨hm, Or.inr (by linarith)⟩
  · -- B: `s = w p`
    have hp0 : 0 < p := by linarith
    obtain ⟨w, hw, rfl⟩ : ∃ w ∈ Icc (0 : ℝ) (2 / 3), s = w * p := by
      refine ⟨s / p, ⟨div_nonneg hs0.le hp0.le, ?_⟩, by field_simp⟩
      rw [div_le_iff₀ hp0]
      linarith
    obtain ⟨hm, hd⟩ := HB p w e0 e1 ⟨hp.1, hB.le⟩ hw h0 h1
    refine ⟨hm, Or.inr ?_⟩
    rw [gA_B]
    exact mul_neg_of_pos_of_neg hp0 (by linarith)

/-! ## 4. The field -/

/-- The chart point of `ρ ≥ 10`: `s = sChart ρ ∈ (0, 1/11]`, and the centre of T8 in `z`-form. -/
theorem chart_point {ρ : ℝ} (hρ : ρ ∈ Ici (10 : ℝ)) (p : ℝ) :
    0 < sChart ρ ∧ sChart ρ ≤ 1 / 11 ∧ (1 + ρ) * sChart ρ = 1 ∧
      (centerFixedP rowsT8 (1 / 11)).Z p ρ 0 = 1 - sChart ρ * cX (sChart ρ) p ∧
      (centerFixedP rowsT8 (1 / 11)).Z p ρ 1 = 1 - sChart ρ * cY (sChart ρ) p ∧
      (centerFixedP rowsT8 (1 / 11)).Z p ρ 2 = sChart ρ * cW (sChart ρ) p := by
  have h10 : (10 : ℝ) ≤ ρ := hρ
  obtain ⟨hsI, hs, hρs⟩ := chart_s (K := Ici (10 : ℝ)) (a := 10) (sK := 1 / 11) (fun _ h => h) (by norm_num)
    (by norm_num [sChart]) hρ
  set s := sChart ρ with hs_def
  have hu : p * (2 / (19 / 20)) + -1 = 40 / 19 * p - 1 := by ring
  have hv : 2 * s / (1 / 11) - 1 = 22 * s - 1 := by ring
  have hd : ((1 / 22 : ℚ) : ℝ) + ((1 / 22 : ℚ) : ℝ) * (22 * s - 1) = s := by push_cast; ring
  have z0 := zform_of chkQ0 (40 / 19 * p - 1) (22 * s - 1)
  have z1 := zform_of chkQ1 (40 / 19 * p - 1) (22 * s - 1)
  have z2 := zform_of chkQ2 (40 / 19 * p - 1) (22 * s - 1)
  rw [hd, pow_one] at z0 z1 z2
  refine ⟨hs, hsI.2, hρs, ?_, ?_, ?_⟩
  · unfold centerFixedP; rw [ofPoly2_Z, ← hs_def, hu, hv, z0]; unfold cX; push_cast; ring
  · unfold centerFixedP; rw [ofPoly2_Z, ← hs_def, hu, hv, z1]; unfold cY; push_cast; ring
  · unfold centerFixedP; rw [ofPoly2_Z, ← hs_def, hu, hv, z2]; unfold cW; push_cast; ring

/-- **`decT8` from the identities (I1), (I2) and the three bounded goals** (Proposition 8 `nprop:alleq`). -/
theorem decT8_of
    (hI1 : ∀ s p : ℝ, cX s p - cY s p = s * cM s p)
    (hI2 : ∀ s p : ℝ, s ≠ 0 →
      NN (cX s p) (cY s p) p s = s ^ 3 * (cX s p * cM s p - -(p * (1 - p) / 4) - 22 * s * cV s p))
    (HT1 : ∀ s q e0 e1 e2 : ℝ, s ∈ Icc (0 : ℝ) (1 / 11) → q ∈ Icc (0 : ℝ) (3 / 2) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → PropT1 s q e0 e1 e2)
    (HA : ∀ s p e0 e1 : ℝ, s ∈ Icc (0 : ℝ) (1 / 11) → p ∈ Icc (3 / 22 : ℝ) (19 / 20) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → PropA s p e0 e1)
    (HB : ∀ p w e0 e1 : ℝ, p ∈ Icc (0 : ℝ) (3 / 22) → w ∈ Icc (0 : ℝ) (2 / 3) → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → PropB p w e0 e1) :
    SourceDecIneq (Ici (10 : ℝ)) tubeT8.c tubeT8.θ' (fun _ => 0) (fun _ => 19 / 20) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨hs, hs1, hρs, hZ0, hZ1, hZ2⟩ := chart_point hρ p
  have hδ' : ∀ i, |δ i| ≤ θ'zT8 * sChart ρ ^ (5 + 1) := hδ
  set s := sChart ρ with hs_def
  have hη : ∀ i, ∃ η : ℝ, η ∈ Icc (-1 : ℝ) 1 ∧ δ i = θ'zT8 * s ^ (5 + 1) * η := fun i =>
    ⟨_, (chart_eta (hδ' i)).1, (chart_eta (hδ' i)).2.symm⟩
  obtain ⟨η0, hη0, hδ0⟩ := hη 0
  obtain ⟨η1, hη1, hδ1⟩ := hη 1
  obtain ⟨η2, hη2, hδ2⟩ := hη 2
  have hp' : p ∈ Icc (0 : ℝ) (19 / 20) := hp
  obtain ⟨hm, hdec⟩ := core HT1 HA HB hs hs1 hp' hη0 hη1 hη2
  have hy0 : (centerFixedP rowsT8 (1 / 11)).Z p ρ 0 + δ 0 = 1 - s * Xh s p η0 := by
    rw [hZ0, hδ0]; unfold Xh θ'zT8; ring
  have hy1 : (centerFixedP rowsT8 (1 / 11)).Z p ρ 1 + δ 1 = 1 - s * Yh s p η1 := by
    rw [hZ1, hδ1]; unfold Yh θ'zT8; ring
  have hy2 : (centerFixedP rowsT8 (1 / 11)).Z p ρ 2 + δ 2 = s * Wh s p η2 := by
    rw [hZ2, hδ2]; unfold Wh θ'zT8; ring
  have hXY : Xh s p η0 - Yh s p η1 = s * mh s p η0 η1 := by
    unfold Xh Yh mh
    linear_combination hI1 s p
  have hN : NN (Xh s p η0) (Yh s p η1) p s = s ^ 3 * nh s p η0 η1 := by
    have h2 := hI2 s p hs.ne'
    unfold NN at h2 ⊢
    unfold Xh Yh nh Dn
    linear_combination h2
  change NumericalReductions.PhiN5 ρ ((centerFixedP rowsT8 (1 / 11)).Z p ρ 0 + δ 0)
      ((centerFixedP rowsT8 (1 / 11)).Z p ρ 1 + δ 1) ((centerFixedP rowsT8 (1 / 11)).Z p ρ 2 + δ 2) p ≠ 0 ∨
    NumericalReductions.Gcrit ρ ((centerFixedP rowsT8 (1 / 11)).Z p ρ 0 + δ 0)
      ((centerFixedP rowsT8 (1 / 11)).Z p ρ 1 + δ 1) p ≤ 0 ∨ _
  rw [hy0, hy1, hy2]
  rcases hdec with hΦ | hG
  · left
    rw [phiN5_eq hs.ne' hm.ne' hρs hXY hN]
    exact div_ne_zero hΦ (pow_ne_zero 2 hm.ne')
  · right; left
    rw [gcrit_eq hs.ne' hm.ne' hρs hXY hN]
    exact (div_neg_of_neg_of_pos hG hm).le

end RevealingRR.CertCheck.ChartDecT8
