import RevealingRR.Asymmetric

/-!
# One firm known to have a breakthrough: `φ^{1,B}`, `φ^{1,A}` and Lemmas SE.3, SE.5

Supplementary Appendix SE `SA:I` (see `Asymmetric.lean` for the setting).

* Lemma SE.3 `lem:EAB`: `φ^{1,B}(p)` is the unique fixed point of `Υ(z) = ψ⁻¹(ψ⁻¹(p z))` in
  `[0, 1]` (`lem_EAB_welldefined`); `φ^{1,B}`, `φ^{1,A} = ψ ∘ φ^{1,B}` are strictly increasing
  (`lem_EAB_strictMono`). Parts (i), (ii) concern trajectories; their algebraic core — the step
  from `eq:e1Be1A` to the bounds — is `lem_EAB_i_core`, `lem_EAB_ii_core`.
* Concavity: `φ^{1,B}` is concave on `[0, 1]` (`lem_E1Bconcave`), via
  convexity of `Ψ(z) = ψ(ψ(z))/z` from the sign of `Ψ''` (`eq:ddPsi`), computed with `HasDerivAt`.
* Lemma SE.5 `lem:e0Bdec`: `lem_e0Bdec_core`, with the explicit `ε` of `epsE6`; the bounds
  `E^{1,A} ≤ e^{1,A}_*` and `φ^{1,B}(p) ≤ E^{1,B}` (from SE.4 and SE.3) are hypotheses.
* Lemmas SE.4 `lem:e1ABinc` and SE.6 `lem:constraints1p`: the second-derivative computations
  and the boundary signs of the vector field.
-/

namespace RevealingRR.Asymmetric

open Set

noncomputable section

/-! ### The functions `φ^{1,B}`, `φ^{1,A}` (Lemma SE.3 `lem:EAB`) -/

/-- `ψ(ψ(z))/z` is strictly increasing where `ψ(z) ∈ (0, 1)` (cross-multiplied). -/
theorem psipsi_mul_lt {r b b' : ℝ} (hr : 0 < r) (hb : 0 < b) (hbb : b < b') (hb1 : b' < 1)
    (ha : 0 < psi r b) (ha1 : psi r b' < 1) :
    psi r (psi r b) * b' < psi r (psi r b') * b := by
  set a := psi r b with ha_def
  set a' := psi r b' with ha'_def
  have hb'0 : 0 < b' := hb.trans hbb
  have haa : a < a' := psi_lt_psi hb.le hbb hb1
  have ha1' : a < 1 := haa.trans ha1
  set c := psi r a with hc_def
  set c' := psi r a' with hc'_def
  have E3 := psi_mul (r := r) ha1'
  have E4 := psi_mul (r := r) ha1
  rw [← hc_def] at E3; rw [← hc'_def] at E4
  have k1 : a * b' < a' * b := psi_mul_lt hr hb hbb hb1
  have k2 : a / (1 - a) < a' / (1 - a') := by
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have k3 : a / b < a' / b' := by rw [div_lt_div_iff₀ hb hb'0]; linarith
  have k4 : a / (1 - a) * (a / b) < a' / (1 - a') * (a' / b') :=
    mul_lt_mul'' k2 k3 (div_pos ha (by linarith)).le (div_pos ha hb).le
  have eA : (c + r) / b = a / (1 - a) * (a / b) / 2 := by
    have : (1 - a) ≠ 0 := by linarith
    field_simp
    linear_combination E3
  have eA' : (c' + r) / b' = a' / (1 - a') * (a' / b') / 2 := by
    have : (1 - a') ≠ 0 := by linarith
    field_simp
    linear_combination E4
  have k5 : c / b < c' / b' := by
    have e1 : c / b = (c + r) / b - r / b := by ring
    have e2 : c' / b' = (c' + r) / b' - r / b' := by ring
    have : r / b' < r / b := div_lt_div_of_pos_left hr hb hbb
    rw [e1, e2, eA, eA']
    linarith
  rwa [div_lt_div_iff₀ hb hb'0] at k5

/-- The map `Υ(z) = ψ⁻¹(ψ⁻¹(p^B z))` of Lemma `lem:EAB`. -/
def Upsilon (r p z : ℝ) : ℝ := psiInv r (psiInv r (p * z))

/-- `ψ⁻¹` is the inverse of `ψ` on `[0, 1)`. -/
theorem psiInv_eq_iff {r y z : ℝ} (hy : 0 ≤ y + r) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    psiInv r y = z ↔ psi r z = y := by
  obtain ⟨h0, h1, h2⟩ := psiInv_spec hy
  constructor
  · rintro rfl; exact h2
  · intro h; exact psi_inj h0 h1 hz0 hz1 (by rw [h2, h])

/-- `z ∈ [0,1]` is a fixed point of `Υ`, written without `ψ⁻¹`:
`z, ψ(z) ∈ [0, 1)` and `ψ(ψ(z)) = p^B z`. -/
def IsPhiB (r p z : ℝ) : Prop :=
  0 ≤ z ∧ z < 1 ∧ 0 ≤ psi r z ∧ psi r z < 1 ∧ psi r (psi r z) = p * z

/-- `IsPhiB` is exactly "fixed point of `Υ` in `[0, 1]`" (for `r > 0`, `p^B ∈ [0, 1]`). -/
theorem isPhiB_iff_fixed {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    IsPhiB r p z ↔ (z ∈ Icc (0 : ℝ) 1 ∧ Upsilon r p z = z) := by
  constructor
  · rintro ⟨hz0, hz1, hy0, hy1, hyy⟩
    refine ⟨⟨hz0, hz1.le⟩, ?_⟩
    have hpz : 0 ≤ p * z + r := by have := mul_nonneg hp hz0; linarith
    have e1 : psiInv r (p * z) = psi r z := (psiInv_eq_iff hpz hy0 hy1).2 hyy
    unfold Upsilon; rw [e1]
    exact (psiInv_eq_iff (by linarith) hz0 hz1).2 rfl
  · rintro ⟨⟨hz0, hz1⟩, hfix⟩
    have hpz : 0 ≤ p * z + r := by have := mul_nonneg hp hz0; linarith
    obtain ⟨y0, y1, hy⟩ := psiInv_spec hpz
    obtain ⟨w0, w1, hw⟩ := psiInv_spec (r := r) (y := psiInv r (p * z)) (by linarith)
    unfold Upsilon at hfix
    rw [hfix] at w0 w1 hw
    refine ⟨hz0, w1, by rw [hw]; exact y0, by rw [hw]; exact y1, by rw [hw, hy]⟩

/-- Positivity of `z` and `ψ(z)` at a fixed point. -/
theorem IsPhiB.pos {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (h : IsPhiB r p z) :
    0 < z ∧ 0 < psi r z := by
  obtain ⟨hz0, hz1, hy0, hy1, hyy⟩ := h
  have hy : 0 < psi r z := by
    rcases hy0.lt_or_eq with h' | h'
    · exact h'
    · exfalso; rw [← h'] at hyy
      have : psi r 0 = -r := by simp [psi]
      rw [this] at hyy; nlinarith [mul_nonneg hp hz0]
  refine ⟨?_, hy⟩
  rcases hz0.lt_or_eq with h' | h'
  · exact h'
  · exfalso; rw [← h'] at hy; simp [psi] at hy; linarith

/-- Uniqueness of the fixed point (Lemma `lem:EAB`: `φ^{1,B}` is well defined). The paper argues
via strict concavity of `Υ`; here via strict monotonicity of `ψ(ψ(z))/z`. -/
theorem IsPhiB.unique {r p z z' : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (h : IsPhiB r p z)
    (h' : IsPhiB r p z') : z = z' := by
  obtain ⟨hz, hy⟩ := h.pos hr hp
  obtain ⟨hz', hy'⟩ := h'.pos hr hp
  rcases lt_trichotomy z z' with hl | hl | hl
  · have := psipsi_mul_lt hr hz hl h'.2.1 hy h'.2.2.2.1
    rw [h.2.2.2.2, h'.2.2.2.2] at this; nlinarith
  · exact hl
  · have := psipsi_mul_lt hr hz' hl h.2.1 hy' h.2.2.2.1
    rw [h.2.2.2.2, h'.2.2.2.2] at this; nlinarith

/-- Existence of the fixed point, located in `[ψ⁻¹(ψ⁻¹(0)), z*]`, for `p^B ∈ [0, 1]`. -/
theorem exists_isPhiB {r p : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ z, IsPhiB r p z ∧ psiInv r (psiInv r 0) ≤ z ∧ z ≤ zStar r := by
  obtain ⟨zs0, zs1, zsf, -⟩ := zstar_spec hr
  obtain ⟨-, hu1, hu⟩ := psiInv_spec (r := r) (y := 0) (by linarith)
  have hu0 : 0 < psiInv r 0 := psiInv_pos (by linarith)
  obtain ⟨-, hz1, hz⟩ := psiInv_spec (r := r) (y := psiInv r 0) (by linarith)
  have hz0 : 0 < psiInv r (psiInv r 0) := psiInv_pos (by linarith)
  set zs := zStar r
  set u0 := psiInv r 0
  set z0 := psiInv r u0
  have hus : u0 < zs := by
    by_contra hc
    have := psi_le_psi (r := r) zs0.le (not_lt.1 hc) hu1
    rw [zsf, hu] at this; linarith
  have hzs : z0 < zs := lt_of_psi_lt_psi zs0.le hz1 (by rw [hz, zsf]; exact hus)
  have hmap : ∀ z ∈ Icc z0 zs, psi r z < 1 := fun z hz' =>
    (psi_le_psi (hz0.le.trans hz'.1) hz'.2 zs1).trans_lt (by rw [zsf]; exact zs1)
  have hcont : ContinuousOn (fun z => psi r (psi r z) - p * z) (Icc z0 zs) := by
    have hpsi : ContinuousOn (psi r) (Icc z0 zs) :=
      (continuousOn_psi r).mono (fun z hz => show z < 1 from hz.2.trans_lt zs1)
    exact ((continuousOn_psi r).comp hpsi (fun z hz => show psi r z < 1 from hmap z hz)).sub
      (continuousOn_const.mul continuousOn_id)
  have h0 : psi r (psi r z0) - p * z0 ≤ 0 := by rw [hz, hu]; nlinarith
  have h1 : 0 ≤ psi r (psi r zs) - p * zs := by rw [zsf, zsf]; nlinarith
  obtain ⟨z, ⟨hza, hzb⟩, hzv⟩ := intermediate_value_Icc hzs.le hcont ⟨h0, h1⟩
  have hz0' : 0 < z := hz0.trans_le hza
  have hpz : u0 ≤ psi r z := by rw [← hz]; exact psi_le_psi hz0.le hza (hzb.trans_lt zs1)
  refine ⟨z, ⟨hz0'.le, hzb.trans_lt zs1, hu0.le.trans hpz, hmap z ⟨hza, hzb⟩, ?_⟩, hza, hzb⟩
  simp only at hzv; linarith

open Classical in
/-- `φ^{1,B}(p^B)`: the unique fixed point of `Υ` in `[0,1]` (Lemma `lem:EAB`); `0` if none. -/
def phiB (r p : ℝ) : ℝ := if h : ∃ z, IsPhiB r p z then h.choose else 0

/-- `φ^{1,A}(p^B) = ψ(φ^{1,B}(p^B))` (Lemma `lem:EAB`). -/
def phiA (r p : ℝ) : ℝ := psi r (phiB r p)

theorem phiB_spec {r p : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsPhiB r p (phiB r p) ∧ psiInv r (psiInv r 0) ≤ phiB r p ∧ phiB r p ≤ zStar r := by
  obtain ⟨z, hz, hlo, hhi⟩ := exists_isPhiB hr hp0 hp1
  have hex : ∃ z, IsPhiB r p z := ⟨z, hz⟩
  have hc : phiB r p = hex.choose := by simp [phiB, hex]
  have := hex.choose_spec
  rw [hc, IsPhiB.unique hr hp0 this hz]
  exact ⟨hz, hlo, hhi⟩

/-- Any fixed point of `Υ` is `φ^{1,B}(p^B)`. -/
theorem phiB_eq {r p z : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : IsPhiB r p z) :
    phiB r p = z :=
  IsPhiB.unique hr hp0 (phiB_spec hr hp0 hp1).1 h

/-- **Lemma SE.3 `lem:EAB`, well-definedness.** For `p^B ∈ [0, 1]`, `Υ` has a unique fixed point
in `[0, 1]`, namely `φ^{1,B}(p^B)`. -/
theorem lem_EAB_welldefined {r p : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃! z, z ∈ Icc (0 : ℝ) 1 ∧ Upsilon r p z = z := by
  refine ⟨phiB r p, (isPhiB_iff_fixed hr hp0).1 (phiB_spec hr hp0 hp1).1, ?_⟩
  intro z hz
  exact (phiB_eq hr hp0 hp1 ((isPhiB_iff_fixed hr hp0).2 hz)).symm

/-- The pair `(φ^{1,A}(p^B), φ^{1,B}(p^B))` makes `eq:ODE1pe-eq1` and `eq:ODE1pe-eq2` stationary at
belief `p^B` (proof of `lem:EAB`). -/
theorem phi_stationary {r p : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e0B : ℝ) :
    F1A r (phiA r p) (phiB r p) e0B p = 0 ∧ F1B r (phiA r p) (phiB r p) e0B p = 0 := by
  obtain ⟨⟨hz0, hz1, hy0, hy1, hyy⟩, -⟩ := phiB_spec hr hp0 hp1
  have E1 := psi_mul (r := r) hy1
  have E2 := psi_mul (r := r) hz1
  rw [hyy] at E1
  constructor
  · simp only [F1A, phiA]; linarith
  · simp only [F1B, phiA]; linarith

/-- At the critical belief, `φ^{1,B}(p^B_*) = e^{1,B}_*` and `φ^{1,A}(p^B_*) = e^{1,A}_*`. -/
theorem IsCrit.phi_eq {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B p) :
    phiB r p = e1B ∧ phiA r p = e1A := by
  have hB : phiB r p = e1B := by
    refine phiB_eq hr h.p_pos.le h.p_lt.le ⟨h.e1B_pos.le, h.e1B_lt, ?_, ?_, ?_⟩
    · rw [h.psi_e1B]; exact h.e1A_pos.le
    · rw [h.psi_e1B]; exact h.e1A_lt
    · rw [h.psi_e1B, h.psi_e1A, h.e0B_eq]
  exact ⟨hB, by rw [phiA, hB, h.psi_e1B]⟩

/-- `φ^{1,B}(0) = ψ⁻¹(ψ⁻¹(0)) > 0` (used in the proof of `lem:e0Bdec`). -/
theorem phiB_zero {r : ℝ} (hr : 0 < r) : phiB r 0 = psiInv r (psiInv r 0) ∧ 0 < phiB r 0 := by
  have hu0 : 0 < psiInv r 0 := psiInv_pos (by linarith)
  have hz0 : 0 < psiInv r (psiInv r 0) := psiInv_pos (by linarith)
  have h := (phiB_spec hr le_rfl zero_le_one).1
  have e1 : psi r (phiB r 0) = psiInv r 0 := by
    have := h.2.2.2.2; rw [zero_mul] at this
    exact ((psiInv_eq_iff (by linarith) h.2.2.1 h.2.2.2.1).2 this).symm
  have e2 : phiB r 0 = psiInv r (psiInv r 0) :=
    ((psiInv_eq_iff (by linarith) h.1 h.2.1).2 e1).symm
  exact ⟨e2, by rw [e2]; exact hz0⟩

/-- **Lemma SE.3 `lem:EAB`, monotonicity.** `φ^{1,B}` and `φ^{1,A}` are strictly increasing on
`[0, 1]`. -/
theorem lem_EAB_strictMono {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (phiB r) (Icc 0 1) ∧ StrictMonoOn (phiA r) (Icc 0 1) := by
  have hB : StrictMonoOn (phiB r) (Icc 0 1) := by
    intro p₁ hp₁ p₂ hp₂ hlt
    obtain ⟨h1, -⟩ := phiB_spec hr hp₁.1 hp₁.2
    obtain ⟨h2, -⟩ := phiB_spec hr hp₂.1 hp₂.2
    obtain ⟨hz1, hy1⟩ := h1.pos hr hp₁.1
    obtain ⟨hz2, hy2⟩ := h2.pos hr hp₂.1
    by_contra hc
    replace hc := not_lt.1 hc
    rcases hc.lt_or_eq with hl | hl
    · have := psipsi_mul_lt hr hz2 hl h1.2.1 hy2 h1.2.2.2.1
      rw [h1.2.2.2.2, h2.2.2.2.2] at this
      nlinarith [mul_pos hz1 hz2]
    · have e := h2.2.2.2.2; rw [hl, h1.2.2.2.2] at e
      have := mul_right_cancel₀ hz1.ne' e; linarith
  refine ⟨hB, ?_⟩
  intro p₁ hp₁ p₂ hp₂ hlt
  have := hB hp₁ hp₂ hlt
  exact psi_lt_psi (phiB_spec hr hp₁.1 hp₁.2).1.1 this (phiB_spec hr hp₂.1 hp₂.2).1.2.1

/-- **Lemma `lem:EAB` (i), algebraic core.** If `χ(e^{1,A}, p e^{1,B}) ≥ 0` and
`χ(e^{1,B}, e^{1,A}) ≥ 0` — i.e. `p e^{1,B} ≤ ψ(e^{1,A})` and `e^{1,A} ≤ ψ(e^{1,B})`, the
inequalities
`eq:e1Be1A` that the paper derives for the infima of a trajectory — then
`e^{1,B} ≥ φ^{1,B}(p)` and `e^{1,A} ≥ φ^{1,A}(p)`. -/
theorem lem_EAB_i_core {r p a b : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha0 : 0 < a) (hb0 : 0 ≤ b)
    (h1 : p * b ≤ psi r a) (h2 : a ≤ psi r b) : phiB r p ≤ b ∧ phiA r p ≤ a := by
  obtain ⟨⟨hz0, hz1, hy0, hy1, hyy⟩, -⟩ := phiB_spec hr hp0 hp1
  obtain ⟨hz, hy⟩ := (phiB_spec hr hp0 hp1).1.pos hr hp0
  have hB : phiB r p ≤ b := by
    by_contra hc
    replace hc := not_le.1 hc
    -- `ψ(b) < ψ(φ^{1,B}) < 1` and `ψ(b) ≥ a > 0`
    have hpb : psi r b < psi r (phiB r p) := psi_lt_psi hb0 hc hz1
    have hbpos : 0 < b := by
      rcases hb0.lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at h2; simp [psi] at h2; linarith
    have k := psipsi_mul_lt hr hbpos hc hz1 (ha0.trans_le h2) hy1
    rw [hyy] at k
    have k2 : psi r a ≤ psi r (psi r b) := psi_le_psi ha0.le h2 (hpb.trans hy1)
    nlinarith [mul_le_mul_of_nonneg_right h1 hz.le, mul_le_mul_of_nonneg_right k2 hz.le]
  refine ⟨hB, ?_⟩
  apply le_of_psi_le_psi (r := r) ha0.le hy1
  rw [hyy]
  calc p * phiB r p ≤ p * b := mul_le_mul_of_nonneg_left hB hp0
    _ ≤ psi r a := h1

/-- **Lemma `lem:EAB` (ii), algebraic core.** If `p e^{1,B} ≥ ψ(e^{1,A})` and `e^{1,A} ≥ ψ(e^{1,B})`
then `e^{1,B} ≤ φ^{1,B}(p)` and `e^{1,A} ≤ φ^{1,A}(p)`. -/
theorem lem_EAB_ii_core {r p a b : ℝ} (hr : 0 < r) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ha1 : a < 1) (hb1 : b < 1)
    (h1 : psi r a ≤ p * b) (h2 : psi r b ≤ a) : b ≤ phiB r p ∧ a ≤ phiA r p := by
  obtain ⟨⟨hz0, hz1, hy0, hy1, hyy⟩, -⟩ := phiB_spec hr hp0 hp1
  obtain ⟨hz, hy⟩ := (phiB_spec hr hp0 hp1).1.pos hr hp0
  have hB : b ≤ phiB r p := by
    by_contra hc
    replace hc := not_le.1 hc
    have hpb : psi r (phiB r p) < psi r b := psi_lt_psi hz0 hc hb1
    have hb1' : psi r b < 1 := lt_of_le_of_lt h2 ha1
    have k := psipsi_mul_lt hr hz hc hb1 hy hb1'
    rw [hyy] at k
    have k2 : psi r (psi r b) ≤ psi r a := psi_le_psi (hy.trans hpb).le h2 ha1
    have hb : 0 < b := hz.trans hc
    nlinarith [mul_le_mul_of_nonneg_right h1 hz.le, mul_le_mul_of_nonneg_right k2 hz.le]
  refine ⟨hB, ?_⟩
  apply le_of_psi_le_psi (r := r) hy0 ha1
  rw [hyy]
  calc psi r a ≤ p * b := h1
    _ ≤ p * phiB r p := mul_le_mul_of_nonneg_left hB hp0

/-! ### Concavity of `φ^{1,B}` -/

/-- `ψ'(y) = y(2 − y) / (2(1 − y)²)`. -/
def dpsi (y : ℝ) : ℝ := y * (2 - y) / (2 * (1 - y) ^ 2)

/-- `ψ''(y) = 1 / (1 − y)³`. -/
def d2psi (y : ℝ) : ℝ := 1 / (1 - y) ^ 3

theorem hasDerivAt_psi (r : ℝ) {y : ℝ} (hy : y < 1) : HasDerivAt (psi r) (dpsi y) y := by
  have hm : (1 - y) ≠ 0 := by linarith
  have hne : (2 * (1 - y)) ≠ 0 := mul_ne_zero two_ne_zero hm
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x)) (2 * -1) y :=
    ((hasDerivAt_id' y).const_sub 1).const_mul 2
  have H := (h1.div h2 hne).sub_const r
  have e : dpsi y = (2 * y * (2 * (1 - y)) - y ^ 2 * (2 * -1)) / (2 * (1 - y)) ^ 2 := by
    unfold dpsi; field_simp; ring
  rw [e]; exact H

theorem hasDerivAt_dpsi {y : ℝ} (hy : y < 1) : HasDerivAt dpsi (d2psi y) y := by
  have hm : (1 - y) ≠ 0 := by linarith
  have hne : (2 * (1 - y) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hm)
  have h1 : HasDerivAt (fun x : ℝ => x * (2 - x)) (1 * (2 - y) + y * -1) y :=
    (hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_sub 2)
  have h2 : HasDerivAt (fun x : ℝ => 2 * (1 - x) ^ 2) (2 * (2 * (1 - y) * -1)) y := by
    have := (((hasDerivAt_id' y).const_sub 1).pow 2).const_mul (2:ℝ)
    simpa using this
  have H := h1.div h2 hne
  have e : d2psi y = ((1 * (2 - y) + y * -1) * (2 * (1 - y) ^ 2)
      - y * (2 - y) * (2 * (2 * (1 - y) * -1))) / (2 * (1 - y) ^ 2) ^ 2 := by
    unfold d2psi; field_simp; ring
  rw [e]; exact H

/-- `Ψ(z) = ψ(ψ(z))/z`, whose inverse is `φ^{1,B}` (proof of the concavity of `φ^{1,B}`,
`lem_E1Bconcave`). -/
def bigPsi (r z : ℝ) : ℝ := psi r (psi r z) / z

/-- `Ψ'(z) = ψ'(ψ(z)) ψ'(z) z⁻¹ − ψ(ψ(z)) z⁻²`. -/
def bigPsi1 (r z : ℝ) : ℝ := dpsi (psi r z) * dpsi z / z - psi r (psi r z) / z ^ 2

/-- `Ψ''(z)`, as displayed in `eq:ddPsi`. -/
def bigPsi2 (r z : ℝ) : ℝ :=
  d2psi (psi r z) * dpsi z ^ 2 / z + dpsi (psi r z) * d2psi z / z
    - 2 * dpsi (psi r z) * dpsi z / z ^ 2 + 2 * psi r (psi r z) / z ^ 3

theorem hasDerivAt_bigPsi {r z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hy1 : psi r z < 1) :
    HasDerivAt (bigPsi r) (bigPsi1 r z) z := by
  have Hpp : HasDerivAt (fun x => psi r (psi r x)) (dpsi (psi r z) * dpsi z) z :=
    (hasDerivAt_psi r hy1).comp z (hasDerivAt_psi r hz1)
  have H := Hpp.div (hasDerivAt_id' z) hz0.ne'
  have e : bigPsi1 r z = (dpsi (psi r z) * dpsi z * z - psi r (psi r z) * 1) / z ^ 2 := by
    unfold bigPsi1; field_simp
  rw [e]; exact H

theorem hasDerivAt_bigPsi1 {r z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (hy1 : psi r z < 1) :
    HasDerivAt (bigPsi1 r) (bigPsi2 r z) z := by
  have Hpp : HasDerivAt (fun x => psi r (psi r x)) (dpsi (psi r z) * dpsi z) z :=
    (hasDerivAt_psi r hy1).comp z (hasDerivAt_psi r hz1)
  have Hdp : HasDerivAt (fun x => dpsi (psi r x)) (d2psi (psi r z) * dpsi z) z :=
    (hasDerivAt_dpsi hy1).comp z (hasDerivAt_psi r hz1)
  have Hz2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
  have H := ((Hdp.mul (hasDerivAt_dpsi hz1)).div (hasDerivAt_id' z) hz0.ne').sub
    (Hpp.div Hz2 (pow_ne_zero 2 hz0.ne'))
  have e : bigPsi2 r z =
      ((d2psi (psi r z) * dpsi z * dpsi z + dpsi (psi r z) * d2psi z) * z
        - dpsi (psi r z) * dpsi z * 1) / z ^ 2
      - (dpsi (psi r z) * dpsi z * z ^ 2 - psi r (psi r z) * (2 * z)) / (z ^ 2) ^ 2 := by
    unfold bigPsi2; field_simp; ring
  rw [e]; exact H

/-- Facts about the interval `[z₀, z*] = [ψ⁻¹(ψ⁻¹(0)), e^{11}_C]` that contains `φ^{1,B}([0,1])`. -/
theorem interval_facts {r : ℝ} (hr : 0 < r) :
    0 < psiInv r (psiInv r 0) ∧ psiInv r (psiInv r 0) < zStar r ∧ zStar r < 1 ∧
    ∀ z ∈ Icc (psiInv r (psiInv r 0)) (zStar r),
      psiInv r 0 ≤ psi r z ∧ psi r z ≤ zStar r ∧ 0 < psi r z ∧ psi r z < 1 ∧
        0 ≤ psi r (psi r z) := by
  obtain ⟨zs0, zs1, zsf, -⟩ := zstar_spec hr
  obtain ⟨-, hu1, hu⟩ := psiInv_spec (r := r) (y := 0) (by linarith)
  have hu0 : 0 < psiInv r 0 := psiInv_pos (by linarith)
  obtain ⟨-, hz1, hz⟩ := psiInv_spec (r := r) (y := psiInv r 0) (by linarith)
  have hz0 : 0 < psiInv r (psiInv r 0) := psiInv_pos (by linarith)
  have hus : psiInv r 0 < zStar r := by
    by_contra hc
    have := psi_le_psi (r := r) zs0.le (not_lt.1 hc) hu1
    rw [zsf, hu] at this; linarith
  have hzs : psiInv r (psiInv r 0) < zStar r :=
    lt_of_psi_lt_psi zs0.le hz1 (by rw [hz, zsf]; exact hus)
  refine ⟨hz0, hzs, zs1, fun z hz' => ?_⟩
  have k1 : psiInv r 0 ≤ psi r z := by
    rw [← hz]; exact psi_le_psi hz0.le hz'.1 (hz'.2.trans_lt zs1)
  have k2 : psi r z ≤ zStar r := by
    rw [← zsf]; exact psi_le_psi (hz0.le.trans hz'.1) hz'.2 zs1
  refine ⟨k1, k2, hu0.trans_le k1, k2.trans_lt zs1, ?_⟩
  rw [← hu]; exact psi_le_psi hu0.le k1 (k2.trans_lt zs1)

/-- `Ψ'' > 0` on `(z₀, z*)` (proof of the concavity of `φ^{1,B}`, `lem_E1Bconcave`). -/
theorem bigPsi2_pos {r z : ℝ} (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) (hy0 : 0 < psi r z)
    (hy1 : psi r z < 1) (hY : 0 ≤ psi r (psi r z)) : 0 < bigPsi2 r z := by
  set y := psi r z with hy_def
  have Ey := psi_mul (r := r) hz1
  rw [← hy_def] at Ey
  have hm : 0 < 1 - z := by linarith
  have hmy : 0 < 1 - y := by linarith
  have hD1 : 0 < dpsi z := by
    unfold dpsi; have : 0 < 2 - z := by linarith
    positivity
  have hDy : 0 < dpsi y := by
    unfold dpsi; have : 0 < 2 - y := by linarith
    positivity
  have hD2z : 0 < d2psi z := by unfold d2psi; positivity
  -- `ψ'(z) z > ψ(z)(2 − ψ(z))(1 − ψ(z))`
  have hX : y * (2 - y) * (1 - y) < dpsi z * z := by
    have e : dpsi z * z = (y + r) * (2 - z) / (1 - z) := by
      unfold dpsi
      rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hm.ne'))
        hm.ne']
      linear_combination (-(2 - z) * (1 - z)) * Ey
    rw [e, lt_div_iff₀ hm]
    have k1 : (2 - y) * (1 - y) ≤ 2 := by nlinarith
    have k2 : y * (2 - y) * (1 - y) ≤ 2 * y := by nlinarith
    nlinarith
  have key : 0 < d2psi y * dpsi z * z - 2 * dpsi y := by
    have e : d2psi y * dpsi z * z - 2 * dpsi y
        = (dpsi z * z - y * (2 - y) * (1 - y)) / (1 - y) ^ 3 := by
      unfold d2psi dpsi; field_simp
    rw [e]; have : 0 < dpsi z * z - y * (2 - y) * (1 - y) := by linarith
    positivity
  have e2 : bigPsi2 r z = dpsi z / z ^ 2 * (d2psi y * dpsi z * z - 2 * dpsi y)
      + dpsi y * d2psi z / z + 2 * psi r y / z ^ 3 := by
    simp only [bigPsi2, ← hy_def]; field_simp; ring
  rw [e2]
  have : 0 < dpsi z / z ^ 2 * (d2psi y * dpsi z * z - 2 * dpsi y) := by positivity
  have : 0 ≤ dpsi y * d2psi z / z := by positivity
  have : 0 ≤ 2 * psi r y / z ^ 3 := by positivity
  linarith

/-- `Ψ` is convex on `[z₀, z*]`. -/
theorem bigPsi_convexOn {r : ℝ} (hr : 0 < r) :
    ConvexOn ℝ (Icc (psiInv r (psiInv r 0)) (zStar r)) (bigPsi r) := by
  obtain ⟨hz0, hzs, zs1, hI⟩ := interval_facts hr
  set z0 := psiInv r (psiInv r 0)
  set zs := zStar r
  have hcont : ContinuousOn (bigPsi r) (Icc z0 zs) := by
    intro x hx
    obtain ⟨-, -, -, hy1, -⟩ := hI x hx
    exact (hasDerivAt_bigPsi (hz0.trans_le hx.1) (hx.2.trans_lt zs1)
      hy1).continuousAt.continuousWithinAt
  have hder : ∀ x ∈ Ioo z0 zs, HasDerivAt (bigPsi1 r) (bigPsi2 r x) x := fun x hx =>
    hasDerivAt_bigPsi1 (hz0.trans hx.1) (hx.2.trans zs1) (hI x (Ioo_subset_Icc_self hx)).2.2.2.1
  have hmono : StrictMonoOn (bigPsi1 r) (Ioo z0 zs) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo z0 zs)
    · intro x hx; exact (hder x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hder x hx).deriv]
      obtain ⟨-, -, hy0, hy1, hY⟩ := hI x (Ioo_subset_Icc_self hx)
      exact bigPsi2_pos hr (hz0.trans hx.1) (hx.2.trans zs1) hy0 hy1 hY
  have heq : EqOn (bigPsi1 r) (deriv (bigPsi r)) (interior (Icc z0 zs)) := by
    intro x hx
    rw [interior_Icc] at hx
    exact ((hasDerivAt_bigPsi (hz0.trans hx.1) (hx.2.trans zs1)
      (hI x (Ioo_subset_Icc_self hx)).2.2.2.1).deriv).symm
  have : StrictMonoOn (deriv (bigPsi r)) (interior (Icc z0 zs)) := by
    rw [interior_Icc] at heq ⊢
    exact hmono.congr heq
  exact (this.strictConvexOn_of_deriv (convex_Icc z0 zs) hcont).convexOn

/-- **Concavity of `φ^{1,B}`.** `φ^{1,B}` is concave on `[0, 1]`. -/
theorem lem_E1Bconcave {r : ℝ} (hr : 0 < r) : ConcaveOn ℝ (Icc 0 1) (phiB r) := by
  obtain ⟨hz0, hzs, zs1, hI⟩ := interval_facts hr
  have hconv := bigPsi_convexOn hr
  -- `Ψ(φ^{1,B}(p)) = p`
  have hval : ∀ p ∈ Icc (0 : ℝ) 1, bigPsi r (phiB r p) = p := by
    intro p hp
    obtain ⟨h, -⟩ := phiB_spec hr hp.1 hp.2
    obtain ⟨hz, -⟩ := h.pos hr hp.1
    rw [bigPsi, h.2.2.2.2, mul_div_assoc, div_self hz.ne', mul_one]
  refine ⟨convex_Icc 0 1, ?_⟩
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  obtain ⟨-, hl1, hu1⟩ := phiB_spec hr hp₁.1 hp₁.2
  obtain ⟨-, hl2, hu2⟩ := phiB_spec hr hp₂.1 hp₂.2
  have hp : a • p₁ + b • p₂ ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hp₁ hp₂ ha hb hab
  obtain ⟨hpp, hlp, hup⟩ := phiB_spec hr hp.1 hp.2
  set z := a • phiB r p₁ + b • phiB r p₂
  have hz : z ∈ Icc (psiInv r (psiInv r 0)) (zStar r) :=
    (convex_Icc _ _) ⟨hl1, hu1⟩ ⟨hl2, hu2⟩ ha hb hab
  have hle : bigPsi r z ≤ a • p₁ + b • p₂ := by
    have := hconv.2 ⟨hl1, hu1⟩ ⟨hl2, hu2⟩ ha hb hab
    rwa [hval p₁ hp₁, hval p₂ hp₂] at this
  change z ≤ phiB r (a • p₁ + b • p₂)
  by_contra hc
  replace hc := not_le.1 hc
  -- strict monotonicity of `Ψ` on `[z₀, z*]`
  have hφ0 : 0 < phiB r (a • p₁ + b • p₂) := hz0.trans_le hlp
  obtain ⟨-, -, hy0, -, -⟩ := hI _ ⟨hlp, hup⟩
  obtain ⟨-, -, -, hy1, -⟩ := hI z hz
  have k := psipsi_mul_lt hr hφ0 hc (hz.2.trans_lt zs1) hy0 hy1
  have hzpos : 0 < z := hφ0.trans hc
  have : bigPsi r (phiB r (a • p₁ + b • p₂)) < bigPsi r z := by
    unfold bigPsi; rw [div_lt_div_iff₀ hφ0 hzpos]; linarith
  rw [hval _ hp] at this
  linarith

/-! ### Lemma SE.5 `lem:e0Bdec`: the algebraic core -/

/-- The explicit `ε`: `ε = δ/(2(r+2)) · (1 − (p^B_*)²)/p^B_* · φ^{1,B}(0)²`. -/
def epsE6 (r ps δ : ℝ) : ℝ := δ / (2 * (r + 2)) * ((1 - ps ^ 2) / ps) * phiB r 0 ^ 2

/-- **Lemma SE.5 `lem:e0Bdec`.** Fix `δ > 0` and let `ε` be as in `epsE6`. For a
belief `p ∈ [0, p^B_* − δ]` and efforts `E^{1,A}, E^{1,B}, E^{0,B}` with
`|E^{0,B} − p E^{1,B}| ≤ ε`, the right-hand side `σ^{0,B}_A` of `eq:ODE1pe-eq3` is negative.

Taken as inputs (they come from the ODE solution in the paper): `E^{1,A} ≤ e^{1,A}_*` (the paper
uses Lemma `lem:e1ABinc`) and `φ^{1,B}(p) ≤ E^{1,B}` (Lemma SE.3 `lem:EAB`); plus the box
constraints
`E^{1,A} ≥ 0`, `E^{1,B}, E^{0,B} ∈ [0, 1)` of Problem `prob:ODE1pe`. The concavity of `φ^{1,B}`
(`lem_E1Bconcave`) is proved, not assumed. -/
theorem lem_e0Bdec_core {r e1A e1B e0B ps : ℝ} (hr : 0 < r) (h : IsCrit r e1A e1B e0B ps)
    {δ : ℝ} (hδ : 0 < δ) {p E1A E1B E0B : ℝ} (hp0 : 0 ≤ p) (hpδ : p ≤ ps - δ)
    (hA0 : 0 ≤ E1A) (hA : E1A ≤ e1A) (hB : phiB r p ≤ E1B) (hB1 : E1B < 1)
    (hC0 : 0 ≤ E0B) (hC1 : E0B < 1) (hε : |E0B - p * E1B| ≤ epsE6 r ps δ) :
    1 / 2 * E0B ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * E0B < 0 := by
  have hps0 := h.p_pos; have hps1 := h.p_lt
  have hp1 : p ≤ 1 := by linarith
  have hpps : p < ps := by linarith
  obtain ⟨hφ0eq, hφ0⟩ := phiB_zero hr
  obtain ⟨hφs, -⟩ := h.phi_eq hr
  set φ0 := phiB r 0
  set φp := phiB r p
  have hmono := (lem_EAB_strictMono hr).1
  have hφp0 : φ0 ≤ φp := by
    rcases hp0.lt_or_eq with h' | h'
    · exact (hmono ⟨le_rfl, zero_le_one⟩ ⟨hp0, hp1⟩ h').le
    · simp only [φp, ← h', φ0, le_refl]
  -- chord inequality from the concavity of `φ^{1,B}` (`lem_E1Bconcave`)
  have hchord : (ps - p) / ps * φ0 + p / ps * e1B ≤ φp := by
    have hab : (ps - p) / ps + p / ps = 1 := by field_simp; ring
    have hc := (lem_E1Bconcave hr).2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show ps ∈ Icc (0:ℝ) 1 from ⟨hps0.le, hps1.le⟩)
      (div_nonneg (by linarith : (0:ℝ) ≤ ps - p) hps0.le) (div_nonneg hp0 hps0.le) hab
    have harg : ((ps - p) / ps) • (0 : ℝ) + (p / ps) • ps = p := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
    rw [harg, hφs] at hc
    simpa only [smul_eq_mul] using hc
  -- `½(1 − p_*²) e^{1,B}_* = p_* (r + e^{1,A}_*)`
  have hid : 1 / 2 * (1 - ps ^ 2) * e1B = ps * (r + e1A) := by
    have := h.f0B; unfold F0B at this; rw [h.e0B_eq] at this
    have hB0 := h.e1B_pos
    have : e1B * (1 / 2 * (1 - ps ^ 2) * e1B - ps * (r + e1A)) = 0 := by linear_combination -this
    have := (mul_eq_zero.1 this).resolve_left hB0.ne'
    linarith
  have hε0 : 0 < epsE6 r ps δ := by
    unfold epsE6
    have : 0 < 1 - ps ^ 2 := by nlinarith
    positivity
  have hm : 0 < 1 - ps ^ 2 := by nlinarith
  -- `C ≤ −(r+2) ε`
  set C := -(1 / 2) * (1 - p ^ 2) * φp ^ 2 + (r + e1A) * p * φp with hC
  have hφp : 0 < φp := hφ0.trans_le hφp0
  have hCbound : C ≤ -(r + 2) * epsE6 r ps δ := by
    have s1 : C ≤ φp * (-(1 / 2) * (1 - ps ^ 2) * φp + p * (r + e1A)) := by
      have : p ^ 2 ≤ ps ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg φp)]
    have s2 : φp * (-(1 / 2) * (1 - ps ^ 2) * φp + p * (r + e1A))
        ≤ φp * (-(1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps * φ0 + p / ps * e1B) + p * (r + e1A)) := by
      apply mul_le_mul_of_nonneg_left _ hφp.le
      nlinarith
    have s3 : -(1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps * φ0 + p / ps * e1B) + p * (r + e1A)
        = -(1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0 := by
      have : (1 - ps ^ 2) * (p / ps * e1B) = 2 * p * (r + e1A) := by
        field_simp; linear_combination 2 * p * hid
      linear_combination (-(1 / 2)) * this
    have ha : δ / ps ≤ (ps - p) / ps := div_le_div_of_nonneg_right (by linarith) hps0.le
    have s4 : φp * (-(1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0)
        ≤ -(1 / 2) * (1 - ps ^ 2) * (δ / ps) * φ0 ^ 2 := by
      have hk : 0 ≤ (1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0 :=
        by have : 0 ≤ (ps - p) / ps := div_nonneg (by linarith) hps0.le
           positivity
      have t1 : φ0 * ((1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0)
          ≤ φp * ((1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0) :=
        mul_le_mul_of_nonneg_right hφp0 hk
      have t2 : (1 / 2) * (1 - ps ^ 2) * (δ / ps) * φ0 ^ 2
          ≤ (1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0 ^ 2 := by
        have : 0 ≤ (1 / 2) * (1 - ps ^ 2) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha this) (sq_nonneg φ0)
      have e1 : φp * (-(1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0)
          = -(φp * ((1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0)) := by ring
      have e2 : φ0 * ((1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0)
          = (1 / 2) * (1 - ps ^ 2) * ((ps - p) / ps) * φ0 ^ 2 := by ring
      have e3 : -(1 / 2) * (1 - ps ^ 2) * (δ / ps) * φ0 ^ 2
          = -((1 / 2) * (1 - ps ^ 2) * (δ / ps) * φ0 ^ 2) := by ring
      rw [e1, e3]
      linarith
    have s5 : -(1 / 2) * (1 - ps ^ 2) * (δ / ps) * φ0 ^ 2 = -(r + 2) * epsE6 r ps δ := by
      unfold epsE6; field_simp; rfl
    rw [s3] at s2
    linarith
  have hCneg : C < 0 := by
    have : 0 < (r + 2) * epsE6 r ps δ := mul_pos (by linarith) hε0
    linarith
  -- `ξ(p E^{1,B}) ≤ C`
  have hB0 : 0 ≤ E1B := hφp.le.trans hB
  have hpE0 : 0 ≤ p * E1B := mul_nonneg hp0 hB0
  have hxi : 1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B) ≤ C := by
    have g1 : 1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B)
        ≤ -(1 / 2) * (1 - p ^ 2) * E1B ^ 2 + (r + e1A) * p * E1B := by
      have key : (-(1 / 2) * (1 - p ^ 2) * E1B ^ 2 + (r + e1A) * p * E1B)
          - (1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B))
          = (e1A - E1A) * (p * E1B) := by ring
      have := mul_nonneg (sub_nonneg.2 hA) hpE0
      linarith
    have eC : C = φp * ((r + e1A) * p - 1 / 2 * (1 - p ^ 2) * φp) := by rw [hC]; ring
    have hlin : (r + e1A) * p - 1 / 2 * (1 - p ^ 2) * φp < 0 := by
      by_contra hc
      have := mul_nonneg hφp.le (not_lt.1 hc)
      linarith
    have hα : 0 ≤ 1 / 2 * (1 - p ^ 2) := by nlinarith
    have g2 : -(1 / 2) * (1 - p ^ 2) * E1B ^ 2 + (r + e1A) * p * E1B ≤ C := by
      have e : (-(1 / 2) * (1 - p ^ 2) * E1B ^ 2 + (r + e1A) * p * E1B) - C
          = (E1B - φp) *
            ((r + e1A) * p - 1 / 2 * (1 - p ^ 2) * φp - 1 / 2 * (1 - p ^ 2) * E1B) := by
        rw [hC]; ring
      have k : (r + e1A) * p - 1 / 2 * (1 - p ^ 2) * φp - 1 / 2 * (1 - p ^ 2) * E1B ≤ 0 := by
        have := mul_nonneg hα hB0; linarith
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hB) k
      linarith
    linarith
  -- Lipschitz step
  have hF0 : 0 ≤ 1 / 2 * (E0B + p * E1B) + r + E1A := by linarith
  have hF1 : 1 / 2 * (E0B + p * E1B) + r + E1A < r + 2 := by
    have : E1A < 1 := hA.trans_lt h.e1A_lt
    have : p * E1B ≤ E1B := mul_le_of_le_one_left hB0 hp1
    linarith
  have hdiff : (1 / 2 * E0B ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * E0B)
      - (1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B))
      = (E0B - p * E1B) * (1 / 2 * (E0B + p * E1B) + r + E1A) := by ring
  have hle : (E0B - p * E1B) * (1 / 2 * (E0B + p * E1B) + r + E1A)
      ≤ epsE6 r ps δ * (1 / 2 * (E0B + p * E1B) + r + E1A) :=
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans hε) hF0
  have hlt : epsE6 r ps δ * (1 / 2 * (E0B + p * E1B) + r + E1A) < epsE6 r ps δ * (r + 2) :=
    mul_lt_mul_of_pos_left hF1 hε0
  have e4 : -(r + 2) * epsE6 r ps δ = -(epsE6 r ps δ * (r + 2)) := by ring
  linarith

/-! ### Algebraic cores of Lemmas SE.4 `lem:e1ABinc` and SE.6 `lem:constraints1p` -/

/-- **Lemma SE.4 `lem:e1ABinc`, Case 1.** Along a trajectory with `ė^{1,A}(τ) = 0`, the
derivative of `F^{1,A}` (i.e. `ë^{1,A}(τ)`) equals `−(ṗ e^{1,B} + p ė^{1,B})(1 − e^{1,A}) < 0` when
`ṗ(τ) > 0`, `e^{1,B}(τ) > 0`, `p(τ), ė^{1,B}(τ) ≥ 0`, `e^{1,A}(τ) < 1`. -/
theorem lem_e1ABinc_case1 {r τ dA dB dp : ℝ} {e1A e1B e0B p : ℝ → ℝ}
    (hA : HasDerivAt e1A dA τ) (hB : HasDerivAt e1B dB τ) (hp : HasDerivAt p dp τ)
    (hdA : dA = 0) (hdp : 0 < dp) (hB0 : 0 < e1B τ) (hp0 : 0 ≤ p τ) (hdB : 0 ≤ dB)
    (hA1 : e1A τ < 1) :
    ∃ d, HasDerivAt (fun t => F1A r (e1A t) (e1B t) (e0B t) (p t)) d τ ∧ d < 0 := by
  have H := ((hA.pow 2).const_mul (1 / 2)).sub (((hp.mul hB).const_add r).mul (hA.const_sub 1))
  refine ⟨_, H, ?_⟩
  subst hdA
  have : 0 < (dp * e1B τ + p τ * dB) * (1 - e1A τ) :=
    mul_pos (by nlinarith [mul_nonneg hp0 hdB]) (by linarith)
  simp only [mul_zero, neg_zero, add_zero]
  linarith

/-- **Lemma SE.4 `lem:e1ABinc`, Case 2.** Along a trajectory with `ė^{1,B}(τ) = 0`, the
derivative of `F^{1,B}` equals `−ė^{1,A}(1 − e^{1,B}) < 0` when `ė^{1,A}(τ) > 0`, `e^{1,B}(τ) < 1`.
(If also `ė^{1,A}(τ) = 0`, Case 1 applies; the paper's case split has to be read with Case 1
taking precedence.) -/
theorem lem_e1ABinc_case2 {r τ dA dB : ℝ} {e1A e1B e0B p : ℝ → ℝ}
    (hA : HasDerivAt e1A dA τ) (hB : HasDerivAt e1B dB τ) (hdB : dB = 0) (hdA : 0 < dA)
    (hB1 : e1B τ < 1) :
    ∃ d, HasDerivAt (fun t => F1B r (e1A t) (e1B t) (e0B t) (p t)) d τ ∧ d < 0 := by
  have H := ((hB.pow 2).const_mul (1 / 2)).sub ((hA.const_add r).mul (hB.const_sub 1))
  refine ⟨_, H, ?_⟩
  subst hdB
  have : 0 < dA * (1 - e1B τ) := mul_pos hdA (by linarith)
  simp only [mul_zero, neg_zero, add_zero]
  linarith

/-- **Lemma SE.6 `lem:constraints1p`, boundary signs of the vector field.** On each boundary
face of the constraint set of Problem `prob:ODE1pe` the vector field points outwards:
`F^{1,A} ≤ −r` at `e^{1,A} = 0`; `F^{1,B} ≤ −r` at `e^{1,B} = 0`; `F^{0,B} = −½(e^{1,B})² < 0` at
`e^{0,B} = 0`; `F^{0,B} + F^{1,B} = ½(1 − e^{1,B})² > 0` at `e^{0,B} + e^{1,B} = 1`. -/
theorem lem_constraints1p_signs {r e1A e1B e0B p : ℝ} :
    (e1A = 0 → 0 ≤ p * e1B → F1A r e1A e1B e0B p ≤ -r) ∧
    (e1B = 0 → 0 ≤ e1A → F1B r e1A e1B e0B p ≤ -r) ∧
    (e0B = 0 → e1B ≠ 0 → F0B r e1A e1B e0B p < 0) ∧
    (e0B + e1B = 1 → e1B ≠ 1 → 0 < F0B r e1A e1B e0B p + F1B r e1A e1B e0B p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro rfl h; simp only [F1A]; nlinarith
  · rintro rfl h; simp only [F1B]; nlinarith
  · rintro rfl h; simp only [F0B]; have := sq_pos_of_ne_zero h; nlinarith
  · intro h h1
    have e : F0B r e1A e1B e0B p + F1B r e1A e1B e0B p = 1 / 2 * (1 - e1B) ^ 2 := by
      simp only [F0B, F1B]
      have : e0B = 1 - e1B := by linarith
      subst this; ring
    rw [e]; have : (1 - e1B) ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    have := sq_pos_of_ne_zero this; linarith

end

end RevealingRR.Asymmetric
