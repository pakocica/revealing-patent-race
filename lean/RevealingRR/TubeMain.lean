import RevealingRR.TubeData
import RevealingRR.TubeAtZero
import RevealingRR.Unconditional

/-!
# Theorem S in Lean: signs at `p = 0`, polynomial centres, closed forms, and the composed theorems

Certificate data: `TubeData.lean`.

* **Centres and closed forms** (§1–§3): the derivative of a polynomial centre
  `TubeCenter.ofPoly2` (`poly2Deriv`), the closed forms of the critical points (`critS_q`, `critA_q`, `critQStatement`), and `TubeIneqs`
  from the box inequalities (H1), (H2′) (`TubeBoxIneqs`), the constants (H4) and the closed-form
  check `CritQS` / `CritQA` (`TubeBoxIneqs.tubeIneqsS`, `tubeIneqsA`).
* **Signs** (§4): the signs of `Δ_N` (N1, `nlem:singleCrossing`, `prop:NR`) and of `Δ_I`
  (N3, `prop:IR`, `eq:revinstant`, `eq:e0bullet`) from the position of the starting efforts
  in the tubes: `deltaN_pos_of_near`, `deltaI_pos_of_signs` (via `PiI`, `sigmaI` and
  `NumericalReductions.N5_sign_at_zero`), and their negative versions. `signStatement_of_nonneg` is
  the interface's `SignStatement` with `θ ≥ 0` added: **`SignStatement` itself is false** as stated
  (with `θ < 0` the hypothesis `sqDist < θ²` does not bound the distance by `θ`, and `IPosIneq` is
  vacuous); every use below has `θ′ > 0` from the field `consts` of `TubeIneqs`.
* **Composition** (§5): `deltaN_pos_of_tubes`, `deltaN_neg_of_tubes`, `deltaI_pos_of_tube`,
  `deltaI_neg_of_tube` (`atZero_symS`, `atZero_symA` and the signs of §4).
* **Design (a), exclusivity** (§6): `Data_exclusive.Certificate` collects the certified polynomial
  hypotheses of design (a); `exclusivity_of_tubes` proves from them the
  hypothesis `hdisj` of `MainTheorem.ρN_lt_ρI_of_disjoint`: `∀ ρ > 0, Δ_N(ρ) ≤ 0 → 0 < Δ_I(ρ)`
  (Theorem S, exclusivity: the pure regimes of `prop:NR` and `prop:IR` never coexist).
* **Design (b), one `ρ`** (§7): `Data_single.Certificate.signs`: `0 < Δ_N(1/7)` and
  `0 < Δ_I(1/7)`; `Data_single.Certificate.no_pure_eq`: at `ρ = 1/7` neither a no-revelation nor an
  instant-revelation equilibrium exists.
* **Corollaries** (§8): `ρN_lt_one_seventh_lt_ρI` (with single crossings, `ρ_N < 1/7 < ρ_I`) and
  `prop_alleq_pure_tube` (Proposition 8 `nprop:alleq`, pure part, qualitative, with the disjointness
  input proved from design (a)).

No ODE-level numerical hypothesis enters (a) or (b): the hypotheses are the polynomial inequalities
of the certificate (`TubeBoxIneqs`, `CritQS`, `CritQA`, `NPosIneq`, `IPosIneq` for exactly the data
of `TubeData.lean`). The constants (H4) are proved here (`chart_consts`).
-/

namespace RevealingRR.Tube

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

noncomputable section

/-! ## 1. Polynomial tube centres (piece E) -/

/-- The derivative of the Horner evaluation. -/
theorem hasDerivAt_horner (l : List ℝ) (x : ℝ) : HasDerivAt (horner l) (hornerD l x) x := by
  induction l with
  | nil => simpa [horner, hornerD] using hasDerivAt_const x (0 : ℝ)
  | cons a as ih =>
    have h2 := (hasDerivAt_const x a).add ((hasDerivAt_id x).mul ih)
    convert h2 using 1
    · funext y; simp [horner]
    · simp [hornerD]

/-- **`Poly2DerivStatement`**: the `Zp` of a polynomial centre `TubeCenter.ofPoly2` is the
`p`-derivative of its `Z` (Horner + chain rule). -/
theorem poly2Deriv : Poly2DerivStatement := by
  intro m rows w u0 vOf ρ p i
  set L := (rows i).map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (vOf ρ)
  have hu : HasDerivAt (fun q : ℝ => q * w ρ + u0 ρ) (w ρ) p := by
    simpa using ((hasDerivAt_id p).mul_const (w ρ)).add_const (u0 ρ)
  have := (hasDerivAt_horner L (p * w ρ + u0 ρ)).comp p hu
  simpa [TubeCenter.ofPoly2, L, Function.comp_def] using this

/-! ## 2. Closed forms of the critical points -/

/-- **Closed form, symmetric** (critical point of Problem 1 `prob:ODEsyme`, Lemma D.1
`lem:uniqueSSpp`): a
critical point `(e¹, e⁰, p)` with `0 < e¹ < 1`, `0 < p < 1` is `e⁰ = p e¹`, `e¹ = E1(p)`,
`ρ = ρ_S(p)`. -/
theorem critS_q {ρ e1 e0 p : ℝ} (h : Symmetric.IsCritical ρ e1 e0 p) (he1 : 0 < e1)
    (he1' : e1 < 1) (hp : 0 < p) (hp1 : p < 1) : e0 = p * e1 ∧ e1 = E1q p ∧ ρ = rhoSq p := by
  obtain ⟨h1, h0, hpp⟩ := h
  unfold Symmetric.F1 at h1; unfold Symmetric.F0 at h0; unfold Symmetric.Fp at hpp
  have he0 : e0 = p * e1 := by
    have : (1 - p) * (e0 - p * e1) = 0 := hpp
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  subst he0
  have hden : 0 < 1 + p - p ^ 2 := by nlinarith
  have key : e1 * (1 + p - p ^ 2) = 1 - p ^ 2 := by
    have h0' : e1 * (p ^ 2 * e1 / 2 - e1 / 2 + p * (ρ + p * e1)) = 0 := by linear_combination h0
    have h0'' : p ^ 2 * e1 / 2 - e1 / 2 + p * (ρ + p * e1) = 0 :=
      (mul_eq_zero.1 h0').resolve_left he1.ne'
    nlinarith
  have hE : e1 = E1q p := by unfold E1q; field_simp; linarith
  refine ⟨rfl, hE, ?_⟩
  have h1' := h1
  rw [hE] at h1'
  unfold E1q at h1'
  unfold rhoSq
  field_simp at h1' ⊢
  linear_combination (-(1:ℝ)) * h1'

/-- **Closed form, asymmetric** (critical point of Problem S1 `prob:ODE1pe`, Lemma E.1
`lem:uniqueSS1p`): `e^{0,B} = p e^{1,B}`, `e^{1,B} = E1(p)`, `ρ = K(p) − e^{1,A}`, and
`a = e^{1,A}` solves `a² − 2(1 + M(p)) a + 2 M(p) = 0`. -/
theorem critA_q {ρ a b c p : ℝ} (h : Asymmetric.IsCrit ρ a b c p) :
    c = p * b ∧ b = E1q p ∧ ρ = Kq p - a ∧ a ^ 2 - 2 * (1 + Mq p) * a + 2 * Mq p = 0 := by
  have hp := h.p_pos; have hp1 := h.p_lt; have hb := h.e1B_pos; have hb1 := h.e1B_lt
  have f1A := h.f1A; have f1B := h.f1B; have f0B := h.f0B; have fp := h.fp
  unfold Asymmetric.F1A at f1A; unfold Asymmetric.F1B at f1B; unfold Asymmetric.F0B at f0B
  unfold Asymmetric.Fp at fp
  have hc : c = p * b := by
    rcases mul_eq_zero.1 fp with h | h
    · linarith
    · linarith
  subst hc
  have hden : 0 < 1 + p - p ^ 2 := by nlinarith
  have key : b * (1 + p - p ^ 2) = 1 - p ^ 2 := by
    have h0' : b * (p ^ 2 * b / 2 - b / 2 + p * (ρ + a)) = 0 := by linear_combination f0B
    have h0'' : p ^ 2 * b / 2 - b / 2 + p * (ρ + a) = 0 :=
      (mul_eq_zero.1 h0').resolve_left hb.ne'
    nlinarith
  have hE : b = E1q p := by unfold E1q; field_simp; linarith
  have hK : ρ = Kq p - a := by
    have f1B' := f1B
    rw [hE] at f1B'; unfold E1q at f1B'
    unfold Kq; field_simp at f1B' ⊢
    linear_combination (-(1:ℝ)) * f1B'
  refine ⟨rfl, hE, hK, ?_⟩
  have f1A' := f1A
  rw [hK, hE] at f1A'; unfold E1q Kq at f1A'; unfold Mq
  field_simp at f1A' ⊢
  linear_combination (-(1:ℝ)) * f1A'

/-- **`CritQStatement`**: the closed-form checks `CritQS`, `CritQA` give the field `crit` of
`TubeIneqs` (every critical point, Lemma D.1 `lem:uniqueSSpp` / Lemma E.1 `lem:uniqueSS1p` bounds included, is the closed-form
point at `q = p*`). -/
theorem critQStatement : CritQStatement := by
  refine ⟨fun J c pmax R hq ρ hρ e p hcrit => ?_, fun J c pmax R hq ρ hρ e p hcrit => ?_⟩
  · obtain ⟨hC, he0, he0', -, -, hp, hp1⟩ := hcrit
    obtain ⟨h1, h2, h3⟩ := critS_q hC he0 he0' hp hp1
    subst h3
    have he : ![E1q p, p * E1q p] = e := by
      funext i; fin_cases i
      · simp [h2]
      · simp [h1, h2]
    have := hq p ⟨hp, hp1⟩ hρ
    rwa [he] at this
  · have hc : Asymmetric.IsCrit ρ (e 0) (e 1) (e 2) p := hcrit
    obtain ⟨h1, h2, h3, h4⟩ := critA_q hc
    subst h3
    have he : ![e 0, E1q p, p * E1q p] = e := by
      funext i; fin_cases i
      · simp
      · simp [h2]
      · simp [h1, h2]
    have := hq p ⟨hc.p_pos, hc.p_lt⟩ (e 0) ⟨hc.e1A_pos, hc.e1A_lt⟩ h4 hρ
    rwa [he] at this

/-! ## 3. `TubeIneqs` from the box inequalities, the constants and the closed forms -/

/-- **The box part of `TubeIneqs`**: the fields (H1) `residual` and (H2′) `repulsion`, verbatim.
These, `CritQS` / `CritQA` and the sign inequalities are what the certificate checks on boxes;
(H4) `consts` is proved in Lean for the chart constants (`chart_consts`). -/
structure TubeBoxIneqs {m : ℕ} (S : TubeSystem m) (J : Set ℝ) (c : TubeCenter m)
    (pmax θ₀ μ R : ℝ → ℝ) : Prop where
  /-- (H1) residual: `|r(p, ρ)|² ≤ θ₀²`, `r = h(Z; p) = F_e(Z) − Z_p F_p(Z)`. -/
  residual : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
    ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ θ₀ ρ ^ 2
  /-- (H2′) repulsion at the points `Z + δ`, `|δ_i| ≤ R/2`: `J(Z + δ) ⪰ μ I` by Gershgorin or
  Sylvester. -/
  repulsion : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∀ δ : Fin m → ℝ, (∀ i, |δ i| ≤ R ρ / 2) →
    S.pdTest (S.J ρ (c.Z p ρ + δ) p (c.Zp p ρ)) (μ ρ)

/-- `TubeIneqs` for the symmetric system from the box inequalities, (H4) and `CritQS`. -/
theorem TubeBoxIneqs.tubeIneqsS {J : Set ℝ} {c : TubeCenter 2} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (h : TubeBoxIneqs symS J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQS J c pmax R) : TubeIneqs symS J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQStatement.1 J c pmax R hq⟩

/-- `TubeIneqs` for the asymmetric system from the box inequalities, (H4) and `CritQA`. -/
theorem TubeBoxIneqs.tubeIneqsA {J : Set ℝ} {c : TubeCenter 3} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (h : TubeBoxIneqs symA J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQA J c pmax R) : TubeIneqs symA J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQStatement.2 J c pmax R hq⟩

/-- The chart variable `s = 1/(1 + ρ)`. -/
def sChart (ρ : ℝ) : ℝ := 1 / (1 + ρ)

/-- Chart functions: `pmax = q_max s`. -/
def chartPmax (qmax ρ : ℝ) : ℝ := qmax * sChart ρ

/-- `θ₀ = θ₀_z s^k`. -/
def chartθ₀ (θ₀z : ℝ) (k : ℕ) (ρ : ℝ) : ℝ := θ₀z * sChart ρ ^ k

/-- `μ = μ_z (1 + ρ)` (`= μ_z / s`). -/
def chartμ (μz ρ : ℝ) : ℝ := μz * (1 + ρ)

/-- `θ′ = θ′_z s^{k+1}`. -/
def chartθ' (θz : ℝ) (k : ℕ) (ρ : ℝ) : ℝ := θz * sChart ρ ^ (k + 1)

/-- `R = R_z s`. -/
def chartR (Rz ρ : ℝ) : ℝ := Rz * sChart ρ

/-- **(H4) in the chart**, proved: from the rational inequalities `0 < θ′_z ≤ R_z`,
`0 ≤ θ₀_z < μ_z θ′_z`, the field `consts` of `TubeIneqs` holds for every `ρ ≥ 0`. -/
theorem chart_consts {θz Rz θ₀z μz : ℝ} (k : ℕ) (ha : 0 < θz) (hab : θz ≤ Rz) (hc : 0 ≤ θ₀z)
    (hcd : θ₀z < μz * θz) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 < chartθ' θz k ρ ∧ chartθ' θz k ρ ≤ chartR Rz ρ ∧ 0 ≤ chartθ₀ θ₀z k ρ ∧
      chartθ₀ θ₀z k ρ < chartμ μz ρ * chartθ' θz k ρ := by
  have hs : 0 < sChart ρ := by unfold sChart; positivity
  have hs1 : sChart ρ ≤ 1 := by unfold sChart; rw [div_le_one (by linarith)]; linarith
  have h1 : (1 + ρ) * sChart ρ = 1 := by unfold sChart; field_simp
  unfold chartθ' chartR chartθ₀ chartμ
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · have hk : sChart ρ ^ (k + 1) ≤ sChart ρ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left hs.le (pow_le_one₀ hs.le hs1)
    calc θz * sChart ρ ^ (k + 1) ≤ θz * sChart ρ := mul_le_mul_of_nonneg_left hk ha.le
      _ ≤ Rz * sChart ρ := mul_le_mul_of_nonneg_right hab hs.le
  · have e : μz * (1 + ρ) * (θz * sChart ρ ^ (k + 1)) = μz * θz * sChart ρ ^ k := by
      rw [pow_succ]; linear_combination (μz * θz * sChart ρ ^ k) * h1
    rw [e]
    exact mul_lt_mul_of_pos_right hcd (pow_pos hs k)

/-! ## 4. The signs at `p = 0` (piece D) -/

/-- From `|x − y|² < θ²` and `θ ≥ 0`: `−θ < x_i − y_i < θ` for every coordinate. -/
theorem abs_lt_of_sqDist_lt {m : ℕ} {x y : Fin m → ℝ} {θ : ℝ} (hθ : 0 ≤ θ)
    (h : sqDist x y < θ ^ 2) (i : Fin m) : -θ < x i - y i ∧ x i - y i < θ :=
  abs_lt_of_sq_lt_sq' ((sq_le_sqDist x y i).trans_lt h) hθ

/-- `Δ_N = E¹_S(0) − E^{1,A}_A(0)` (`ΔN = D(0) = V^{1,A}_A(0) − V^1_S(0)`). -/
theorem ΔN_eq (ρ : ℝ) : ΔN ρ = eS0 ρ 0 - eA0 ρ 0 := by
  simp only [ΔN, D, V1A, V1S, eS0, eA0, Matrix.cons_val_zero]
  ring

/-- The all-polynomial form of `Δ_I`: `Φ(0) (B − A)² = Π`
(`NumericalReductions.PhiN5`, Lemma N5.2). -/
theorem PiI_eq (r A B C : ℝ) (h : A ≠ B) :
    NumericalReductions.PhiN5 r A B C 0 * (B - A) ^ 2 = PiI r A B C := by
  obtain ⟨he, -, hΦ⟩ := NumericalReductions.N5_at_zero r A B C
  rw [hΦ, he]
  have : B - A ≠ 0 := sub_ne_zero.2 (Ne.symm h)
  unfold PiI sigmaI qIR
  field_simp
  ring

/-- **`Δ_N > 0` from two tube positions** (N1, `nlem:singleCrossing`, `prop:NR`): if
`|e_S(0) − z_S| < θ_S`, `|e_A(0) − z_A| < θ_A` and `z_{S,1} − z_{A,1} ≥ θ_S + θ_A`, then
`Δ_N = E¹_S(0) − E^{1,A}_A(0) > 0`. -/
theorem deltaN_pos_of_near {ρ θS θA : ℝ} {zS : Fin 2 → ℝ} {zA : Fin 3 → ℝ} (hθS : 0 ≤ θS)
    (hθA : 0 ≤ θA) (hS : sqDist (eS0 ρ) zS < θS ^ 2) (hA : sqDist (eA0 ρ) zA < θA ^ 2)
    (h : θS + θA ≤ zS 0 - zA 0) : 0 < ΔN ρ := by
  have h1 := (abs_lt_of_sqDist_lt hθS hS 0).1
  have h2 := (abs_lt_of_sqDist_lt hθA hA 0).2
  rw [ΔN_eq]
  linarith

/-- **`Δ_N < 0` from two tube positions**. -/
theorem deltaN_neg_of_near {ρ θS θA : ℝ} {zS : Fin 2 → ℝ} {zA : Fin 3 → ℝ} (hθS : 0 ≤ θS)
    (hθA : 0 ≤ θA) (hS : sqDist (eS0 ρ) zS < θS ^ 2) (hA : sqDist (eA0 ρ) zA < θA ^ 2)
    (h : zS 0 - zA 0 + θS + θA ≤ 0) : ΔN ρ < 0 := by
  have h1 := (abs_lt_of_sqDist_lt hθS hS 0).2
  have h2 := (abs_lt_of_sqDist_lt hθA hA 0).1
  rw [ΔN_eq]
  linarith

/-- **`Δ_I > 0` from polynomial signs at the true starting efforts** (N3, `prop:IR`): with
`A = E^{1,A}_A(0) < B = E^{1,B}_A(0)`, `C = E^{0,B}_A(0)`, `σ = sigmaI > 0` and `Π = PiI > 0`, the
right side of `eq:revinstant` at the root `e⁰_I` of `eq:e0bullet` is positive. `A < 1` is
`V_at_zero` (Proposition 4 `prop:uniqeq1p`); the sign equivalence is Lemma N5.2
(`NumericalReductions.N5_sign_at_zero`), and `Φ(0) (B − A)² = Π` (`PiI_eq`). -/
theorem deltaI_pos_of_signs {ρ : ℝ} (hρ : 0 < ρ) (hAB : E1A ρ 0 < E1B ρ 0)
    (hσ : 0 < sigmaI ρ (E1A ρ 0) (E1B ρ 0))
    (hPi : 0 < PiI ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0)) : 0 < ΔI ρ := by
  obtain ⟨hV, -, -, -, -⟩ := V_at_zero oneDimStableManifoldStatement hρ
  obtain ⟨he0I, hq⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV
  have hA1 : E1A ρ 0 < 1 := by have : 0 < 1 - E1A ρ 0 := hV; linarith
  have key := NumericalReductions.N5_sign_at_zero (C := E0B ρ 0) hρ hA1 hAB hσ he0I hq
  have hBA : 0 < (E1B ρ 0 - E1A ρ 0) ^ 2 := by have := sub_pos.2 hAB; positivity
  rw [← PiI_eq ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0) hAB.ne] at hPi
  exact key.1.1 ((mul_pos_iff_of_pos_right hBA).1 hPi)

/-- **`Δ_I < 0` from polynomial signs**: `A < B` and (`σ ≤ 0` or `Π < 0`).
For `σ ≤ 0`, `Δ_I = σ − e⁰_I (B − A) < 0` (`NumericalReductions.revInstant_eq`); otherwise Lemma
N5.2 as in `deltaI_pos_of_signs`. -/
theorem deltaI_neg_of_signs {ρ : ℝ} (hρ : 0 < ρ) (hAB : E1A ρ 0 < E1B ρ 0)
    (h : sigmaI ρ (E1A ρ 0) (E1B ρ 0) ≤ 0 ∨ PiI ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0) < 0) :
    ΔI ρ < 0 := by
  obtain ⟨hV, -, -, -, -⟩ := V_at_zero oneDimStableManifoldStatement hρ
  obtain ⟨he0I, hq⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV
  rcases le_or_gt (sigmaI ρ (E1A ρ 0) (E1B ρ 0)) 0 with hσ | hσ
  · have h1 := NumericalReductions.revInstant_eq ρ (E1A ρ 0) (E1B ρ 0) (e0I ρ)
    have h2 : 0 < e0I ρ * (E1B ρ 0 - E1A ρ 0) := mul_pos he0I (sub_pos.2 hAB)
    have h3 : Asymmetric.F1A ρ (E1A ρ 0) (E1B ρ 0) 0 0 = sigmaI ρ (E1A ρ 0) (E1B ρ 0) := rfl
    change revInstant 1 1 ρ (1 - E1A ρ 0) (1 - E1B ρ 0) (e0I ρ) < 0
    rw [h1]
    linarith
  · have hPi := h.resolve_left (not_le.2 hσ)
    have hA1 : E1A ρ 0 < 1 := by have : 0 < 1 - E1A ρ 0 := hV; linarith
    have key := NumericalReductions.N5_sign_at_zero (C := E0B ρ 0) hρ hA1 hAB hσ he0I hq
    have hBA : 0 < (E1B ρ 0 - E1A ρ 0) ^ 2 := by have := sub_pos.2 hAB; positivity
    rw [← PiI_eq ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0) hAB.ne] at hPi
    exact key.2.2.1 (neg_of_mul_neg_left hPi hBA.le)

/-- `Δ_I > 0` from the cube test `IPosIneq` at one `ρ` and the position of the starting efforts. -/
theorem deltaI_pos_of_cube {ρ θ : ℝ} {z : Fin 3 → ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hA : sqDist (eA0 ρ) z < θ ^ 2)
    (hI : ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ) →
      let x := z + δ
      x 0 < x 1 ∧ 0 < sigmaI ρ (x 0) (x 1) ∧ 0 < PiI ρ (x 0) (x 1) (x 2)) : 0 < ΔI ρ := by
  have hx : z + (eA0 ρ - z) = eA0 ρ := by abel
  have h := hI (eA0 ρ - z) fun i => abs_le.2 ⟨(abs_lt_of_sqDist_lt hθ hA i).1.le,
    (abs_lt_of_sqDist_lt hθ hA i).2.le⟩
  simp only [hx] at h
  exact deltaI_pos_of_signs hρ h.1 h.2.1 h.2.2

/-- `Δ_I < 0` from the cube test `INegIneq` at one `ρ` and the position of the starting efforts. -/
theorem deltaI_neg_of_cube {ρ θ : ℝ} {z : Fin 3 → ℝ} (hρ : 0 < ρ) (hθ : 0 ≤ θ)
    (hA : sqDist (eA0 ρ) z < θ ^ 2)
    (hI : ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ) →
      let x := z + δ
      x 0 < x 1 ∧ (sigmaI ρ (x 0) (x 1) ≤ 0 ∨ PiI ρ (x 0) (x 1) (x 2) < 0)) : ΔI ρ < 0 := by
  have hx : z + (eA0 ρ - z) = eA0 ρ := by abel
  have h := hI (eA0 ρ - z) fun i => abs_le.2 ⟨(abs_lt_of_sqDist_lt hθ hA i).1.le,
    (abs_lt_of_sqDist_lt hθ hA i).2.le⟩
  simp only [hx] at h
  exact deltaI_neg_of_signs hρ h.1 h.2

/-- **The signs**: the interface's `SignStatement` with the tube
radii assumed nonnegative. (Without `0 ≤ θ` the interface statement is false: a negative radius
makes `NPosIneq`'s margin and `IPosIneq`'s cube meaningless.) -/
theorem signStatement_of_nonneg :
    (∀ (J : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ),
      (∀ ρ ∈ J, 0 ≤ θS ρ) → (∀ ρ ∈ J, 0 ≤ θA ρ) →
      (∀ ρ ∈ J, 0 < ρ → sqDist (eS0 ρ) (cS.Z 0 ρ) < θS ρ ^ 2) →
      (∀ ρ ∈ J, 0 < ρ → sqDist (eA0 ρ) (cA.Z 0 ρ) < θA ρ ^ 2) →
      (NPosIneq J cS cA θS θA → ∀ ρ ∈ J, 0 < ρ → 0 < ΔN ρ) ∧
      (NNegIneq J cS cA θS θA → ∀ ρ ∈ J, 0 < ρ → ΔN ρ < 0)) ∧
    (∀ (J : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ), (∀ ρ ∈ J, 0 ≤ θA ρ) →
      (∀ ρ ∈ J, 0 < ρ → sqDist (eA0 ρ) (cA.Z 0 ρ) < θA ρ ^ 2) →
      (IPosIneq J cA θA → ∀ ρ ∈ J, 0 < ρ → 0 < ΔI ρ) ∧
      (INegIneq J cA θA → ∀ ρ ∈ J, 0 < ρ → ΔI ρ < 0)) := by
  refine ⟨fun J cS cA θS θA h0S h0A hS hA => ⟨fun hN ρ hρJ hρ => ?_, fun hN ρ hρJ hρ => ?_⟩,
    fun J cA θA h0A hA => ⟨fun hI ρ hρJ hρ => ?_, fun hI ρ hρJ hρ => ?_⟩⟩
  · exact deltaN_pos_of_near (h0S ρ hρJ) (h0A ρ hρJ) (hS ρ hρJ hρ) (hA ρ hρJ hρ) (hN ρ hρJ)
  · exact deltaN_neg_of_near (h0S ρ hρJ) (h0A ρ hρJ) (hS ρ hρJ hρ) (hA ρ hρJ hρ) (hN ρ hρJ)
  · exact deltaI_pos_of_cube hρ (h0A ρ hρJ) (hA ρ hρJ hρ) (hI ρ hρJ)
  · exact deltaI_neg_of_cube hρ (h0A ρ hρJ) (hA ρ hρJ hρ) (hI ρ hρJ)

/-! ## 5. Composition: signs of `Δ_N`, `Δ_I` from certified tubes -/

section Compose

variable {JS JA J : Set ℝ} {cS : TubeCenter 2} {cA : TubeCenter 3}
  {pmaxS θ₀S μS θS RS pmaxA θ₀A μA θA RA : ℝ → ℝ}

/-- **`Δ_N > 0` on `J` from two certified tubes** (Theorem S; N1):
`atZero_symS`, `atZero_symA` (the starting efforts lie in the tubes, Props. 2, 4
`prop:uniqeq`, `prop:uniqeq1p`) and `NPosIneq`. -/
theorem deltaN_pos_of_tubes (hcS : cS.IsDeriv) (hcA : cA.IsDeriv)
    (hS : TubeIneqs symS JS cS pmaxS θ₀S μS θS RS) (hA : TubeIneqs symA JA cA pmaxA θ₀A μA θA RA)
    (hJS : J ⊆ JS) (hJA : J ⊆ JA) (hN : NPosIneq J cS cA θS θA) :
    ∀ ρ ∈ J, 0 < ρ → 0 < ΔN ρ := fun ρ hρJ hρ =>
  deltaN_pos_of_near (hS.consts ρ (hJS hρJ)).1.le (hA.consts ρ (hJA hρJ)).1.le
    (atZero_symS JS cS pmaxS θ₀S μS θS RS hcS hS ρ (hJS hρJ) hρ)
    (atZero_symA JA cA pmaxA θ₀A μA θA RA hcA hA ρ (hJA hρJ) hρ) (hN ρ hρJ)

/-- **`Δ_N < 0` on `J` from two certified tubes**. -/
theorem deltaN_neg_of_tubes (hcS : cS.IsDeriv) (hcA : cA.IsDeriv)
    (hS : TubeIneqs symS JS cS pmaxS θ₀S μS θS RS) (hA : TubeIneqs symA JA cA pmaxA θ₀A μA θA RA)
    (hJS : J ⊆ JS) (hJA : J ⊆ JA) (hN : NNegIneq J cS cA θS θA) :
    ∀ ρ ∈ J, 0 < ρ → ΔN ρ < 0 := fun ρ hρJ hρ =>
  deltaN_neg_of_near (hS.consts ρ (hJS hρJ)).1.le (hA.consts ρ (hJA hρJ)).1.le
    (atZero_symS JS cS pmaxS θ₀S μS θS RS hcS hS ρ (hJS hρJ) hρ)
    (atZero_symA JA cA pmaxA θ₀A μA θA RA hcA hA ρ (hJA hρJ) hρ) (hN ρ hρJ)

/-- **`Δ_I > 0` on `J` from a certified asymmetric tube** (Theorem S;
N3, `prop:IR`). -/
theorem deltaI_pos_of_tube (hcA : cA.IsDeriv) (hA : TubeIneqs symA JA cA pmaxA θ₀A μA θA RA)
    (hJA : J ⊆ JA) (hI : IPosIneq J cA θA) : ∀ ρ ∈ J, 0 < ρ → 0 < ΔI ρ := fun ρ hρJ hρ =>
  deltaI_pos_of_cube hρ (hA.consts ρ (hJA hρJ)).1.le
    (atZero_symA JA cA pmaxA θ₀A μA θA RA hcA hA ρ (hJA hρJ) hρ) (hI ρ hρJ)

/-- **`Δ_I < 0` on `J` from a certified asymmetric tube**. -/
theorem deltaI_neg_of_tube (hcA : cA.IsDeriv) (hA : TubeIneqs symA JA cA pmaxA θ₀A μA θA RA)
    (hJA : J ⊆ JA) (hI : INegIneq J cA θA) : ∀ ρ ∈ J, 0 < ρ → ΔI ρ < 0 := fun ρ hρJ hρ =>
  deltaI_neg_of_cube hρ (hA.consts ρ (hJA hρJ)).1.le
    (atZero_symA JA cA pmaxA θ₀A μA θA RA hcA hA ρ (hJA hρJ) hρ) (hI ρ hρJ)

end Compose

/-! ## 6. Design (a): exclusivity of no revelation and instant revelation -/

namespace Data_exclusive

/-- **The certified hypotheses of design (a)** (data `TubeData.lean`,
namespace `Data_exclusive`). Each field is a polynomial inequality on a box (or the univariate
closed-form check of the critical point). Chart `s = 1/(1 + ρ)`;
S tube on `ρ ∈ Ici (1/7)` (`s ∈ (0, 7/8]`, `q_max = 3/5`, `k = 4`, `θ₀_z = 71/500000`,
`μ_z = 19/100`, `θ′_z = 9/10000`, `R_z = 1/100`); A tube on `ρ ∈ Ioi 0` (`s ∈ (0, 1)`,
`q_max = 53/100`, `k = 4`, `θ₀_z = 111/1000000`, `μ_z = 273/1000`, `θ′_z = 49/100000`,
`R_z = 1/100`). -/
structure Certificate : Prop where
  /-- S tube, (H1) and (H2′) (log: `tube S …`, lines `residual`, `repulsion`). -/
  boxS : TubeBoxIneqs symS (Ici (1 / 7)) centerS (chartPmax (3 / 5)) (chartθ₀ (71 / 500000) 4)
    (chartμ (19 / 100)) (chartR (1 / 100))
  /-- S tube, closed-form critical point (log: line `CritQS`). -/
  critQS : CritQS (Ici (1 / 7)) centerS (chartPmax (3 / 5)) (chartR (1 / 100))
  /-- A tube, (H1) and (H2′) (log: `tube A …`, lines `residual`, `repulsion`). -/
  boxA : TubeBoxIneqs symA (Ioi 0) centerA (chartPmax (53 / 100)) (chartθ₀ (111 / 1000000) 4)
    (chartμ (273 / 1000)) (chartR (1 / 100))
  /-- A tube, closed-form critical point (log: line `CritQA`). -/
  critQA : CritQA (Ioi 0) centerA (chartPmax (53 / 100)) (chartR (1 / 100))
  /-- `Δ_N > 0` margin on `Ici (1/7)` (log: line `NPosIneq`). -/
  nPos : NPosIneq (Ici (1 / 7)) centerS centerA (chartθ' (9 / 10000) 4) (chartθ' (49 / 100000) 4)
  /-- `Δ_I > 0` cube test on `Ioc 0 (1/7)` (log: line `IPosIneq`). -/
  iPos : IPosIneq (Ioc 0 (1 / 7)) centerA (chartθ' (49 / 100000) 4)

/-- The symmetric tube of design (a) satisfies `TubeIneqs` ((H4) proved by `chart_consts`). -/
theorem Certificate.tubeS (h : Certificate) :
    TubeIneqs symS (Ici (1 / 7)) centerS (chartPmax (3 / 5)) (chartθ₀ (71 / 500000) 4)
      (chartμ (19 / 100)) (chartθ' (9 / 10000) 4) (chartR (1 / 100)) :=
  h.boxS.tubeIneqsS (fun _ hρ => chart_consts 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith [mem_Ici.1 hρ])) h.critQS

/-- The asymmetric tube of design (a) satisfies `TubeIneqs` ((H4) proved by `chart_consts`). -/
theorem Certificate.tubeA (h : Certificate) :
    TubeIneqs symA (Ioi 0) centerA (chartPmax (53 / 100)) (chartθ₀ (111 / 1000000) 4)
      (chartμ (273 / 1000)) (chartθ' (49 / 100000) 4) (chartR (1 / 100)) :=
  h.boxA.tubeIneqsA (fun _ hρ => chart_consts 4 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioi.1 hρ).le) h.critQA

/-- **`Δ_N > 0` for every `ρ ≥ 1/7`** (N1 on `[1/7, ∞)`, `nlem:singleCrossing`), from the
certificate of design (a); the chart reaches `ρ = ∞`, so no tail theorem is used. -/
theorem Certificate.deltaN_pos (h : Certificate) (ρ : ℝ) (hρ : 1 / 7 ≤ ρ) : 0 < ΔN ρ :=
  deltaN_pos_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeS h.tubeA subset_rfl
    (fun _ hx => mem_Ioi.2 (lt_of_lt_of_le (by norm_num) (mem_Ici.1 hx))) h.nPos ρ (mem_Ici.2 hρ)
    (lt_of_lt_of_le (by norm_num) hρ)

/-- **`Δ_I > 0` for every `ρ ∈ (0, 1/7]`** (N3 on `(0, 1/7]`, `prop:IR`), from the
certificate of design (a). -/
theorem Certificate.deltaI_pos (h : Certificate) (ρ : ℝ) (hρ : ρ ∈ Ioc 0 (1 / 7)) : 0 < ΔI ρ :=
  deltaI_pos_of_tube (poly2Deriv _ _ _ _ _) h.tubeA Ioc_subset_Ioi_self h.iPos ρ hρ hρ.1

end Data_exclusive

/-- **Theorem S, exclusivity** (Propositions 10 `prop:NR` and 11 `prop:IR`
in sign form, `MainTheorem.isNoRevEq_iff_ΔN`, `isIREq_iff_ΔI`): from the certified polynomial
hypotheses of design (a) (`Data_exclusive.Certificate`), `Δ_N(ρ) ≤ 0` implies `Δ_I(ρ) > 0` for every
`ρ > 0`. This is the hypothesis `hdisj` of `MainTheorem.ρN_lt_ρI_of_disjoint` and
`prop_alleq_pure_qual'` (Proposition 8 `nprop:alleq`): no-revelation and instant-revelation equilibria
never coexist. No ODE-level numerical hypothesis is used: `Δ_N > 0` on `[1/7, ∞)` and `Δ_I > 0` on
`(0, 1/7]`. -/
theorem exclusivity_of_tubes (h : Data_exclusive.Certificate) :
    ∀ ρ, 0 < ρ → ΔN ρ ≤ 0 → 0 < ΔI ρ := by
  intro ρ hρ hN
  rcases le_or_gt (1 / 7) ρ with h7 | h7
  · exact absurd hN (not_le.2 (h.deltaN_pos ρ h7))
  · exact h.deltaI_pos ρ ⟨hρ, h7.le⟩

/-! ## 7. Design (b): neither pure equilibrium at `ρ = 1/7` -/

namespace Data_single

/-- **The certified hypotheses of design (b)** (data `TubeData.lean`,
namespace `Data_single`), all at the single point
`ρ = 1/7` (`s = 7/8`). S tube: `q_max = 3/5`, `k = 0`,
`θ₀_z = 91/2500000`, `μ_z = 19/100`, `θ′_z = 23/100000`, `R_z = 1/100`; A tube: `q_max = 1/2`,
`k = 0`, `θ₀_z = 119/1000000`, `μ_z = 111/250`, `θ′_z = 33/100000`, `R_z = 1/100`. -/
structure Certificate : Prop where
  /-- S tube, (H1) and (H2′) (log: `tube S …`, lines `residual`, `repulsion`). -/
  boxS : TubeBoxIneqs symS ({1 / 7} : Set ℝ) centerS (chartPmax (3 / 5))
    (chartθ₀ (91 / 2500000) 0) (chartμ (19 / 100)) (chartR (1 / 100))
  /-- S tube, closed-form critical point (log: line `CritQS`). -/
  critQS : CritQS ({1 / 7} : Set ℝ) centerS (chartPmax (3 / 5)) (chartR (1 / 100))
  /-- A tube, (H1) and (H2′) (log: `tube A …`, lines `residual`, `repulsion`). -/
  boxA : TubeBoxIneqs symA ({1 / 7} : Set ℝ) centerA (chartPmax (1 / 2))
    (chartθ₀ (119 / 1000000) 0) (chartμ (111 / 250)) (chartR (1 / 100))
  /-- A tube, closed-form critical point (log: line `CritQA`). -/
  critQA : CritQA ({1 / 7} : Set ℝ) centerA (chartPmax (1 / 2)) (chartR (1 / 100))
  /-- `Δ_N > 0` margin at `ρ = 1/7` (log: line `NPosIneq`). -/
  nPos : NPosIneq ({1 / 7} : Set ℝ) centerS centerA (chartθ' (23 / 100000) 0)
    (chartθ' (33 / 100000) 0)
  /-- `Δ_I > 0` cube test at `ρ = 1/7` (log: line `IPosIneq`). -/
  iPos : IPosIneq ({1 / 7} : Set ℝ) centerA (chartθ' (33 / 100000) 0)

/-- The symmetric tube of design (b) satisfies `TubeIneqs`. -/
theorem Certificate.tubeS (h : Certificate) :
    TubeIneqs symS ({1 / 7} : Set ℝ) centerS (chartPmax (3 / 5)) (chartθ₀ (91 / 2500000) 0)
      (chartμ (19 / 100)) (chartθ' (23 / 100000) 0) (chartR (1 / 100)) :=
  h.boxS.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [mem_singleton_iff.1 hρ]; norm_num)) h.critQS

/-- The asymmetric tube of design (b) satisfies `TubeIneqs`. -/
theorem Certificate.tubeA (h : Certificate) :
    TubeIneqs symA ({1 / 7} : Set ℝ) centerA (chartPmax (1 / 2)) (chartθ₀ (119 / 1000000) 0)
      (chartμ (111 / 250)) (chartθ' (33 / 100000) 0) (chartR (1 / 100)) :=
  h.boxA.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by rw [mem_singleton_iff.1 hρ]; norm_num)) h.critQA

/-- **`Δ_N(1/7) > 0` and `Δ_I(1/7) > 0`** (N1, N3 at one point; `nlem:singleCrossing`,
`prop:NR`, `prop:IR`), from the certificate of design (b). -/
theorem Certificate.signs (h : Certificate) : 0 < ΔN (1 / 7) ∧ 0 < ΔI (1 / 7) :=
  ⟨deltaN_pos_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeS h.tubeA subset_rfl
      subset_rfl h.nPos _ (mem_singleton _) (by norm_num),
    deltaI_pos_of_tube (poly2Deriv _ _ _ _ _) h.tubeA subset_rfl h.iPos _ (mem_singleton _)
      (by norm_num)⟩

/-- **At `ρ = 1/7` neither pure equilibrium exists** (Props. 9 `prop:NR` and 10 `prop:IR`, sign
form, `Unconditional.isNoRevEq_iff_ΔN`, `Unconditional.isIREq_iff_ΔI`): from the certificate of
design (b), there is no no-revelation equilibrium (`Δ_N(1/7) > 0`; the N2 premise of
`isNoRevEq_iff_ΔN` is needed only when `Δ_N ≤ 0`, so it is vacuous here) and no instant-revelation
equilibrium (`Δ_I(1/7) > 0`). So every equilibrium at `ρ = 1/7` randomizes (`nprop:alleq`, mixed
region). -/
theorem Certificate.no_pure_eq (h : Certificate) :
    ¬ IsNoRevEq (pS (1 / 7)) (V1S (1 / 7)) (V1A (1 / 7)) ∧ ¬ ∃ e0 v0, IsIREq (1 / 7) e0 v0 := by
  obtain ⟨hN, hI⟩ := h.signs
  have h7 : (0 : ℝ) < 1 / 7 := by norm_num
  refine ⟨fun hNR => ?_, fun hIR => ?_⟩
  · have := (Unconditional.isNoRevEq_iff_ΔN h7 fun h' => absurd h' (not_le.2 hN)).1 hNR
    linarith
  · have := (Unconditional.isIREq_iff_ΔI h7).1 hIR
    linarith

end Data_single

/-! ## 8. Corollaries: thresholds and Proposition 8 `nprop:alleq` with the exclusivity proved -/

/-- **`ρ_N < 1/7 < ρ_I`** (Proposition 8 `nprop:alleq`): if `Δ_N` crosses up once at `ρ_N` and `Δ_I`
crosses down once at `ρ_I` (single crossings, N1/N3), the certificate of design (a) places the
thresholds on either side of `1/7`; in particular `ρ_N < ρ_I` (`MainTheorem.ρN_lt_ρI_of_disjoint`
with `hdisj := exclusivity_of_tubes`). -/
theorem ρN_lt_one_seventh_lt_ρI (h : Data_exclusive.Certificate) {ρN ρI : ℝ}
    (hN : CrossesUpAt ΔN ρN) (hI : CrossesDownAt ΔI ρI) : ρN < 1 / 7 ∧ 1 / 7 < ρI := by
  have h7 : (0 : ℝ) < 1 / 7 := by norm_num
  exact ⟨((hN.2 _ h7).2.2.1 (h.deltaN_pos _ le_rfl)),
    ((hI.2 _ h7).1.1 (h.deltaI_pos _ ⟨h7, le_rfl⟩))⟩

/-- **Proposition 8 (`nprop:alleq`), pure-strategy part, qualitative, exclusivity proved**:
`Unconditional.prop_alleq_pure_qual'` with its disjointness input `hdisj` discharged by
`exclusivity_of_tubes` (design (a)). Remaining hypotheses: the derivative form of the single
crossings of `Δ_N` (N1) and `Δ_I` (N3) with abstract endpoints, and N2 where `Δ_I > 0`. Conclusion:
thresholds `ρ_N < 1/7 < ρ_I`; no revelation iff `ρ ≤ ρ_N`; instant revelation iff `ρ ≥ ρ_I`, and
it is unique. -/
theorem prop_alleq_pure_tube (h : Data_exclusive.Certificate)
    (hN1 : ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ ρ ∈ Ioc 0 a, ΔN ρ < 0) ∧ (∀ ρ, b ≤ ρ → 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc a b, ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3 : ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ ρ ∈ Ioc 0 a, 0 < ΔI ρ) ∧ (∀ ρ, b ≤ ρ → ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc a b, ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN2 : ∀ ρ, 0 < ρ → 0 < ΔI ρ → N2Shape ρ) :
    ∃ ρN ρI : ℝ, 0 < ρN ∧ ρN < 1 / 7 ∧ 1 / 7 < ρI ∧ CrossesUpAt ΔN ρN ∧ CrossesDownAt ΔI ρI ∧
      ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') := by
  obtain ⟨ρN, ρI, h0, -, hN, hI, hall⟩ :=
    Unconditional.prop_alleq_pure_qual' hN1 hN3 (exclusivity_of_tubes h) hN2
  obtain ⟨h1, h2⟩ := ρN_lt_one_seventh_lt_ρI h hN hI
  exact ⟨ρN, ρI, h0, h1, h2, hN, hI, hall⟩

end

end RevealingRR.Tube
