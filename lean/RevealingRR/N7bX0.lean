import RevealingRR.N7bRhoX

/-!
# N7(b), analytic part VIII: `δ = D(p*_S) = 0` (the point `ρ_x`)

At `ρ` with `δ = D(p*_S) = 0` (numerically only `ρ_x ≈ 1.4548`) the asymmetric branch passes
through the symmetric critical point: `E^{1,A}_A(p*_S) = e¹_*` (`E1A_pS`), hence `G_crit(p*_S) = 0`
and `Φ(p*_S) = 0` (`Gc_pS`, `PhiA_pS`). This file
proves that no equilibrium path randomizes there (`no_rand_x0`), from four facts at `p*_S`:
the zeros of `D` on `[0, p*_S]` are `p*_S` only, N4 (`Z > 0`), `trJ > 0` and `Φ′ = PhiD > 0`
(the source property). `RhoXData.no_rand_x0` reads them off the `ρ_x`
certificate, so the case needs no numerical input beyond `RhoXCert`.

**The argument.** Let `P = p*_S`, `g* = G_crit′(P)` (`GcD`). Near `P`, on the planar mixing
system (`v¹ = V^{1,A}_A(p)`, `g = G_M`), the slack `s ≥ 0` is non-decreasing (`ṡ = sdotS ≥ 0`,
because `Φ ≤ 0` left of `P` and `trJ > 0`), and `G_M = G_crit(p) − s (1 + 1/k)`.
* If `g* > 0`, then `G_crit < 0` just left of `P`, so `G_M < 0` there: the path cannot reveal
  with belief in `[P − δ, P)`, and at belief `P` the hazard is `0` (`G(P) = 0`, since the path
  stays at `P` afterwards).
* If `g* ≤ 0`, then `G_M` is non-increasing along the mixing system near `P` (`GMdot ≤ 0`).
  A mixing stretch entered from `Δ = v¹ − V^{1,A}_A(p) > 0` starts with `G_M ≤ 0` (`restart`),
  so it cannot reach `G_M > 0` (`no_entry`). If instead the path mixes all the
  time near `P`, then `s` is non-decreasing with limit `0`, hence `s ≡ 0` and the belief is
  constant `= P`, where the hazard is `0`.
Both cases apply to a path that stops revealing (junction at `P`, Proposition 12 (i) `prop:charmix`)
and to a path that keeps revealing (Lemma F.3 (i) `nlem:mixing`: it converges to the symmetric
critical point with hazard `→ 0`, `stops_of_noSteady_sym`). No Grönwall argument in three dimensions
is needed: the stretches with and without revelation are handled by `restart`.
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-! ## The symmetric critical point lies on the asymmetric branch -/

section Crit

variable {ρ : ℝ}

/-- At `δ = 0`: `E^{1,A}_A(p*_S) = e¹_*`. -/
theorem E1A_pS (hδ : D ρ (pStarS ρ) = 0) : E1A ρ (pStarS ρ) = (critS ρ).1 := by
  have hE : E1S ρ (pStarS ρ) = (critS ρ).1 := by simp [E1S]
  simp only [D, V1A, V1S, hE] at hδ
  linarith

variable (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

/-- At `δ = 0`: `G_crit(p*_S) = 0`. -/
theorem Gc_pS (hδ : D ρ (pStarS ρ) = 0) : Gc ρ (pStarS ρ) = 0 := by
  have hc : Symmetric.IsCritical ρ (critS ρ).1 (critS ρ).2.1 (pStarS ρ) := (critS_spec hρ).1
  have hba := (xA_bounds hSM hρ (pStarS_pos hρ).le (pStarS_lt_one hρ)).1
  have ha := E1A_pS hδ
  have hF1 := hc.1
  simp only [Symmetric.F1] at hF1
  unfold Gc e0c e0cN
  rw [ha]
  rw [ha] at hba
  have hne : E1B ρ (pStarS ρ) - (critS ρ).1 ≠ 0 := (sub_pos.2 hba).ne'
  rw [div_sub' hne, div_eq_zero_iff]
  left
  linear_combination hF1

/-- At `δ = 0`: `Φ(p*_S) = 0`: `(p*_S, v⁰_*)` is a critical point of the planar
mixing system. -/
theorem PhiA_pS (hδ : D ρ (pStarS ρ) = 0) : PhiA ρ (pStarS ρ) = 0 := by
  have hc : Symmetric.IsCritical ρ (critS ρ).1 (critS ρ).2.1 (pStarS ρ) := (critS_spec hρ).1
  have hba := (xA_bounds hSM hρ (pStarS_pos hρ).le (pStarS_lt_one hρ)).1
  have ha := E1A_pS hδ
  obtain ⟨he0, h1, h2⟩ := hc.eqs (pStarS_lt_one hρ)
  set P := pStarS ρ with hPdef
  set a := (critS ρ).1
  set e := (critS ρ).2.1
  set b := E1B ρ P
  rw [ha] at hba
  have hne : b - a ≠ 0 := (sub_pos.2 hba).ne'
  have hG : NumericalReductions.Gcrit ρ a b P = 0 := by
    unfold NumericalReductions.Gcrit Asymmetric.F1A
    field_simp
    linear_combination h1 + 2 * (1 - a) * he0
  have he : NumericalReductions.e0crit ρ a b P = P * a := by
    have : NumericalReductions.e0crit ρ a b P = NumericalReductions.Gcrit ρ a b P + P * a := by
      unfold NumericalReductions.e0crit NumericalReductions.Gcrit; ring
    rw [this, hG, zero_add]
  unfold PhiA NumericalReductions.PhiN5
  rw [ha, hG, he, ← he0]
  linear_combination h1 / 2 - h2 / 2

end Crit

/-! ## Continuity at a regular belief, and the box near `p*_S` -/

section Box

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

/-- Continuity at a regular belief `q > 0` (with `Z ≠ 0`) of `k = dsdv`, `k′ = dsdvD` and
`G_crit′ = GcD` (as `contAt_reg`). -/
theorem contAt_reg2 {q : ℝ} (hq : RegPt ρ q) (hq0 : 0 < q) (hZ : Zq ρ q ≠ 0) :
    ContinuousAt (dsdv ρ) q ∧ ContinuousAt (dsdvD ρ) q ∧ ContinuousAt (GcD ρ) q := by
  have hn := Ici_mem_nhds hq0
  have cA : ContinuousAt (E1A ρ) q := ((hasDeriv_E1A hSM hρ hq).hasDerivAt hn).continuousAt
  have cB : ContinuousAt (E1B ρ) q := ((hasDeriv_E1B hSM hρ hq).hasDerivAt hn).continuousAt
  have c0 : ContinuousAt (E0B ρ) q := ((hasDeriv_E0B hSM hρ hq).hasDerivAt hn).continuousAt
  have cS : ContinuousAt (slopeA ρ) q := ((hasDeriv_slopeA hSM hρ hq).hasDerivAt hn).continuousAt
  have hba : E1B ρ q - E1A ρ q ≠ 0 := (sub_pos.2 (xA_bounds hSM hρ hq.1 hq.2.1).1).ne'
  have hFp := Fpq_ne hSM hρ hq
  have cFp : ContinuousAt (Fpq ρ) q := by unfold Fpq Asymmetric.Fp; fun_prop
  have cF1 : ContinuousAt (F1Aq ρ) q := by unfold F1Aq Asymmetric.F1A; fun_prop
  have cSB : ContinuousAt (slopeB ρ) q := by
    have : ContinuousAt (fun y => Asymmetric.F1B ρ (E1A ρ y) (E1B ρ y) (E0B ρ y) y) q := by
      unfold Asymmetric.F1B; fun_prop
    exact this.div cFp hFp
  have cS0 : ContinuousAt (slope0B ρ) q := by
    have : ContinuousAt (fun y => Asymmetric.F0B ρ (E1A ρ y) (E1B ρ y) (E0B ρ y) y) q := by
      unfold Asymmetric.F0B; fun_prop
    exact this.div cFp hFp
  have cdF1 : ContinuousAt (dF1Aq ρ) q := by unfold dF1Aq; fun_prop
  have cdFp : ContinuousAt (dFpq ρ) q := by unfold dFpq; fun_prop
  have cS2 : ContinuousAt (slope2A ρ) q :=
    ((cdF1.mul cFp).sub (cF1.mul cdFp)).div (cFp.pow 2) (pow_ne_zero 2 hFp)
  have cZ : ContinuousAt (Zq ρ) q := by unfold Zq; fun_prop
  have cZD : ContinuousAt (ZqD ρ) q := by unfold ZqD; fun_prop
  have cd : ContinuousAt (dsdv ρ) q := (cB.sub cA).div cZ hZ
  have cdD : ContinuousAt (dsdvD ρ) q :=
    (((cSB.sub cS).mul cZ).sub ((cB.sub cA).mul cZD)).div (cZ.pow 2) (pow_ne_zero 2 hZ)
  have cN : ContinuousAt (e0cN ρ) q := by unfold e0cN; fun_prop
  have cND : ContinuousAt (e0cND ρ) q := by unfold e0cND; fun_prop
  have ceD : ContinuousAt (e0cD ρ) q :=
    ((cND.mul (cB.sub cA)).sub (cN.mul (cSB.sub cS))).div ((cB.sub cA).pow 2)
      (pow_ne_zero 2 hba)
  refine ⟨cd, cdD, ?_⟩
  change ContinuousAt (fun y => e0cD ρ y - E1A ρ y - y * slopeA ρ y) q
  exact (ceD.sub cA).sub (continuousAt_id.mul cS)

omit hSM hρ in
/-- `d G_M/dt` along the planar mixing system, at belief `q` and slack `S`: the right derivative of
`G_crit(p) − s (1 + 1/k(p))` when `ṗ = (1 − q) S`, `ṡ = sdotS(q, S)`. -/
def GMdot (ρ q S : ℝ) : ℝ :=
  GcD ρ q * ((1 - q) * S) - (sdotS ρ q S * (1 + (dsdv ρ q)⁻¹) +
    S * (-(dsdvD ρ q * ((1 - q) * S)) / dsdv ρ q ^ 2))

/-- The belief `p*_S` is regular, with `b > a` there. -/
theorem regPt_pS : RegPt ρ (pStarS ρ) ∧ 0 < E1B ρ (pStarS ρ) - E1A ρ (pStarS ρ) :=
  ⟨⟨(pStarS_pos hρ).le, pStarS_lt_one hρ, (pStarA_lt_pStarS hρ).ne'⟩,
    sub_pos.2 (xA_bounds hSM hρ (pStarS_pos hρ).le (pStarS_lt_one hρ)).1⟩

/-- **The box near `p*_S` when `G_crit′(p*_S) ≤ 0`.** For `q ∈ [p*_S − δ, p*_S]` and
`S ∈ [0, σ₀]`: `q` is regular with N4, `ṡ = sdotS(q, S) ≥ 0` and `d G_M/dt = GMdot(q, S) ≤ 0`. -/
theorem box_nonpos (hδ : D ρ (pStarS ρ) = 0) (hN4 : 0 < Zq ρ (pStarS ρ))
    (htr : 0 < trJ ρ (pStarS ρ)) (hPhiD : 0 < PhiD ρ (pStarS ρ)) (hg : GcD ρ (pStarS ρ) ≤ 0) :
    ∃ δ > 0, ∃ σ0 > 0, ∀ q ∈ Icc (pStarS ρ - δ) (pStarS ρ), RegPt ρ q ∧ 0 < Zq ρ q ∧
      ∀ S ∈ Icc 0 σ0, 0 ≤ sdotS ρ q S ∧ GMdot ρ q S ≤ 0 := by
  set P := pStarS ρ with hPdef
  have hP0 : 0 < P := pStarS_pos hρ
  have hP1 : P < 1 := pStarS_lt_one hρ
  have hPA : P ≠ pStarA ρ := (pStarA_lt_pStarS hρ).ne'
  obtain ⟨hregP, hbaP⟩ := regPt_pS hSM hρ
  have hkP : 0 < dsdv ρ P := div_pos hbaP hN4
  obtain ⟨-, ctr, cC⟩ := contAt_reg hSM hρ hregP hP0 hN4.ne'
  obtain ⟨cd, cdD, cg⟩ := contAt_reg2 hSM hρ hregP hP0 hN4.ne'
  have cZ := (contAt_reg hSM hρ hregP hP0 hN4.ne').1
  -- `Φ < 0` just left of `P`
  have hPhiAt : HasDerivAt (PhiA ρ) (PhiD ρ P) P :=
    (hasDeriv_PhiA hSM hρ hregP).hasDerivAt (Ici_mem_nhds hP0)
  have hΦlt : ∀ᶠ q in 𝓝[<] P, PhiA ρ q < 0 := by
    have hΦP : PhiA ρ P = 0 := PhiA_pS hSM hρ hδ
    have := eventually_lt_left hPhiAt hPhiD
    rwa [hΦP] at this
  set τ := trJ ρ P with hτ
  set κ := dsdv ρ P with hκ
  set M := |sdotC ρ P| + 1 with hM
  set B := |dsdvD ρ P| + 1 with hB
  have hMpos : 0 < M := by positivity
  have hBpos : 0 < B := by positivity
  have hnear : ∀ᶠ q in 𝓝 P, (0 < q ∧ q < 1 ∧ q ≠ pStarA ρ) ∧ 0 < Zq ρ q ∧
      τ / 2 < trJ ρ q ∧ |sdotC ρ q| < M ∧ κ / 2 < dsdv ρ q ∧ |dsdvD ρ q| < B ∧
      GcD ρ q < τ / 8 := by
    have e1 : ∀ᶠ q in 𝓝 P, 0 < q := Ioi_mem_nhds hP0
    have e2 : ∀ᶠ q in 𝓝 P, q < 1 := Iio_mem_nhds hP1
    have e3 : ∀ᶠ q in 𝓝 P, q ≠ pStarA ρ := eventually_ne_nhds hPA
    have e4 := cZ.eventually (lt_mem_nhds hN4)
    have e5 := ctr.eventually (lt_mem_nhds (half_lt_self htr))
    have e6 := (continuous_abs.continuousAt.comp cC).eventually
      (gt_mem_nhds (lt_add_one |sdotC ρ P|))
    have e7 := cd.eventually (lt_mem_nhds (half_lt_self hkP))
    have e8 := (continuous_abs.continuousAt.comp cdD).eventually
      (gt_mem_nhds (lt_add_one |dsdvD ρ P|))
    have e9 := cg.eventually (gt_mem_nhds (show GcD ρ P < τ / 8 by linarith))
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with q h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨l, hl, hlΦ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hΦlt
  have hl' : l < P := hl
  refine ⟨min (ε1 / 2) ((P - l) / 2), lt_min (by linarith) (by linarith),
    min (τ / (4 * M)) (τ * κ ^ 2 / (32 * B)), lt_min (by positivity) (by positivity),
    fun q hq => ?_⟩
  have hδ1 := min_le_left (ε1 / 2) ((P - l) / 2)
  have hδ2 := min_le_right (ε1 / 2) ((P - l) / 2)
  have hd : dist q P < ε1 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hq.2])]; linarith [hq.1]
  obtain ⟨⟨h0, h1, h2⟩, hZ, htq, hCq, hkq, hdDq, hgq⟩ := hball hd
  have hΦq : PhiA ρ q ≤ 0 := by
    rcases hq.2.lt_or_eq with h | h
    · exact (hlΦ ⟨by linarith [hq.1], h⟩).le
    · rw [h]; exact (PhiA_pS hSM hρ hδ).le
  refine ⟨⟨h0.le, h1, h2⟩, hZ, fun S hS => ?_⟩
  have hS1 := hS.2.trans (min_le_left _ _)
  have hS2 := hS.2.trans (min_le_right _ _)
  have hS0 := hS.1
  have hba : E1B ρ q - E1A ρ q ≠ 0 := (sub_pos.2 (xA_bounds hSM hρ h0.le h1).1).ne'
  set k := dsdv ρ q with hk
  have hkpos : 0 < k := by linarith
  -- `ṡ ≥ (τ/4) S`
  have hsd : τ / 4 * S ≤ sdotS ρ q S := by
    rw [sdotS_expand hZ.ne' hba]
    have e1 : 0 ≤ -(k * PhiA ρ q) := by
      have := mul_nonneg hkpos.le (neg_nonneg.2 hΦq)
      linarith [show k * -PhiA ρ q = -(k * PhiA ρ q) by ring]
    have e2 : -(M * S ^ 2) ≤ sdotC ρ q * S ^ 2 := by
      have h := mul_nonneg (by linarith [neg_abs_le (sdotC ρ q)] : 0 ≤ sdotC ρ q + M)
        (sq_nonneg S)
      linarith [show (sdotC ρ q + M) * S ^ 2 = sdotC ρ q * S ^ 2 + M * S ^ 2 by ring]
    have e3 : M * S ≤ τ / 4 := by
      have h := mul_le_mul_of_nonneg_left hS1 hMpos.le
      have : M * (τ / (4 * M)) = τ / 4 := by field_simp
      linarith
    have e4 : τ / 2 * S ≤ trJ ρ q * S := mul_le_mul_of_nonneg_right htq.le hS0
    have e5 : M * S ^ 2 ≤ τ / 4 * S := by
      have h := mul_le_mul_of_nonneg_left e3 hS0
      linarith [show S * (M * S) = M * S ^ 2 by ring, show S * (τ / 4) = τ / 4 * S by ring]
    linarith
  have hsd0 : 0 ≤ sdotS ρ q S := le_trans (by positivity) hsd
  refine ⟨hsd0, ?_⟩
  -- the three terms of `GMdot`
  have hq1 : 0 ≤ 1 - q := by linarith
  have hqS : (1 - q) * S ≤ S := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 - q ≤ 1) hS0
    linarith
  have hT1 : GcD ρ q * ((1 - q) * S) ≤ τ / 8 * S := by
    have a1 : GcD ρ q * ((1 - q) * S) ≤ τ / 8 * ((1 - q) * S) :=
      mul_le_mul_of_nonneg_right hgq.le (mul_nonneg hq1 hS0)
    have a2 : τ / 8 * ((1 - q) * S) ≤ τ / 8 * S :=
      mul_le_mul_of_nonneg_left hqS (by positivity)
    linarith
  have hT2 : τ / 4 * S ≤ sdotS ρ q S * (1 + k⁻¹) := by
    have : 0 ≤ sdotS ρ q S * k⁻¹ := mul_nonneg hsd0 (inv_nonneg.2 hkpos.le)
    linarith [show sdotS ρ q S * (1 + k⁻¹) = sdotS ρ q S + sdotS ρ q S * k⁻¹ by ring]
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hT3 : -(4 * B / κ ^ 2 * S ^ 2) ≤ S * (-(dsdvD ρ q * ((1 - q) * S)) / k ^ 2) := by
    have hk2 : κ ^ 2 / 4 ≤ k ^ 2 := by nlinarith
    have hk2pos : 0 < k ^ 2 := by positivity
    set w := dsdvD ρ q * ((1 - q) * S)
    have hnum : |w| ≤ B * S := by
      simp only [w]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hq1 hS0)]
      calc |dsdvD ρ q| * ((1 - q) * S) ≤ B * ((1 - q) * S) :=
            mul_le_mul_of_nonneg_right hdDq.le (mul_nonneg hq1 hS0)
        _ ≤ B * S := mul_le_mul_of_nonneg_left hqS hBpos.le
    have hBS : 0 ≤ B * S := mul_nonneg hBpos.le hS0
    have a1 : -(B * S) / k ^ 2 ≤ -w / k ^ 2 :=
      div_le_div_of_nonneg_right (by linarith [le_abs_self w]) hk2pos.le
    have a2 : B * S / k ^ 2 ≤ B * S / (κ ^ 2 / 4) :=
      div_le_div_of_nonneg_left hBS (by positivity) hk2
    have a3 : B * S / (κ ^ 2 / 4) = 4 * B / κ ^ 2 * S := by field_simp
    have a4 : -(B * S) / k ^ 2 = -(B * S / k ^ 2) := by ring
    have a5 : -(4 * B / κ ^ 2 * S) ≤ -w / k ^ 2 := by linarith
    have a6 := mul_le_mul_of_nonneg_left a5 hS0
    linarith [show S * -(4 * B / κ ^ 2 * S) = -(4 * B / κ ^ 2 * S ^ 2) by ring]
  have hσ2 : 4 * B / κ ^ 2 * S ≤ τ / 8 := by
    have : 4 * B / κ ^ 2 * (τ * κ ^ 2 / (32 * B)) = τ / 8 := by field_simp; ring
    have h := mul_le_mul_of_nonneg_left hS2 (by positivity : (0 : ℝ) ≤ 4 * B / κ ^ 2)
    linarith
  have h5 : 4 * B / κ ^ 2 * S ^ 2 ≤ τ / 8 * S := by
    have h := mul_le_mul_of_nonneg_left hσ2 hS0
    linarith [show S * (4 * B / κ ^ 2 * S) = 4 * B / κ ^ 2 * S ^ 2 by ring,
      show S * (τ / 8) = τ / 8 * S by ring]
  unfold GMdot
  linarith

/-- **The box near `p*_S` when `G_crit′(p*_S) > 0`**: `G_crit < 0` just left of `p*_S`. -/
theorem box_pos (hδ : D ρ (pStarS ρ) = 0) (hN4 : 0 < Zq ρ (pStarS ρ))
    (hg : 0 < GcD ρ (pStarS ρ)) :
    ∃ δ > 0, ∀ q ∈ Icc (pStarS ρ - δ) (pStarS ρ), RegPt ρ q ∧ 0 < Zq ρ q ∧
      (q < pStarS ρ → Gc ρ q < 0) := by
  set P := pStarS ρ with hPdef
  have hP0 : 0 < P := pStarS_pos hρ
  have hP1 : P < 1 := pStarS_lt_one hρ
  have hPA : P ≠ pStarA ρ := (pStarA_lt_pStarS hρ).ne'
  obtain ⟨hregP, -⟩ := regPt_pS hSM hρ
  have cZ := (contAt_reg hSM hρ hregP hP0 hN4.ne').1
  have hGcAt : HasDerivAt (Gc ρ) (GcD ρ P) P :=
    (hasDeriv_Gc hSM hρ hregP).hasDerivAt (Ici_mem_nhds hP0)
  have hlt : ∀ᶠ q in 𝓝[<] P, Gc ρ q < 0 := by
    have hGP : Gc ρ P = 0 := Gc_pS hSM hρ hδ
    have := eventually_lt_left hGcAt hg
    rwa [hGP] at this
  have hnear : ∀ᶠ q in 𝓝 P, (0 < q ∧ q < 1 ∧ q ≠ pStarA ρ) ∧ 0 < Zq ρ q := by
    have e1 : ∀ᶠ q in 𝓝 P, 0 < q := Ioi_mem_nhds hP0
    have e2 : ∀ᶠ q in 𝓝 P, q < 1 := Iio_mem_nhds hP1
    have e3 : ∀ᶠ q in 𝓝 P, q ≠ pStarA ρ := eventually_ne_nhds hPA
    have e4 := cZ.eventually (lt_mem_nhds hN4)
    filter_upwards [e1, e2, e3, e4] with q h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, h4⟩
  obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨l, hl, hlG⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hlt
  have hl' : l < P := hl
  refine ⟨min (ε1 / 2) ((P - l) / 2), lt_min (by linarith) (by linarith), fun q hq => ?_⟩
  have hδ1 := min_le_left (ε1 / 2) ((P - l) / 2)
  have hδ2 := min_le_right (ε1 / 2) ((P - l) / 2)
  have hd : dist q P < ε1 := by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hq.2])]; linarith [hq.1]
  obtain ⟨⟨h0, h1, h2⟩, hZ⟩ := hball hd
  exact ⟨⟨h0.le, h1, h2⟩, hZ, fun h => hlG ⟨by linarith [hq.1], h⟩⟩

end Box

/-! ## Lemma F.3 (i) `nlem:mixing` with the symmetric limit returned -/

/-- **Lemma F.3 (i) `nlem:mixing` up to its residuals** (the argument of `stops_of_noSteady`,
copied, without `D(p*_S) ≠ 0`): a path that keeps revealing either converges, with positive limiting
hazard, to a critical point of the planar mixing system (`hsteady`), or converges to the symmetric
critical point with hazard `→ 0` and `E⁰ − p E¹ → 0` (`hsym`, Lemma N5.3 identifies the limit belief
as `p*_S`). `stops_of_noSteady` excludes the second case by `D(p*_S) ≠ 0`; here it is left to the
caller (`stops_x0` at `δ = 0`). -/
theorem stops_of_noSteady_sym {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1)
    (hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False)
    (hsym : Tendsto p atTop (𝓝 (pStarS ρ)) → Tendsto (fun t => G (p t)) atTop (𝓝 0) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t)) atTop (𝓝 0) → RevealsLate p G → False) :
    ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
  by_contra hno
  have hM := hP.path
  have hB := hM.belief
  have hlate : RevealsLate p G := by
    intro T₀ hT₀
    by_contra h
    push Not at h
    exact hno ⟨T₀, hT₀, fun t ht => le_antisymm (h t ht) (hM.G_nonneg t (hT₀.trans ht))⟩
  have hfreq : ∃ᶠ t in atTop, 0 < G (p t) := by
    rw [frequently_atTop]
    intro T
    obtain ⟨t, ht, hg⟩ := hlate (max T 0) (le_max_right _ _)
    exact ⟨t, (le_max_left _ _).trans ht, hg⟩
  -- 1. the belief is monotone and bounded, so it converges
  obtain ⟨P, hpP, hle⟩ : ∃ P, Tendsto p atTop (𝓝 P) ∧ ∀ t, 0 ≤ t → p t ≤ P := by
    have hqm : Monotone (fun t => p (max t 0)) := fun s t hst =>
      hB.monotoneOn (mem_Ici.2 (le_max_right _ _)) (mem_Ici.2 (le_max_right _ _))
        (max_le_max hst le_rfl)
    have hqb : BddAbove (range fun t => p (max t 0)) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact (hB.lt_one _ (mem_Ici.2 (le_max_right _ _))).le⟩
    refine ⟨_, (tendsto_atTop_ciSup hqm hqb).congr' ?_, fun t ht => ?_⟩
    · filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [max_eq_left ht]
    · have := le_ciSup hqb t
      simp only [max_eq_left ht] at this
      exact this
  have hPpos : 0 < P :=
    lt_of_lt_of_le (hB.pos_of_G_lt hP.notIR one_pos) (hle 1 zero_le_one)
  have hP1 : P ≤ 1 :=
    le_of_tendsto hpP (eventually_atTop.2 ⟨0, fun t ht => (hB.lt_one t (mem_Ici.2 ht)).le⟩)
  -- revealing times have belief `< 19/20` (`reveal_lt_19_20`), so `P ≤ 19/20`
  have hPX : P ≤ 19 / 20 := by
    by_contra h
    push Not at h
    obtain ⟨t, ⟨hgt, ht⟩, hpt⟩ := ((hfreq.and_eventually (eventually_ge_atTop 0)).and_eventually
      (hpP.eventually (lt_mem_nhds h))).exists
    exact absurd (reveal_lt_19_20 hSM hρ hP ht hgt) (not_lt.2 hpt.le)
  have hX1 : (19 / 20 : ℝ) < 1 := by norm_num
  -- 2. the hazard converges (piecewise continuity of `G`)
  obtain ⟨g, hg⟩ : ∃ g, Tendsto (fun t => G (p t)) atTop (𝓝 g) := by
    by_cases hreach : ∃ t₀, 0 ≤ t₀ ∧ p t₀ = P
    · obtain ⟨t₀, ht₀, hpt₀⟩ := hreach
      refine ⟨G P, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hpt : p t = P := le_antisymm (hle t (ht₀.trans ht))
        (hpt₀ ▸ hB.monotoneOn (mem_Ici.2 ht₀) (mem_Ici.2 (ht₀.trans ht)) ht)
      rw [hpt]
    · push Not at hreach
      obtain ⟨l, hl⟩ := hP.G_pw.2.1 P ⟨hPpos, hP1⟩
      refine ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨hpP, ?_⟩)⟩
      filter_upwards [eventually_ge_atTop 0] with t ht
      exact lt_of_le_of_ne (hle t ht) (hreach t ht)
  have hg0 : 0 ≤ g := ge_of_tendsto hg (eventually_atTop.2 ⟨0, fun t ht => hM.G_nonneg t ht⟩)
  -- 3. the stationary equations at the limit
  have hfoc1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by
    have := hM.foc1 t ht; linarith
  have hfoc0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by
    have := hM.foc0 t ht; linarith
  have hVB : ∀ t, 0 ≤ t → |V1B ρ (p t)| ≤ 2 ∧ |V0B ρ (p t)| ≤ 2 := fun t ht => by
    obtain ⟨-, h1, h2, h3, h4⟩ :=
      xA_bounds hSM hρ (hB.nonneg t (mem_Ici.2 ht)) (hB.lt_one t (mem_Ici.2 ht))
    simp only [V1B, V0B]
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  have hprod : ∀ V : ℝ → ℝ, (∀ t, 0 ≤ t → |V (p t)| ≤ 2) →
      (g = 0 ∨ Tendsto (fun t => V (p t)) atTop (𝓝 (V P))) →
      Tendsto (fun t => G (p t) * V (p t)) atTop (𝓝 (g * V P)) := by
    intro V hV hcase
    rcases hcase with h0 | hc
    · subst h0
      rw [zero_mul]
      have h2 : Tendsto (fun t => |G (p t)| * 2) atTop (𝓝 0) := by
        simpa using hg.abs.mul_const 2
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hV t ht) (abs_nonneg _)
    · exact hg.mul hc
  -- the products `G · V^{1,B}_A`, `G · V^{0,B}_A` converge (bounded if `g = 0`; continuity of the
  -- branch on `[0, p*_S]` if `g > 0`)
  have hcontV : 0 < g → Tendsto (fun t => V1B ρ (p t)) atTop (𝓝 (V1B ρ P)) ∧
      Tendsto (fun t => V0B ρ (p t)) atTop (𝓝 (V0B ρ P)) := by
    intro hgpos
    have hw : Tendsto p atTop (𝓝[Icc 0 (19 / 20)] P) := tendsto_nhdsWithin_iff.2 ⟨hpP,
      eventually_atTop.2 ⟨0, fun t ht => ⟨hB.nonneg t (mem_Ici.2 ht), (hle t ht).trans hPX⟩⟩⟩
    have hcx : ∀ i, Tendsto (fun t => xA ρ (p t) i) atTop (𝓝 (xA ρ P i)) := fun i =>
      ((xA_coord_contOn hSM hρ i hX1) P ⟨hPpos.le, hPX⟩).tendsto.comp hw
    exact ⟨(hcx 1).const_sub 1, ((hcx 1).const_sub 1).sub (hcx 2)⟩
  have h1 : Tendsto (fun t => G (p t) * V1B ρ (p t)) atTop (𝓝 (g * V1B ρ P)) :=
    hprod (V1B ρ) (fun t ht => (hVB t ht).1) (hg0.eq_or_lt.imp Eq.symm fun h => (hcontV h).1)
  have h0 : Tendsto (fun t => G (p t) * V0B ρ (p t)) atTop (𝓝 (g * V0B ρ P)) :=
    hprod (V0B ρ) (fun t ht => (hVB t ht).2) (hg0.eq_or_lt.imp Eq.symm fun h => (hcontV h).2)
  -- 3. the values converge (`tendsto_of_bounded_quadODE`)
  have hv1b : ∀ t, 0 ≤ t → |v1 t| ≤ 1 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hP.cons t ht; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hv0b : ∀ t, 0 ≤ t → |v0 t| ≤ 1 := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := hP.cons t ht; exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨a, ha⟩ := tendsto_of_bounded_quadODE (u := v1) (c2 := fun t => -(1 / 2 + p t))
    (c1 := fun t => 1 + ρ + G (p t) + p t) (c0 := fun t => -1 / 2 - G (p t) * V1B ρ (p t))
    (C2 := -(1 / 2 + P)) (C1 := 1 + ρ + g + P) (C0 := -1 / 2 - g * V1B ρ P) (by linarith)
    hM.v1_cont (fun t ht => hM.v1_deriv t ht) (fun t ht => by rw [hfoc1 t ht]; ring)
    (tendsto_const_nhds.add hpP).neg ((tendsto_const_nhds.add hg).add hpP)
    (tendsto_const_nhds.sub h1) hv1b
  obtain ⟨b, hb⟩ := tendsto_of_bounded_quadODE (u := v0) (c2 := fun _ => -1 / 2)
    (c1 := fun t => v1 t + ρ + G (p t) + p t * (1 - v1 t))
    (c0 := fun t => -1 / 2 * v1 t ^ 2 - G (p t) * V0B ρ (p t))
    (C2 := -1 / 2) (C1 := a + ρ + g + P * (1 - a)) (C0 := -1 / 2 * a ^ 2 - g * V0B ρ P)
    (by norm_num) hP.v0_cont (fun t ht => hM.v0_deriv t ht)
    (fun t ht => by rw [hfoc1 t ht, hfoc0 t ht]; ring)
    tendsto_const_nhds (((ha.add tendsto_const_nhds).add hg).add (hpP.mul (ha.const_sub 1)))
    (((ha.pow 2).const_mul (-1 / 2)).sub h0) hv0b
  have ha1 : a ≤ 1 :=
    le_of_tendsto ha (eventually_atTop.2 ⟨0, fun t ht => (hP.cons t ht).2.2.le⟩)
  have hk : Tendsto (fun t => ρ + G (p t) + p t * (1 - v1 t)) atTop
      (𝓝 (ρ + g + P * (1 - a))) :=
    ((tendsto_const_nhds : Tendsto (fun _ : ℝ => ρ) atTop (𝓝 ρ)).add hg).add
      (hpP.mul (ha.const_sub 1))
  have hL : ∀ L1 L0 : ℝ, Tendsto (fun t => G (p t) * V1B ρ (p t)) atTop (𝓝 L1) →
      Tendsto (fun t => G (p t) * V0B ρ (p t)) atTop (𝓝 L0) →
      1 / 2 * (1 - a) ^ 2 + L1 - (ρ + g + P * (1 - a)) * a = 0 ∧
      1 / 2 * (a - b) ^ 2 + L0 - (ρ + g + P * (1 - a)) * b = 0 := by
    intro L1 L0 h1 h0
    constructor
    · have hT : Tendsto (fun t => -(1 / 2 * E1 (p t) ^ 2 + G (p t) * V1B ρ (p t)
          - (ρ + G (p t) + p t * E1 (p t)) * v1 t)) atTop
          (𝓝 (-(1 / 2 * (1 - a) ^ 2 + L1 - (ρ + g + P * (1 - a)) * a))) := by
        refine (((((ha.const_sub 1).pow 2).const_mul (1 / 2)).add h1).sub (hk.mul ha)).neg.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp only [hfoc1 t ht]
      have := deriv_tendsto_zero (a := 0) hM.v1_cont (fun t ht => hM.v1_deriv t ht) ha hT
      linarith
    · have hT : Tendsto (fun t => -(1 / 2 * E0 (p t) ^ 2 + G (p t) * V0B ρ (p t)
          - (ρ + G (p t) + p t * E1 (p t)) * v0 t)) atTop
          (𝓝 (-(1 / 2 * (a - b) ^ 2 + L0 - (ρ + g + P * (1 - a)) * b))) := by
        refine (((((ha.sub hb).pow 2).const_mul (1 / 2)).add h0).sub (hk.mul hb)).neg.congr' ?_
        filter_upwards [eventually_ge_atTop 0] with t ht
        simp only [hfoc1 t ht, hfoc0 t ht]
      have := deriv_tendsto_zero (a := 0) hP.v0_cont (fun t ht => hM.v0_deriv t ht) hb hT
      linarith
  have hdiff : Tendsto (fun t => (v1 t - v0 t) - p t * (1 - v1 t) - G (p t)) atTop
      (𝓝 ((a - b) - P * (1 - a) - g)) := ((ha.sub hb).sub (hpP.mul (ha.const_sub 1))).sub hg
  -- `ṗ ≥ 0` in the limit (Lemma 1 `lem:instantORnever`)
  have hIneq : 0 ≤ (a - b) - P * (1 - a) - g := by
    refine ge_of_tendsto hdiff (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    have := hB.G_le ht
    rw [hfoc0 t ht, hfoc1 t ht] at this
    linarith
  -- `ṗ → 0` if `P < 1`
  have hLp : P < 1 → (a - b) - P * (1 - a) - g = 0 := by
    intro hP1'
    have hT : Tendsto (fun t => drift E0 E1 G (p t)) atTop
        (𝓝 ((1 - P) * ((a - b) - P * (1 - a) - g))) := by
      refine (((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).sub
        hpP).mul hdiff).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [drift, hfoc0 t ht, hfoc1 t ht]
    have := deriv_tendsto_zero (a := 0) hB.cont (fun t ht => hB.deriv t (mem_Ici.2 ht)) hpP hT
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by linarith)
    · exact h
  -- indifference along the revealing times: `v¹_∞ = V^{1,A}_A(P)`
  have hind : E1A ρ P = 1 - a := by
    have hw : Tendsto p atTop (𝓝[Icc 0 (19 / 20)] P) := tendsto_nhdsWithin_iff.2 ⟨hpP,
      eventually_atTop.2 ⟨0, fun t ht => ⟨hB.nonneg t (mem_Ici.2 ht), (hle t ht).trans hPX⟩⟩⟩
    have hcA : Tendsto (fun t => E1A ρ (p t)) atTop (𝓝 (E1A ρ P)) :=
      ((xA_coord_contOn hSM hρ 0 hX1) P ⟨hPpos.le, hPX⟩).tendsto.comp hw
    have h := eq_zero_of_tendsto_frequently (ha.sub (hcA.const_sub 1))
      ((hfreq.and_eventually (eventually_ge_atTop 0)).mono fun t ⟨hgt, ht⟩ => by
        have := hM.indiff t ht hgt
        simp only [V1A] at this
        rw [this, sub_self])
    linarith
  -- 4. the critical point
  rcases hg0.eq_or_lt with hg0' | hgpos
  · -- limiting hazard `0`: a critical point of the symmetric system (Lemma N5.3)
    subst hg0'
    obtain ⟨hL1, hL0⟩ := hL _ _ h1 h0
    have he1 : 0 < 1 - a := by
      by_contra h
      have h1 : a = 1 := by linarith
      rw [h1] at hL1
      nlinarith
    have hP1' : P < 1 := by
      refine lt_of_le_of_ne hP1 fun h1 => ?_
      rw [h1] at hL1 hL0 hIneq
      have hy : 0 < a - b := by linarith
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (a - b) - (1 - a))
        (by linarith : (0 : ℝ) ≤ (a - b) + (1 - a)), mul_pos (by linarith : 0 < ρ + (1 - a)) hy]
    have hLp' := hLp hP1'
    have hc : Symmetric.IsCritical ρ (1 - a) (a - b) P := by
      refine ⟨?_, ?_, ?_⟩
      · unfold Symmetric.F1; linear_combination hL1
      · unfold Symmetric.F0; linear_combination hL0 - hL1
      · unfold Symmetric.Fp; linear_combination (1 - P) * hLp'
    obtain ⟨hcS, he1S, -, -, -, hpS0, hpS1⟩ := critS_spec hρ
    have hPS : P = pStarS ρ :=
      (Symmetric.critical_unique hρ hc he1 hPpos.le hP1' hcS he1S hpS0.le hpS1).2.2
    have hf0 : Tendsto (fun t => E0 (p t) - p t * E1 (p t)) atTop (𝓝 0) := by
      have h := hdiff.add hg
      rw [hLp', zero_add] at h
      refine h.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hfoc0 t ht, hfoc1 t ht]
      ring
    exact hsym (hPS ▸ hpP) hg hf0 hlate
  · -- limiting hazard `g > 0`: a critical point of the mixing system, `Φ(P) = 0` (Lemma N5.1)
    have hPlt1 : P < 1 := by linarith
    obtain ⟨hL1, hL0⟩ := hL _ _ h1 h0
    have hLp' := hLp hPlt1
    have hAB := (xA_bounds hSM hρ hPpos.le hPlt1).1
    have ha' : a = 1 - E1A ρ P := by linarith [hind]
    subst ha'
    have hV1P : V1B ρ P = 1 - E1B ρ P := rfl
    have hV0P : V0B ρ P = 1 - E1B ρ P - E0B ρ P := rfl
    rw [hV1P] at hL1
    rw [hV0P] at hL0
    have hBA : E1B ρ P - E1A ρ P ≠ 0 := sub_ne_zero.2 hAB.ne'
    have hσ : Asymmetric.F1A ρ (E1A ρ P) (E1B ρ P) 0 P =
        (g - P * (1 - E1A ρ P)) * (E1B ρ P - E1A ρ P) := by
      unfold Asymmetric.F1A; linear_combination hL1
    have hG : NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g := by
      unfold NumericalReductions.Gcrit
      rw [hσ, mul_div_assoc, div_self hBA, mul_one]; ring
    have he : NumericalReductions.e0crit ρ (E1A ρ P) (E1B ρ P) P = (1 - E1A ρ P) - b := by
      unfold NumericalReductions.e0crit
      rw [hσ, mul_div_assoc, div_self hBA, mul_one]; linear_combination -hLp'
    have hΦ0 : PhiA ρ P = 0 := by
      unfold PhiA NumericalReductions.PhiN5
      rw [hG, he]
      linear_combination hL0
    have hs0 : Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) := by
      rw [← hLp']
      refine hdiff.congr' ?_
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [hfoc0 t ht, hfoc1 t ht]
    exact hsteady P g hgpos hPpos hPX hΦ0 hG hpP hg hs0


/-! ## Along an equilibrium path near `p*_S` -/

section Path

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
  (hP : IsEqPath ρ p E0 E1 G v0 v1)
include hSM hρ hP

omit hSM hρ in
/-- Where the hazard is positive, indifference holds on a right neighbourhood. -/
theorem indiff_right {t : ℝ} (ht : 0 ≤ t) (hG : 0 < G (p t)) :
    ∃ z, t < z ∧ ∀ x ∈ Icc t z, v1 x - V1A ρ (p x) = 0 := by
  have hM := hP.path
  have hev : ∀ᶠ s in 𝓝[≥] t, 0 < G (p s) := (hM.G_rcont t ht).eventually (lt_mem_nhds hG)
  obtain ⟨z, hz, hsub⟩ := (mem_nhdsGE_iff_exists_Icc_subset).1 hev
  refine ⟨z, hz, fun x hx => ?_⟩
  have := hM.indiff x (ht.trans hx.1) (hsub hx)
  linarith

omit hSM hρ in
/-- On indifference with `G = G_M`, the slack `s` is the drift slack `E⁰ − p E¹ − G`. -/
theorem slack_eq_drift {x : ℝ} (hx : 0 ≤ x) (hv1 : v1 x = V1A ρ (p x))
    (hG : G (p x) = GM ρ (p x) (v0 x)) :
    slackM ρ (p x) (v0 x) = E0 (p x) - p x * E1 (p x) - G (p x) := by
  have hE := hP.path
  have hE1 : E1 (p x) = 1 - v1 x := by have := hE.foc1 x hx; linarith
  have hE0 : E0 (p x) = v1 x - v0 x := by have := hE.foc0 x hx; linarith
  rw [hE1, hE0, hG, hv1]
  simp only [slackM, e0M, V1A]
  ring

omit hP in
/-- Continuity of the branch on a set of regular beliefs with N4. -/
theorem branchCont_of {X : Set ℝ} (hXr : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q) : BranchCont ρ X := by
  have hX0 : X ⊆ Ici 0 := fun q hq => mem_Ici.2 (hXr q hq).1.1
  exact ⟨fun q hq => (hasDeriv_E1A hSM hρ (hXr q hq).1).continuousWithinAt.mono hX0,
    fun q hq => (hasDeriv_E1B hSM hρ (hXr q hq).1).continuousWithinAt.mono hX0,
    fun q hq => (hasDeriv_E0B hSM hρ (hXr q hq).1).continuousWithinAt.mono hX0,
    fun q hq => (hasDeriv_slopeA hSM hρ (hXr q hq).1).continuousWithinAt.mono hX0,
    fun q hq => Zq_pos_iff.1 (hXr q hq).2⟩

/-- **Along a mixing stretch** (`Δ = v¹ − V^{1,A}_A(p) ≡ 0` on `[a, b]`) with beliefs in a set `X`
of regular beliefs with N4: `G = G_M`, the slack `s ≥ 0`, `ṗ = (1 − p) s`, `ṡ = sdotS(p, s)`, and
`G_crit(p) − s (1 + 1/k(p))` (`= G_M`) has right derivative `GMdot(p, s)`. -/
theorem mix_facts {X : Set ℝ} (hXr : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q) {a b x : ℝ} (ha : 0 ≤ a)
    (hΔ : ∀ y ∈ Icc a b, v1 y - V1A ρ (p y) = 0) (hpX : ∀ y ∈ Icc a b, p y ∈ X)
    (hx : x ∈ Ico a b) :
    G (p x) = GM ρ (p x) (v0 x) ∧ 0 ≤ slackM ρ (p x) (v0 x) ∧
      HasDerivWithinAt p ((1 - p x) * slackM ρ (p x) (v0 x)) (Ici x) x ∧
      HasDerivWithinAt (fun u => slackM ρ (p u) (v0 u))
        (sdotS ρ (p x) (slackM ρ (p x) (v0 x))) (Ici x) x ∧
      HasDerivWithinAt (fun u => Gc ρ (p u) - slackM ρ (p u) (v0 u) * (1 + (dsdv ρ (p u))⁻¹))
        (GMdot ρ (p x) (slackM ρ (p x) (v0 x))) (Ici x) x := by
  have hE := hP.path
  have hB := hE.belief
  have hx0 : 0 ≤ x := ha.trans hx.1
  obtain ⟨hR, hZ⟩ := hXr (p x) (hpX x (Ico_subset_Icc_self hx))
  have hN4 : VBar ρ (p x) < V1B ρ (p x) := Zq_pos_iff.1 hZ
  have hGx := G_eq_GM hSM hρ hP hx0 hR hN4 hx.2 fun y hy => hΔ y ⟨hx.1.trans hy.1, hy.2⟩
  have hv1x : v1 x = V1A ρ (p x) := by linarith [hΔ x (Ico_subset_Icc_self hx)]
  have hE1 : E1 (p x) = 1 - v1 x := by have := hE.foc1 x hx0; linarith
  have hE0 : E0 (p x) = v1 x - v0 x := by have := hE.foc0 x hx0; linarith
  have hseq := slack_eq_drift hP hx0 hv1x hGx
  set s := slackM ρ (p x) (v0 x) with hs
  have hdr : drift E0 E1 G (p x) = (1 - p x) * s := by
    simp only [drift, hseq]
  have hpd : HasDerivWithinAt p ((1 - p x) * s) (Ici x) x := by
    have := hB.deriv x (mem_Ici.2 hx0); rwa [hdr] at this
  have hsn : 0 ≤ s := by
    have h1 := hB.drift_nonneg hx0
    rw [hdr] at h1
    exact (mul_nonneg_iff_of_pos_left (by linarith [hB.lt_one x (mem_Ici.2 hx0)])).1 h1
  have hpnn : ∀ u ∈ Ici x, p u ∈ Ici 0 := fun u hu =>
    mem_Ici.2 (hB.nonneg u (mem_Ici.2 (hx0.trans hu)))
  have hba : E1B ρ (p x) - E1A ρ (p x) ≠ 0 :=
    (sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1).ne'
  have hsd : HasDerivWithinAt (fun u => slackM ρ (p u) (v0 u)) (sdotS ρ (p x) s) (Ici x) x := by
    refine slack_deriv hSM hρ hR hZ ?_ hpd ?_ hpnn
    · filter_upwards [Ico_mem_nhdsGE hx.2] with u hu
      obtain ⟨hRu, hZu⟩ := hXr (p u) (hpX u ⟨hx.1.trans hu.1, hu.2.le⟩)
      exact slackM_eq hZu.ne' (sub_pos.2 (xA_bounds hSM hρ hRu.1 hRu.2.1).1).ne'
    · have := hE.v0_deriv x hx0
      convert this using 1
      rw [hE0, hE1, hGx, hv1x]
      simp only [e0M, V1A]
      ring
  have hkx : dsdv ρ (p x) ≠ 0 := div_ne_zero hba hZ.ne'
  have h1 := (hasDeriv_Gc hSM hρ hR).comp x hpd hpnn
  have h3 := ((hasDeriv_dsdv hSM hρ hR hZ.ne').comp x hpd hpnn).inv hkx
  have h4 := hsd.mul (h3.const_add 1)
  refine ⟨hGx, hsn, hpd, hsd, (h1.sub h4).congr_deriv ?_⟩
  simp only [GMdot, Function.comp_apply, Pi.inv_apply, hs]

/-- **Monotonicity along a mixing stretch in the box** (case `G_crit′(p*_S) ≤ 0`): `G_M` is
non-increasing and the slack non-decreasing. -/
theorem GM_le_of_stretch {X : Set ℝ} {σ0 : ℝ}
    (hXr : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q ∧ ∀ S ∈ Icc 0 σ0, 0 ≤ sdotS ρ q S ∧ GMdot ρ q S ≤ 0)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hΔ : ∀ y ∈ Icc a b, v1 y - V1A ρ (p y) = 0)
    (hpX : ∀ y ∈ Icc a b, p y ∈ X) (hσ : ∀ y ∈ Ico a b, slackM ρ (p y) (v0 y) ≤ σ0) :
    GM ρ (p b) (v0 b) ≤ GM ρ (p a) (v0 a) ∧
      slackM ρ (p a) (v0 a) ≤ slackM ρ (p b) (v0 b) := by
  have hE := hP.path
  have hB := hE.belief
  have hXr' : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q := fun q hq => ⟨(hXr q hq).1, (hXr q hq).2.1⟩
  have hX := branchCont_of hSM hρ hXr'
  have hX0 : X ⊆ Ici 0 := fun q hq => mem_Ici.2 (hXr q hq).1.1
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
  have cp : ContinuousOn p (Icc a b) := hB.cont.mono hsub
  have cs : ContinuousOn (fun u => slackM ρ (p u) (v0 u)) (Icc a b) :=
    hX.cslack cp hpX (hP.v0_cont.mono hsub)
  have cG : ContinuousOn (fun u => Gc ρ (p u)) (Icc a b) := fun u hu =>
    ((hasDeriv_Gc hSM hρ (hXr _ (hpX u hu)).1).continuousWithinAt.mono hX0).comp (cp u hu) hpX
  have cd : ContinuousOn (fun u => dsdv ρ (p u)) (Icc a b) := fun u hu =>
    ((hasDeriv_dsdv hSM hρ (hXr _ (hpX u hu)).1 (hXr _ (hpX u hu)).2.1.ne').continuousWithinAt.mono
      hX0).comp (cp u hu) hpX
  have hkne : ∀ u ∈ Icc a b, dsdv ρ (p u) ≠ 0 := fun u hu => by
    obtain ⟨hR, hZ, -⟩ := hXr _ (hpX u hu)
    exact div_ne_zero (sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1).ne' hZ.ne'
  have cΨ : ContinuousOn (fun u => Gc ρ (p u) - slackM ρ (p u) (v0 u) *
      (1 + (dsdv ρ (p u))⁻¹)) (Icc a b) :=
    cG.sub (cs.mul (continuousOn_const.add (cd.inv₀ hkne)))
  have hfacts := fun x (hx : x ∈ Ico a b) => mix_facts hSM hρ hP hXr' ha hΔ hpX hx
  have hS : ∀ x ∈ Ico a b, slackM ρ (p x) (v0 x) ∈ Icc 0 σ0 := fun x hx =>
    ⟨(hfacts x hx).2.1, hσ x hx⟩
  have h1 := le_of_rderiv_le (c := 0) hab.le cΨ (fun x hx => (hfacts x hx).2.2.2.2)
    fun x hx => ((hXr _ (hpX x (Ico_subset_Icc_self hx))).2.2 _ (hS x hx)).2
  have h2 := ge_of_rderiv_ge (c := 0) hab.le cs (fun x hx => (hfacts x hx).2.2.2.1)
    fun x hx => ((hXr _ (hpX x (Ico_subset_Icc_self hx))).2.2 _ (hS x hx)).1
  have hGMeq : ∀ u ∈ Icc a b, GM ρ (p u) (v0 u) =
      Gc ρ (p u) - slackM ρ (p u) (v0 u) * (1 + (dsdv ρ (p u))⁻¹) := fun u hu => by
    obtain ⟨hR, hZ, -⟩ := hXr _ (hpX u hu)
    rw [GM_eq_cone hZ.ne' (sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1).ne', one_div]
    rfl
  refine ⟨?_, by linarith⟩
  rw [hGMeq a ⟨le_rfl, hab.le⟩, hGMeq b ⟨hab.le, le_rfl⟩]
  linarith

/-- The belief is constant along a mixing stretch where the slack is `≤ 0`. -/
theorem const_of_slack {X : Set ℝ} (hXr : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hΔ : ∀ y ∈ Icc a b, v1 y - V1A ρ (p y) = 0)
    (hpX : ∀ y ∈ Icc a b, p y ∈ X) (hs : ∀ y ∈ Ico a b, slackM ρ (p y) (v0 y) ≤ 0) :
    p b = p a := by
  have hB := hP.path.belief
  have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
  have h1 := le_of_rderiv_le (c := 0) hab (hB.cont.mono hsub)
    (fun x hx => (mix_facts hSM hρ hP hXr ha hΔ hpX hx).2.2.1) fun x hx => by
      have h0 : 0 ≤ 1 - p x := by linarith [hB.lt_one x (hsub (Ico_subset_Icc_self hx))]
      exact mul_nonpos_of_nonneg_of_nonpos h0 (hs x hx)
  have h2 := hB.monotoneOn (hsub ⟨le_rfl, hab⟩) (hsub ⟨hab, le_rfl⟩) hab
  linarith

/-- The slack is at most the drift slack `E⁰ − p E¹` along a mixing stretch. -/
theorem slack_le_drift {X : Set ℝ} (hXr : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q) {a b x : ℝ}
    (ha : 0 ≤ a) (hΔ : ∀ y ∈ Icc a b, v1 y - V1A ρ (p y) = 0) (hpX : ∀ y ∈ Icc a b, p y ∈ X)
    (hx : x ∈ Ico a b) : slackM ρ (p x) (v0 x) ≤ E0 (p x) - p x * E1 (p x) := by
  have hx0 : 0 ≤ x := ha.trans hx.1
  have hv1 : v1 x = V1A ρ (p x) := by linarith [hΔ x (Ico_subset_Icc_self hx)]
  rw [slack_eq_drift hP hx0 hv1 (mix_facts hSM hρ hP hXr ha hΔ hpX hx).1]
  linarith [hP.path.G_nonneg x hx0]

/-- **Case `G_crit′(p*_S) > 0`: no revelation with belief in `[p*_S − δ, p*_S)`** (there
`G_M = G_crit − s (1 + 1/k) < 0`). -/
theorem no_reveal_pos {δ : ℝ}
    (hbox : ∀ q ∈ Icc (pStarS ρ - δ) (pStarS ρ), RegPt ρ q ∧ 0 < Zq ρ q ∧
      (q < pStarS ρ → Gc ρ q < 0))
    {t : ℝ} (ht : 0 ≤ t) (hpt : p t ∈ Icc (pStarS ρ - δ) (pStarS ρ)) (hlt : p t < pStarS ρ)
    (hG : 0 < G (p t)) : False := by
  obtain ⟨z, hz, hzΔ⟩ := indiff_right hP ht hG
  obtain ⟨hR, hZ, hGc⟩ := hbox _ hpt
  have hGx := G_eq_GM hSM hρ hP ht hR (Zq_pos_iff.1 hZ) hz hzΔ
  have hv1 : v1 t = V1A ρ (p t) := by linarith [hzΔ t ⟨le_rfl, hz.le⟩]
  have hs : 0 ≤ slackM ρ (p t) (v0 t) := by
    rw [slack_eq_drift hP ht hv1 hGx]
    linarith [hP.path.belief.G_le ht]
  have hba := sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1
  have hk : 0 < dsdv ρ (p t) := div_pos hba hZ
  rw [GM_eq_cone hZ.ne' hba.ne'] at hGx
  have h1 : 0 ≤ slackM ρ (p t) (v0 t) * (1 + 1 / dsdv ρ (p t)) := mul_nonneg hs (by positivity)
  have h2 := hGc hlt
  have h3 : Gc ρ (p t) = e0c ρ (p t) - p t * E1A ρ (p t) := rfl
  linarith

/-- **No entry into `G_M > 0`** (case `G_crit′(p*_S) ≤ 0`). Along a stretch `[t₃, t₂]` of the box,
a path with `Δ > 0` at `t₃` cannot reveal at `t₂`: the last mixing stretch `[t₁, t₂]` starts with
`Δ = 0` after `Δ > 0`, so with `G_M ≤ 0` (`restart`), and `G_M` does not increase along it. -/
theorem no_entry {δ σ0 : ℝ}
    (hbox : ∀ q ∈ Icc (pStarS ρ - δ) (pStarS ρ), RegPt ρ q ∧ 0 < Zq ρ q ∧
      ∀ S ∈ Icc 0 σ0, 0 ≤ sdotS ρ q S ∧ GMdot ρ q S ≤ 0)
    {t₃ t₂ : ℝ} (ht₃ : 0 ≤ t₃) (h32 : t₃ < t₂)
    (hpX : ∀ x ∈ Icc t₃ t₂, p x ∈ Icc (pStarS ρ - δ) (pStarS ρ))
    (hσ : ∀ x ∈ Icc t₃ t₂, E0 (p x) - p x * E1 (p x) ≤ σ0)
    (hΔ3 : 0 < v1 t₃ - V1A ρ (p t₃)) (hG2 : 0 < G (p t₂)) : False := by
  have hE := hP.path
  have hB := hE.belief
  have hXr : ∀ q ∈ Icc (pStarS ρ - δ) (pStarS ρ), RegPt ρ q ∧ 0 < Zq ρ q := fun q hq =>
    ⟨(hbox q hq).1, (hbox q hq).2.1⟩
  have hsub : Icc t₃ t₂ ⊆ Ici 0 := fun x hx => mem_Ici.2 (ht₃.trans hx.1)
  set Δ : ℝ → ℝ := fun x => v1 x - V1A ρ (p x) with hΔdef
  have cΔ : ContinuousOn Δ (Icc t₃ t₂) :=
    (hE.v1_cont.mono hsub).sub ((branchCont_of hSM hρ hXr).cVA (hB.cont.mono hsub) hpX)
  have hΔnn : ∀ x, 0 ≤ x → 0 ≤ Δ x := fun x hx => by
    have := hE.option x hx; simp only [hΔdef]; linarith
  have hΔ2 : Δ t₂ = 0 := by
    have := hE.indiff t₂ (ht₃.trans h32.le) hG2; simp only [hΔdef]; linarith
  -- `t₁`: the last date in `[t₃, t₂]` with `Δ > 0` before it
  set A := {x | x ∈ Icc t₃ t₂ ∧ 0 < Δ x} with hAdef
  have hAne : A.Nonempty := ⟨t₃, ⟨le_rfl, h32.le⟩, hΔ3⟩
  have hAbdd : BddAbove A := ⟨t₂, fun x hx => hx.1.2⟩
  set t₁ := sSup A with ht₁def
  have h31 : t₃ ≤ t₁ := le_csSup hAbdd ⟨⟨le_rfl, h32.le⟩, hΔ3⟩
  have h12 : t₁ ≤ t₂ := csSup_le hAne fun x hx => hx.1.2
  have hΔafter : ∀ x ∈ Ioc t₁ t₂, Δ x = 0 := fun x hx => by
    have hnot : x ∉ A := fun hxA => absurd (le_csSup hAbdd hxA) (not_le.2 hx.1)
    have h0 := hΔnn x (ht₃.trans (h31.trans hx.1.le))
    by_contra hne
    exact hnot ⟨⟨h31.trans hx.1.le, hx.2⟩, lt_of_le_of_ne h0 (Ne.symm hne)⟩
  have hΔ1 : Δ t₁ = 0 := by
    rcases h12.lt_or_eq with hlt | heq
    · exact MixedPhase.eq_of_right_lim hlt
        ((cΔ t₁ ⟨h31, h12⟩).mono (Icc_subset_Icc h31 le_rfl)) hΔafter
    · rw [heq]; exact hΔ2
  have h31' : t₃ < t₁ := lt_of_le_of_ne h31 fun h => by
    rw [← h] at hΔ1; simp only [hΔdef] at hΔ1 hΔ3; linarith
  -- `Δ > 0` arbitrarily close to `t₁` from the left: `Q(t₁) ≤ 0` (`restart`)
  have hQ : Qd ρ (p t₁) (v0 t₁) (v1 t₁) ≤ 0 := by
    by_contra hQ
    push Not at hQ
    obtain ⟨ε, hε, -, hεΔ⟩ := restart hSM hρ hP ht₃ h31'
      (fun x hx => (hbox _ (hpX x ⟨hx.1, hx.2.trans h12⟩)).1) hΔ1 hQ
    obtain ⟨x, hxA, hx⟩ := exists_lt_of_lt_csSup hAne (show t₁ - ε < t₁ by linarith)
    have hxle : x ≤ t₁ := le_csSup hAbdd hxA
    have h1 := hεΔ x ⟨hx.le, hxle⟩
    have h2 := hxA.2
    simp only [hΔdef] at h2
    linarith
  -- so `G_M(t₁) ≤ 0`
  obtain ⟨-, hZ1, -⟩ := hbox _ (hpX t₁ ⟨h31, h12⟩)
  have hv11 : v1 t₁ = V1A ρ (p t₁) := by simp only [hΔdef] at hΔ1; linarith
  have hGM1 : GM ρ (p t₁) (v0 t₁) ≤ 0 := by
    have hN4 : VBar ρ (p t₁) < V1B ρ (p t₁) := Zq_pos_iff.1 hZ1
    have hQe : Qd ρ (p t₁) (v0 t₁) (v1 t₁) =
        GM ρ (p t₁) (v0 t₁) * (V1B ρ (p t₁) - VBar ρ (p t₁)) := by
      simp only [Qd]; rw [hv11]; exact Q_at_indiff hN4
    rw [hQe] at hQ
    by_contra h
    push Not at h
    have := mul_pos h (sub_pos.2 hN4)
    linarith
  -- indifference on `[t₁, z]`, `z > t₂`
  obtain ⟨z, hz, hzΔ⟩ := indiff_right hP (ht₃.trans h32.le) hG2
  have hΔ1z : ∀ x ∈ Icc t₁ z, v1 x - V1A ρ (p x) = 0 := fun x hx => by
    rcases le_or_gt x t₂ with h | h
    · rcases hx.1.lt_or_eq with h' | h'
      · exact hΔafter x ⟨h', h⟩
      · rw [← h']; exact hΔ1
    · exact hzΔ x ⟨h.le, hx.2⟩
  obtain ⟨hR2, hZ2, -⟩ := hbox _ (hpX t₂ ⟨h32.le, le_rfl⟩)
  have hGM2 : G (p t₂) = GM ρ (p t₂) (v0 t₂) :=
    G_eq_GM hSM hρ hP (ht₃.trans h32.le) hR2 (Zq_pos_iff.1 hZ2) hz hzΔ
  rcases h12.lt_or_eq with hlt | heq
  · have hpX' : ∀ y ∈ Icc t₁ t₂, p y ∈ Icc (pStarS ρ - δ) (pStarS ρ) := fun y hy =>
      hpX y ⟨h31.trans hy.1, hy.2⟩
    have hΔ' : ∀ y ∈ Icc t₁ t₂, v1 y - V1A ρ (p y) = 0 := fun y hy =>
      hΔ1z y ⟨hy.1, hy.2.trans hz.le⟩
    have hσ' : ∀ y ∈ Ico t₁ t₂, slackM ρ (p y) (v0 y) ≤ σ0 := fun y hy =>
      (slack_le_drift hSM hρ hP hXr (ht₃.trans h31) hΔ' hpX' hy).trans
        (hσ y ⟨h31.trans hy.1, hy.2.le⟩)
    have := (GM_le_of_stretch hSM hρ hP hbox (ht₃.trans h31) hlt hΔ' hpX' hσ').1
    linarith
  · rw [heq] at hGM1
    linarith

end Path

/-! ## No randomizing path at `δ = 0` -/

section Main

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
  (hP : IsEqPath ρ p E0 E1 G v0 v1)
include hSM hρ hP

/-- **Stop case** (Proposition 12 (i) `prop:charmix` at `δ = 0`). Under the facts at `p*_S`, no
equilibrium path randomizes and stops revealing: the junction is `p*_S`, and just before it the path
can neither enter `G_M > 0` from `Δ > 0` (`no_entry`) nor mix all the time (then `s ≤ s(T) = 0`, so
the belief is already `p*_S`, where the hazard is `0`). -/
theorem no_rand_x0_stop (hδ : D ρ (pStarS ρ) = 0)
    (hzero : ∀ q ∈ Icc 0 (pStarS ρ), D ρ q = 0 → q = pStarS ρ)
    (hN4 : 0 < Zq ρ (pStarS ρ)) (htr : 0 < trJ ρ (pStarS ρ)) (hPhiD : 0 < PhiD ρ (pStarS ρ))
    (hrand : Randomizes p G) (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  set P := pStarS ρ with hPdef
  have hE := hP.path
  have hB := hE.belief
  obtain ⟨hT, hzeroT, hnear, hv1T, hDT, hpT0, hpTS⟩ := junction hSM hρ hP hrand hstop
  set T := revEnd fun t => G (p t) with hTdef
  have hpT : p T = P := hzero _ ⟨hpT0.le, hpTS⟩ hDT
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hle : ∀ t, 0 ≤ t → p t ≤ P := fun t ht => hP.le_pStarS hρ hT.le hzeroT ht
  have hafter : ∀ t, T ≤ t → p t = P := fun t ht =>
    le_antisymm (hle t (hT.le.trans ht)) (hpT ▸ hmono T t hT.le ht)
  have hGP : G P = 0 := by have := hzeroT T le_rfl; rwa [hpT] at this
  have hrev : ∀ t, 0 ≤ t → 0 < G (p t) → p t < P := fun t ht hG =>
    lt_of_le_of_ne (hle t ht) fun h => by rw [h, hGP] at hG; exact lt_irrefl _ hG
  have hfoc1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by
    have := hE.foc1 t ht; linarith
  have hfoc0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by
    have := hE.foc0 t ht; linarith
  set f : ℝ → ℝ := fun t => (v1 t - v0 t) - p t * (1 - v1 t) with hfdef
  have hfE : ∀ t, 0 ≤ t → f t = E0 (p t) - p t * E1 (p t) := fun t ht => by
    simp only [hfdef, hfoc0 t ht, hfoc1 t ht]
  -- `E⁰ − p E¹ = 0` at `T`: the belief is constant from `T` on, and `G(P) = 0`
  have hfT : f T = 0 := by
    have h0 : HasDerivWithinAt p 0 (Ici T) T :=
      (hasDerivWithinAt_const T _ P).congr (fun y hy => hafter y hy) hpT
    have heq := (uniqueDiffWithinAt_Ici T).eq_deriv _ (hB.deriv T (mem_Ici.2 hT.le)) h0
    simp only [drift] at heq
    rw [hpT, hGP] at heq
    rw [hfE T hT.le, hpT]
    rcases mul_eq_zero.1 heq with h | h
    · linarith [pStarS_lt_one hρ]
    · linarith
  have cp : ContinuousAt p T := hB.cont.continuousAt (Ici_mem_nhds hT)
  have cf : ContinuousAt f T :=
    ((hE.v1_cont.sub hP.v0_cont).sub (hB.cont.mul (continuousOn_const.sub hE.v1_cont))).continuousAt
      (Ici_mem_nhds hT)
  -- a window `[t₀, T]` near `T`
  have hwin : ∀ δ σ0 : ℝ, 0 < δ → 0 < σ0 → ∃ t0, 0 ≤ t0 ∧ t0 < T ∧ ∀ t ∈ Icc t0 T,
      p t ∈ Icc (P - δ) P ∧ E0 (p t) - p t * E1 (p t) ≤ σ0 := by
    intro δ σ0 hδ0 hσ0
    obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1
      ((cp.eventually (lt_mem_nhds (show P - δ < p T by linarith))).and
        (cf.eventually (gt_mem_nhds (show f T < σ0 by linarith))))
    refine ⟨max (T - η / 2) 0, le_max_right _ _, max_lt (by linarith) hT, fun t ht => ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht.1
    have hd : dist t T < η := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.2])]
      have := le_max_left (T - η / 2) 0
      linarith [ht.1]
    obtain ⟨h1, h2⟩ := hηb hd
    exact ⟨⟨h1.le, hle t ht0⟩, by rw [← hfE t ht0]; exact h2.le⟩
  by_cases hg : GcD ρ P ≤ 0
  · obtain ⟨δ, hδpos, σ0, hσ0, hbox⟩ := box_nonpos hSM hρ hδ hN4 htr hPhiD hg
    have hXr : ∀ q ∈ Icc (P - δ) P, RegPt ρ q ∧ 0 < Zq ρ q := fun q hq =>
      ⟨(hbox q hq).1, (hbox q hq).2.1⟩
    obtain ⟨t0, ht0, ht0T, hw⟩ := hwin δ σ0 hδpos hσ0
    by_cases h3 : ∃ t₃ ∈ Ico t0 T, 0 < v1 t₃ - V1A ρ (p t₃)
    · -- `Δ > 0` at some `t₃ ∈ [t₀, T)`, revelation at `t₂ ∈ (t₃, T)`
      obtain ⟨t₃, ht₃, hΔ3⟩ := h3
      obtain ⟨t₂, h2a, h2b, hG2⟩ := hnear (T - t₃) (by linarith [ht₃.2]) (by linarith [ht₃.1])
      exact no_entry hSM hρ hP hbox (ht0.trans ht₃.1) (by linarith)
        (fun x hx => (hw x ⟨ht₃.1.trans hx.1, hx.2.trans h2b.le⟩).1)
        (fun x hx => (hw x ⟨ht₃.1.trans hx.1, hx.2.trans h2b.le⟩).2) hΔ3 hG2
    · -- the path mixes on all of `[t₀, T]`
      push Not at h3
      have hΔ0 : ∀ x ∈ Icc t0 T, v1 x - V1A ρ (p x) = 0 := fun x hx => by
        rcases hx.2.lt_or_eq with h | h
        · exact le_antisymm (h3 x ⟨hx.1, h⟩) (by linarith [hE.option x (ht0.trans hx.1)])
        · rw [h, hv1T]; ring
      have hpX : ∀ x ∈ Icc t0 T, p x ∈ Icc (P - δ) P := fun x hx => (hw x hx).1
      -- `s(T) = 0`
      have hsT : slackM ρ (p T) (v0 T) = 0 := by
        have hVA : V1A ρ P = V1S ρ P := by simp only [D] at hδ; linarith
        have hΔT : ∀ x ∈ Icc T (T + 1), v1 x - V1A ρ (p x) = 0 := fun x hx => by
          rw [hP.v1_eq hSM hρ hT.le hzeroT hx.1, hafter x hx.1, hVA]; ring
        obtain ⟨hRP, -⟩ := regPt_pS hSM hρ
        have hGT := G_eq_GM hSM hρ hP hT.le (by rw [hpT]; exact hRP)
          (by rw [hpT]; exact Zq_pos_iff.1 hN4) (lt_add_one T) hΔT
        rw [slack_eq_drift hP hT.le (by linarith [hΔ0 T ⟨ht0T.le, le_rfl⟩]) hGT]
        linarith [hfE T hT.le, hfT, hzeroT T le_rfl]
      -- `s` is non-decreasing up to `s(T) = 0`, so `s ≤ 0` and the belief is constant
      have hs0 : ∀ y ∈ Ico t0 T, slackM ρ (p y) (v0 y) ≤ 0 := fun y hy => by
        have hΔy : ∀ x ∈ Icc y T, v1 x - V1A ρ (p x) = 0 := fun x hx =>
          hΔ0 x ⟨hy.1.trans hx.1, hx.2⟩
        have hpy : ∀ x ∈ Icc y T, p x ∈ Icc (P - δ) P := fun x hx => hpX x ⟨hy.1.trans hx.1, hx.2⟩
        have hσy : ∀ x ∈ Ico y T, slackM ρ (p x) (v0 x) ≤ σ0 := fun x hx =>
          (slack_le_drift hSM hρ hP hXr (ht0.trans hy.1) hΔy hpy hx).trans
            (hw x ⟨hy.1.trans hx.1, hx.2.le⟩).2
        have := (GM_le_of_stretch hSM hρ hP hbox (ht0.trans hy.1) hy.2 hΔy hpy hσy).2
        rwa [hsT] at this
      have hpc := const_of_slack hSM hρ hP hXr ht0 ht0T.le hΔ0 hpX hs0
      obtain ⟨u, hu1, hu2, hGu⟩ := hnear (T - t0) (by linarith) (by linarith)
      have hpu : p u = P := le_antisymm (hle u (by linarith))
        (by rw [← hpT, hpc]; exact hmono t0 u ht0 (by linarith))
      rw [hpu, hGP] at hGu
      exact lt_irrefl _ hGu
  · push Not at hg
    obtain ⟨δ, hδpos, hbox⟩ := box_pos hSM hρ hδ hN4 hg
    obtain ⟨t0, ht0, ht0T, hw⟩ := hwin δ 1 hδpos one_pos
    obtain ⟨u, hu1, hu2, hGu⟩ := hnear (T - t0) (by linarith) (by linarith)
    have hu0 : 0 ≤ u := by linarith
    exact no_reveal_pos hSM hρ hP hbox hu0 (hw u ⟨by linarith, hu2.le⟩).1 (hrev u hu0 hGu) hGu

/-- **Never-stop case** (Lemma F.3 (i) `nlem:mixing` at `δ = 0`). Under the facts at `p*_S`, an
equilibrium path stops revealing, given the residual `hsteady` for limits with positive hazard
(discharged by the source certificate, as for `stops_of_noSteady`). A path that keeps revealing
converges to the symmetric critical point (`stops_of_noSteady_sym`); near it the path can neither
enter `G_M > 0` from `Δ > 0` (`no_entry`) nor mix all the time (then `s` is non-decreasing with
limit `0`). -/
theorem stops_x0 (hδ : D ρ (pStarS ρ) = 0) (hN4 : 0 < Zq ρ (pStarS ρ))
    (htr : 0 < trJ ρ (pStarS ρ)) (hPhiD : 0 < PhiD ρ (pStarS ρ))
    (hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False) :
    ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
  refine stops_of_noSteady_sym hSM hρ hP hsteady fun hpP hG0 hf0 hlate => ?_
  set P := pStarS ρ with hPdef
  have hE := hP.path
  have hB := hE.belief
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hle : ∀ t, 0 ≤ t → p t ≤ P := fun t ht =>
    ge_of_tendsto hpP (eventually_atTop.2 ⟨t, fun u hu => hmono t u ht hu⟩)
  -- a date with positive hazard has belief `< P` (at `P` the hazard is its limit `0`)
  have hrev : ∀ t, 0 ≤ t → 0 < G (p t) → p t < P := by
    intro t ht hG
    refine lt_of_le_of_ne (hle t ht) fun h => ?_
    have hc : ∀ u, t ≤ u → p u = P := fun u hu =>
      le_antisymm (hle u (ht.trans hu)) (h ▸ hmono t u ht hu)
    have hlim : Tendsto (fun u => G (p u)) atTop (𝓝 (G P)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t, fun u hu => by
        change G P = G (p u); rw [hc u hu]⟩)
    have := tendsto_nhds_unique hlim hG0
    rw [h, this] at hG
    exact lt_irrefl _ hG
  have hwin : ∀ δ σ0 : ℝ, 0 < δ → 0 < σ0 → ∃ t0, 0 ≤ t0 ∧ ∀ t, t0 ≤ t →
      p t ∈ Icc (P - δ) P ∧ E0 (p t) - p t * E1 (p t) ≤ σ0 := by
    intro δ σ0 hδ0 hσ0
    obtain ⟨t0, ht0⟩ := eventually_atTop.1 (((hpP.eventually (lt_mem_nhds
      (show P - δ < P by linarith))).and (hf0.eventually (gt_mem_nhds hσ0))).and
      (eventually_ge_atTop 0))
    refine ⟨max t0 0, le_max_right _ _, fun t ht => ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht0 t ((le_max_left _ _).trans ht)
    exact ⟨⟨h1.le, hle t h3⟩, h2.le⟩
  by_cases hg : GcD ρ P ≤ 0
  · obtain ⟨δ, hδpos, σ0, hσ0, hbox⟩ := box_nonpos hSM hρ hδ hN4 htr hPhiD hg
    have hXr : ∀ q ∈ Icc (P - δ) P, RegPt ρ q ∧ 0 < Zq ρ q := fun q hq =>
      ⟨(hbox q hq).1, (hbox q hq).2.1⟩
    obtain ⟨t0, ht0, hw⟩ := hwin δ σ0 hδpos hσ0
    by_cases h3 : ∃ t₃, t0 ≤ t₃ ∧ 0 < v1 t₃ - V1A ρ (p t₃)
    · obtain ⟨t₃, ht₃, hΔ3⟩ := h3
      obtain ⟨t₂, ht₂, hG2⟩ := hlate (t₃ + 1) (by linarith)
      exact no_entry hSM hρ hP hbox (ht0.trans ht₃) (by linarith)
        (fun x hx => (hw x (ht₃.trans hx.1)).1) (fun x hx => (hw x (ht₃.trans hx.1)).2) hΔ3 hG2
    · -- the path mixes on all of `[t₀, ∞)`
      push Not at h3
      have hΔ0 : ∀ x, t0 ≤ x → v1 x - V1A ρ (p x) = 0 := fun x hx =>
        le_antisymm (h3 x hx) (by linarith [hE.option x (ht0.trans hx)])
      have hs0 : ∀ y, t0 ≤ y → slackM ρ (p y) (v0 y) ≤ 0 := by
        intro y hy
        refine ge_of_tendsto hf0 (eventually_atTop.2 ⟨y + 1, fun u hu => ?_⟩)
        have hΔy : ∀ x ∈ Icc y u, v1 x - V1A ρ (p x) = 0 := fun x hx => hΔ0 x (hy.trans hx.1)
        have hpy : ∀ x ∈ Icc y u, p x ∈ Icc (P - δ) P := fun x hx => (hw x (hy.trans hx.1)).1
        have hσy : ∀ x ∈ Ico y u, slackM ρ (p x) (v0 x) ≤ σ0 := fun x hx =>
          (slack_le_drift hSM hρ hP hXr (ht0.trans hy) hΔy hpy hx).trans (hw x (hy.trans hx.1)).2
        have h1 := (GM_le_of_stretch hSM hρ hP hbox (ht0.trans hy) (by linarith) hΔy hpy hσy).2
        have hΔu : ∀ x ∈ Icc u (u + 1), v1 x - V1A ρ (p x) = 0 := fun x hx =>
          hΔ0 x (by linarith [hx.1])
        have hpu : ∀ x ∈ Icc u (u + 1), p x ∈ Icc (P - δ) P := fun x hx =>
          (hw x (by linarith [hx.1])).1
        have h2 := slack_le_drift hSM hρ hP hXr (by linarith) hΔu hpu ⟨le_rfl, lt_add_one u⟩
        linarith
      have hc : ∀ u, t0 ≤ u → p u = p t0 := fun u hu =>
        const_of_slack hSM hρ hP hXr ht0 hu (fun x hx => hΔ0 x hx.1)
          (fun x hx => (hw x hx.1).1) fun x hx => hs0 x hx.1
      have hlim : Tendsto p atTop (𝓝 (p t0)) :=
        tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t0, fun u hu => (hc u hu).symm⟩)
      have hpt0 : p t0 = P := tendsto_nhds_unique hlim hpP
      obtain ⟨t, ht, hGt⟩ := hlate t0 ht0
      have := hrev t (ht0.trans ht) hGt
      rw [hc t ht, hpt0] at this
      exact lt_irrefl _ this
  · push Not at hg
    obtain ⟨δ, hδpos, hbox⟩ := box_pos hSM hρ hδ hN4 hg
    obtain ⟨t0, ht0, hw⟩ := hwin δ 1 hδpos one_pos
    obtain ⟨t, ht, hGt⟩ := hlate t0 ht0
    exact no_reveal_pos hSM hρ hP hbox (ht0.trans ht) (hw t ht).1 (hrev t (ht0.trans ht) hGt) hGt

/-- **N7(b) at `δ = D(p*_S) = 0`: no equilibrium path randomizes**, given four facts at `p*_S`
(the zeros of `D` on `[0, p*_S]` are `p*_S` only; N4, `trJ > 0`, `Φ′ > 0` at `p*_S`) and the
residual `hsteady` of Lemma F.3 (i) `nlem:mixing` for limits with positive hazard. -/
theorem no_rand_x0 (hδ : D ρ (pStarS ρ) = 0)
    (hzero : ∀ q ∈ Icc 0 (pStarS ρ), D ρ q = 0 → q = pStarS ρ)
    (hN4 : 0 < Zq ρ (pStarS ρ)) (htr : 0 < trJ ρ (pStarS ρ)) (hPhiD : 0 < PhiD ρ (pStarS ρ))
    (hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False)
    (hrand : Randomizes p G) : False :=
  no_rand_x0_stop hSM hρ hP hδ hzero hN4 htr hPhiD hrand
    (stops_x0 hSM hρ hP hδ hN4 htr hPhiD hsteady)

end Main

/-! ## The facts at `p*_S` from the ρ_x certificate -/

/-- `H(p, 0) = trJ(p)`: the cone/ρ_x certificates' `H` at zero slack is the trace of the
Jacobian. -/
theorem Hc_zero (ρ q : ℝ) : Hc ρ q 0 = trJ ρ q := by
  simp only [Hc, trJ, zero_div, mul_zero, sub_zero, zero_sub]
  ring

/-- **N7(b) at `δ = 0` from the ρ_x certificate.** `RhoXData` supplies the facts at `p*_S` used by
`no_rand_x0`: the zeros of `D` on `[0, p*_S]` lie in `(u, p*_S]` and `D′ ≤ d_h < 0` on
`[u, p*_S)`, so `p*_S` is the only one; N4 at `p*_S`; `trJ(p*_S) = H(p*_S, 0) > ℓ (1 − p*_S) > 0`
(`H_bd`, `left2`); `Φ′(p*_S) ≥ f_l > 0` (`f_bd`). No numerical input beyond `RhoXCert`. -/
theorem RhoXData.no_rand_x0 {ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh
    σl σh Ql Qh : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement)
    (hρ : 0 < ρ)
    (hd : RhoXData ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh)
    (hδ : D ρ (pStarS ρ) = 0) (hP : IsEqPath ρ p E0 E1 G v0 v1)
    (hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False)
    (hrand : Randomizes p G) : False := by
  set pS := pStarS ρ with hpSdef
  have hu0 := hd.u0_pos
  obtain ⟨cD, dD⟩ := D_regular hSM hρ hu0
  have hDdec : ∀ a b, u0 ≤ a → a ≤ b → b ≤ pS → D ρ b ≤ D ρ a := by
    intro a b ha hab hb
    have := le_of_rderiv_le (c := 0) hab (cD.mono (Icc_subset_Icc ha hb))
      (fun x hx => dD x ⟨ha.trans hx.1, hx.2.trans_le hb⟩)
      fun x hx => (hd.D_neg_deriv x ⟨ha.trans hx.1, hx.2.trans_le hb⟩).le
    linarith
  have hzero : ∀ q ∈ Icc 0 pS, D ρ q = 0 → q = pS := by
    intro q hq hD
    by_contra hne
    have hqS : q < pS := lt_of_le_of_ne hq.2 hne
    rcases le_or_gt q u0 with h1 | h1
    · exact hd.D_ne q ⟨hq.1, h1⟩ hD
    rcases le_or_gt q u with h2 | h2
    · have := hDdec q u h1.le h2 hd.u_lt.le
      linarith [hd.D_u_pos]
    · have h3 := le_of_rderiv_le (c := dh) hqS.le (cD.mono (Icc_subset_Icc h1.le le_rfl))
        (fun x hx => dD x ⟨h1.le.trans hx.1, hx.2⟩)
        fun x hx => (hd.dD_bd x ⟨h2.le.trans hx.1, hx.2⟩).2
      have h4 : dh * (pS - q) < 0 := mul_neg_of_neg_of_pos hd.dh_neg (by linarith)
      linarith
  have hpSK : pS ∈ Icc pK pS := ⟨hd.pK_le.trans hd.u_lt.le, le_rfl⟩
  have hPhiD : 0 < PhiD ρ pS := hd.fl_pos.trans_le (hd.f_bd pS hpSK).1
  have htr : 0 < trJ ρ pS := by
    have hdl : dl < 0 := ((hd.dD_bd u ⟨le_rfl, hd.u_lt⟩).1.trans
      (hd.dD_bd u ⟨le_rfl, hd.u_lt⟩).2).trans_lt hd.dh_neg
    have hS0 : (0 : ℝ) ∈ Icc 0 ((pS - u) * (-dl) * h) :=
      ⟨le_rfl, mul_nonneg (mul_nonneg (by linarith [hd.u_lt]) (by linarith)) hd.h_pos.le⟩
    have hl2 := hd.left2 pS hpSK _ (hd.H_bd pS hpSK 0 hS0)
    rw [Hc_zero] at hl2
    have : 0 < ℓ * (1 - pS) := mul_pos hd.ℓ_pos (by linarith [pStarS_lt_one hρ])
    linarith
  exact RevealingRR.N7b.no_rand_x0 hSM hρ hP hδ hzero (hd.N4 pS hpSK) htr hPhiD hsteady hrand

end

end RevealingRR.N7b
