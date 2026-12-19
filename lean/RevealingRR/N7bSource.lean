import RevealingRR.N7bStrip

/-!
# N7(b), analytic part III: no equilibrium path converges to a source of the mixing system

The residual of Lemma F.3 `nlem:mixing` (i) above `ρ_I` (`N7bJunction.stops_of_noSteady`, hypothesis
`hsteady`): an equilibrium path that keeps revealing converges to a critical point `(P, v⁰_s(P))`
of the planar mixing system, with `Φ(P) = 0`, hazard `g = G_crit(P) > 0`, slack `→ 0`. This file
excludes it when that critical point is a **source**: `trJ > 0`, `detJ > 0` (`SourceCert`).

**The Jacobian.** In the coordinates `(p, s)` (belief, slack; `s = dsdv · (v⁰ − v⁰_s(p))`), the
planar mixing system is `ṗ = (1 − p) s`, `ṡ = sdotS(p, s)`, and `sdotS` is a quadratic in `s`
(`sdotS_expand`): `sdotS(p, s) = −dsdv(p) Φ(p) + trJ(p) s + sdotC(p) s²`. At a critical point
(`s = 0`, `Φ(P) = 0`) the Jacobian is `[[0, 1 − P], [−dsdv(P) Φ'(P), trJ(P)]]`, so its trace is
`trJ(P)` and its determinant `detJ(P) = (1 − P) dsdv(P) Φ'(P)` (both invariant under the change of
coordinates `(p, v⁰) ↦ (p, s)`, which fixes the critical point).

**The argument** (`no_steady`; elementary, no Lyapunov matrix needed, because the path approaches
from the quadrant `p ≤ P`, `s ≥ 0`). `detJ > 0` gives `Φ'(P) > 0`, so `Φ < 0` just left of `P`;
`trJ > 0` and continuity give `sdotS(p, s) ≥ 0` for `p ∈ [P − δ, P]`, `s ∈ [0, σ₀]`. Eventually
the path mixes (`g > 0`) in that box, so `s` is non-decreasing; since `s → 0` and `s ≥ 0`,
`s ≡ 0`, and `p ≡ P` from some date on. Let `t*` be the first such date (`t* > 0` as `p₀ = 0`). At
`t*` the hazard cannot restart from `0` (`G_M = g > 0`, `restart`), so the path mixes just before
`t*`, inside the box, where again `s` is non-decreasing up to `s(t*) = 0`: `s ≡ 0` and `p ≡ P`
before `t*`, a contradiction.

The regularity used (branch derivatives on both sides of `p*_{BA}`, `RegPt`) is `branch_reg`.
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-! ## The Jacobian at a critical point -/

/-- **Trace of the Jacobian** of the planar mixing system at a critical point `(p, s = 0)`:
`∂ṡ/∂s(p, 0) = 2e⁰_c + ρ + (1 + dsdv)(1 − b − c − v⁰_s) − (1 − p) dsdv · (v⁰_s)′`. -/
def trJ (ρ q : ℝ) : ℝ :=
  2 * e0c ρ q + ρ + (1 + dsdv ρ q) * ((1 - E1B ρ q - E0B ρ q) - v0s ρ q) -
    (1 - q) * dsdv ρ q * v0sD ρ q

/-- The `s²` coefficient of `sdotS`. -/
def sdotC (ρ q : ℝ) : ℝ := (1 - q) * dsdvD ρ q / dsdv ρ q - (3 + 2 * dsdv ρ q) / (2 * dsdv ρ q)

/-- `Φ′` along the branch: `Φ = E²/2 + (E − p a)(1 − b − c) − (ρ + E)(1 − a − E)` with
`E = e⁰_crit`, so `Φ′ = E E′ + (E′ − a − p a′)(1 − b − c) − (E − p a)(b′ + c′)
− E′(1 − a − E) + (ρ + E)(a′ + E′)`. -/
def PhiD (ρ q : ℝ) : ℝ :=
  e0c ρ q * e0cD ρ q + (e0cD ρ q - E1A ρ q - q * slopeA ρ q) * (1 - E1B ρ q - E0B ρ q) -
    (e0c ρ q - q * E1A ρ q) * (slopeB ρ q + slope0B ρ q) - e0cD ρ q * (1 - E1A ρ q - e0c ρ q) +
    (ρ + e0c ρ q) * (slopeA ρ q + e0cD ρ q)

/-- **Determinant of the Jacobian** at a critical point: `(1 − p) dsdv(p) Φ′(p)`. -/
def detJ (ρ q : ℝ) : ℝ := (1 - q) * dsdv ρ q * PhiD ρ q

/-- **The critical point at `P` is a source**: N4 at `P` (`V̄ < V^{1,B}_A`, so `dsdv > 0`),
`trJ(P) > 0`, `detJ(P) > 0`, with the slopes `F/F^p` of Lean's branch (`no_steady` uses it at
regular `P ≠ p*_{BA}`). -/
def SourceCert (ρ P : ℝ) : Prop :=
  VBar ρ P < V1B ρ P ∧ 0 < trJ ρ P ∧ 0 < detJ ρ P

/-! ### The same quantities with given branch slopes `a′, b′, c′` (`G` = generic slopes) -/

def ZqG (ρ q a1 : ℝ) : ℝ := (1 - q) * a1 - (E1B ρ q - E1A ρ q)
def dsdvG (ρ q a1 : ℝ) : ℝ := (E1B ρ q - E1A ρ q) / ZqG ρ q a1
def e0cNDG (ρ q a1 b1 : ℝ) : ℝ :=
  E1A ρ q * a1 + ρ * a1 - (E1A ρ q * (1 - E1B ρ q) + q * a1 * (1 - E1B ρ q) - q * E1A ρ q * b1)
def e0cDG (ρ q a1 b1 : ℝ) : ℝ :=
  (e0cNDG ρ q a1 b1 * (E1B ρ q - E1A ρ q) - e0cN ρ q * (b1 - a1)) / (E1B ρ q - E1A ρ q) ^ 2
def v0sDG (ρ q a1 b1 : ℝ) : ℝ := -a1 - e0cDG ρ q a1 b1
def trJG (ρ q a1 b1 : ℝ) : ℝ :=
  2 * e0c ρ q + ρ + (1 + dsdvG ρ q a1) * ((1 - E1B ρ q - E0B ρ q) - v0s ρ q) -
    (1 - q) * dsdvG ρ q a1 * v0sDG ρ q a1 b1
def PhiDG (ρ q a1 b1 c1 : ℝ) : ℝ :=
  e0c ρ q * e0cDG ρ q a1 b1 + (e0cDG ρ q a1 b1 - E1A ρ q - q * a1) * (1 - E1B ρ q - E0B ρ q) -
    (e0c ρ q - q * E1A ρ q) * (b1 + c1) - e0cDG ρ q a1 b1 * (1 - E1A ρ q - e0c ρ q) +
    (ρ + e0c ρ q) * (a1 + e0cDG ρ q a1 b1)
def detJG (ρ q a1 b1 c1 : ℝ) : ℝ := (1 - q) * dsdvG ρ q a1 * PhiDG ρ q a1 b1 c1

/-- **The source condition with given slopes**: `Z > 0`, `trJ > 0`, `detJ > 0`. -/
def SourceCertG (ρ q a1 b1 c1 : ℝ) : Prop :=
  0 < ZqG ρ q a1 ∧ 0 < trJG ρ q a1 b1 ∧ 0 < detJG ρ q a1 b1 c1

/-- **The true slopes of the asymmetric branch at `q`**: `F/F^p` at `q ≠ p*_{BA}`; at the critical
belief `p*_{BA}` (where Lean's `F/F^p` is `0/0`), the ratios `μᵢ/μ_p` of a stable eigenvector of
the Jacobian `J_A` (the branch is tangent to it). -/
def TrueSlopes (ρ q a1 b1 c1 : ℝ) : Prop :=
  (q ≠ pStarA ρ ∧ a1 = slopeA ρ q ∧ b1 = slopeB ρ q ∧ c1 = slope0B ρ q) ∨
    (q = pStarA ρ ∧ ∃ (μ : Fin 4 → ℝ) (l : ℝ), l < 0 ∧ μ 3 ≠ 0 ∧
      (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
        l • μ ∧ a1 = μ 0 / μ 3 ∧ b1 = μ 1 / μ 3 ∧ c1 = μ 2 / μ 3)

theorem sourceCert_of_G {ρ P : ℝ} (h : SourceCertG ρ P (slopeA ρ P) (slopeB ρ P) (slope0B ρ P)) :
    SourceCert ρ P :=
  ⟨Zq_pos_iff.1 h.1, h.2.1, h.2.2⟩

/-- `Φ` in terms of `e⁰_crit` (`NumericalReductions.e0crit = e0c`, `G_crit = e0c − p a`). -/
theorem PhiA_eq {ρ q : ℝ} (hba : E1B ρ q - E1A ρ q ≠ 0) :
    PhiA ρ q = e0c ρ q ^ 2 / 2 + (e0c ρ q - q * E1A ρ q) * (1 - E1B ρ q - E0B ρ q) -
      (ρ + e0c ρ q) * v0s ρ q := by
  have he : NumericalReductions.e0crit ρ (E1A ρ q) (E1B ρ q) q = e0c ρ q := by
    unfold NumericalReductions.e0crit e0c e0cN Asymmetric.F1A
    field_simp
    ring
  have hG : NumericalReductions.Gcrit ρ (E1A ρ q) (E1B ρ q) q = e0c ρ q - q * E1A ρ q := by
    rw [← he]; unfold NumericalReductions.Gcrit NumericalReductions.e0crit; ring
  unfold PhiA NumericalReductions.PhiN5
  rw [he, hG]
  simp only [v0s]
  ring

/-- **`sdotS` is quadratic in the slack**: `sdotS(p, S) = −dsdv Φ + trJ S + sdotC S²`. -/
theorem sdotS_expand {ρ q S : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    sdotS ρ q S = -(dsdv ρ q * PhiA ρ q) + trJ ρ q * S + sdotC ρ q * S ^ 2 := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  have hv : v0s ρ q = 1 - E1A ρ q - e0c ρ q := by simp only [v0s]
  rw [PhiA_eq hba]
  unfold sdotS v0dotS trJ sdotC
  rw [hv]
  field_simp
  ring

/-- If `f′(x) > 0`, then `f < f(x)` just left of `x`. -/
theorem eventually_lt_left {f : ℝ → ℝ} {d x : ℝ} (hd : HasDerivAt f d x) (hpos : 0 < d) :
    ∀ᶠ y in 𝓝[<] x, f y < f x := by
  have hs : Tendsto (slope f x) (𝓝[<] x) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono x fun y hy => ne_of_lt hy)
  filter_upwards [hs (Ioi_mem_nhds hpos), self_mem_nhdsWithin] with y hy hy'
  simp only [mem_preimage, mem_Ioi] at hy
  rw [slope_def_field] at hy
  have hyx : y - x < 0 := sub_neg.2 hy'
  by_contra h
  push Not at h
  have : (f y - f x) / (y - x) ≤ 0 := div_nonpos_of_nonneg_of_nonpos (by linarith) hyx.le
  linarith

section Reg

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

theorem hasDeriv_e0c {q : ℝ} (hq : RegPt ρ q) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    HasDerivWithinAt (e0c ρ) (e0cD ρ q) (Ici 0) q := by
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have hN : HasDerivWithinAt (e0cN ρ) (e0cND ρ q) (Ici 0) q := by
    have := (((ha.pow 2).div_const 2).sub (ha.const_sub 1 |>.const_mul ρ)).sub
      ((hid.mul ha).mul (hb.const_sub 1))
    unfold e0cN
    refine this.congr_deriv ?_
    simp only [e0cND, Pi.mul_apply]
    push_cast
    ring
  have hc := hN.div (hb.sub ha) hba
  unfold e0c
  exact hc.congr_deriv (by simp only [e0cD, Pi.sub_apply])

/-- **`Φ′`**: at a regular belief, `Φ = PhiA` has the right derivative `PhiD`. -/
theorem hasDeriv_PhiA {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (PhiA ρ) (PhiD ρ q) (Ici 0) q := by
  have hba : ∀ y, 0 ≤ y → y < 1 → E1B ρ y - E1A ρ y ≠ 0 := fun y h0 h1 =>
    (sub_pos.2 (xA_bounds hSM hρ h0 h1).1).ne'
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  have hc := hasDeriv_E0B hSM hρ hq
  have he := hasDeriv_e0c hSM hρ hq (hba q hq.1 hq.2.1)
  have hv := hasDeriv_v0s hSM hρ hq (hba q hq.1 hq.2.1)
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have h := (((he.pow 2).div_const 2).add ((he.sub (hid.mul ha)).mul ((hb.const_sub 1).sub hc))).sub
    ((he.const_add ρ).mul hv)
  have hev : PhiA ρ =ᶠ[𝓝[Ici 0] q] fun y => e0c ρ y ^ 2 / 2 +
      (e0c ρ y - y * E1A ρ y) * (1 - E1B ρ y - E0B ρ y) - (ρ + e0c ρ y) * v0s ρ y := by
    filter_upwards [inter_mem_nhdsWithin (Ici (0 : ℝ)) (Iio_mem_nhds hq.2.1)] with y hy
    exact PhiA_eq (hba y hy.1 hy.2)
  refine (h.congr_of_eventuallyEq hev (PhiA_eq (hba q hq.1 hq.2.1))).congr_deriv ?_
  simp only [PhiD, v0sD, v0s, Pi.mul_apply, Pi.sub_apply]
  push_cast
  ring

/-- Continuity at a regular belief `q > 0` of `Z`, `trJ` and `sdotC`. -/
theorem contAt_reg {q : ℝ} (hq : RegPt ρ q) (hq0 : 0 < q) (hZ : Zq ρ q ≠ 0) :
    ContinuousAt (Zq ρ) q ∧ ContinuousAt (trJ ρ) q ∧ ContinuousAt (sdotC ρ) q := by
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
  have ce : ContinuousAt (e0c ρ) q := cN.div (cB.sub cA) hba
  have ceD : ContinuousAt (e0cD ρ) q :=
    ((cND.mul (cB.sub cA)).sub (cN.mul (cSB.sub cS))).div ((cB.sub cA).pow 2)
      (pow_ne_zero 2 hba)
  have cv : ContinuousAt (v0s ρ) q := by unfold v0s; fun_prop
  have cvD : ContinuousAt (v0sD ρ) q := by unfold v0sD; fun_prop
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  refine ⟨cZ, by unfold trJ; fun_prop, ?_⟩
  unfold sdotC
  exact (((continuousAt_const.sub continuousAt_id).mul cdD).div cd hd).sub
    ((continuousAt_const.add (continuousAt_const.mul cd)).div (continuousAt_const.mul cd)
      (mul_ne_zero two_ne_zero hd))

end Reg

/-! ## No equilibrium path converges to a source -/

/-- **No equilibrium path converges, with positive limiting hazard, to a source of the planar
mixing system** (the residual `hsteady` of `stops_of_noSteady`, discharged by `SourceCert`). -/
theorem no_steady {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement)
    (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1) {P g : ℝ} (hg : 0 < g) (hP0 : 0 < P)
    (hP1 : P < 1) (hPA : P ≠ pStarA ρ) (hΦ : PhiA ρ P = 0) (hc : SourceCert ρ P)
    (hpP : Tendsto p atTop (𝓝 P))
    (hG : Tendsto (fun t => G (p t)) atTop (𝓝 g))
    (hs : Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0)) : False := by
  obtain ⟨hN4P, htr, hdet⟩ := hc
  have hE := hP.path
  have hB := hE.belief
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hle : ∀ t, 0 ≤ t → p t ≤ P := fun t ht =>
    ge_of_tendsto hpP (eventually_atTop.2 ⟨t, fun u hu => hmono t u ht hu⟩)
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  have hregP : RegPt ρ P := ⟨hP0.le, hP1, hPA⟩
  have hbaR : ∀ q, RegPt ρ q → E1B ρ q - E1A ρ q ≠ 0 := fun q hq =>
    (sub_pos.2 (xA_bounds hSM hρ hq.1 hq.2.1).1).ne'
  have hZP : 0 < Zq ρ P := Zq_pos_iff.2 hN4P
  have hdP : 0 < dsdv ρ P := div_pos (sub_pos.2 (xA_bounds hSM hρ hP0.le hP1).1) hZP
  have hPhiD : 0 < PhiD ρ P := by
    have h1 : 0 < (1 - P) * dsdv ρ P := mul_pos (by linarith) hdP
    exact pos_of_mul_pos_right hdet h1.le
  -- the box `[P − δ, P] × [0, σ₀]` where `ṡ ≥ 0`
  have hPhiAt : HasDerivAt (PhiA ρ) (PhiD ρ P) P :=
    (hasDeriv_PhiA hSM hρ hregP).hasDerivAt (Ici_mem_nhds hP0)
  have hΦlt : ∀ᶠ q in 𝓝[<] P, PhiA ρ q < 0 := by
    simpa [hΦ] using eventually_lt_left hPhiAt hPhiD
  obtain ⟨cZ, ctr, cC⟩ := contAt_reg hSM hρ hregP hP0 hZP.ne'
  set M := |sdotC ρ P| + 1 with hM
  have hMpos : 0 < M := by positivity
  set σ0 := trJ ρ P / (2 * M) with hσ0
  have hσ0pos : 0 < σ0 := by positivity
  have hnear : ∀ᶠ q in 𝓝 P, (0 < q ∧ q < 1 ∧ q ≠ pStarA ρ) ∧ 0 < Zq ρ q ∧
      trJ ρ P / 2 < trJ ρ q ∧ |sdotC ρ q| < M := by
    have e1 : ∀ᶠ q in 𝓝 P, 0 < q := Ioi_mem_nhds hP0
    have e2 : ∀ᶠ q in 𝓝 P, q < 1 := Iio_mem_nhds hP1
    have e3 : ∀ᶠ q in 𝓝 P, q ≠ pStarA ρ := eventually_ne_nhds hPA
    have e4 := cZ.eventually (lt_mem_nhds hZP)
    have e5 := ctr.eventually (lt_mem_nhds (half_lt_self htr))
    have e6 := (continuous_abs.continuousAt.comp cC).eventually
      (gt_mem_nhds (lt_add_one |sdotC ρ P|))
    filter_upwards [e1, e2, e3, e4, e5, e6] with q h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  obtain ⟨ε1, hε1, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨l, hl, hlΦ⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hΦlt
  have hl' : l < P := hl
  set δ := min (ε1 / 2) ((P - l) / 2) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ < ε1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ2 : P - δ > l := by have := min_le_right (ε1 / 2) ((P - l) / 2); linarith
  set X := Icc (P - δ) P with hXdef
  have hreg : ∀ q ∈ X, RegPt ρ q ∧ 0 < Zq ρ q ∧ PhiA ρ q ≤ 0 ∧ trJ ρ P / 2 < trJ ρ q ∧
      |sdotC ρ q| < M := by
    intro q hq
    have hd : dist q P < ε1 := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hq.2])]; linarith [hq.1]
    obtain ⟨⟨h0, h1, h2⟩, hZ, ht, hCq⟩ := hball hd
    refine ⟨⟨h0.le, h1, h2⟩, hZ, ?_, ht, hCq⟩
    rcases hq.2.lt_or_eq with h | h
    · exact (hlΦ ⟨by linarith [hq.1], h⟩).le
    · rw [h, hΦ]
  have hsd : ∀ q ∈ X, ∀ S ∈ Icc 0 σ0, 0 ≤ sdotS ρ q S := by
    intro q hq S hS
    obtain ⟨hR, hZ, hΦq, htq, hCq⟩ := hreg q hq
    rw [sdotS_expand hZ.ne' (hbaR q hR)]
    have hdq : 0 < dsdv ρ q := div_pos (sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1) hZ
    have h1 : 0 ≤ -(dsdv ρ q * PhiA ρ q) := by nlinarith
    have h2 : -(M * S ^ 2) ≤ sdotC ρ q * S ^ 2 := by
      have := neg_abs_le (sdotC ρ q)
      nlinarith [sq_nonneg S]
    have h3 : M * S ≤ trJ ρ P / 2 := by
      have : M * σ0 = trJ ρ P / 2 := by rw [hσ0]; field_simp
      nlinarith [hS.2]
    have h4 : 0 ≤ S * (trJ ρ P / 2 - M * S) := mul_nonneg hS.1 (by linarith)
    nlinarith [hS.1]
  have hX0 : X ⊆ Ici 0 := fun q hq => mem_Ici.2 (hreg q hq).1.1
  have hX : BranchCont ρ X :=
    ⟨fun q hq => (hasDeriv_E1A hSM hρ (hreg q hq).1).continuousWithinAt.mono hX0,
      fun q hq => (hasDeriv_E1B hSM hρ (hreg q hq).1).continuousWithinAt.mono hX0,
      fun q hq => (hasDeriv_E0B hSM hρ (hreg q hq).1).continuousWithinAt.mono hX0,
      fun q hq => (hasDeriv_slopeA hSM hρ (hreg q hq).1).continuousWithinAt.mono hX0,
      fun q hq => Zq_pos_iff.1 (hreg q hq).2.1⟩
  -- along a mixing stretch inside the box, `s` is non-decreasing
  set s : ℝ → ℝ := fun t => slackM ρ (p t) (v0 t) with hsdef
  have hmix : ∀ a b, 0 ≤ a → a ≤ b → (∀ x ∈ Icc a b, v1 x - V1A ρ (p x) = 0) → P - δ ≤ p a →
      (∀ x ∈ Icc a b, s x ≤ σ0) →
      s a ≤ s b ∧ ∀ x ∈ Ico a b, 0 ≤ s x ∧ HasDerivWithinAt p ((1 - p x) * s x) (Ici x) x := by
    intro a b ha hab hΔ hpa hsσ
    have hpX : ∀ x ∈ Icc a b, p x ∈ X := fun x hx =>
      ⟨hpa.trans (hmono a x ha hx.1), hle x (ha.trans hx.1)⟩
    have hloc : ∀ x ∈ Ico a b, 0 ≤ s x ∧ HasDerivWithinAt p ((1 - p x) * s x) (Ici x) x ∧
        HasDerivWithinAt s (sdotS ρ (p x) (s x)) (Ici x) x := by
      intro x hx
      have hx0 : 0 ≤ x := ha.trans hx.1
      have hxX := hpX x (Ico_subset_Icc_self hx)
      obtain ⟨hR, hZ, -, -, -⟩ := hreg (p x) hxX
      have hN4 : VBar ρ (p x) < V1B ρ (p x) := Zq_pos_iff.1 hZ
      have hGx := G_eq_GM hSM hρ hP hx0 hR hN4 hx.2 fun y hy => hΔ y ⟨hx.1.trans hy.1, hy.2⟩
      have hv1x : v1 x = V1A ρ (p x) := by linarith [hΔ x (Ico_subset_Icc_self hx)]
      have hdr : drift E0 E1 G (p x) = (1 - p x) * s x := by
        simp only [drift, hsdef, slackM, e0M, hE1 x hx0, hE0 x hx0, hGx, hv1x, V1A]
        ring
      have hpd : HasDerivWithinAt p ((1 - p x) * s x) (Ici x) x := by
        have := hB.deriv x (mem_Ici.2 hx0); rwa [hdr] at this
      have hsn : 0 ≤ s x := by
        have h1 := hB.drift_nonneg hx0
        rw [hdr] at h1
        exact (mul_nonneg_iff_of_pos_left (by linarith [hle x hx0])).1 h1
      refine ⟨hsn, hpd, slack_deriv hSM hρ hR hZ ?_ hpd ?_ ?_⟩
      · filter_upwards [Ico_mem_nhdsGE hx.2] with u hu
        obtain ⟨hRu, hZu, -⟩ := hreg (p u) (hpX u ⟨hx.1.trans hu.1, hu.2.le⟩)
        exact slackM_eq hZu.ne' (hbaR _ hRu)
      · have := hE.v0_deriv x hx0
        convert this using 1
        rw [hE0 x hx0, hE1 x hx0, hGx, hv1x]
        simp only [e0M, V1A]
        ring
      · intro u hu; exact mem_Ici.2 (hB.nonneg u (mem_Ici.2 (hx0.trans hu)))
    refine ⟨?_, fun x hx => ⟨(hloc x hx).1, (hloc x hx).2.1⟩⟩
    have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
    have hcont : ContinuousOn s (Icc a b) :=
      hX.cslack (hB.cont.mono hsub) hpX (hP.v0_cont.mono hsub)
    have := ge_of_rderiv_ge (c := 0) hab hcont (fun x hx => (hloc x hx).2.2) fun x hx =>
      hsd (p x) (hpX x (Ico_subset_Icc_self hx)) (s x)
        ⟨(hloc x hx).1, hsσ x (Ico_subset_Icc_self hx)⟩
    linarith
  -- `p` is constant where `s ≤ 0` along a mixing stretch
  have hpconst : ∀ a b, a ≤ b → (∀ x ∈ Ico a b, s x ≤ 0 ∧ 0 ≤ a ∧
      HasDerivWithinAt p ((1 - p x) * s x) (Ici x) x) → 0 ≤ a → p b = p a := by
    intro a b hab h ha
    have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
    have h1 := le_of_rderiv_le (c := 0) hab (hB.cont.mono hsub) (fun x hx => (h x hx).2.2)
      fun x hx => by
        have := (h x hx).1
        have h2 : 0 ≤ 1 - p x := by linarith [hle x (ha.trans hx.1)]
        nlinarith
    have h2 := hmono a b ha hab
    linarith
  -- 1. eventually the path mixes inside the box, so `s ≡ 0` and `p ≡ P`
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 ((((hG.eventually (lt_mem_nhds (half_lt_self hg))).and
    (hpP.eventually (lt_mem_nhds (by linarith : P - δ < P)))).and
    (hs.eventually (gt_mem_nhds hσ0pos))).and (eventually_ge_atTop 0))
  have ht00 : 0 ≤ t0 := (ht0 t0 le_rfl).2
  have hΔf : ∀ x, t0 ≤ x → v1 x - V1A ρ (p x) = 0 := fun x hx => by
    have := hE.indiff x (ht0 x hx).2 (by linarith [(ht0 x hx).1.1.1]); linarith
  have hs_eq : ∀ x, t0 ≤ x → s x = E0 (p x) - p x * E1 (p x) - G (p x) := by
    intro x hx
    have hx0 := (ht0 x hx).2
    have hxX : p x ∈ X := ⟨(ht0 x hx).1.1.2.le, hle x hx0⟩
    obtain ⟨hR, hZ, -⟩ := hreg (p x) hxX
    have hGx := G_eq_GM hSM hρ hP hx0 hR (Zq_pos_iff.1 hZ) (lt_add_one x)
      fun y hy => hΔf y (hx.trans hy.1)
    have hv1x : v1 x = V1A ρ (p x) := by linarith [hΔf x hx]
    simp only [hsdef, slackM, e0M, hE1 x hx0, hE0 x hx0, hGx, hv1x, V1A]
    ring
  have hsσ : ∀ x, t0 ≤ x → s x ≤ σ0 := fun x hx => by
    rw [hs_eq x hx]; exact (ht0 x hx).1.2.le
  have hmixf : ∀ a b, t0 ≤ a → a ≤ b → s a ≤ s b ∧
      ∀ x ∈ Ico a b, 0 ≤ s x ∧ HasDerivWithinAt p ((1 - p x) * s x) (Ici x) x :=
    fun a b ha hab => hmix a b (ht00.trans ha) hab (fun x hx => hΔf x (ha.trans hx.1))
      (ht0 a ha).1.1.2.le fun x hx => hsσ x (ha.trans hx.1)
  have hsT : Tendsto s atTop (𝓝 0) :=
    hs.congr' (eventually_atTop.2 ⟨t0, fun x hx => (hs_eq x hx).symm⟩)
  have hs0 : ∀ t, t0 ≤ t → s t = 0 := by
    intro t ht
    have h1 : s t ≤ 0 := ge_of_tendsto hsT
      (eventually_atTop.2 ⟨t, fun u hu => (hmixf t u ht hu).1⟩)
    have h2 := ((hmixf t (t + 1) ht (by linarith)).2 t ⟨le_rfl, by linarith⟩).1
    linarith
  have hPconst : ∀ u, t0 ≤ u → p u = P := by
    have hc : ∀ u, t0 ≤ u → p u = p t0 := fun u hu =>
      hpconst t0 u hu (fun x hx => ⟨(hs0 x hx.1).le, ht00,
        ((hmixf t0 u le_rfl hu).2 x hx).2⟩) ht00
    have hlim : Tendsto p atTop (𝓝 (p t0)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t0, fun u hu => (hc u hu).symm⟩)
    intro u hu
    rw [hc u hu, tendsto_nhds_unique hlim hpP]
  -- 2. the first date `t*` from which `p ≡ P`
  set A := {t | 0 ≤ t ∧ ∀ u, t ≤ u → p u = P} with hAdef
  have ht0A : t0 ∈ A := ⟨ht00, hPconst⟩
  have hAne : A.Nonempty := ⟨t0, ht0A⟩
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1⟩
  set ts := sInf A with htsdef
  have hts0 : 0 ≤ ts := le_csInf hAne fun x hx => hx.1
  have hafter : ∀ u, ts < u → p u = P := by
    intro u hu
    obtain ⟨a, ha, hau⟩ := exists_lt_of_csInf_lt hAne hu
    exact ha.2 u hau.le
  have hpts : p ts = P :=
    MixedPhase.eq_of_right_lim (lt_add_one ts)
      ((hB.cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hts0))) ts
        ⟨le_rfl, by linarith⟩) fun x hx => hafter x hx.1
  have hall : ∀ u, ts ≤ u → p u = P := fun u hu => by
    rcases hu.lt_or_eq with h | h
    · exact hafter u h
    · rw [← h]; exact hpts
  have htspos : 0 < ts := by
    refine lt_of_le_of_ne hts0 fun h => ?_
    have := hpts
    rw [← h, hB.init] at this
    linarith
  have hGP : G P = g := by
    have : Tendsto (fun t => G (p t)) atTop (𝓝 (G P)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t0, fun u hu => by
        change G P = G (p u); rw [hPconst u hu]⟩)
    exact tendsto_nhds_unique this hG
  have hΔs : ∀ u, ts ≤ u → v1 u - V1A ρ (p u) = 0 := fun u hu => by
    have h := hall u hu
    have := hE.indiff u (hts0.trans hu) (by rw [h, hGP]; exact hg)
    linarith
  have hGts : G (p ts) = GM ρ (p ts) (v0 ts) := by
    refine G_eq_GM hSM hρ hP hts0 (by rw [hpts]; exact hregP) (by rw [hpts]; exact hN4P)
      (lt_add_one ts) fun y hy => hΔs y hy.1
  have hGMts : 0 < GM ρ (p ts) (v0 ts) := by rw [← hGts, hpts, hGP]; exact hg
  have hv1ts : v1 ts = V1A ρ (p ts) := by linarith [hΔs ts le_rfl]
  have hQ : 0 < Qd ρ (p ts) (v0 ts) (v1 ts) := by
    have hN4 : VBar ρ (p ts) < V1B ρ (p ts) := by rw [hpts]; exact hN4P
    have : Qd ρ (p ts) (v0 ts) (v1 ts) =
        GM ρ (p ts) (v0 ts) * (V1B ρ (p ts) - VBar ρ (p ts)) := by
      simp only [Qd]; rw [hv1ts]; exact Q_at_indiff hN4
    rw [this]; exact mul_pos hGMts (sub_pos.2 hN4)
  -- `s(t*) = 0`: `p` is constant to the right of `t*`
  have hsts : s ts = 0 := by
    have hdr : drift E0 E1 G (p ts) = (1 - p ts) * s ts := by
      simp only [drift, hsdef, slackM, e0M, hE1 ts hts0, hE0 ts hts0, hGts, hv1ts, V1A]
      ring
    have h0 : HasDerivWithinAt p 0 (Ici ts) ts :=
      (hasDerivWithinAt_const ts _ P).congr (fun y hy => hall y hy) hpts
    have heq := (uniqueDiffWithinAt_Ici ts).eq_deriv _ (hB.deriv ts (mem_Ici.2 hts0)) h0
    rw [hdr, hpts] at heq
    rcases mul_eq_zero.1 heq with h | h
    · linarith
    · exact h
  -- a date `a < t*` from which the path is in the box
  have hcp : ContinuousWithinAt p (Icc 0 ts) ts := hB.cont.mono Icc_subset_Ici_self ts
    ⟨hts0, le_rfl⟩ |>.mono le_rfl
  obtain ⟨η, hη, hηp⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hcp.eventually (lt_mem_nhds (by rw [hpts]; linarith :
      P - δ < p ts))))
  set a := max (ts - η / 2) 0 with ha
  have ha0 : 0 ≤ a := le_max_right _ _
  have hats : a < ts := max_lt (by linarith) htspos
  have hpa : P - δ < p a := hηp (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
    have := le_max_left (ts - η / 2) 0; linarith) ⟨ha0, hats.le⟩
  have hboxR : ∀ x ∈ Icc a ts, RegPt ρ (p x) := fun x hx =>
    (hreg (p x) ⟨hpa.le.trans (hmono a x ha0 hx.1), hle x (ha0.trans hx.1)⟩).1
  -- no restart at `t*` (`G_M = g > 0`): the path mixes on `[t* − ε, t*]`
  obtain ⟨ε, hε, hεa, hεΔ⟩ := restart hSM hρ hP ha0 hats hboxR (hΔs ts le_rfl) hQ
  -- `s < σ₀` near `t*`
  have hsc : ContinuousOn s (Icc a ts) :=
    hX.cslack (hB.cont.mono fun x hx => mem_Ici.2 (ha0.trans hx.1))
      (fun x hx => ⟨hpa.le.trans (hmono a x ha0 hx.1), hle x (ha0.trans hx.1)⟩)
      (hP.v0_cont.mono fun x hx => mem_Ici.2 (ha0.trans hx.1))
  obtain ⟨η', hη', hη's⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
    ((hsc ts ⟨hats.le, le_rfl⟩).eventually (gt_mem_nhds (by rw [hsts]; exact hσ0pos))))
  set c := ts - min (ε / 2) (η' / 2) with hc
  have hcpos : 0 < min (ε / 2) (η' / 2) := lt_min (by linarith) (by linarith)
  have hcts : c < ts := by linarith
  have hca : a < c := by have := min_le_left (ε / 2) (η' / 2); linarith
  have hc0 : 0 ≤ c := ha0.trans hca.le
  have hΔc : ∀ x ∈ Icc c ts, v1 x - V1A ρ (p x) = 0 := fun x hx =>
    hεΔ x ⟨by have := min_le_left (ε / 2) (η' / 2); linarith [hx.1], hx.2⟩
  have hsσc : ∀ x ∈ Icc c ts, s x ≤ σ0 := fun x hx => (hη's (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]
    have := min_le_right (ε / 2) (η' / 2); linarith [hx.1]) ⟨hca.le.trans hx.1, hx.2⟩).le
  have hpc : P - δ ≤ p c := hpa.le.trans (hmono a c ha0 hca.le)
  have hmixb := hmix c ts hc0 hcts.le hΔc hpc hsσc
  -- `s ≡ 0` on `[c, t*]`, hence `p ≡ P` there
  have hsle : ∀ x ∈ Ico c ts, s x ≤ 0 := fun x hx => by
    have := (hmix x ts (hc0.trans hx.1) hx.2.le (fun y hy => hΔc y ⟨hx.1.trans hy.1, hy.2⟩)
      (hpc.trans (hmono c x hc0 hx.1)) fun y hy => hsσc y ⟨hx.1.trans hy.1, hy.2⟩).1
    rw [hsts] at this; exact this
  have hpcP : p ts = p c :=
    hpconst c ts hcts.le (fun x hx => ⟨hsle x hx, hc0, (hmixb.2 x hx).2⟩) hc0
  have hcA : c ∈ A := ⟨hc0, fun u hu => by
    rcases le_or_gt ts u with h | h
    · exact hall u h
    · have h1 := hmono c u hc0 hu
      have h2 := hle u (hc0.trans hu)
      rw [← hpcP, hpts] at h1
      linarith⟩
  have := csInf_le hAbdd hcA
  linarith

end

end RevealingRR.N7b
