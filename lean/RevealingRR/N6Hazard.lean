import RevealingRR.N6Interface
import RevealingRR.N7aBarrier
import RevealingRR.F234Prior

/-!
# N6: the hazard decreases during mixing (Theorem H′ in Lean)

Proofs of the statements of `N6Interface.lean`. Paper: Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`.

Main results:
* `gdec_belief : GDecBeliefStatement` — `p ↦ G_M(p, V(p))` strictly decreasing on `[0, p̄]`, from
  `Standing` (N4, `Φ > 0`, `η > 0`) and `HInputs` ((i_θ), (ii_θ) with `Φ` cancelled, (J3′_θ));
* `gdec_time : GDecTimeStatement` — along an equilibrium path, `t ↦ g_t` strictly decreasing on
  `[0, T)`;
* `hazPiece`, `j3Piece`, `hInputs_of_cert`, `gdec_of_cert : GDecCertStatement`,
  `gdec_time_of_cert`, `n6Cert_of_data` — the same from the cube inequalities of the N6
  certificate on the certified tubes T5, `Sn`, design (a) `S`.

The one numerical input left is `N6Data`, certified in `N6DataCert.lean`.
-/

namespace RevealingRR.N6

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.N7b RevealingRR.N7a
  RevealingRR.N7a.Band RevealingRR.F234 RevealingRR.Tube

/-! ## 1. Algebra at one belief -/

section Algebra

variable {ρ q : ℝ}

/-- `φ_θ = v⁰_s + θ Φ/dsdv` (definitional).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem phiTh_eq (θ : ℝ) : phiTh ρ θ q = v0s ρ q + θ * PhiA ρ q / dsdv ρ q := rfl

/-- `φ_θ′` (definitional).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem phiThD_eq (θ : ℝ) :
    phiThD ρ θ q = v0sD ρ q +
      θ * (dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) * dsdv ρ q - PhiA ρ q * dsdvD ρ q) /
        dsdv ρ q ^ 2 := rfl

/-- **The hazard is affine in `v⁰`**:
`G_M = (1 − a) − v⁰ − p a − dsdv (v⁰ − n)`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem GM_lin (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (v : ℝ) :
    GM ρ q v = (1 - E1A ρ q) - v - q * E1A ρ q - dsdv ρ q * (v - v0s ρ q) := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  rw [GM_eq_cone hZ hba, slackM_eq hZ hba]
  simp only [v0s]
  field_simp
  ring

/-- **`N` on the nullcline and above it**:
`N(p, n + u) = Φ + N₁ u + (κ + ½) u²`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem numM_shift (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (u : ℝ) :
    numM ρ q (v0s ρ q + u) = PhiA ρ q + N1S ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) * u +
      (dsdv ρ q + 3 / 2) * u ^ 2 := by
  rw [PhiA_eq hba]
  have hG := GM_lin hZ hba (v0s ρ q + u)
  unfold numM
  rw [hG]
  have e1 : N1S ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) =
      -2 * e0c ρ q - ρ - (dsdv ρ q + 1) * ((1 - E1B ρ q - E0B ρ q) - v0s ρ q) := rfl
  rw [e1]
  simp only [e0M, V1A, V0B, v0s]
  ring

/-- `s(p, n + u) = dsdv · u`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem slackM_shift (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (u : ℝ) :
    slackM ρ q (v0s ρ q + u) = dsdv ρ q * u := by
  rw [slackM_eq hZ hba]; ring

/-- **`Ġ` is quadratic in `v⁰`**: in `u = v⁰ − n`,
`Ġ(p, n + u) = κ Φ + B u + C u²`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hazDot_shift (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (u : ℝ) :
    hazDot ρ q (v0s ρ q + u) = (dsdv ρ q + 1) * PhiA ρ q +
      ((1 - q) * dsdv ρ q * GpnS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) +
        (dsdv ρ q + 1) * N1S ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)) * u +
      ((dsdv ρ q + 1) * (dsdv ρ q + 3 / 2) - (1 - q) * dsdv ρ q * dsdvD ρ q) * u ^ 2 := by
  unfold hazDot
  rw [slackM_shift hZ hba, numM_shift hZ hba]
  have e1 : GpnS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) =
      -(1 + q) * slopeA ρ q - E1A ρ q + dsdv ρ q * v0sD ρ q := rfl
  rw [e1]
  simp only [GMpD]
  ring

/-- **`Ġ` at `n`**: `Ġ(p, n) = κ Φ`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hazDot_v0s (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    hazDot ρ q (v0s ρ q) = (dsdv ρ q + 1) * PhiA ρ q := by
  have h := hazDot_shift hZ hba 0
  simp only [add_zero, mul_zero, zero_pow two_ne_zero] at h
  exact h

/-- `∂ₚG_M` on the hazard-zero curve is `κ m′` (since `G_M(p, m(p)) ≡ 0`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem GMpD_mG (hd1 : dsdv ρ q + 1 ≠ 0) :
    GMpD ρ q (mG ρ q) = (dsdv ρ q + 1) * mGD ρ q := by
  simp only [GMpD, mG, mGD]
  field_simp
  ring

/-- **`Ġ` at `m`**: `Ġ(p, m) = −κ (1 − p) s(m) η_p` (`η` in belief form, `N7a.etaP`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hazDot_mG (hd1 : dsdv ρ q + 1 ≠ 0) (hden : (1 - q) * slackM ρ q (mG ρ q) ≠ 0) :
    hazDot ρ q (mG ρ q) =
      -((dsdv ρ q + 1) * ((1 - q) * slackM ρ q (mG ρ q)) * etaP ρ q) := by
  unfold hazDot etaP
  rw [GMpD_mG hd1, mixRHS_eq_num]
  have h : (1 - q) * slackM ρ q (mG ρ q) *
      (-numM ρ q (mG ρ q) / ((1 - q) * slackM ρ q (mG ρ q))) = -numM ρ q (mG ρ q) :=
    mul_div_cancel₀ _ hden
  linear_combination (dsdv ρ q + 1) * h

/-- **(i_θ) with `Φ` cancelled**: `mixRHS(p, φ_θ) = −[N(p, φ_θ)/Φ]/((1 − p) θ)`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem mixRHS_phiTh (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (hq : 1 - q ≠ 0) {θ : ℝ}
    (hθ : θ ≠ 0) (hΦ : PhiA ρ q ≠ 0) :
    mixRHS ρ q (phiTh ρ θ q) = -NphiS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q) / ((1 - q) * θ) := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  rw [mixRHS_eq_num, phiTh_eq, numM_shift hZ hba, slackM_shift hZ hba]
  have e : NphiS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = 1 + N1S ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) *
      (θ / dsdv ρ q) + (dsdv ρ q + 3 / 2) * θ ^ 2 * PhiA ρ q / dsdv ρ q ^ 2 := rfl
  rw [e]
  field_simp

/-- (i_θ) in the hand proof's form, from its `Φ`-cancelled form: `mixRHS(p, φ_θ) < φ_θ′`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hzI_iff (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (hq : 1 - q ≠ 0) {θ : ℝ}
    (hθ : θ ≠ 0) (hΦ : PhiA ρ q ≠ 0) :
    0 < hzI ρ θ q ↔ mixRHS ρ q (phiTh ρ θ q) < phiThD ρ θ q := by
  rw [mixRHS_phiTh hZ hba hq hθ hΦ]
  have e : hzI ρ θ q = phiThD ρ θ q + NphiS ρ θ q (E1A ρ q) (E1B ρ q) (E0B ρ q) / ((1 - q) * θ) :=
    rfl
  rw [e, neg_div]
  constructor <;> intro h <;> linarith

/-- **(ii_θ) with `Φ` cancelled**: `Ġ(p, φ_θ) = −Φ · hzII`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hazDot_phiTh (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) (θ : ℝ) :
    hazDot ρ q (phiTh ρ θ q) = -(PhiA ρ q * hzII ρ θ q) := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  rw [phiTh_eq, hazDot_shift hZ hba]
  have e : hzII ρ θ q = -((1 - q) * θ * (GpnS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) -
      dsdvD ρ q * (θ * PhiA ρ q / dsdv ρ q)) +
      (dsdv ρ q + 1) * (1 + N1S ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) * (θ / dsdv ρ q) +
        (dsdv ρ q + 3 / 2) * θ ^ 2 * PhiA ρ q / dsdv ρ q ^ 2)) := rfl
  rw [e]
  field_simp
  ring

/-- **Derivative along a solution**: the `p`-derivative of `G_M(p, V(p))` along a solution of
`mixRHS` is
`Ġ/((1 − p) s)`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem dGM_eq (hden : (1 - q) * slackM ρ q v ≠ 0) :
    GMpD ρ q v - (dsdv ρ q + 1) * mixRHS ρ q v = hazDot ρ q v / ((1 - q) * slackM ρ q v) := by
  rw [mixRHS_eq_num, eq_div_iff hden]
  unfold hazDot
  have h : (1 - q) * slackM ρ q v * (-numM ρ q v / ((1 - q) * slackM ρ q v)) = -numM ρ q v :=
    mul_div_cancel₀ _ hden
  linear_combination (-(dsdv ρ q + 1)) * h

end Algebra

/-! ## 2. A quadratic with `f(n) ≥ 0 > f(φ)` and `f(m) ≤ 0` is negative on `(φ, m)` -/

/-- **Negativity of the quadratic** (Theorem H′, Step 2): if
`f(n + u) = A + B u + C u²`, `n < φ < v < m`, `f(n) ≥ 0`, `f(φ) < 0` and `f(m) ≤ 0`, then
`f(v) < 0` (if `C ≤ 0`, concavity on `[n, v]`; if `C > 0`, convexity on `[φ, m]`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem quad_neg {f : ℝ → ℝ} {n A B C φ v m : ℝ}
    (hf : ∀ u, f (n + u) = A + B * u + C * u ^ 2) (h1 : n < φ) (h2 : φ < v) (h3 : v < m)
    (hn : 0 ≤ f n) (hφ : f φ < 0) (hm : f m ≤ 0) : f v < 0 := by
  have en : f n = A := by simpa using hf 0
  have eφ : f φ = A + B * (φ - n) + C * (φ - n) ^ 2 := by
    rw [← hf]; congr 1; ring
  have ev : f v = A + B * (v - n) + C * (v - n) ^ 2 := by
    rw [← hf]; congr 1; ring
  have em : f m = A + B * (m - n) + C * (m - n) ^ 2 := by
    rw [← hf]; congr 1; ring
  rcases le_or_gt C 0 with hC | hC
  · -- `(φ − n) f(v) = (v − n) f(φ) − (v − φ) f(n) + C (φ − n)(v − φ)(v − n)`
    have key : (φ - n) * f v =
        (v - n) * f φ - (v - φ) * f n + C * ((φ - n) * (v - φ) * (v - n)) := by
      rw [en, eφ, ev]; ring
    have t1 : (v - n) * f φ < 0 := mul_neg_of_pos_of_neg (by linarith) hφ
    have t2 : 0 ≤ (v - φ) * f n := mul_nonneg (by linarith) hn
    have t3 : C * ((φ - n) * (v - φ) * (v - n)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (by
        have := mul_pos (mul_pos (sub_pos.2 h1) (sub_pos.2 h2)) (sub_pos.2 (h1.trans h2))
        exact this.le)
    have : (φ - n) * f v < 0 := by linarith
    by_contra hc
    nlinarith [mul_nonneg (sub_pos.2 h1).le (not_lt.1 hc)]
  · -- `(m − φ) f(v) = (m − v) f(φ) + (v − φ) f(m) − C (v − φ)(m − v)(m − φ)`
    have key : (m - φ) * f v =
        (m - v) * f φ + (v - φ) * f m - C * ((v - φ) * (m - v) * (m - φ)) := by
      rw [eφ, ev, em]; ring
    have t1 : (m - v) * f φ < 0 := mul_neg_of_pos_of_neg (by linarith) hφ
    have t2 : (v - φ) * f m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hm
    have t3 : 0 < C * ((v - φ) * (m - v) * (m - φ)) :=
      mul_pos hC (mul_pos (mul_pos (sub_pos.2 h2) (sub_pos.2 h3)) (sub_pos.2 (h2.trans h3)))
    have : (m - φ) * f v < 0 := by linarith
    by_contra hc
    nlinarith [mul_nonneg (sub_pos.2 (h2.trans h3)).le (not_lt.1 hc)]

/-! ## 3. Derivatives along the branch -/

section Deriv

variable {ρ : ℝ} (hρ : 0 < ρ)
include hρ

/-- `b − a ≠ 0` on the lower branch (Proposition 6 `prop:e1Ae1B`, `D4ii.xA_bounds`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem ba_ne {q : ℝ} (hq : q ∈ Ico 0 (pStarA ρ)) : E1B ρ q - E1A ρ q ≠ 0 :=
  (sub_pos.2 (D4ii.xA_bounds oneDimStableManifoldStatement hρ hq.1
    (hq.2.trans (pStarA_lt_one hρ))).1).ne'

/-- **`φ_θ′`**: `φ_θ = v⁰_s + θ Φ/dsdv` has the right derivative `phiThD` on the lower branch
(`N7b.hasDeriv_v0s`, `F234.dPhiDeriv`, `N7b.hasDeriv_dsdv`; needs `Z ≠ 0`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hasDeriv_phiTh {q : ℝ} (hq : q ∈ Ico 0 (pStarA ρ)) (hZ : Zq ρ q ≠ 0) (θ : ℝ) :
    HasDerivWithinAt (phiTh ρ θ) (phiThD ρ θ q) (Ici 0) q := by
  have hSM := oneDimStableManifoldStatement
  have hreg := RegPt.of_lower hρ hq
  have hba := ba_ne hρ hq
  have hdne : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  have h := (hasDeriv_v0s hSM hρ hreg hba).add
    (((F234.dPhiDeriv ρ hρ q hq).const_mul θ).div (hasDeriv_dsdv hSM hρ hreg hZ) hdne)
  have hfun : phiTh ρ θ = fun x => v0s ρ x + θ * PhiA ρ x / dsdv ρ x := funext fun _ => rfl
  rw [hfun, phiThD_eq]
  refine h.congr_deriv ?_
  field_simp

/-- **The derivative of the hazard along a solution**: if `V`
has derivative `V′` within `[0, p̄]` at `q`, then `p ↦ G_M(p, V(p))` has derivative
`∂ₚG_M(q, V q) − κ V′` there (`G_M = (1 − a) − v⁰ − p a − dsdv (v⁰ − n)`, `GM_lin`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hasDeriv_GM_along {pb : ℝ} (hpb : pb < pStarA ρ) (hZ : ∀ x ∈ Icc 0 pb, Zq ρ x ≠ 0)
    {V : ℝ → ℝ} {V' q : ℝ} (hq : q ∈ Icc 0 pb) (hV : HasDerivWithinAt V V' (Icc 0 pb) q) :
    HasDerivWithinAt (fun x => GM ρ x (V x)) (GMpD ρ q (V q) - (dsdv ρ q + 1) * V')
      (Icc 0 pb) q := by
  have hSM := oneDimStableManifoldStatement
  have hA : ∀ x ∈ Icc 0 pb, x ∈ Ico 0 (pStarA ρ) := fun x hx => ⟨hx.1, hx.2.trans_lt hpb⟩
  have hreg := RegPt.of_lower hρ (hA q hq)
  have hba := ba_ne hρ (hA q hq)
  have hsub : Icc 0 pb ⊆ Ici 0 := Icc_subset_Ici_self
  have ha := (hasDeriv_E1A hSM hρ hreg).mono hsub
  have hd := (hasDeriv_dsdv hSM hρ hreg (hZ q hq)).mono hsub
  have hv := (hasDeriv_v0s hSM hρ hreg hba).mono hsub
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Icc 0 pb) q :=
    (hasDerivAt_id' q).hasDerivWithinAt
  have h := (((ha.const_sub 1).sub hV).sub (hid.mul ha)).sub (hd.mul (hV.sub hv))
  have rep : ∀ x ∈ Icc 0 pb, GM ρ x (V x) =
      (1 - E1A ρ x) - V x - x * E1A ρ x - dsdv ρ x * (V x - v0s ρ x) := fun x hx =>
    GM_lin (hZ x hx) (ba_ne hρ (hA x hx)) (V x)
  refine (h.congr (fun x hx => rep x hx) (rep q hq)).congr_deriv ?_
  simp only [GMpD, Pi.sub_apply]
  ring

end Deriv

/-! ## 4. The barrier (Theorem H′, Step 1) -/

/-- **A one-sided barrier, backward in `p`** (the argument of `N7a.barrier` for one curve): if
`V′ = F(p, V)` within `[0, p̄]`, `φ` has right derivatives `φ′` on `[0, p̄]`, `F(p, φ(p)) < φ′(p)`
(going backward, the orbit cannot cross `φ` from above) and `φ(p̄) < V(p̄)`, then `φ < V` on
`[0, p̄]`. At a first touching point `t` from the right, the right derivative of `V − φ` would be
`≥ 0`, but it is `F(t, φ(t)) − φ′(t) < 0`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem above_barrier {F : ℝ → ℝ → ℝ} {V φ φ' : ℝ → ℝ} {pb : ℝ} (hpb : 0 ≤ pb)
    (hV : ∀ q ∈ Icc 0 pb, HasDerivWithinAt V (F q (V q)) (Icc 0 pb) q)
    (hφ : ∀ q ∈ Icc 0 pb, HasDerivWithinAt φ (φ' q) (Ici 0) q)
    (hbar : ∀ q ∈ Icc 0 pb, F q (φ q) < φ' q) (hend : φ pb < V pb) :
    ∀ q ∈ Icc 0 pb, φ q < V q := by
  have hVc : ∀ q ∈ Icc 0 pb, ContinuousWithinAt V (Icc 0 pb) q :=
    fun q hq => (hV q hq).continuousWithinAt
  have hφc : ∀ q ∈ Icc 0 pb, ContinuousWithinAt φ (Icc 0 pb) q :=
    fun q hq => (hφ q hq).continuousWithinAt.mono Icc_subset_Ici_self
  refine MixedPhase.backward_induction (P := fun t => φ t < V t) hpb hend ?_ ?_
  · intro t ht hright
    have htI : t ∈ Icc 0 pb := Ico_subset_Icc_self ht
    have h0 : 0 ≤ V t - φ t := nonneg_of_pos_Ioc (f := fun x => V x - φ x) ht
      ((hVc t htI).sub (hφc t htI)) (fun x hx => sub_pos.2 (hright x hx))
    refine lt_of_le_of_ne (by linarith) fun heq => ?_
    have hIci : Icc 0 pb ∈ 𝓝[Ici t] t :=
      mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl)
    have hd : HasDerivWithinAt V (F t (V t)) (Ici t) t := (hV t htI).mono_of_mem_nhdsWithin hIci
    have hψ := hd.sub ((hφ t htI).mono (Ici_subset_Ici.2 ht.1))
    have := rderiv_nonneg_of_zero ht.2 hψ (by simp [heq]) (fun x hx => sub_pos.2 (hright x hx))
    rw [← heq] at this
    linarith [hbar t htI]
  · intro t ht hPt
    have htI : t ∈ Icc 0 pb := Ioc_subset_Icc_self ht
    have e1 : ∀ᶠ x in 𝓝[Icc 0 pb] t, φ x < V x := (hφc t htI).eventually_lt (hVc t htI) hPt
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 e1
    refine ⟨min (δ / 2) t, lt_min (half_pos hδ) ht.1, fun x hx => hsub ⟨?_, ?_⟩⟩
    · have := min_le_left (δ / 2) t
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [hx.1, hx.2]
    · have := min_le_right (δ / 2) t
      exact ⟨by linarith [hx.1], hx.2.trans ht.2⟩

/-! ## 5. Theorem H′: the hazard decreases in the belief, and over time -/

/-- `N7a.PointFacts` (the pointwise inputs of N7(a), produced from the certificates by
`N7a.pointFacts_N4z`) contain the standing inputs of Theorem H′.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem standing_of_pointFacts {ρ pb : ℝ} (hP : PointFacts ρ pb) : Standing ρ pb :=
  ⟨hP.rho_pos, hP.pb_lt, fun q hq => (hP.reg q hq).2, hP.Phi_pos, hP.eta_pos⟩

/-- **Theorem H′, belief form** (Lemma F.3 (iii) `nlem:mixing` in the
form "`G_M(p)` strictly decreasing on `[0, p̄_M]`", Proposition 12 (ii) `prop:charmix`). Premises:
`Standing` (N4, `Φ > 0`, `η > 0` on `[0, p̄]`, `p̄ < p*_{BA}`), `HInputs` ((i_θ), (ii_θ) with `Φ`
cancelled, (J3′_θ), `θ > 0`), and a backward solution `V` of `mixRHS` from the junction with
`G_M > 0` on `[0, p̄]` (N7(a)).

Step 1 (`above_barrier`): `V > φ_θ` on `[0, p̄]`, from (J3′_θ) at `p̄` and (i_θ) (`hzI_iff`).
Step 2 (`quad_neg`): `Ġ(p, ·)` is quadratic in `v⁰` (`hazDot_shift`) with `Ġ(n) = κ Φ > 0`
(`hazDot_v0s`), `Ġ(φ_θ) = −Φ · hzII < 0` (`hazDot_phiTh`), `Ġ(m) = −κ (1 − p) s(m) η_p < 0`
(`hazDot_mG`), and `n < φ_θ < V < m` (`G_M > 0` is `V < m`), so `Ġ(p, V(p)) < 0`.
Step 3: `d/dp G_M(p, V(p)) = Ġ/((1 − p) s) < 0` (`hasDeriv_GM_along`, `dGM_eq`). -/
theorem gdec_belief : GDecBeliefStatement := by
  intro ρ pb θ V hS hH hVb hVd hVG
  have hρ := hS.rho_pos
  have hθ := hH.theta_pos
  rcases lt_or_ge pb 0 with hneg | hpb0
  · intro a ha
    exact absurd (ha.1.trans ha.2) (not_le.2 hneg)
  have hA : ∀ q ∈ Icc 0 pb, q ∈ Ico 0 (pStarA ρ) := fun q hq => ⟨hq.1, hq.2.trans_lt hS.pb_lt⟩
  have hq1 : ∀ q ∈ Icc 0 pb, q < 1 := fun q hq => (hA q hq).2.trans (pStarA_lt_one hρ)
  have hZ : ∀ q ∈ Icc 0 pb, 0 < Zq ρ q := hS.N4
  have hba : ∀ q ∈ Icc 0 pb, E1B ρ q - E1A ρ q ≠ 0 := fun q hq => ba_ne hρ (hA q hq)
  have hbapos : ∀ q ∈ Icc 0 pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (D4ii.xA_bounds oneDimStableManifoldStatement hρ (hA q hq).1 (hq1 q hq)).1
  have hd : ∀ q ∈ Icc 0 pb, 0 < dsdv ρ q := fun q hq => div_pos (hbapos q hq) (hZ q hq)
  -- Step 1: the orbit stays above `φ_θ`
  have hbar : ∀ q ∈ Icc 0 pb, mixRHS ρ q (phiTh ρ θ q) < phiThD ρ θ q := fun q hq =>
    (hzI_iff (hZ q hq).ne' (hba q hq) (sub_ne_zero.2 (hq1 q hq).ne') hθ.ne'
      (hS.Phi_pos q hq).ne').1 (hH.hzI_pos q hq)
  have hpbI : pb ∈ Icc 0 pb := ⟨hpb0, le_rfl⟩
  have hend : phiTh ρ θ pb < V pb := by
    have hJ := hH.J3
    rw [← hVb, slackM_eq (hZ pb hpbI).ne' (hba pb hpbI)] at hJ
    have h : θ * PhiA ρ pb / dsdv ρ pb < V pb - v0s ρ pb := by
      rw [div_lt_iff₀ (hd pb hpbI)]
      linarith [mul_comm (dsdv ρ pb) (V pb - v0s ρ pb)]
    rw [phiTh_eq]
    linarith
  have habove : ∀ q ∈ Icc 0 pb, phiTh ρ θ q < V q :=
    above_barrier hpb0 hVd (fun q hq => hasDeriv_phiTh hρ (hA q hq) (hZ q hq).ne' θ) hbar hend
  -- the band `n < φ_θ < V < m`
  have hn : ∀ q ∈ Icc 0 pb, v0s ρ q < phiTh ρ θ q := fun q hq => by
    rw [phiTh_eq]
    have := div_pos (mul_pos hθ (hS.Phi_pos q hq)) (hd q hq)
    linarith
  have hm : ∀ q ∈ Icc 0 pb, V q < mG ρ q := fun q hq => by
    have h := hVG q hq
    rw [GM_eq_mG (hZ q hq) (hbapos q hq)] at h
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hd q hq] : 0 ≤ dsdv ρ q + 1)
      (sub_nonpos.2 (not_lt.1 hc))
    linarith
  have hs : ∀ q ∈ Icc 0 pb, 0 < slackM ρ q (V q) := fun q hq => by
    rw [slackM_eq (hZ q hq).ne' (hba q hq)]
    exact mul_pos (hd q hq) (by linarith [hn q hq, habove q hq])
  have h1q : ∀ q ∈ Icc 0 pb, 0 < 1 - q := fun q hq => by linarith [hq1 q hq]
  -- Step 2: `Ġ < 0` along the orbit
  have hneg : ∀ q ∈ Icc 0 pb, hazDot ρ q (V q) < 0 := by
    intro q hq
    have hZq := (hZ q hq).ne'
    have hbaq := hba q hq
    have hk : 0 < dsdv ρ q + 1 := by linarith [hd q hq]
    have hΦ := hS.Phi_pos q hq
    have hsm : 0 < slackM ρ q (mG ρ q) := by
      rw [slackM_eq hZq hbaq]
      exact mul_pos (hd q hq) (by linarith [hn q hq, habove q hq, hm q hq])
    refine quad_neg (f := hazDot ρ q) (n := v0s ρ q) (hazDot_shift hZq hbaq) (hn q hq)
      (habove q hq) (hm q hq) ?_ ?_ ?_
    · rw [hazDot_v0s hZq hbaq]
      exact (mul_pos hk hΦ).le
    · rw [hazDot_phiTh hZq hbaq]
      linarith [mul_pos hΦ (hH.hzII_pos q hq)]
    · rw [hazDot_mG hk.ne' (mul_pos (h1q q hq) hsm).ne']
      linarith [mul_pos (mul_pos hk (mul_pos (h1q q hq) hsm)) (hS.eta_pos q hq)]
  -- Step 3: the derivative along the orbit is negative
  have hderiv : ∀ q ∈ Icc 0 pb, HasDerivWithinAt (fun x => GM ρ x (V x))
      (hazDot ρ q (V q) / ((1 - q) * slackM ρ q (V q))) (Icc 0 pb) q := by
    intro q hq
    have h := hasDeriv_GM_along hρ hS.pb_lt (fun x hx => (hZ x hx).ne') hq (hVd q hq)
    rwa [dGM_eq (mul_pos (h1q q hq) (hs q hq)).ne'] at h
  have hcont : ContinuousOn (fun x => GM ρ x (V x)) (Icc 0 pb) := fun q hq =>
    (hderiv q hq).continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 pb) hcont fun q hq => ?_
  rw [interior_Icc] at hq
  have hqI := Ioo_subset_Icc_self hq
  rw [((hderiv q hqI).hasDerivAt (Icc_mem_nhds hq.1 hq.2)).deriv]
  exact div_neg_of_neg_of_pos (hneg q hqI) (mul_pos (h1q q hqI) (hs q hqI))

/-- **Theorem H′, time form** (Proposition 12 (ii) `prop:charmix`: a decreasing hazard rate
`g_t`; Lemma F.3 (iii) `nlem:mixing`). Along an
equilibrium path whose mixing phase ends at `T > 0` at the junction, `g_t = G_M(p_t, V⁰_M(p_t))` on
`[0, T)` (`MainTheorem.IsEqPath.follows_mix`, Lemma F.2 (ii) `lem:postponeRcor`), the belief is
strictly increasing on
`[0, T]` (`τ(p_t) = t`, `MixedPhase.tau_comp`, `ṗ = (1 − p) s > 0`), and `G_M` is strictly
decreasing in the belief (`gdec_belief`). -/
theorem gdec_time : GDecTimeStatement := by
  intro ρ pb θ T V0M p E0 E1 G v0 v1 hS hH hM hP hT hpT hv1T hv0T
  obtain ⟨hA, hGA⟩ := hP.follows_mix hM hT hpT hv1T hv0T
  have hanti := gdec_belief ρ pb θ V0M hS hH hM.term hM.deriv hM.GM_pos
  have hc : 0 ≤ pb := hM.pb_pos.le
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hP.path.belief.nonneg t (mem_Ici.2 ht.1),
      hpT ▸ hP.path.belief.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hT.le) ht.2⟩
  have hτ := fun t (ht : t ∈ Icc 0 T) => MixedPhase.tau_comp hc hM.cH hM.H_pos
    hP.path.belief.init (hP.path.belief.cont.mono Icc_subset_Ici_self) hmaps
    (hP.p_deriv_of_follows hA hGA) ht
  have hpmono : StrictMonoOn p (Icc 0 T) := by
    intro a ha b hb hab
    refine lt_of_le_of_ne (hP.path.belief.monotoneOn (mem_Ici.2 ha.1) (mem_Ici.2 hb.1) hab.le)
      fun heq => ?_
    have h1 := hτ a ha
    have h2 := hτ b hb
    rw [heq] at h1
    linarith
  intro a ha b hb hab
  change G (p b) < G (p a)
  rw [hGA a ha, hGA b hb]
  exact hanti (hmaps a (Ico_subset_Icc_self ha)) (hmaps b (Ico_subset_Icc_self hb))
    (hpmono (Ico_subset_Icc_self ha) (Ico_subset_Icc_self hb) hab)

/-! ## 6. From the certificate's cube inequalities -/

/-- **A certified N6 piece gives (i_θ), (ii_θ) on `[0, 1/8]`** (`HazPieceStatement`; as
`F234.f3PieceStatement_of`): for `ρ ∈ K`, `0 < ρ ≤ 2`, the branch state at `p ∈ [0, 1/8]` lies in
the cube of the tube (`F234.priorInTubeA`, `stA_cube`; `p ≤ 1/8 < p*_{BA} ≤ p_max` by Lemma P
`F234.lemmaP` and the tube's `crit` field), and `hzI`, `hzII` are `hzIS`, `hzIIS` at the branch
state by definition.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hazPiece : HazPieceStatement := by
  intro K TA θ hK ρ hρK hρ hρ2 p hp
  have hρA := hK.subA hρK
  have h8 := lemmaP ρ hρ hρ2
  have hpA := pStarA_le_pmax hK.validA hρA hρ
  have hp1 : p < 1 := by linarith [hp.2]
  have cA := stA_cube priorInTubeA hK.validA hρA hρ ⟨hp.1, by linarith [hp.2]⟩ hp1
  have h := hK.haz ρ hρK p hp _ cA
  simp only [add_sub_center] at h
  exact h

/-! ## 7. (J3′_θ) from the product-tube cube inequalities -/

/-- **The slack at the junction** ((J3′_θ)): at a zero `p̄` of `D`
(`E¹_S(p̄) = E^{1,A}_A(p̄) = a`), `V⁰_S(p̄) = 1 − a − e⁰` and
`s(J) − θ Φ(p̄) = (e⁰_cN − (b − a) e⁰)/Z − θ Φ = J3JS` with `e⁰ = E⁰_S(p̄)`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem slack_junction {ρ pb : ℝ} (θ : ℝ) (hD : D ρ pb = 0) (hZ : Zq ρ pb ≠ 0)
    (hba : E1B ρ pb - E1A ρ pb ≠ 0) :
    slackM ρ pb (V0S ρ pb) - θ * PhiA ρ pb =
      J3JS ρ θ pb (E0S ρ pb) (E1A ρ pb) (E1B ρ pb) (E0B ρ pb) := by
  have hE : E1S ρ pb = E1A ρ pb := by simp only [D, V1A, V1S] at hD; linarith
  rw [slackM_eq hZ hba]
  have e : J3JS ρ θ pb (E0S ρ pb) (E1A ρ pb) (E1B ρ pb) (E0B ρ pb) =
      (e0cN ρ pb - (E1B ρ pb - E1A ρ pb) * E0S ρ pb) / Zq ρ pb - θ * PhiA ρ pb := rfl
  rw [e]
  simp only [V0S, hE, v0s, e0c, dsdv]
  field_simp
  ring

/-- **A (J3′) piece gives (J3′_θ)** (`J3PieceStatement`): at a zero `p̄ ∈ [0, 1/8]` of `D`, both
branch states are in their cubes (`F234.priorInTubeS`, `priorInTubeA`; `p̄ ≤ 1/8 < p*_{BA} < p*_S`,
Lemma P and Proposition 7 `prop:compSS`); `D > 0` on `[0, P_lo)` (`dpos` with the cubes at
index `0`) puts `p̄` in
`[P_lo, 1/8]`, where `j3` and `slack_junction` give `θ Φ(p̄) < s(J)`.
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem j3Piece : J3PieceStatement := by
  intro K TS TA Plo θ hK ρ hρK hρ hρ2 pb hpb hD hZ
  have hρS := hK.subS hρK
  have hρA := hK.subA hρK
  have h8 := lemmaP ρ hρ hρ2
  have hpA := pStarA_le_pmax hK.validA hρA hρ
  have hAS := pStarA_lt_pStarS hρ
  have hp1 : pb < 1 := by linarith [hpb.2]
  have cS := stS_cube priorInTubeS hK.validS hρS hρ (p := pb) ⟨hpb.1, by linarith [hpb.2]⟩
  have cA := stA_cube priorInTubeA hK.validA hρA hρ (p := pb) ⟨hpb.1, by linarith [hpb.2]⟩ hp1
  have hge : Plo ρ ≤ pb := by
    by_contra hlt
    have h := hK.dpos ρ hρK pb ⟨hpb.1, not_le.1 hlt⟩
    have h1 := abs_le.1 (cS 0)
    have h2 := abs_le.1 (cA 0)
    have e1 : (stS ρ pb - TS.c.Z pb ρ) 0 = E1S ρ pb - TS.c.Z pb ρ 0 := rfl
    have e2 : (stA ρ pb - TA.c.Z pb ρ) 0 = E1A ρ pb - TA.c.Z pb ρ 0 := rfl
    rw [e1] at h1
    rw [e2] at h2
    have hD' : D ρ pb = E1S ρ pb - E1A ρ pb := by simp only [D, V1A, V1S]; ring
    linarith [h1.1, h2.2]
  have h := hK.j3 ρ hρK pb ⟨hge, hpb.2⟩ _ _ cS cA
  simp only [add_sub_center] at h
  have e := slack_junction θ hD hZ.ne' (ba_ne hρ ⟨hpb.1, by linarith [hpb.2]⟩)
  have : 0 < slackM ρ pb (V0S ρ pb) - θ * PhiA ρ pb := by rw [e]; exact h
  linarith

/-! ## 8. Theorem H′ from the N6 certificate -/

/-- **The inputs of Theorem H′ from the N6 certificate** (`hazPiece`, `j3Piece`): for
`ρ ∈ [0.1113, 0.1707]` and a zero `p̄` of `D` with `N7a.PointFacts` (`p̄ < 1/8` from N2P, N4 at
`p̄`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem hInputs_of_cert {θ : ℝ} (hC : N6Cert θ) {ρ pb : ℝ}
    (hρ : ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000)) (hPF : PointFacts ρ pb) (hD : D ρ pb = 0) :
    HInputs ρ pb θ := by
  obtain ⟨K, TA, hρK, hH⟩ := hC.haz ρ hρ
  obtain ⟨K', TS, TA', Plo, hρK', hJ⟩ := hC.j3 ρ hρ
  have hρ2 : ρ ≤ 2 := by linarith [hρ.2]
  have h8 : ∀ q ∈ Icc 0 pb, q ∈ Icc (0 : ℝ) (1 / 8) := fun q hq =>
    ⟨hq.1, hq.2.trans hPF.pb_lt_eighth.le⟩
  have hp := fun q hq => hazPiece K TA θ hH ρ hρK hPF.rho_pos hρ2 q (h8 q hq)
  exact ⟨hC.theta_pos, fun q hq => (hp q hq).1, fun q hq => (hp q hq).2,
    j3Piece K' TS TA' Plo θ hJ ρ hρK' hPF.rho_pos hρ2 pb
      ⟨hPF.pb_pos.le, hPF.pb_lt_eighth.le⟩ hD (hPF.reg pb ⟨hPF.pb_pos.le, le_rfl⟩).2⟩

/-- **"`G_M` decreasing" from the N6 certificate, belief form** (`GDecCertStatement`;
Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`): `gdec_belief` with
`HInputs` from `hInputs_of_cert` and `Standing` from `N7a.PointFacts`. -/
theorem gdec_of_cert : GDecCertStatement := by
  intro θ hC ρ hρ pb V hPF hD hVb hVd hVG
  exact gdec_belief ρ pb θ V (standing_of_pointFacts hPF) (hInputs_of_cert hC hρ hPF hD) hVb hVd
    hVG

/-- **"`g` decreasing over time" from the N6 certificate** (Proposition 12 (ii) `prop:charmix`,
Lemma F.3 (iii) `nlem:mixing`): `gdec_time` with the inputs of `hInputs_of_cert`. -/
theorem gdec_time_of_cert {θ : ℝ} (hC : N6Cert θ) {ρ pb T : ℝ}
    {V0M p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000))
    (hPF : PointFacts ρ pb) (hD : D ρ pb = 0) (hM : MixSol ρ pb V0M)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hT : 0 < T) (hpT : p T = pb) (hv1T : v1 T = V1A ρ pb)
    (hv0T : v0 T = V0S ρ pb) : StrictAntiOn (fun t => G (p t)) (Ico 0 T) :=
  gdec_time ρ pb θ T V0M p E0 E1 G v0 v1 (standing_of_pointFacts hPF)
    (hInputs_of_cert hC hρ hPF hD) hM hP hT hpT hv1T hv0T

/-- **The concrete data give the N6 certificate** (`θ = 3`): (i_θ), (ii_θ) on T5
(`F234.tubeT5_valid`); (J3′_θ) on `Sn` × T5 for `ρ ≤ 1/7` (`P_lo = 0`, `DPosIneq` vacuous) and on
design (a) `S` × T5 for `ρ ≥ 1/7` (`F234.tubeSn_valid`, `tubeSex_valid`).
Part of N6 (Lemma F.3 (iii) `nlem:mixing`, Proposition 12 (ii) `prop:charmix`). -/
theorem n6Cert_of_data (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hF : Data_F234.Certificate) {Plo : ℝ → ℝ} (h : N6Data Plo) : N6Cert 3 := by
  have hT5 := tubeT5_valid hF
  have hsubT5 : ∀ {a : ℝ}, 0 < a → Icc a (1707 / 10000) ⊆
      (tubeT5 Data_F234.rowsT5 Data_F234.θ₀T5 Data_F234.μT5 Data_F234.θ'T5 Data_F234.RT5).J :=
    fun ha _ hρ => ⟨ha.trans_le hρ.1, hρ.2⟩
  refine ⟨by norm_num, fun ρ hρ => ⟨_, _, hρ, hT5, hsubT5 (by norm_num), h.haz⟩, fun ρ hρ => ?_⟩
  rcases le_or_gt ρ (1 / 7) with h7 | h7
  · refine ⟨Icc (1113 / 10000) (1 / 7), tubeSn, _, fun _ => 0, ⟨hρ.1, h7⟩,
      tubeSn_valid hth, hT5, fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩,
      fun _ hx => ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num)⟩,
      fun _ _ => ⟨le_rfl, by norm_num⟩, fun _ _ p hp => absurd hp.2 (not_lt.2 hp.1), h.j3lo⟩
  · exact ⟨Icc (1 / 7) (1707 / 10000), tubeSex, _, Plo, ⟨h7.le, hρ.2⟩, tubeSex_valid hex, hT5,
      Icc_subset_Ici_self, hsubT5 (by norm_num), h.plo, h.dposhi, h.j3hi⟩

end RevealingRR.N6
