import RevealingRR.N7aInterface
import RevealingRR.SMProof
import RevealingRR.N7bCone
import RevealingRR.N7bX0

/-!
# N7(a), piece B: the band, its coefficients and the choice of `ε`

Paper labels: Proposition 12 `prop:charmix`, Proposition 8 `nprop:alleq`.

`bandData : BandDataStatement`: from the pointwise facts of piece C on `[0, p̄]`, the band
`v⁰_s + ε ≤ v⁰ ≤ m` with an explicit offset

    ε = min (min 1 (g₀/2)) (min ((V⁰_S(p̄) − v⁰_s(p̄))/2) (Φ₀/(2C + 1))),

where `g₀ = min (m − v⁰_s) > 0`, `Φ₀ = min Φ > 0` and `C` bounds
`|n₁| + |n₂| (2 |v⁰_s| + 1) + |dsdv| |v⁰_s′|` on `[0, p̄]` (compactness).

**Algebra.** `s = dsdv (v⁰ − v⁰_s)` (`N7b.slackM_eq`) and, new here,
`G_M = (dsdv + 1)(m − v⁰)` (`GM_eq_mG`, from `N7b.GM_eq_cone`); `dsdv = (b − a)/Z > 0`, so
`s > 0 ⇔ v⁰ > v⁰_s` and `G_M > 0 ⇔ v⁰ < m`. `m − v⁰_s = (e⁰_c − p a)/(dsdv + 1) > 0` since
`(e⁰_c − p a)(b − a) = F^{1,A} + p (1 − a)(b − a)` and `F^{1,A} = a′ F^p > 0`.

**Slack barrier.** The HJB numerator `N(p, v⁰) = n₀ + n₁ v⁰ + n₂ v⁰²` (`numM_poly`)
equals `Φ` on the slack curve (`numM_v0s`, from `N7b.PhiA_eq`), so
`N(p, v⁰_s + ε) + (1 − p) dsdv ε v⁰_s′ = Φ + ε (n₁ + n₂ (2 v⁰_s + ε) + (1 − p) dsdv v⁰_s′)
≥ Φ₀ − ε C > 0`, which is `mixRHS(p, v⁰_s + ε) < v⁰_s′`.

The regularity of the branch (continuity of `a, b, c, a′`) is `N7b.branchCont_of` under the
stable-manifold theorem `oneDimStableManifoldStatement` (proved, `SMProof.lean`).
-/

namespace RevealingRR.N7a

open Set RevealingRR RevealingRR.MainTheorem RevealingRR.N7b

noncomputable section

namespace Band

/-! ## Algebra of the band -/

/-- The numerator of `mixRHS`: the HJB right side `N(p, v⁰)` of the mixing phase (main text after
Proposition 12 `prop:charmix`). -/
def numM (ρ q w : ℝ) : ℝ :=
  e0M ρ q w ^ 2 / 2 + GM ρ q w * V0B ρ q - (ρ + GM ρ q w + q * E1A ρ q) * w

theorem mixRHS_eq_num (ρ q w : ℝ) :
    mixRHS ρ q w = -numM ρ q w / ((1 - q) * slackM ρ q w) := rfl

variable {ρ q : ℝ}

/-- `N(p, v⁰) = n₀ + n₁ v⁰ + n₂ v⁰²` (`G_M` affine in `v⁰`, `MainTheorem.GM_affine`). -/
theorem numM_poly (hN4 : VBar ρ q < V1B ρ q) (w : ℝ) :
    numM ρ q w = n0M ρ q + n1M ρ q * w + n2M ρ q * w ^ 2 := by
  have h := GM_affine (v := w) (w := 0) hN4
  simp only [numM, e0M, n0M, n1M, n2M, h]
  ring

/-- The slack is affine in `v⁰`: `s = s₀ + s₁ v⁰`. -/
theorem slackM_affine (hN4 : VBar ρ q < V1B ρ q) (w : ℝ) :
    slackM ρ q w = s0M ρ q + s1M ρ q * w := by
  have h := GM_affine (v := w) (w := 0) hN4
  simp only [slackM, e0M, s0M, s1M, h]
  ring

/-- `mixRHS` is the quadratic-over-linear field of piece A. -/
theorem mixRHS_ql (hN4 : VBar ρ q < V1B ρ q) (w : ℝ) :
    mixRHS ρ q w = qlField (n0M ρ) (n1M ρ) (n2M ρ) (fun q => 1 - q) (s0M ρ) (s1M ρ) q w := by
  rw [mixRHS_eq_num, numM_poly hN4, slackM_affine hN4]
  rfl

/-- On the slack curve the HJB numerator is `Φ` (`N7b.PhiA_eq`). -/
theorem numM_v0s (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    numM ρ q (v0s ρ q) = PhiA ρ q := by
  have hG : GM ρ q (v0s ρ q) = e0c ρ q - q * E1A ρ q := by
    rw [GM_eq_cone hZ hba, slackM_eq hZ hba]
    ring
  have he : e0M ρ q (v0s ρ q) = e0c ρ q := by
    simp only [e0M, V1A, v0s]
    ring
  rw [PhiA_eq hba]
  unfold numM
  rw [hG, he]
  simp only [V0B]
  ring

/-- **The hazard is affine with zero on `m`**:
`G_M(p, v⁰) = (dsdv + 1)(m(p) − v⁰)`. -/
theorem GM_eq_mG (hZ : 0 < Zq ρ q) (hba : 0 < E1B ρ q - E1A ρ q) (w : ℝ) :
    GM ρ q w = (dsdv ρ q + 1) * (mG ρ q - w) := by
  have hd : 0 < dsdv ρ q := div_pos hba hZ
  have hd0 : dsdv ρ q ≠ 0 := hd.ne'
  have hd1 : dsdv ρ q + 1 ≠ 0 := by linarith
  rw [GM_eq_cone hZ.ne' hba.ne', slackM_eq hZ.ne' hba.ne']
  simp only [mG, v0s]
  field_simp
  ring

/-- `m − v⁰_s = (e⁰_c − p a)/(dsdv + 1)`. -/
theorem mG_sub_v0s : mG ρ q - v0s ρ q = (e0c ρ q - q * E1A ρ q) / (dsdv ρ q + 1) := by
  simp only [mG, v0s]
  ring

/-- `e⁰_c − p a > 0` on the branch: `(e⁰_c − p a)(b − a) = F^{1,A} + p (1 − a)(b − a)`. -/
theorem e0c_sub_pos (hq : 0 ≤ q) (ha1 : E1A ρ q < 1) (hba : 0 < E1B ρ q - E1A ρ q)
    (hF : 0 < F1Aq ρ q) : 0 < e0c ρ q - q * E1A ρ q := by
  have hba0 : E1B ρ q - E1A ρ q ≠ 0 := hba.ne'
  have h : e0c ρ q - q * E1A ρ q = q * (1 - E1A ρ q) + F1Aq ρ q / (E1B ρ q - E1A ρ q) := by
    unfold e0c e0cN F1Aq Asymmetric.F1A
    field_simp
    ring
  rw [h]
  have h1 := mul_nonneg hq (sub_nonneg.2 ha1.le)
  have h2 := div_pos hF hba
  linarith

/-! ## Continuity on `[0, p̄]` -/

section Cont

variable {pb : ℝ} (hP : PointFacts ρ pb)
include hP

theorem branchCont : BranchCont ρ (Icc 0 pb) :=
  branchCont_of oneDimStableManifoldStatement hP.rho_pos hP.reg

theorem cont_slopeB : ContinuousOn (slopeB ρ) (Icc 0 pb) := by
  have hB := branchCont hP
  have cA := hB.cA
  have cB := hB.cB
  have c0 := hB.c0B
  have h1 : ContinuousOn (fun y => Asymmetric.F1B ρ (E1A ρ y) (E1B ρ y) (E0B ρ y) y)
      (Icc 0 pb) := by
    unfold Asymmetric.F1B; fun_prop
  have h2 : ContinuousOn (fun y => Asymmetric.Fp ρ (E1A ρ y) (E1B ρ y) (E0B ρ y) y)
      (Icc 0 pb) := by
    unfold Asymmetric.Fp; fun_prop
  exact h1.div h2 fun q hq => (hP.Fp_pos q hq).ne'

/-- Continuity on `[0, p̄]` of the band coefficients, of `v⁰_s`, `m`, `dsdv` and `v⁰_s′`. -/
theorem cont :
    ContinuousOn (n0M ρ) (Icc 0 pb) ∧ ContinuousOn (n1M ρ) (Icc 0 pb) ∧
      ContinuousOn (n2M ρ) (Icc 0 pb) ∧ ContinuousOn (s0M ρ) (Icc 0 pb) ∧
      ContinuousOn (s1M ρ) (Icc 0 pb) ∧ ContinuousOn (v0s ρ) (Icc 0 pb) ∧
      ContinuousOn (mG ρ) (Icc 0 pb) ∧ ContinuousOn (dsdv ρ) (Icc 0 pb) ∧
      ContinuousOn (v0sD ρ) (Icc 0 pb) := by
  have hB := branchCont hP
  have cA := hB.cA
  have cB := hB.cB
  have c0 := hB.c0B
  have cS := hB.cS
  have cSB := cont_slopeB hP
  have hid : ∀ t ∈ Icc 0 pb, (fun q : ℝ => q) t ∈ Icc 0 pb := fun t ht => ht
  have cid : ContinuousOn (fun q : ℝ => q) (Icc 0 pb) := continuousOn_id
  have cVA : ContinuousOn (V1A ρ) (Icc 0 pb) := hB.cVA cid hid
  have cV0B : ContinuousOn (V0B ρ) (Icc 0 pb) := hB.cV0B cid hid
  have cg : ContinuousOn (gmSlope ρ) (Icc 0 pb) := hB.cg1 cid hid
  have cG0 : ContinuousOn (fun q => GM ρ q 0) (Icc 0 pb) := hB.cGM cid hid continuousOn_const
  have hba : ∀ q ∈ Icc 0 pb, E1B ρ q - E1A ρ q ≠ 0 := fun q hq =>
    (sub_pos.2 (hP.bounds q hq).2.1).ne'
  have hZ : ∀ q ∈ Icc 0 pb, Zq ρ q ≠ 0 := fun q hq => (hP.reg q hq).2.ne'
  have cBA : ContinuousOn (fun q => E1B ρ q - E1A ρ q) (Icc 0 pb) := cB.sub cA
  have cN : ContinuousOn (e0cN ρ) (Icc 0 pb) := by unfold e0cN; fun_prop
  have cND : ContinuousOn (e0cND ρ) (Icc 0 pb) := by unfold e0cND; fun_prop
  have cZ : ContinuousOn (Zq ρ) (Icc 0 pb) := by unfold Zq; fun_prop
  have cv : ContinuousOn (v0s ρ) (Icc 0 pb) := (continuousOn_const.sub cA).sub (cN.div cBA hba)
  have cd : ContinuousOn (dsdv ρ) (Icc 0 pb) := cBA.div cZ hZ
  have hd1 : ∀ q ∈ Icc 0 pb, dsdv ρ q + 1 ≠ 0 := fun q hq => by
    have := div_pos (sub_pos.2 (hP.bounds q hq).2.1) (hP.reg q hq).2
    exact (by unfold dsdv; linarith : (0 : ℝ) < dsdv ρ q + 1).ne'
  have cm : ContinuousOn (mG ρ) (Icc 0 pb) :=
    cv.add (((((continuousOn_const.sub cA).sub cv).sub (cid.mul cA))).div
      (cd.add continuousOn_const) hd1)
  have ceD : ContinuousOn (e0cD ρ) (Icc 0 pb) :=
    ((cND.mul cBA).sub (cN.mul (cSB.sub cS))).div (cBA.pow 2)
      fun q hq => pow_ne_zero 2 (hba q hq)
  refine ⟨?_, ?_, ?_, ?_, ?_, cv, cm, cd, cS.neg.sub ceD⟩
  · exact ((cVA.pow 2).div_const 2).add (cG0.mul cV0B)
  · exact ((cVA.neg.add (cg.mul cV0B)).sub ((continuousOn_const.add cG0).add (cid.mul cA)))
  · exact continuousOn_const.sub cg
  · exact (cVA.sub (cid.mul cA)).sub cG0
  · exact continuousOn_const.sub cg

end Cont

end Band

open Band in
/-- **Piece B** (with the fixed offset `ε` of the module header; Proposition 12 `prop:charmix`,
Proposition 8 `nprop:alleq`): the band
`v⁰_s + ε ≤ v⁰ ≤ m` on `[0, p̄]`, its coefficients and the slack barrier. -/
theorem bandData : BandDataStatement := by
  intro ρ pb hP
  have hpb0 : (0 : ℝ) ≤ pb := hP.pb_pos.le
  have hne : (Icc (0 : ℝ) pb).Nonempty := nonempty_Icc.2 hpb0
  have hpb1 : pb < 1 := by linarith [hP.pb_lt_eighth]
  have hq1 : ∀ q ∈ Icc (0 : ℝ) pb, q < 1 := fun q hq => lt_of_le_of_lt hq.2 hpb1
  -- pointwise facts
  have hZ : ∀ q ∈ Icc (0 : ℝ) pb, 0 < Zq ρ q := fun q hq => (hP.reg q hq).2
  have hba : ∀ q ∈ Icc (0 : ℝ) pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (hP.bounds q hq).2.1
  have hd : ∀ q ∈ Icc (0 : ℝ) pb, 0 < dsdv ρ q := fun q hq => div_pos (hba q hq) (hZ q hq)
  have hN4 : ∀ q ∈ Icc (0 : ℝ) pb, VBar ρ q < V1B ρ q := fun q hq => Zq_pos_iff.1 (hZ q hq)
  have hGM : ∀ q ∈ Icc (0 : ℝ) pb, ∀ w, GM ρ q w = (dsdv ρ q + 1) * (mG ρ q - w) :=
    fun q hq w => GM_eq_mG (hZ q hq) (hba q hq) w
  have hsl : ∀ q ∈ Icc (0 : ℝ) pb, ∀ w, slackM ρ q w = dsdv ρ q * (w - v0s ρ q) :=
    fun q hq w => slackM_eq (hZ q hq).ne' (hba q hq).ne'
  have hgap : ∀ q ∈ Icc (0 : ℝ) pb, 0 < mG ρ q - v0s ρ q := by
    intro q hq
    have hb := hP.bounds q hq
    have hS : 0 < slopeA ρ q := by
      have h := hZ q hq
      unfold Zq at h
      have := hba q hq
      have := hq1 q hq
      exact pos_of_mul_pos_right (by linarith : 0 < (1 - q) * slopeA ρ q) (by linarith)
    have hF : 0 < F1Aq ρ q := by
      have hFp := hP.Fp_pos q hq
      have : F1Aq ρ q = slopeA ρ q * Fpq ρ q := by
        rw [show slopeA ρ q = F1Aq ρ q / Fpq ρ q from rfl, div_mul_cancel₀ _ hFp.ne']
      rw [this]
      exact mul_pos hS hFp
    rw [mG_sub_v0s]
    have := hd q hq
    exact div_pos (e0c_sub_pos hq.1 (by linarith [hb.2.2.1]) (hba q hq) hF) (by linarith)
  have hPhi : ∀ q ∈ Icc (0 : ℝ) pb,
      PhiA ρ q = n0M ρ q + n1M ρ q * v0s ρ q + n2M ρ q * v0s ρ q ^ 2 := fun q hq => by
    rw [← numM_v0s (hZ q hq).ne' (hba q hq).ne', numM_poly (hN4 q hq)]
  -- continuity
  obtain ⟨c_n0, c_n1, c_n2, c_s0, c_s1, c_lo, c_hi, c_d, c_vD⟩ := cont hP
  -- compactness constants
  obtain ⟨qd, hqd, hmind⟩ := isCompact_Icc.exists_isMinOn hne c_d
  obtain ⟨qg, hqg, hming⟩ := isCompact_Icc.exists_isMinOn hne (c_hi.sub c_lo)
  have cPhi : ContinuousOn (fun q => n0M ρ q + n1M ρ q * v0s ρ q + n2M ρ q * v0s ρ q ^ 2)
      (Icc 0 pb) := (c_n0.add (c_n1.mul c_lo)).add (c_n2.mul (c_lo.pow 2))
  obtain ⟨qf, hqf, hminf⟩ := isCompact_Icc.exists_isMinOn hne cPhi
  have cM : ContinuousOn (fun q => |n1M ρ q| + |n2M ρ q| * (2 * |v0s ρ q| + 1) +
      |dsdv ρ q| * |v0sD ρ q|) (Icc 0 pb) :=
    (c_n1.abs.add (c_n2.abs.mul ((continuousOn_const.mul c_lo.abs).add continuousOn_const))).add
      (c_d.abs.mul c_vD.abs)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cM
  rw [isMinOn_iff] at hmind hming hminf
  simp only [Pi.sub_apply] at hming
  set d₀ := dsdv ρ qd with hd₀
  set g₀ := mG ρ qg - v0s ρ qg with hg₀
  set Φ₀ := n0M ρ qf + n1M ρ qf * v0s ρ qf + n2M ρ qf * v0s ρ qf ^ 2 with hΦ₀
  have hd₀pos : 0 < d₀ := hd qd hqd
  have hg₀pos : 0 < g₀ := hgap qg hqg
  have hΦ₀pos : 0 < Φ₀ := by rw [hΦ₀, ← hPhi qf hqf]; exact hP.Phi_pos qf hqf
  have hMC : ∀ q ∈ Icc (0 : ℝ) pb,
      |n1M ρ q| + |n2M ρ q| * (2 * |v0s ρ q| + 1) + |dsdv ρ q| * |v0sD ρ q| ≤ C := by
    intro q hq
    have := hC q hq
    rw [Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (left_mem_Icc.2 hpb0))
  -- the junction is strictly inside the open band
  have hJ2 : 0 < V0S ρ pb - v0s ρ pb := by
    have h := hP.J2
    have hpbm : pb ∈ Icc (0 : ℝ) pb := right_mem_Icc.2 hpb0
    rw [hsl pb hpbm] at h
    exact pos_of_mul_pos_right h (hd pb hpbm).le
  have hJ1 : V0S ρ pb < mG ρ pb := by
    have h := hP.J1
    have hpbm : pb ∈ Icc (0 : ℝ) pb := right_mem_Icc.2 hpb0
    rw [hGM pb hpbm] at h
    have := pos_of_mul_pos_right h (by linarith [hd pb hpbm])
    linarith
  -- the offset `ε`
  set ε := min (min 1 (g₀ / 2)) (min ((V0S ρ pb - v0s ρ pb) / 2) (Φ₀ / (2 * C + 1))) with hε
  have hC1 : 0 < 2 * C + 1 := by linarith
  have hεpos : 0 < ε := by
    rw [hε]
    refine lt_min (lt_min one_pos (by linarith)) (lt_min (by linarith) (div_pos hΦ₀pos hC1))
  have hε1 : ε ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hεg : ε ≤ g₀ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hεJ : ε ≤ (V0S ρ pb - v0s ρ pb) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hεΦ : ε ≤ Φ₀ / (2 * C + 1) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, ⟨hεpos, c_n0, c_n1, c_n2, c_s0, c_s1, c_lo, c_hi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- lo_lt_hi
    intro q hq
    have := hming q hq
    linarith
  · -- sigma
    refine ⟨(1 - pb) * d₀ * ε, mul_pos (mul_pos (by linarith) hd₀pos) hεpos, ?_⟩
    intro q hq w hw
    rw [← slackM_affine (hN4 q hq), hsl q hq]
    have h1 : 1 - pb ≤ 1 - q := by linarith [hq.2]
    have h2 : d₀ ≤ dsdv ρ q := hmind q hq
    have h3 : ε ≤ w - v0s ρ q := by linarith [hw.1]
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul h1 h2 hd₀pos.le (by linarith [hq1 q hq])) h3 hεpos.le
      (mul_nonneg (by linarith [hq1 q hq]) (hd q hq).le)
  · -- ql
    intro q hq w
    exact mixRHS_ql (hN4 q hq) w
  · -- slack_pos
    intro q hq w hw
    rw [hsl q hq]
    exact mul_pos (hd q hq) (by linarith)
  · -- GM_pos
    intro q hq w hw
    rw [hGM q hq]
    exact mul_pos (by linarith [hd q hq]) (by linarith)
  · -- GM_nonneg
    intro q hq w hw
    rw [hGM q hq]
    exact mul_nonneg (by linarith [hd q hq]) (by linarith)
  · -- slack_barrier
    intro q hq
    have hdq := hd q hq
    have h1q : 0 < 1 - q := by linarith [hq1 q hq]
    have hden : 0 < (1 - q) * slackM ρ q (v0s ρ q + ε) := by
      rw [hsl q hq]
      exact mul_pos h1q (mul_pos hdq (by linarith))
    rw [mixRHS_eq_num, div_lt_iff₀ hden, numM_poly (hN4 q hq), hsl q hq]
    -- `N(v⁰_s + ε) = Φ + ε T`
    set T := n1M ρ q + n2M ρ q * (2 * v0s ρ q + ε) + v0sD ρ q * (1 - q) * dsdv ρ q with hT
    have hTC : |T| ≤ C := by
      refine le_trans ?_ (hMC q hq)
      have ha : |n2M ρ q * (2 * v0s ρ q + ε)| ≤ |n2M ρ q| * (2 * |v0s ρ q| + 1) := by
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hεpos]
        linarith
      have hb : |v0sD ρ q * (1 - q) * dsdv ρ q| ≤ |dsdv ρ q| * |v0sD ρ q| := by
        rw [abs_mul, abs_mul, abs_of_pos h1q]
        have h1 : 1 - q ≤ 1 := by linarith [hq.1]
        have hp := mul_nonneg (abs_nonneg (v0sD ρ q)) (abs_nonneg (dsdv ρ q))
        rw [show |v0sD ρ q| * (1 - q) * |dsdv ρ q| = (1 - q) * (|v0sD ρ q| * |dsdv ρ q|) by ring,
          mul_comm |dsdv ρ q|]
        exact mul_le_of_le_one_left hp h1
      calc |T| ≤ |n1M ρ q + n2M ρ q * (2 * v0s ρ q + ε)| + |v0sD ρ q * (1 - q) * dsdv ρ q| :=
            abs_add_le _ _
        _ ≤ |n1M ρ q| + |n2M ρ q * (2 * v0s ρ q + ε)| + |v0sD ρ q * (1 - q) * dsdv ρ q| := by
            linarith [abs_add_le (n1M ρ q) (n2M ρ q * (2 * v0s ρ q + ε))]
        _ ≤ _ := by linarith
    have hkey : n0M ρ q + n1M ρ q * (v0s ρ q + ε) + n2M ρ q * (v0s ρ q + ε) ^ 2 +
        v0sD ρ q * ((1 - q) * (dsdv ρ q * (v0s ρ q + ε - v0s ρ q))) = PhiA ρ q + ε * T := by
      rw [hPhi q hq, hT]
      ring
    have hΦq : Φ₀ ≤ PhiA ρ q := by rw [hPhi q hq]; exact hminf q hq
    have hεT : -(ε * C) ≤ ε * T := by
      have := neg_abs_le T
      nlinarith
    have hεC : ε * (2 * C + 1) ≤ Φ₀ := (le_div_iff₀ hC1).1 hεΦ
    have : 0 < PhiA ρ q + ε * T := by nlinarith
    linarith
  · -- junction
    exact ⟨by linarith, hJ1⟩

end

end RevealingRR.N7a
