import RevealingRR.N7bC1Tube
import RevealingRR.N7bTubeRho

/-!
# N7(b) by tubes, stage 2: the v0-barrier and the source property through `p*_{BA}`

V1′, V2′, S′; interface `N7bTubeInterface.lean` §1 (`tslopeB`, `v0sDT`, `crossVT`, `VConeData`,
`VConeCert`), §5 (`NoRandVConeStatement`), §7 (`VConePiece1`, `SourcePiece1`, their
statements). All three are steps of N7(b) in the proof of Proposition 8 `nprop:alleq`, through
Lemma F.3 `nlem:mixing` (i) and (iv).

Stage 1 needed windows at `p*_{BA}` because Lean's slopes `F/F^p` are `0/0` there. Here:
* **true derivative of `E^{1,B}_A`** through `p*_{BA}` (`hasDerivAt_E1B_true`, a copy of
  `N7b.hasDerivAt_E1A_true` via the one-sided extension `hasDerivAt_of_tendsto_slope`), hence of
  `v⁰_s` with derivative `v0sDT` (`hasDerivAt_v0s_true`). The true derivative of `E^{0,B}_A` is
  not needed: `v⁰_s` involves `E^{1,A}_A`, `E^{1,B}_A` only.
* **V2′** `noRandVCone : NoRandVConeStatement`: the argument of `N7bT.noRandVConeReg` with every
  slope the true one (`ZqT`, `dsdvT`, `slackMT`, `GMT`; `G_eq_GMT`, `restartT`, `GMT_eq_cone`), so
  the region may contain `p*_{BA}`. Fields of `VConeData` used: `pv_nonneg`, `pv_lt`, `entry`,
  `N4`, `cross`, `GMtop` (as stage 1; `m_pos`, `slack_pos`, `GM_junction`, `G0` are not used).
* **V1′** `vconePiece1 : VConePiece1Statement`: piece E1 (`C1PriorStatement`) puts
  `stA6 = (a, b, c, a′, b′, c′)` with the true slopes in the cube, so the stage-2 fields at the
  cube point `stA6` are the `VConeData` fields (definitional, and `crossVT_eqGS` for the crossing
  rate). `b > a` is taken from `D4ii.xA_bounds`, not from the region field.
* **S′** `sourcePiece1 : SourcePiece1Statement`: at `P = p*_{BA}` the eigenvector slopes of
  `N7b.TrueSlopes` are `aStar`, `bStar`, `cStar` (`trueSlopes_tslope`): the stable eigenvalue is
  unique (`Asymmetric.lem_uniquenu1p`) and an eigenvector for a negative eigenvalue has `μ_p ≠ 0`
  (`Asymmetric.lem_nunu1p`), so two such eigenvectors have the same ratios (`eig_ratio_eq`).
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.D4ii
  RevealingRR.N7b

noncomputable section

namespace VConeT

/-! ## 1. True derivatives through `p*_{BA}` -/

/-- **One-sided derivative extension** (as in `N7b.hasDerivAt_E1A_true`): if `f` is continuous at
`P ∈ (0, 1)`, has derivative `s y` at every `y ∈ (0, 1) \ {P}`, and `s → L` at `P`, then
`f′(P) = L`. -/
theorem hasDerivAt_of_tendsto_slope {f s : ℝ → ℝ} {P L : ℝ} (hP0 : 0 < P) (hP1 : P < 1)
    (hreg : ∀ y, 0 < y → y < 1 → y ≠ P → HasDerivAt f (s y) y) (hc : ContinuousAt f P)
    (hT : Tendsto s (𝓝[≠] P) (𝓝 L)) : HasDerivAt f L P := by
  have hR : HasDerivWithinAt f L (Ici P) P := by
    refine hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo P 1)
      (fun y hy => (hreg y (hP0.trans hy.1) hy.2 hy.1.ne').differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt (Ioo_mem_nhdsGT hP1) ?_
    refine (hT.mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hP1] with y hy
    exact (hreg y (hP0.trans hy.1) hy.2 hy.1.ne').deriv.symm
  have hL : HasDerivWithinAt f L (Iic P) P := by
    refine hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo 0 P)
      (fun y hy => (hreg y hy.1 (hy.2.trans hP1) hy.2.ne).differentiableAt.differentiableWithinAt)
      hc.continuousWithinAt (Ioo_mem_nhdsLT hP0) ?_
    refine (hT.mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hP0] with y hy
    exact (hreg y hy.1 (hy.2.trans hP1) hy.2.ne).deriv.symm
  have := hR.union hL
  rwa [Ici_union_Iic, hasDerivWithinAt_univ] at this

/-- `F^{1,B}/F^p → bStar` at `p*_{BA}` (tangency from both sides, `N7b.tangent_both`). -/
theorem slopeB_tendsto {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (N7b.slopeB ρ) (𝓝[≠] pStarA ρ) (𝓝 (bStar ρ)) := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  obtain ⟨μ, -, -, -, -, htan⟩ := N7b.tangent_both hSM hρ
  have hT : Tendsto (N7b.slopeB ρ) (𝓝[≠] pStarA ρ) (𝓝 (μ 1 / μ 3)) := by
    refine (htan 1).congr' ?_
    filter_upwards [inter_mem_nhdsWithin {pStarA ρ}ᶜ
      (Ioo_mem_nhds (pStarA_pos hρ) (pStarA_lt_one hρ))] with q hq
    rw [N7b.field_xA hSM hρ hq.2.1.le hq.2.2]
    simp [N7b.slopeB, N7b.Fpq]
  rwa [show bStar ρ = μ 1 / μ 3 from hT.limUnder_eq]

/-- **`E^{1,B}_A` is differentiable on `(0, 1)` with derivative `tslopeB`**, through `p*_{BA}`
(the copy of `N7b.hasDerivAt_E1A_true` for `b`). -/
theorem hasDerivAt_E1B_true {ρ q : ℝ} (hρ : 0 < ρ) (hq0 : 0 < q) (hq1 : q < 1) :
    HasDerivAt (E1B ρ) (tslopeB ρ q) q := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have hreg : ∀ y, 0 < y → y < 1 → y ≠ pStarA ρ → HasDerivAt (E1B ρ) (N7b.slopeB ρ y) y :=
    fun y h0 h1 hne => (hasDeriv_E1B hSM hρ ⟨h0.le, h1, hne⟩).hasDerivAt (Ici_mem_nhds h0)
  by_cases hq : q = pStarA ρ
  · subst hq
    rw [show tslopeB ρ (pStarA ρ) = bStar ρ by simp [tslopeB]]
    exact hasDerivAt_of_tendsto_slope hq0 hq1 hreg
      ((xA_coord_contOn hSM hρ 1 (by norm_num : (19 / 20 : ℝ) < 1)).continuousAt
        (Icc_mem_nhds hq0 ((pStarA_lt_pStarS hρ).trans (pStarS_lt_19_20 hρ))))
      (slopeB_tendsto hρ)
  · rw [show tslopeB ρ q = N7b.slopeB ρ q by simp [tslopeB, hq]]
    exact hreg q hq0 hq1 hq

/-- **`v⁰_s` is differentiable on `(0, 1)` with derivative `v0sDT`** (wherever `b ≠ a`), through
`p*_{BA}` (stage 1 had `N7b.hasDeriv_v0s` off `p*_{BA}` only). -/
theorem hasDerivAt_v0s_true {ρ q : ℝ} (hρ : 0 < ρ) (hq0 : 0 < q) (hq1 : q < 1)
    (hba : E1B ρ q - E1A ρ q ≠ 0) : HasDerivAt (v0s ρ) (v0sDT ρ q) q := by
  have ha := hasDerivAt_E1A_true RevealingRR.oneDimStableManifoldStatement hρ hq0 hq1
  have hb := hasDerivAt_E1B_true hρ hq0 hq1
  have hid : HasDerivAt (fun x : ℝ => x) 1 q := hasDerivAt_id' q
  have hN : HasDerivAt (e0cN ρ) (e0cNDT ρ q) q := by
    have := (((ha.pow 2).div_const 2).sub (ha.const_sub 1 |>.const_mul ρ)).sub
      ((hid.mul ha).mul (hb.const_sub 1))
    unfold e0cN
    refine this.congr_deriv ?_
    simp only [e0cNDT, Pi.mul_apply]
    push_cast
    ring
  have hc := hN.div (hb.sub ha) hba
  have := ha.const_sub 1 |>.sub hc
  unfold v0s e0c
  refine this.congr_deriv ?_
  simp only [v0sDT, e0cDT, Pi.sub_apply]

/-! ## 2. The slack and the crossing rate with the true slope -/

/-- `slackMT = dsdvT · (v − v⁰_s)` (`N7b.slackM_eq` with the true slope). -/
theorem slackMT_eq_dsdvT {ρ q v : ℝ} (hZ : ZqT ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    slackMT ρ q v = dsdvT ρ q * (v - v0s ρ q) := by
  have hden : VBarT ρ q - V1B ρ q ≠ 0 := by
    have : VBarT ρ q - V1B ρ q = -ZqT ρ q := by simp only [VBarT, V1A, V1B, ZqT]; ring
    rw [this]; exact neg_ne_zero.2 hZ
  simp only [slackMT, GMT, thetaMix, e0M, dsdvT, v0s, e0c, e0cN]
  simp only [VBarT, V1A, V1B, ZqT] at hden hZ ⊢
  field_simp
  ring

/-- **The crossing rate at the true state with the true slopes is `crossVGS`** (the
stage-2 form of `PieceV1.crossVT_eq`, now also at `p*_{BA}`): with `Z > 0`, `b > a`, the
slack on the barrier top is `k β` (`slackMT_eq_dsdvT`, `β = m (q − p_v)`) and
`G_M = e⁰_c − q a − β (k + 1)` (`GMT_eq_cone`). -/
theorem crossVT_eqGS {ρ m pv q : ℝ} (hZ : 0 < ZqT ρ q) (hba : 0 < E1B ρ q - E1A ρ q) :
    crossVT ρ m pv q =
      crossVGS ρ m pv q (E1A ρ q) (E1B ρ q) (E0B ρ q) (tslopeA ρ q) (tslopeB ρ q) := by
  have hZ' : ZqT ρ q ≠ 0 := hZ.ne'
  have hk : dsdvT ρ q ≠ 0 := div_ne_zero hba.ne' hZ'
  have hslack : slackMT ρ q (vTop ρ m pv q) = dsdvT ρ q * (m * (q - pv)) := by
    rw [slackMT_eq_dsdvT hZ' hba.ne']
    unfold vTop
    ring
  have hGM : GMT ρ q (vTop ρ m pv q) =
      e0c ρ q - q * E1A ρ q - m * (q - pv) * (dsdvT ρ q + 1) := by
    rw [GMT_eq_cone hZ' hba.ne', hslack]
    field_simp
  unfold crossVT FvT
  rw [hGM, hslack]
  change _ = -(((1 - E1A ρ q) - (v0s ρ q + m * (q - pv))) ^ 2 / 2 +
      (e0c ρ q - q * E1A ρ q - (m * (q - pv)) * (dsdvT ρ q + 1)) * (1 - E1B ρ q - E0B ρ q) -
      (ρ + (e0c ρ q - q * E1A ρ q - (m * (q - pv)) * (dsdvT ρ q + 1)) + q * E1A ρ q) *
        (v0s ρ q + m * (q - pv))) -
    (v0sDT ρ q + m) * ((1 - q) * (dsdvT ρ q * (m * (q - pv))))
  simp only [e0M, V1A, V0B, vTop]

/-! ## 3. The true slopes at `p*_{BA}` are unique -/

/-- **Two stable eigenvectors of `J_A` have the same ratios** (Lemmas SE.1 `lem:uniquenu1p`,
SE.8 `lem:nunu1p`): both eigenvalues are the unique non-positive one, and `μ/μ_p − ν/ν_p` is an
eigenvector for it with `p`-component `0` unless it vanishes. -/
theorem eig_ratio_eq {ρ : ℝ} (hρ : 0 < ρ) {μ ν : Fin 4 → ℝ} {l l' : ℝ} (hl : l < 0)
    (hμ3 : μ 3 ≠ 0)
    (hμ : (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
      l • μ)
    (hl' : l' < 0) (hν3 : ν 3 ≠ 0)
    (hν : (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec ν =
      l' • ν) :
    ∀ i, μ i / μ 3 = ν i / ν 3 := by
  set A := Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2
  have hc := critA_spec hρ
  obtain ⟨l₁, -, -, huniq, -⟩ := Asymmetric.lem_uniquenu1p hρ hc
  have hev : ∀ (w : Fin 4 → ℝ) (k : ℝ), w 3 ≠ 0 → A.mulVec w = k • w →
      Module.End.HasEigenvalue (Matrix.toLin' A) k := by
    intro w k hw h
    rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
    refine ⟨w, ?_, fun h0 => hw (by rw [h0]; rfl)⟩
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact h
  have hll : l' = l := (huniq l' hl'.le (hev ν l' hν3 hν)).trans
    (huniq l hl.le (hev μ l hμ3 hμ)).symm
  set w : Fin 4 → ℝ := (μ 3)⁻¹ • μ - (ν 3)⁻¹ • ν with hwdef
  have hw : A.mulVec w = l • w := by
    rw [hwdef, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hμ, hν, hll, smul_sub,
      smul_comm l (μ 3)⁻¹, smul_comm l (ν 3)⁻¹]
  have hw3 : w 3 = 0 := by
    simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hμ3,
      inv_mul_cancel₀ hν3, sub_self]
  have hw0 : w = 0 := by
    by_contra h
    exact (Asymmetric.lem_nunu1p hρ hc hl h hw).1 hw3
  intro i
  have := congrFun hw0 i
  simp only [hwdef, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
  rw [div_eq_inv_mul, div_eq_inv_mul]
  linarith

/-- **`N7b.TrueSlopes` are the true slopes `tslopeA`, `tslopeB`, `tslope0B`** (interface §7, S′):
`F/F^p` off `p*_{BA}`; at `p*_{BA}` the ratios of a stable eigenvector, which are `aStar`,
`bStar`, `cStar` (`trueSlopes_eq`, `eig_ratio_eq`). -/
theorem trueSlopes_tslope {ρ P a1 b1 c1 : ℝ} (hρ : 0 < ρ) (hT : N7b.TrueSlopes ρ P a1 b1 c1) :
    a1 = N7b.tslopeA ρ P ∧ b1 = tslopeB ρ P ∧ c1 = tslope0B ρ P := by
  rcases hT with ⟨hne, rfl, rfl, rfl⟩ | ⟨rfl, μ, l, hl, hμ3, heig, rfl, rfl, rfl⟩
  · simp [N7b.tslopeA, tslopeB, tslope0B, hne]
  · obtain ⟨ν, l', hl', hν3, heig', ha, hb, hc⟩ := trueSlopes_eq hρ
    have hr := eig_ratio_eq hρ hl hμ3 heig hl' hν3 heig'
    simp only [N7b.tslopeA, tslopeB, tslope0B, ite_true, ha, hb, hc]
    exact ⟨hr 0, hr 1, hr 2⟩

end VConeT

open VConeT

/-! ## 4. V2′: the v0-barrier through `p*_{BA}` -/

/-- **V2′: the v0-barrier excludes randomizing equilibrium paths, stage 2** (N7(b) in the proof of
Proposition 8 `nprop:alleq`; Lemma F.3 `nlem:mixing` (iv); the barrier argument). For `ρ > 0`,
`VConeCert ρ` (`D(p*_S) ≠ 0`, and every zero `p̄ ∈ [0, p*_S)` of `D` has a v0-barrier
`VConeData ρ p̄ p_v m`, whose region may contain `p*_{BA}`) gives `NoRandStop ρ`. The proof of `noRandVConeReg` with the true slopes:
`G = G_M` by `G_eq_GMT` (at `p > 0`; at `p = 0 ≠ p*_{BA}` by `G_eq_GM`), the restart by
`restartT`, `G_M` by `GMT_eq_cone`, `d/dt v⁰_s(p)` by `hasDerivAt_v0s_true`. Premises consumed:
`N7b.junction`, `N7b.junction_lt` (both use `hstop`), `IsEqPath.v0_deriv`, `IsEqPath.notIR`, the
stable-manifold theorem `oneDimStableManifoldStatement` (also through `tangent_both`). -/
theorem noRandVCone : NoRandVConeStatement := by
  intro ρ hρ hC p E0 E1 G v0 v1 hP hrand hstop
  have hSM : OneDimStableManifoldStatement := oneDimStableManifoldStatement
  obtain ⟨hDS, hC⟩ := hC
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t)
  set pb := p T
  obtain ⟨pv, m, hd⟩ := hC pb ⟨hp0.le, hpTS⟩ hDT
  have hE := hP.path
  have hB := hE.belief
  have hpb19 : pb < 19 / 20 := hpTS.trans (pStarS_lt_19_20 hρ)
  have hpb1 : pb < 1 := by linarith
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hppos : ∀ t, 0 < t → 0 < p t := fun t ht => hB.pos_of_G_lt hP.notIR ht
  have hp00 : p 0 = 0 := hB.init
  -- the region `[p_v, p̄]` (may contain `p*_{BA}`): `b > a`, N4 with the true slope, `k > 0`
  have hR0 : ∀ q ∈ Icc pv pb, q ∈ Icc 0 pb := fun q hq => ⟨hd.pv_nonneg.trans hq.1, hq.2⟩
  have hba : ∀ q ∈ Icc 0 pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (xA_bounds hSM hρ hq.1 (hq.2.trans_lt hpb1)).1
  have hZ : ∀ q ∈ Icc pv pb, 0 < ZqT ρ q := hd.N4
  have hk : ∀ q ∈ Icc pv pb, 0 < dsdvT ρ q := fun q hq => div_pos (hba q (hR0 q hq)) (hZ q hq)
  have hsl : ∀ q ∈ Icc pv pb, ∀ v, slackMT ρ q v = dsdvT ρ q * (v - v0s ρ q) := fun q hq _ =>
    slackMT_eq_dsdvT (hZ q hq).ne' (hba q (hR0 q hq)).ne'
  -- `G_M > 0` below the barrier's top (`G_M` is decreasing in `v⁰`; `GMtop`)
  have hGMreg : ∀ q ∈ Icc pv pb, ∀ v, v ≤ vTop ρ m pv q → 0 < GMT ρ q v := by
    intro q hq v hv
    have hkq := hk q hq
    have hk0 : dsdvT ρ q ≠ 0 := hkq.ne'
    have hv' : v - v0s ρ q ≤ m * (q - pv) := by simp only [vTop] at hv; linarith
    have h1 : slackMT ρ q v * (1 + 1 / dsdvT ρ q) ≤ m * (q - pv) * (dsdvT ρ q + 1) := by
      rw [hsl q hq v]
      have : dsdvT ρ q * (v - v0s ρ q) * (1 + 1 / dsdvT ρ q) =
          (v - v0s ρ q) * (dsdvT ρ q + 1) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hv' (by linarith)
    have h2 := hd.GMtop q hq
    rw [GMT_eq_cone (hZ q hq).ne' (hba q (hR0 q hq)).ne']
    linarith
  -- continuity on `[0, T]` (the branch is continuous through `p*_{BA}`)
  have hX : (19 / 20 : ℝ) < 1 := by norm_num
  have cE1A : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX
  have cE1B : ContinuousOn (E1B ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 1 hX
  have hmaps19 : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 (19 / 20) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans hpb19.le⟩
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cA : ContinuousOn (fun t => E1A ρ (p t)) (Icc 0 T) := cE1A.comp cp hmaps19
  have cBt : ContinuousOn (fun t => E1B ρ (p t)) (Icc 0 T) := cE1B.comp cp hmaps19
  have cv0 : ContinuousOn v0 (Icc 0 T) := hP.v0_cont.mono Icc_subset_Ici_self
  have cv0s : ContinuousOn (fun t => v0s ρ (p t)) (Icc 0 T) := by
    have cN : ContinuousOn (fun t => e0cN ρ (p t)) (Icc 0 T) :=
      (((cA.pow 2).div_const 2).sub (continuousOn_const.mul (continuousOn_const.sub cA))).sub
        ((cp.mul cA).mul (continuousOn_const.sub cBt))
    exact (continuousOn_const.sub cA).sub
      (cN.div (cBt.sub cA) fun t ht => (hba _ (hmaps t ht)).ne')
  set ψ : ℝ → ℝ := fun t => v0 t - v0s ρ (p t) - m * (p t - pv) with hψdef
  have cψ : ContinuousOn ψ (Icc 0 T) :=
    (cv0.sub cv0s).sub (continuousOn_const.mul (cp.sub continuousOn_const))
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) :=
    (hE.v1_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.sub cA)
  have hΔT : v1 T - V1A ρ (p T) = 0 := by rw [hv1T]; ring
  -- `t₁`: the start of the last mixing phase
  set A := {t | t ∈ Icc 0 T ∧ ∀ x ∈ Icc t T, v1 x - V1A ρ (p x) = 0}
  have hTA : T ∈ A :=
    ⟨⟨hTpos.le, le_rfl⟩, fun x hx => by rw [le_antisymm hx.2 hx.1]; exact hΔT⟩
  have hAne : A.Nonempty := ⟨T, hTA⟩
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set t₁ := sInf A
  have ht₁0 : 0 ≤ t₁ := le_csInf hAne fun x hx => hx.1.1
  have ht₁T : t₁ ≤ T := csInf_le hAbdd hTA
  have hgt1 : ∀ x ∈ Ioc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hAne hx.1
    exact ha.2 x ⟨hax.le, hx.2⟩
  have hΔ1 : ∀ x ∈ Icc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · exact hgt1 x ⟨h, hx.2⟩
    · rw [← h]
      rcases ht₁T.lt_or_eq with h' | h'
      · exact MixedPhase.eq_of_right_lim (f := fun s => v1 s - V1A ρ (p s)) h'
          ((cΔ t₁ ⟨ht₁0, ht₁T⟩).mono (Icc_subset_Icc ht₁0 le_rfl)) hgt1
      · rw [h']; exact hΔT
  have hv1eq : ∀ x ∈ Icc t₁ T, v1 x = V1A ρ (p x) := fun x hx => by linarith [hΔ1 x hx]
  have hnot : ∀ ε, 0 < ε → ε ≤ t₁ → ¬ ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
    intro ε hε hεt h
    have hmem : t₁ - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => by
      rcases le_or_gt x t₁ with h' | h'
      · exact h x ⟨hx.1, h'⟩
      · exact hΔ1 x ⟨h'.le, hx.2⟩⟩
    have := csInf_le hAbdd hmem
    linarith
  have hreg01 : ∀ x, 0 < x → x ≤ T → 0 < p x ∧ p x < 1 := fun x hx hxT =>
    ⟨hppos x hx, (hmaps x ⟨hx.le, hxT⟩).2.trans_lt hpb1⟩
  have hpin : ∀ t ∈ Icc t₁ T, pv ≤ p t → p t ∈ Icc pv pb := fun t ht h =>
    ⟨h, (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩).2⟩
  -- a restart of the hazard at `t₁ > 0` needs `G_M ≤ 0` there (`restartT`)
  have hnoRestart : 0 < t₁ → pv ≤ p t₁ → GMT ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0 hpl
    have hq := hpin t₁ ⟨le_rfl, ht₁T⟩ hpl
    by_contra h2
    push Not at h2
    have hN4 : VBarT ρ (p t₁) < V1B ρ (p t₁) := ZqT_pos_iff.1 (hZ _ hq)
    have hQ : 0 < QdT ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hv1eq t₁ ⟨le_rfl, ht₁T⟩, Q_at_indiffT hN4]; exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restartT hSM hρ hP (a := t₁ / 2) (by positivity)
      (by linarith) (fun x hx => hreg01 x (by linarith [hx.1]) (hx.2.trans ht₁T))
      (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- the mixing phase on `[t₁, T)` where `p ≥ p_v`: `G = G_M` with the true slope
  have hGM : ∀ t ∈ Ico t₁ T, pv ≤ p t → G (p t) = GMT ρ (p t) (v0 t) := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    have hq := hpin t (Ico_subset_Icc_self ht) h
    have hΔt : ∀ x ∈ Icc t T, v1 x - V1A ρ (p x) = 0 := fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
    rcases (hR0 _ hq).1.lt_or_eq with h0 | h0
    · exact G_eq_GMT hSM hρ hP ht0 h0 (hq.2.trans_lt hpb1) (ZqT_pos_iff.1 (hZ _ hq)) ht.2 hΔt
    · have hne : p t ≠ pStarA ρ := by rw [← h0]; exact (pStarA_pos hρ).ne
      rw [GMT_eq hne]
      exact G_eq_GM hSM hρ hP ht0 ⟨(hR0 _ hq).1, hq.2.trans_lt hpb1, hne⟩
        (Zq_pos_iff.1 (by rw [← ZqT_eq hne]; exact hZ _ hq)) ht.2 hΔt
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackMT ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, pv ≤ p t → drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackMT, e0M, hE1 t ht0, hE0 t ht0, hGM t ht h,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, pv ≤ p t → HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t :=
    fun t ht h => by
      have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht h] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, pv ≤ p t → 0 ≤ s t := by
    intro t ht h
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht h] at h1
    have h2 : 0 < 1 - p t := by linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  -- at `p = 0` the slack is `E⁰(0) − G(0) > 0` (`IsEqPath.notIR`)
  have hs_zero : ∀ t ∈ Ico t₁ T, pv ≤ p t → p t = 0 → 0 < s t := by
    intro t ht h h0
    have hdr := hdrift t ht h
    simp only [drift, h0, sub_zero, one_mul, zero_mul] at hdr
    have := hP.notIR
    linarith
  -- the slack in terms of the barrier: `s = k (v⁰ − v⁰_s) = k (ψ + m (p − p_v))`
  have hsψ : ∀ t ∈ Icc t₁ T, pv ≤ p t → s t = dsdvT ρ (p t) * (ψ t + m * (p t - pv)) := by
    intro t ht h
    change slackMT ρ (p t) (v0 t) =
      dsdvT ρ (p t) * ((v0 t - v0s ρ (p t) - m * (p t - pv)) + m * (p t - pv))
    rw [hsl _ (hpin t ht h)]
    ring
  -- the right derivative of the barrier function `ψ` (at `p > 0`, also at `p*_{BA}`)
  have hψd : ∀ t ∈ Ico t₁ T, pv ≤ p t → 0 < p t → HasDerivWithinAt ψ
      (-FvT ρ (p t) (v0 t) - (v0sDT ρ (p t) + m) * ((1 - p t) * s t)) (Ici t) t := by
    intro t ht h hpt0
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hq := hpin t htT h
    have hv0d : HasDerivWithinAt v0 (-FvT ρ (p t) (v0 t)) (Ici t) t := by
      have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGM t ht h, hv1eq t htT]
      simp only [FvT, e0M, V1A]
      ring
    have hpnn : MapsTo p (Ici t) (Ici 0) := fun u hu =>
      mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
    have hv0s := ((hasDerivAt_v0s_true hρ hpt0 (hq.2.trans_lt hpb1)
      (hba _ (hR0 _ hq)).ne').hasDerivWithinAt (s := Ici 0)).comp t (hpd t ht h) hpnn
    exact ((hv0d.sub hv0s).sub (((hpd t ht h).sub_const pv).const_mul m)).congr_deriv (by ring)
  have hψT : ψ T < 0 := by
    change v0 T - v0s ρ pb - m * (pb - pv) < 0
    rw [hv0T]
    linarith [hd.entry]
  -- the barrier: `ψ < 0` on `[t₁, T]` wherever `p ≥ p_v`
  have hbar : ∀ t ∈ Icc t₁ T, pv ≤ p t → ψ t < 0 := by
    intro t ht hpt
    by_contra hge
    push Not at hge
    have ht0 : 0 ≤ t := ht₁0.trans ht.1
    have hψc : ContinuousOn ψ (Icc t T) := cψ.mono (Icc_subset_Icc ht0 le_rfl)
    set B := Icc t T ∩ ψ ⁻¹' Ici 0
    have hBcl : IsClosed B := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hge⟩
    have hBbdd : BddAbove B := ⟨T, fun u hu => hu.1.2⟩
    set t' := sSup B
    have ht'B : t' ∈ B := hBcl.csSup_mem hBne hBbdd
    have ht'T : t' < T := by
      refine lt_of_le_of_ne ht'B.1.2 fun h => ?_
      have := ht'B.2
      rw [h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 hψT)
    have hafter : ∀ u ∈ Ioc t' T, ψ u < 0 := by
      intro u hu
      by_contra hle
      push Not at hle
      have := le_csSup hBbdd ⟨⟨ht'B.1.1.trans hu.1.le, hu.2⟩, hle⟩
      linarith [hu.1]
    have ht't : t ≤ t' := ht'B.1.1
    have ht'I : t' ∈ Ico t₁ T := ⟨ht.1.trans ht't, ht'T⟩
    have hψt' : ψ t' = 0 := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt ψ (Ioi t') t' :=
        ((hψc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'T.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'T)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'T] with u hu using (hafter u hu).le)
    have hpt' : pv ≤ p t' := hpt.trans (hmono t t' ht0 ht't)
    have hq' := hpin t' (Ico_subset_Icc_self ht'I) hpt'
    rcases (hB.nonneg t' (mem_Ici.2 (ht0.trans ht't))).lt_or_eq with hp' | hp'
    · -- `p > 0`: the barrier is crossed upwards (`cross`; at `p = p_v` the vertex)
      have hv0t' : v0 t' = vTop ρ m pv (p t') := by
        have : v0 t' - v0s ρ (p t') - m * (p t' - pv) = 0 := hψt'
        simp only [vTop]
        linarith
      have hval : -FvT ρ (p t') (v0 t') - (v0sDT ρ (p t') + m) * ((1 - p t') * s t') =
          crossVT ρ m pv (p t') := by
        change -FvT ρ (p t') (v0 t') -
            (v0sDT ρ (p t') + m) * ((1 - p t') * slackMT ρ (p t') (v0 t')) = _
        rw [hv0t']
        rfl
      have hd' := (hψd t' ht'I hpt' hp').congr_deriv hval
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' (hd.cross _ hq' hp')).and
        (Ioc_mem_nhdsGT ht'T)).exists
      have := hafter u hu2
      linarith
    · -- `p = 0` (so `p_v = 0`): the slack `k ψ = 0` contradicts `notIR`
      have hpv0 : pv = 0 := le_antisymm (by linarith) hd.pv_nonneg
      have h1 := hs_zero t' ht'I hpt' hp'.symm
      have h2 : s t' = 0 := by
        rw [hsψ t' (Ico_subset_Icc_self ht'I) hpt', hψt', ← hp', hpv0]
        ring
      linarith
  rcases le_or_gt pv (p t₁) with hI | hII
  · have hψ1 := hbar t₁ ⟨le_rfl, ht₁T⟩ hI
    have hq := hpin t₁ ⟨le_rfl, ht₁T⟩ hI
    rcases ht₁0.lt_or_eq with hpos | h0
    · -- the mixing phase starts below the barrier's top: a restart with `G_M > 0`
      have hv : v0 t₁ ≤ vTop ρ m pv (p t₁) := by
        have : v0 t₁ - v0s ρ (p t₁) - m * (p t₁ - pv) < 0 := hψ1
        simp only [vTop]
        linarith
      linarith [hnoRestart hpos hI, hGMreg _ hq _ hv]
    · -- `t₁ = 0`: `p = 0 = p_v`, and the slack `k ψ < 0` contradicts `notIR`
      have hp1 : p t₁ = 0 := by rw [← h0]; exact hp00
      have hpv0 : pv = 0 := le_antisymm (by linarith) hd.pv_nonneg
      have ht₁I : t₁ ∈ Ico t₁ T := ⟨le_rfl, by rw [← h0]; exact hTpos⟩
      have h1 := hs_zero t₁ ht₁I hI hp1
      have h2 := hsψ t₁ ⟨le_rfl, ht₁T⟩ hI
      have hz : p t₁ - pv = 0 := by rw [hp1, hpv0]; ring
      rw [hz, mul_zero, add_zero] at h2
      have h3 : s t₁ < 0 := by rw [h2]; exact mul_neg_of_pos_of_neg (hk _ hq) hψ1
      linarith
  · -- the path enters the region from below, at `p = p_v > 0`: there `s = k ψ < 0`
    obtain ⟨tv, htv, hptv⟩ : ∃ tv ∈ Icc t₁ T, p tv = pv :=
      intermediate_value_Icc ht₁T (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨hII.le, hd.pv_lt.le⟩
    have htvT : tv < T := lt_of_le_of_ne htv.2 fun h => by
      rw [h] at hptv
      exact hd.pv_lt.ne' hptv
    have htvI : tv ∈ Ico t₁ T := ⟨htv.1, htvT⟩
    have hψv := hbar tv htv hptv.ge
    have hs0 := hs_nonneg tv htvI hptv.ge
    have h2 := hsψ tv htv hptv.ge
    rw [hptv, sub_self, mul_zero, add_zero] at h2
    have h3 : s tv < 0 := by
      rw [h2]; exact mul_neg_of_pos_of_neg (hk pv ⟨le_rfl, hd.pv_lt.le⟩) hψv
    linarith

/-! ## 5. V1′: a stage-2 v0-barrier piece gives `VConeCert` -/

open RevealingRR.Tube RevealingRR.F234 PieceR in
/-- **V1′ (N7(b), proof of Proposition 8 `nprop:alleq` / Lemma F.3
`nlem:mixing` (iv))**: a certified stage-2 v0-barrier piece gives `VConeCert ρ` at every `ρ > 0`
of the piece, with no regularity condition at `p*_{BA}`. Premises: piece A for the symmetric state
(`priorInTubeS`), piece E1 for the asymmetric state with its true slopes (`valid1`, i.e.
`C1PriorStatement`), piece R (`lt_pStarS_iff`), `p*_S ≤ p_max` (`pStarS_le_pmax`), `b > a`
(`D4ii.xA_bounds`) and `crossVT_eqGS`. Fields of `VConePiece1` used: all but the `b > a` part of
`region` (`VRegionIneq1`, first conjunct). -/
theorem vconePiece1 : VConePiece1Statement := by
  intro K TS c pmax θ pv m lo hi hK ρ hρK hρ
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have hρS := hK.subS hρK
  have hpS := pStarS_le_pmax hK.validS hρS hρ
  have hpm := hK.pmax_le ρ hρK
  have hS1 := pStarS_lt_one hρ
  have hpv0 := hK.pv_nonneg ρ hρK
  have hpvlo := hK.pv_lt ρ hρK
  obtain ⟨hhi1, hhiρ⟩ := hK.hi_lt ρ hρK
  have hhi0 : 0 < hi ρ := by linarith [hK.lo_le ρ hρK]
  -- piece R: `hi < p*_S`
  have hhiS : hi ρ < pStarS ρ := (lt_pStarS_iff ρ hρ (hi ρ) ⟨hhi0, hhi1⟩).2 hhiρ
  -- piece E1: the state with its true slopes is in the C¹ cube on `[0, p*_S]`
  have c6 : ∀ p ∈ Icc 0 (pStarS ρ), ∀ i, |(stA6 ρ p - c.Z p ρ) i| ≤ θ ρ := fun p hp =>
    hK.valid1 ρ hρK hρ p ⟨hp.1, hp.2.trans (hpS.trans hpm)⟩ (hp.2.trans_lt hS1)
  -- the sign of `D` from `SepIneq`, on `[0, p*_S]`
  have hDsep : ∀ p ∈ Icc 0 (pStarS ρ), (p < lo ρ → 0 < D ρ p) ∧ (hi ρ < p → D ρ p < 0) := by
    intro p hp
    have cS := abs_lt_of_sqDist_lt (hK.validS.2.consts ρ hρS).1.le
      (stS_ball priorInTubeS hK.validS hρS hρ hp) 0
    have cA := abs_le.1 (c6 p hp 0)
    have hsep := hK.sep ρ hρK p ⟨hp.1, hp.2.trans hpS⟩
    have e1 : stS ρ p 0 = E1S ρ p := rfl
    have e2 : (stA6 ρ p - c.Z p ρ) 0 = E1A ρ p - (state3 c).Z p ρ 0 := rfl
    rw [e1] at cS
    rw [e2] at cA
    rw [D_eq]
    exact ⟨fun h => by linarith [hsep.1 h, cS.1, cA.2], fun h => by linarith [hsep.2 h, cS.2, cA.1]⟩
  refine ⟨((hDsep _ ⟨(pStarS_pos hρ).le, le_rfl⟩).2 hhiS).ne, fun pb hpb hD => ?_⟩
  have hpbS : pb ≤ pStarS ρ := hpb.2.le
  have hlo : lo ρ ≤ pb := not_lt.1 fun h => ((hDsep pb ⟨hpb.1, hpbS⟩).1 h).ne' hD
  have hhi : pb ≤ hi ρ := not_lt.1 fun h => ((hDsep pb ⟨hpb.1, hpbS⟩).2 h).ne hD
  -- the region fields at the cube point `stA6` (the true state and slopes), on `[p_v, p̄]`
  have hR : ∀ q ∈ Icc (pv ρ) pb, 0 < ZqT ρ q ∧
      (0 < q → 0 < crossVGS ρ (m ρ) (pv ρ) q (E1A ρ q) (E1B ρ q) (E0B ρ q) (N7b.tslopeA ρ q)
        (tslopeB ρ q)) ∧
      0 < e0c ρ q - q * E1A ρ q ∧
      0 < e0c ρ q - q * E1A ρ q - m ρ * (q - pv ρ) * (dsdvT ρ q + 1) := by
    intro q hq
    have h := hK.region ρ hρK q ⟨hq.1, hq.2.trans hhi⟩ _
      (c6 q ⟨hpv0.trans hq.1, hq.2.trans hpbS⟩)
    simp only [add_sub_center] at h
    exact h.2
  have hba : ∀ q ∈ Icc (pv ρ) pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (xA_bounds hSM hρ (hpv0.trans hq.1) ((hq.2.trans hpbS).trans_lt hS1)).1
  -- the junction fields at the true states (`E^{1,A}_A(p̄) = E^1_S(p̄)`)
  have cS := stS_cube priorInTubeS hK.validS hρS hρ ⟨hpb.1, hpbS⟩
  have hJ := hK.junc ρ hρK pb ⟨hlo, hhi⟩ _ _ cS (c6 pb ⟨hpb.1, hpbS⟩)
  simp only [add_sub_center] at hJ
  have hE : stS ρ pb 0 = stA6 ρ pb 0 := by
    have := D_eq ρ pb
    change E1S ρ pb = E1A ρ pb
    linarith
  obtain ⟨hJs, hJe, hJg⟩ := hJ hE
  exact ⟨pv ρ, m ρ, hpv0, hpvlo.trans_le hlo, hK.m_pos ρ hρK, hJs, hJe, hJg,
    fun q hq => (hR q hq).1,
    fun q hq hq0 => by rw [crossVT_eqGS (hR q hq).1 (hba q hq)]; exact (hR q hq).2.1 hq0,
    fun q hq => (hR q hq).2.2.1, fun q hq => (hR q hq).2.2.2⟩

/-! ## 6. S′: a stage-2 source piece gives `SourceAt` -/

open RevealingRR.F234 in
/-- **S′ (the source hypothesis `hN7b_source` of Proposition 8
`nprop:alleq`, Lemma F.3 `nlem:mixing` (i))**: a certified stage-2 source piece gives
`SourceAt ρ` at every `ρ > 0` of the piece, including a rest point `P = p*_{BA}`. Premises: piece
E1 (`valid1`) at `P ≤ 19/20 ≤ p_max`; the decision `SourceDecIneq1` at the cube point `stA6 ρ P`;
`TrueSlopes` are the true slopes (`trueSlopes_tslope`); `PhiA`, `Gcrit`, `SourceCertG` are the
state forms at `stA6` by definition. Fields of `SourcePiece1` used: `valid1`, `19/20 ≤ p_max`
(not `p_max < 1`), and of `dec` the source inequalities (not `b > a`). -/
theorem sourcePiece1 : SourcePiece1Statement := by
  intro K c pmax θ hK ρ hρK hρ P hP hΦ hG a1 b1 c1 hT
  have hpm := (hK.pmax_ge ρ hρK).1
  have hP1 : P < 1 := by linarith [hP.2]
  have c6 := hK.valid1 ρ hρK hρ P ⟨hP.1.le, hP.2.trans hpm⟩ hP1
  have h := hK.dec ρ hρK P ⟨hP.1.le, hP.2⟩ (stA6 ρ P - c.Z P ρ) c6
  simp only [add_sub_center] at h
  obtain ⟨rfl, rfl, rfl⟩ := trueSlopes_tslope hρ hT
  rcases h with h | h | ⟨-, hsrc⟩
  · exact absurd hΦ h
  · exact absurd hG (not_lt.2 h)
  · exact hsrc

end

end RevealingRR.N7bT
