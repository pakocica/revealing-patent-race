import RevealingRR.N7bSource

/-!
# N7(b), analytic part V: the source condition at `P = p*_{BA}`

At `ρ̂ ≈ 0.90292` the zero `P` of `Φ` crosses the asymmetric critical belief `p*_{BA}`,
where Lean's slopes `F/F^p` are `0/0`. The
true slopes there are the stable-eigenvector ratios `μᵢ/μ_p` (tangency, `lower_tangent`, from the
stable-manifold curve `Bridge.AsymSM`). `no_steady_cross` excludes convergence to such a point
with `SourceCertG` at those slopes, in the coordinates `(p, w)`, `w = v⁰ − v⁰_s(p)`, where the
mixing system involves only first derivatives of the branch:
`ẇ = −Φ + trJ·w − (3/2 + dsdv)·w²` (`wdot_eq`).
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-- **Tangency at `p*_{BA}`**: along the lower branch, `F_i/F^p → μᵢ/μ_p` as `p ↑ p*_{BA}`, for a
stable eigenvector `μ` of `J_A` (`StableCurve.tendsto_field_ratio_curve`). -/
theorem lower_tangent {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) :
    ∃ (μ : Fin 4 → ℝ) (l : ℝ), l < 0 ∧ μ 3 ≠ 0 ∧
      (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
        l • μ ∧ ∀ i : Fin 4, Tendsto (fun q => Asymmetric.field ρ (xA ρ q) i /
          Asymmetric.field ρ (xA ρ q) 3) (𝓝[<] pStarA ρ) (𝓝 (μ i / μ 3)) := by
  have hc := critA_spec hρ
  obtain ⟨C⟩ := Asymmetric.asymSM_of_statement hSM hρ hc
  obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
  set x := solA ρ 0 with hxdef
  have hlim := (Asymmetric.lem_convSS1p hρ hc hx).1
  have hx' : ∀ t, 0 ≤ t → HasDerivWithinAt x (Asymmetric.field ρ (x t)) (Ici 0) t := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact (hx.sol.hasDerivAt h).hasDerivWithinAt
    · subst h; exact hx.sol.deriv 0 le_rfl
  have hon := C.eventually_onCurve hx' hlim
  have hb0 := C.tendsto_coord hlim
  have hbne : ∀ᶠ t in atTop,
      C.ℓ (x t - ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2]) ≠ 0 := by
    filter_upwards [hon, eventually_ge_atTop 0] with t ht ht0 hb
    have h1 : x t = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] := by
      rw [ht.2, hb, C.hγ0]
    have h2 := congrFun h1 3
    have h3 := hP.lt_lim ht0
    simp only [Matrix.cons_val] at h2
    simp only [h2, pStarA] at h3
    exact lt_irrefl _ h3
  have hbl : Tendsto (fun t => C.ℓ (x t - ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1,
      (critA ρ).2.2.2])) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hb0, hbne⟩
  refine ⟨C.μ, C.lam, C.hlam, C.hμ3, by simpa using C.heig, fun i => ?_⟩
  have h1 := (C.tendsto_field_ratio_curve i 3 C.hμ3).comp hbl
  have h2 : Tendsto (fun t => Asymmetric.field ρ (x t) i / Asymmetric.field ρ (x t) 3) atTop
      (𝓝 (C.μ i / C.μ 3)) := h1.congr' (by
    filter_upwards [hon] with t ht
    simp only [Function.comp]
    rw [← ht.2])
  exact hP.tendsto_left_of_comp h2 fun t ht => by
    simp only [xA_path hSM hρ hx ht (hP.lt_lim ht).ne]

/-- `G_crit = e⁰_c − p a`. -/
theorem Gcrit_eq {ρ q : ℝ} (hba : E1B ρ q - E1A ρ q ≠ 0) :
    NumericalReductions.Gcrit ρ (E1A ρ q) (E1B ρ q) q = e0c ρ q - q * E1A ρ q := by
  unfold NumericalReductions.Gcrit e0c e0cN Asymmetric.F1A
  field_simp
  ring

/-- **The mixing system in `(p, w)`, `w = v⁰ − v⁰_s(p)`**: `ẇ = −Φ + trJ·w − (3/2 + dsdv)·w²`
(no second derivative of the branch). -/
theorem wdot_eq {ρ q w : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    v0dotS ρ q (dsdv ρ q * w) - v0sD ρ q * ((1 - q) * (dsdv ρ q * w)) =
      -PhiA ρ q + trJ ρ q * w - (3 / 2 + dsdv ρ q) * w ^ 2 := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  have hv : v0s ρ q = 1 - E1A ρ q - e0c ρ q := by simp only [v0s]
  rw [PhiA_eq hba]
  unfold v0dotS trJ
  rw [hv]
  field_simp
  ring

theorem w_deriv {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) {p v0 : ℝ → ℝ}
    {t : ℝ} (hq : RegPt ρ (p t)) (hZ : 0 < Zq ρ (p t))
    (hpd : HasDerivWithinAt p ((1 - p t) * slackM ρ (p t) (v0 t)) (Ici t) t)
    (hvd : HasDerivWithinAt v0 (-(e0M ρ (p t) (v0 t) ^ 2 / 2 + GM ρ (p t) (v0 t) * V0B ρ (p t) -
      (ρ + GM ρ (p t) (v0 t) + p t * E1A ρ (p t)) * v0 t)) (Ici t) t)
    (hpnn : ∀ u ∈ Ici t, p u ∈ Ici 0) :
    HasDerivWithinAt (fun u => v0 u - v0s ρ (p u))
      (-PhiA ρ (p t) + trJ ρ (p t) * (v0 t - v0s ρ (p t)) -
        (3 / 2 + dsdv ρ (p t)) * (v0 t - v0s ρ (p t)) ^ 2) (Ici t) t := by
  have hba : E1B ρ (p t) - E1A ρ (p t) ≠ 0 :=
    (sub_pos.2 (xA_bounds hSM hρ hq.1 hq.2.1).1).ne'
  have h2 := (hasDeriv_v0s hSM hρ hq hba).comp t hpd hpnn
  refine (hvd.sub h2).congr_deriv ?_
  rw [← v0dotS_eq hZ.ne' hba, slackM_eq hZ.ne' hba, ← wdot_eq hZ.ne' hba]

theorem contOn_v0s {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) :
    ContinuousOn (v0s ρ) (Icc 0 (19 / 20)) := by
  have hX : (19 / 20 : ℝ) < 1 := by norm_num
  have cA : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX
  have cB : ContinuousOn (E1B ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 1 hX
  have hne : ∀ q ∈ Icc (0 : ℝ) (19 / 20), E1B ρ q - E1A ρ q ≠ 0 := fun q hq =>
    (sub_pos.2 (xA_bounds hSM hρ hq.1 (hq.2.trans_lt hX)).1).ne'
  have cN : ContinuousOn (e0cN ρ) (Icc 0 (19 / 20)) := by
    unfold e0cN
    exact ((cA.pow 2).div_const 2 |>.sub (continuousOn_const.mul (continuousOn_const.sub cA))).sub
      ((continuousOn_id.mul cA).mul (continuousOn_const.sub cB))
  unfold v0s e0c
  exact (continuousOn_const.sub cA).sub (cN.div (cB.sub cA) hne)

/-- **No equilibrium path converges, with positive hazard, to the critical point at
`P = p*_{BA}`** when it is a source with the true (eigenvector) slopes. In `(p, w)`: `ẇ ≥ 0` on the
box `p ∈ (u, P)`, `0 ≤ w ≤ σ₀` (`detJ > 0`: `Φ ≤ 0` left of `P`; `trJ > 0`), where the branch is
regular. Either `p < P` forever (then `w ≡ 0` eventually, `p` constant, contradiction), or `p`
reaches `P` at a first date `t*`; the left limit of `Q` at `t*` is `g · Z > 0`, so the path mixes
just before `t*`, where `w` is non-decreasing up to `w(t*) = 0`: `w ≡ 0`, `p ≡ P` before `t*`. -/
theorem no_steady_cross {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement)
    (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1) {g : ℝ} (hg : 0 < g)
    (hpP : Tendsto p atTop (𝓝 (pStarA ρ))) (hG : Tendsto (fun t => G (p t)) atTop (𝓝 g))
    (hs : Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0))
    (hΦ : PhiA ρ (pStarA ρ) = 0)
    (hGc : NumericalReductions.Gcrit ρ (E1A ρ (pStarA ρ)) (E1B ρ (pStarA ρ)) (pStarA ρ) = g)
    (hcert : ∀ a1 b1 c1, TrueSlopes ρ (pStarA ρ) a1 b1 c1 → SourceCertG ρ (pStarA ρ) a1 b1 c1) :
    False := by
  set P := pStarA ρ with hPdef
  obtain ⟨μ, l, hl, hμ3, heig, htan⟩ := lower_tangent hSM hρ
  set a1 := μ 0 / μ 3
  set b1 := μ 1 / μ 3
  set c1 := μ 2 / μ 3
  obtain ⟨hZs, htrs, hdets⟩ := hcert a1 b1 c1 (Or.inr ⟨rfl, μ, l, hl, hμ3, heig, rfl, rfl, rfl⟩)
  have hP0 : 0 < P := pStarA_pos hρ
  have hP19 : P < 19 / 20 := (pStarA_lt_pStarS hρ).trans (pStarS_lt_19_20 hρ)
  have hP1 : P < 1 := by linarith
  have hX : (19 / 20 : ℝ) < 1 := by norm_num
  have hbaP : 0 < E1B ρ P - E1A ρ P := sub_pos.2 (xA_bounds hSM hρ hP0.le hP1).1
  have hds : 0 < dsdvG ρ P a1 := div_pos hbaP hZs
  have hPhiDs : 0 < PhiDG ρ P a1 b1 c1 :=
    pos_of_mul_pos_right hdets (mul_pos (by linarith) hds).le
  -- the branch at `P`: continuity, left limits of the slopes
  have hnP : Icc (0 : ℝ) (19 / 20) ∈ 𝓝 P := Icc_mem_nhds hP0 hP19
  have cA : ContinuousAt (E1A ρ) P := (xA_coord_contOn hSM hρ 0 hX).continuousAt hnP
  have cB : ContinuousAt (E1B ρ) P := (xA_coord_contOn hSM hρ 1 hX).continuousAt hnP
  have c0 : ContinuousAt (E0B ρ) P := (xA_coord_contOn hSM hρ 2 hX).continuousAt hnP
  set F := 𝓝[<] P with hF
  have hA := cA.tendsto.mono_left (nhdsWithin_le_nhds : F ≤ 𝓝 P)
  have hB := cB.tendsto.mono_left (nhdsWithin_le_nhds : F ≤ 𝓝 P)
  have hC := c0.tendsto.mono_left (nhdsWithin_le_nhds : F ≤ 𝓝 P)
  have hq : Tendsto (fun q : ℝ => q) F (𝓝 P) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hlow : ∀ᶠ q in F, 0 < q ∧ q < P := Ioo_mem_nhdsLT hP0
  have hslope : ∀ (i : Fin 4) (f : ℝ → ℝ), (∀ q, 0 < q → q < P →
      f q = Asymmetric.field ρ (xA ρ q) i / Asymmetric.field ρ (xA ρ q) 3) →
      Tendsto f F (𝓝 (μ i / μ 3)) := fun i f hf =>
    (htan i).congr' (by filter_upwards [hlow] with q hq using (hf q hq.1 hq.2).symm)
  have hsA : Tendsto (slopeA ρ) F (𝓝 a1) := hslope 0 _ fun q h0 h1 => by
    rw [field_xA hSM hρ h0.le (h1.trans hP1)]; simp [slopeA, F1Aq, Fpq]
  have hsB : Tendsto (slopeB ρ) F (𝓝 b1) := hslope 1 _ fun q h0 h1 => by
    rw [field_xA hSM hρ h0.le (h1.trans hP1)]; simp [slopeB, Fpq]
  have hsC : Tendsto (slope0B ρ) F (𝓝 c1) := hslope 2 _ fun q h0 h1 => by
    rw [field_xA hSM hρ h0.le (h1.trans hP1)]; simp [slope0B, Fpq]
  have hZl : Tendsto (Zq ρ) F (𝓝 (ZqG ρ P a1)) := by
    unfold Zq ZqG; exact ((tendsto_const_nhds.sub hq).mul hsA).sub (hB.sub hA)
  have hdl : Tendsto (dsdv ρ) F (𝓝 (dsdvG ρ P a1)) := by
    unfold dsdv dsdvG; exact (hB.sub hA).div hZl hZs.ne'
  have hNl : Tendsto (e0cN ρ) F (𝓝 (e0cN ρ P)) := by
    unfold e0cN
    exact (((hA.pow 2).div_const 2).sub (tendsto_const_nhds.mul (tendsto_const_nhds.sub hA))).sub
      ((hq.mul hA).mul (tendsto_const_nhds.sub hB))
  have hel : Tendsto (e0c ρ) F (𝓝 (e0c ρ P)) := by
    unfold e0c; exact hNl.div (hB.sub hA) hbaP.ne'
  have hv0sl : Tendsto (v0s ρ) F (𝓝 (v0s ρ P)) := by
    unfold v0s; exact (tendsto_const_nhds.sub hA).sub hel
  have hNDl : Tendsto (e0cND ρ) F (𝓝 (e0cNDG ρ P a1 b1)) := by
    unfold e0cND e0cNDG
    exact ((hA.mul hsA).add (tendsto_const_nhds.mul hsA)).sub
      (((hA.mul (tendsto_const_nhds.sub hB)).add ((hq.mul hsA).mul (tendsto_const_nhds.sub hB))).sub
        ((hq.mul hA).mul hsB))
  have heDl : Tendsto (e0cD ρ) F (𝓝 (e0cDG ρ P a1 b1)) := by
    unfold e0cD e0cDG
    exact ((hNDl.mul (hB.sub hA)).sub (hNl.mul (hsB.sub hsA))).div ((hB.sub hA).pow 2)
      (pow_ne_zero 2 hbaP.ne')
  have hv0sDl : Tendsto (v0sD ρ) F (𝓝 (v0sDG ρ P a1 b1)) := by
    unfold v0sD v0sDG; exact hsA.neg.sub heDl
  have htrl : Tendsto (trJ ρ) F (𝓝 (trJG ρ P a1 b1)) := by
    unfold trJ trJG
    exact ((tendsto_const_nhds.mul hel).add tendsto_const_nhds |>.add
      ((tendsto_const_nhds.add hdl).mul (((tendsto_const_nhds.sub hB).sub hC).sub hv0sl))).sub
      (((tendsto_const_nhds.sub hq).mul hdl).mul hv0sDl)
  have hPhiDl : Tendsto (PhiD ρ) F (𝓝 (PhiDG ρ P a1 b1 c1)) := by
    unfold PhiD PhiDG
    exact ((((hel.mul heDl).add (((heDl.sub hA).sub (hq.mul hsA)).mul
      ((tendsto_const_nhds.sub hB).sub hC))).sub ((hel.sub (hq.mul hA)).mul (hsB.add hsC))).sub
      (heDl.mul ((tendsto_const_nhds.sub hA).sub hel))).add
      ((tendsto_const_nhds.add hel).mul (hsA.add heDl))
  -- the box `(u, P)`
  have hev : ∀ᶠ q in F, (0 < q ∧ q < P) ∧ 0 < Zq ρ q ∧ trJG ρ P a1 b1 / 2 < trJ ρ q ∧
      dsdv ρ q < dsdvG ρ P a1 + 1 ∧ 0 < PhiD ρ q := by
    filter_upwards [hlow, hZl.eventually (lt_mem_nhds hZs),
      htrl.eventually (lt_mem_nhds (half_lt_self htrs)),
      hdl.eventually (gt_mem_nhds (lt_add_one _)), hPhiDl.eventually (lt_mem_nhds hPhiDs)]
      with q h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨u, hu, hubox⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev
  have huP : u < P := hu
  set U := max u (P / 2) with hU
  have hUP : U < P := max_lt huP (by linarith)
  have hU0 : 0 < U := lt_max_of_lt_right (by linarith)
  have hbox : ∀ q ∈ Ioo U P, RegPt ρ q ∧ 0 < Zq ρ q ∧ trJG ρ P a1 b1 / 2 < trJ ρ q ∧
      dsdv ρ q < dsdvG ρ P a1 + 1 ∧ 0 < PhiD ρ q ∧ 0 < dsdv ρ q := by
    intro q hq
    obtain ⟨⟨h0, h1⟩, h2, h3, h4, h5⟩ := hubox ⟨(le_max_left u (P / 2)).trans_lt hq.1, hq.2⟩
    exact ⟨⟨h0.le, h1.trans hP1, h1.ne⟩, h2, h3, h4, h5,
      div_pos (sub_pos.2 (xA_bounds hSM hρ h0.le (h1.trans hP1)).1) h2⟩
  -- `Φ ≤ 0` on the box (`Φ′ > 0`, `Φ(P) = 0`)
  have cN : ContinuousAt (e0cN ρ) P := by unfold e0cN; fun_prop
  have ce : ContinuousAt (e0c ρ) P := cN.div (cB.sub cA) hbaP.ne'
  have cv : ContinuousAt (v0s ρ) P := by unfold v0s; fun_prop
  have cPhi : ContinuousAt (PhiA ρ) P := by
    have h : ContinuousAt (fun y => e0c ρ y ^ 2 / 2 + (e0c ρ y - y * E1A ρ y) *
        (1 - E1B ρ y - E0B ρ y) - (ρ + e0c ρ y) * v0s ρ y) P := by fun_prop
    have heq : (fun y => e0c ρ y ^ 2 / 2 + (e0c ρ y - y * E1A ρ y) * (1 - E1B ρ y - E0B ρ y) -
        (ρ + e0c ρ y) * v0s ρ y) =ᶠ[𝓝 P] PhiA ρ := by
      filter_upwards [Ioo_mem_nhds hP0 hP1] with y hy
      exact (PhiA_eq (sub_pos.2 (xA_bounds hSM hρ hy.1.le hy.2).1).ne').symm
    exact h.congr heq
  have hΦle : ∀ q ∈ Ioo U P, PhiA ρ q ≤ 0 := by
    intro q hq
    have hsub : Icc q P ⊆ Ici 0 := fun y hy => mem_Ici.2 (hU0.le.trans (hq.1.le.trans hy.1))
    have hcont : ContinuousOn (PhiA ρ) (Icc q P) := by
      intro y hy
      rcases hy.2.lt_or_eq with h | h
      · exact (hasDeriv_PhiA hSM hρ (hbox y ⟨hq.1.trans_le hy.1, h⟩).1).continuousWithinAt.mono
          hsub
      · rw [h]; exact cPhi.continuousWithinAt
    have := ge_of_rderiv_ge (c := 0) hq.2.le hcont (fun y hy =>
      (hasDeriv_PhiA hSM hρ (hbox y ⟨hq.1.trans_le hy.1, hy.2⟩).1).mono
        (Ici_subset_Ici.2 (hU0.le.trans (hq.1.le.trans hy.1))))
      fun y hy => (hbox y ⟨hq.1.trans_le hy.1, hy.2⟩).2.2.2.2.1.le
    linarith
  -- `ẇ ≥ 0` on the box
  set τ := trJG ρ P a1 b1 with hτ
  set Dm := dsdvG ρ P a1 + 5 / 2 with hDm
  have hDm0 : 0 < Dm := by linarith
  set σ0 := τ / (2 * Dm) with hσ0
  have hσ0pos : 0 < σ0 := by positivity
  have hwdot : ∀ q ∈ Ioo U P, ∀ w ∈ Icc 0 σ0,
      0 ≤ -PhiA ρ q + trJ ρ q * w - (3 / 2 + dsdv ρ q) * w ^ 2 := by
    intro q hq w hw
    obtain ⟨-, -, htr, hd1, -, hd0⟩ := hbox q hq
    have h1 := hΦle q hq
    have h2 : (3 / 2 + dsdv ρ q) * w ^ 2 ≤ Dm * w ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg w)
    have h3 : Dm * w ≤ τ / 2 := by
      have : Dm * σ0 = τ / 2 := by rw [hσ0]; field_simp
      nlinarith [hw.2]
    have h4 : τ / 2 * w ≤ trJ ρ q * w := mul_le_mul_of_nonneg_right htr.le hw.1
    nlinarith [hw.1]
  -- the path
  have hE := hP.path
  have hB := hE.belief
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hle : ∀ t, 0 ≤ t → p t ≤ P := fun t ht =>
    ge_of_tendsto hpP (eventually_atTop.2 ⟨t, fun u hu => hmono t u ht hu⟩)
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  have hp00 : p 0 = 0 := hB.init
  set w : ℝ → ℝ := fun t => v0 t - v0s ρ (p t) with hwdef
  have hpI : ∀ t, 0 ≤ t → p t ∈ Icc 0 (19 / 20) := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht), (hle t ht).trans hP19.le⟩
  have cw : ∀ a b, 0 ≤ a → ContinuousOn w (Icc a b) := fun a b ha => by
    have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
    exact (hP.v0_cont.mono hsub).sub ((contOn_v0s hSM hρ).comp (hB.cont.mono hsub)
      fun x hx => hpI x (ha.trans hx.1))
  have cE1A : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX
  -- a mixing stretch inside the box: `w` non-decreasing
  have hmixw : ∀ a b, 0 ≤ a → a ≤ b → (∀ x ∈ Icc a b, v1 x - V1A ρ (p x) = 0) →
      (∀ x ∈ Ico a b, p x ∈ Ioo U P) → (∀ x ∈ Ico a b, w x ≤ σ0) →
      w a ≤ w b ∧ ∀ x ∈ Ico a b, 0 ≤ w x ∧ 0 < dsdv ρ (p x) ∧
        HasDerivWithinAt p ((1 - p x) * (dsdv ρ (p x) * w x)) (Ici x) x := by
    intro a b ha hab hΔ hbx hwσ
    have hloc : ∀ x ∈ Ico a b, (0 ≤ w x ∧ 0 < dsdv ρ (p x) ∧
        HasDerivWithinAt p ((1 - p x) * (dsdv ρ (p x) * w x)) (Ici x) x) ∧
        HasDerivWithinAt w (-PhiA ρ (p x) + trJ ρ (p x) * w x -
          (3 / 2 + dsdv ρ (p x)) * w x ^ 2) (Ici x) x := by
      intro x hx
      have hx0 : 0 ≤ x := ha.trans hx.1
      obtain ⟨hR, hZ, -, -, -, hd0⟩ := hbox (p x) (hbx x hx)
      have hN4 : VBar ρ (p x) < V1B ρ (p x) := Zq_pos_iff.1 hZ
      have hba := (sub_pos.2 (xA_bounds hSM hρ hR.1 hR.2.1).1).ne'
      have hGx := G_eq_GM hSM hρ hP hx0 hR hN4 hx.2 fun y hy => hΔ y ⟨hx.1.trans hy.1, hy.2⟩
      have hv1x : v1 x = V1A ρ (p x) := by linarith [hΔ x (Ico_subset_Icc_self hx)]
      have hsw : slackM ρ (p x) (v0 x) = dsdv ρ (p x) * w x := slackM_eq hZ.ne' hba
      have hdr : drift E0 E1 G (p x) = (1 - p x) * slackM ρ (p x) (v0 x) := by
        simp only [drift, slackM, e0M, hE1 x hx0, hE0 x hx0, hGx, hv1x, V1A]
        ring
      have hpd : HasDerivWithinAt p ((1 - p x) * slackM ρ (p x) (v0 x)) (Ici x) x := by
        have := hB.deriv x (mem_Ici.2 hx0); rwa [hdr] at this
      have hsn : 0 ≤ slackM ρ (p x) (v0 x) := by
        have h1 := hB.drift_nonneg hx0
        rw [hdr] at h1
        exact (mul_nonneg_iff_of_pos_left (by linarith [hle x hx0])).1 h1
      have hwn : 0 ≤ w x := by rw [hsw] at hsn; exact (mul_nonneg_iff_of_pos_left hd0).1 hsn
      refine ⟨⟨hwn, hd0, by rw [← hsw]; exact hpd⟩, w_deriv hSM hρ hR hZ hpd ?_ ?_⟩
      · have := hE.v0_deriv x hx0
        convert this using 1
        rw [hE0 x hx0, hE1 x hx0, hGx, hv1x]
        simp only [e0M, V1A]
        ring
      · intro y hy; exact mem_Ici.2 (hB.nonneg y (mem_Ici.2 (hx0.trans hy)))
    refine ⟨?_, fun x hx => (hloc x hx).1⟩
    have := ge_of_rderiv_ge (c := 0) hab (cw a b ha) (fun x hx => (hloc x hx).2) fun x hx =>
      hwdot (p x) (hbx x hx) (w x) ⟨(hloc x hx).1.1, hwσ x hx⟩
    linarith
  have hpconst : ∀ a b, 0 ≤ a → a ≤ b → (∀ x ∈ Ico a b, w x ≤ 0 ∧ 0 < dsdv ρ (p x) ∧
      HasDerivWithinAt p ((1 - p x) * (dsdv ρ (p x) * w x)) (Ici x) x) → p b = p a := by
    intro a b ha hab h
    have hsub : Icc a b ⊆ Ici 0 := fun x hx => mem_Ici.2 (ha.trans hx.1)
    have h1 := le_of_rderiv_le (c := 0) hab (hB.cont.mono hsub) (fun x hx => (h x hx).2.2)
      fun x hx => by
        obtain ⟨hw, hd, -⟩ := h x hx
        have h2 : 0 ≤ 1 - p x := by linarith [hle x (ha.trans hx.1)]
        have : dsdv ρ (p x) * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd.le hw
        nlinarith
    have h2 := hmono a b ha hab
    linarith
  -- limits: `w → 0`
  have hcritA : E1A ρ P = (critA ρ).1 := by simp [E1A, xA, hPdef]
  have hcritB : E1B ρ P = (critA ρ).2.1 := by simp [E1B, xA, hPdef]
  have hcrit := critA_spec hρ
  have hF1 : Asymmetric.F1A ρ (E1A ρ P) (E1B ρ P) 0 P = 0 := by
    rw [hcritA, hcritB]; have := hcrit.f1A; unfold Asymmetric.F1A at this ⊢; exact this
  have hgP : g = P * (1 - E1A ρ P) := by
    rw [← hGc]; unfold NumericalReductions.Gcrit; rw [hF1]; ring
  have he0cP : e0c ρ P = g + P * E1A ρ P := by
    have := Gcrit_eq (ρ := ρ) (q := P) hbaP.ne'; rw [hGc] at this; linarith
  have hkey : V1A ρ P - P * (1 - V1A ρ P) - g = v0s ρ P := by
    simp only [V1A, v0s, he0cP]; ring
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 ((hG.eventually (lt_mem_nhds (half_lt_self hg))).and
    (eventually_ge_atTop 0))
  have hv1ev : ∀ t, t0 ≤ t → v1 t = V1A ρ (p t) := fun t ht =>
    hE.indiff t (ht0 t ht).2 (by linarith [(ht0 t ht).1])
  have hVl : Tendsto (fun t => V1A ρ (p t)) atTop (𝓝 (V1A ρ P)) :=
    tendsto_const_nhds.sub (cA.tendsto.comp hpP)
  have hv1l : Tendsto v1 atTop (𝓝 (V1A ρ P)) :=
    hVl.congr' (eventually_atTop.2 ⟨t0, fun t ht => (hv1ev t ht).symm⟩)
  have hv0l : Tendsto v0 atTop (𝓝 (V1A ρ P - P * (1 - V1A ρ P) - g - 0)) := by
    refine (((hv1l.sub (hpP.mul (tendsto_const_nhds.sub hv1l))).sub hG).sub hs).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [hE0 t ht, hE1 t ht]
    ring
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have := hv0l.sub (cv.tendsto.comp hpP)
    rw [sub_zero, hkey, sub_self] at this
    exact this
  obtain ⟨t1, ht1⟩ := eventually_atTop.1 (((hpP.eventually (lt_mem_nhds hUP)).and
    (hw0.eventually (gt_mem_nhds hσ0pos))).and (eventually_ge_atTop t0))
  have ht10 : 0 ≤ t1 := (ht0 t1 (ht1 t1 le_rfl).2).2
  have hΔf : ∀ x, t1 ≤ x → v1 x - V1A ρ (p x) = 0 := fun x hx => by
    rw [hv1ev x (ht1 x hx).2]; ring
  by_cases hreach : ∃ t, 0 ≤ t ∧ p t = P
  swap
  · -- `p < P` forever: `w ≡ 0` eventually and `p` constant
    push Not at hreach
    have hlt : ∀ t, 0 ≤ t → p t < P := fun t ht => lt_of_le_of_ne (hle t ht) (hreach t ht)
    have hmf : ∀ a b, t1 ≤ a → a ≤ b → w a ≤ w b ∧ ∀ x ∈ Ico a b, 0 ≤ w x ∧
        0 < dsdv ρ (p x) ∧ HasDerivWithinAt p ((1 - p x) * (dsdv ρ (p x) * w x)) (Ici x) x :=
      fun a b ha hab => hmixw a b (ht10.trans ha) hab (fun x hx => hΔf x (ha.trans hx.1))
        (fun x hx => ⟨(ht1 x (ha.trans hx.1)).1.1, hlt x (ht10.trans (ha.trans hx.1))⟩)
        fun x hx => (ht1 x (ha.trans hx.1)).1.2.le
    have hw00 : ∀ t, t1 ≤ t → w t = 0 := by
      intro t ht
      have h1 : w t ≤ 0 := ge_of_tendsto hw0
        (eventually_atTop.2 ⟨t, fun u hu => (hmf t u ht hu).1⟩)
      have h2 := ((hmf t (t + 1) ht (by linarith)).2 t ⟨le_rfl, by linarith⟩).1
      linarith
    have hc : ∀ u, t1 ≤ u → p u = p t1 := fun u hu =>
      hpconst t1 u ht10 hu fun x hx => ⟨(hw00 x hx.1).le,
        ((hmf t1 u le_rfl hu).2 x hx).2⟩
    have hlim : Tendsto p atTop (𝓝 (p t1)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨t1, fun u hu => (hc u hu).symm⟩)
    have := tendsto_nhds_unique hlim hpP
    linarith [hlt t1 ht10]
  -- `p` reaches `P` at a first date `t*`
  set A := {t | 0 ≤ t ∧ p t = P} with hAdef
  have hAne : A.Nonempty := hreach
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1⟩
  set ts := sInf A with htsdef
  have hts0 : 0 ≤ ts := le_csInf hAne fun x hx => hx.1
  have hafter : ∀ x, ts < x → p x = P := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hAne hx
    exact le_antisymm (hle x (ha.1.trans hax.le)) (ha.2 ▸ hmono a x ha.1 hax.le)
  have hpts : p ts = P :=
    MixedPhase.eq_of_right_lim (lt_add_one ts)
      ((hB.cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.2 hts0))) ts
        ⟨le_rfl, by linarith⟩) fun x hx => hafter x hx.1
  have hall : ∀ x, ts ≤ x → p x = P := fun x hx => by
    rcases hx.lt_or_eq with h | h
    · exact hafter x h
    · rw [← h]; exact hpts
  have hbefore : ∀ x, 0 ≤ x → x < ts → p x < P := fun x hx0 hx => by
    refine lt_of_le_of_ne (hle x hx0) fun h => ?_
    have := csInf_le hAbdd ⟨hx0, h⟩
    linarith
  have htspos : 0 < ts := by
    refine lt_of_le_of_ne hts0 fun h => ?_
    have := hpts
    rw [← h, hp00] at this
    linarith
  have hGP : G P = g := by
    have : Tendsto (fun t => G (p t)) atTop (𝓝 (G P)) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨ts, fun u hu => by
        change G P = G (p u); rw [hall u hu]⟩)
    exact tendsto_nhds_unique this hG
  have hΔs : ∀ x, ts ≤ x → v1 x - V1A ρ (p x) = 0 := fun x hx => by
    have := hE.indiff x (hts0.trans hx) (by rw [hall x hx, hGP]; exact hg)
    linarith
  -- the state at `t*` is the critical point: `w(t*) = 0`
  have hwts : w ts = 0 := by
    have h0 : HasDerivWithinAt p 0 (Ici ts) ts :=
      (hasDerivWithinAt_const ts _ P).congr (fun y hy => hall y hy) hpts
    have heq := (uniqueDiffWithinAt_Ici ts).eq_deriv _ (hB.deriv ts (mem_Ici.2 hts0)) h0
    simp only [drift] at heq
    rw [hE0 ts hts0, hE1 ts hts0, hpts, hGP] at heq
    have hv1 : v1 ts = V1A ρ P := by have := hΔs ts le_rfl; rw [hpts] at this; linarith
    have h1P : (1 - P) ≠ 0 := by linarith
    have h2 : v1 ts - v0 ts - P * (1 - v1 ts) - g = 0 := by
      rcases mul_eq_zero.1 heq with h | h
      · exact absurd h h1P
      · linarith
    change v0 ts - v0s ρ (p ts) = 0
    rw [hpts, ← hkey, ← hv1]
    linarith
  -- the left limit of `Q` at `t*` is `g · Z > 0`
  have hcts : ∀ f : ℝ → ℝ, ContinuousOn f (Ici 0) → Tendsto f (𝓝[<] ts) (𝓝 (f ts)) := fun f hf =>
    ((hf ts (mem_Ici.2 hts0)).continuousAt (Ici_mem_nhds htspos)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hp' : Tendsto p (𝓝[<] ts) (𝓝 P) := by have := hcts p hB.cont; rwa [hpts] at this
  have hpl : Tendsto p (𝓝[<] ts) (𝓝[<] P) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hp', ?_⟩
    filter_upwards [Ioo_mem_nhdsLT htspos] with x hx using hbefore x hx.1.le hx.2
  have hv1ts : v1 ts = V1A ρ P := by have := hΔs ts le_rfl; rw [hpts] at this; linarith
  have hv0ts : v0 ts = v0s ρ P := by
    have : v0 ts - v0s ρ (p ts) = 0 := hwts
    rw [hpts] at this; linarith
  have hv1' : Tendsto v1 (𝓝[<] ts) (𝓝 (V1A ρ P)) := by
    have := hcts v1 hE.v1_cont; rwa [hv1ts] at this
  have hv0' : Tendsto v0 (𝓝[<] ts) (𝓝 (v0s ρ P)) := by
    have := hcts v0 hP.v0_cont; rwa [hv0ts] at this
  have hsl : Tendsto (fun x => slopeA ρ (p x)) (𝓝[<] ts) (𝓝 a1) := hsA.comp hpl
  set Qs := -((1 - V1A ρ P) ^ 2 / 2 - (ρ + P * (1 - V1A ρ P)) * V1A ρ P) +
    a1 * ((1 - P) * ((V1A ρ P - v0s ρ P) - P * (1 - V1A ρ P))) with hQsdef
  have hQl : Tendsto (fun x => Qd ρ (p x) (v0 x) (v1 x)) (𝓝[<] ts) (𝓝 Qs) := by
    unfold Qd
    exact ((((tendsto_const_nhds.sub hv1').pow 2).div_const 2).sub
      ((tendsto_const_nhds.add (hp'.mul (tendsto_const_nhds.sub hv1'))).mul hv1')).neg.add
      (hsl.mul ((tendsto_const_nhds.sub hp').mul ((hv1'.sub hv0').sub
        (hp'.mul (tendsto_const_nhds.sub hv1')))))
  have hQs : Qs = g * ZqG ρ P a1 := by
    have hF1' := hF1
    unfold Asymmetric.F1A at hF1'
    simp only [hQsdef, ZqG, V1A, v0s, he0cP]
    linear_combination (-1 : ℝ) * hF1' + (E1B ρ P - E1A ρ P) * hgP
  have hQpos : 0 < Qs := by rw [hQs]; exact mul_pos hg hZs
  -- a left neighbourhood `(c₀, t*)` of `t*` in the box, with `Q > 0`
  have hwc : ContinuousAt w ts := (cw 0 (ts + 1) le_rfl).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))
  have hev2 : ∀ᶠ x in 𝓝[<] ts, (0 < x ∧ x < ts) ∧ 0 < Qd ρ (p x) (v0 x) (v1 x) ∧ U < p x ∧
      w x < σ0 := by
    filter_upwards [Ioo_mem_nhdsLT htspos, hQl.eventually (lt_mem_nhds hQpos),
      hp'.eventually (lt_mem_nhds hUP),
      (hwc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by rw [hwts]; exact hσ0pos))] with x h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨c0, hc0, hc0sub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset).1 hev2
  have hc0ts : c0 < ts := hc0
  set c := (max c0 0 + ts) / 2 with hcdef
  have hcc0 : c0 < c := by have := le_max_left c0 0; rw [hcdef]; linarith
  have hc0' : 0 < c := by have := le_max_right c0 0; rw [hcdef]; linarith
  have hcts : c < ts := by have := max_lt hc0ts htspos; rw [hcdef]; linarith
  have hin : ∀ x ∈ Ico c ts, (0 < x ∧ x < ts) ∧ 0 < Qd ρ (p x) (v0 x) (v1 x) ∧ U < p x ∧
      w x < σ0 := fun x hx => hc0sub ⟨hcc0.trans_le hx.1, hx.2⟩
  have hboxx : ∀ x ∈ Ico c ts, p x ∈ Ioo U P := fun x hx =>
    ⟨(hin x hx).2.2.1, hbefore x (hin x hx).1.1.le hx.2⟩
  -- no restart at `t*`: `Δ ≡ 0` on `[c, t*]`
  have hΔc : ∀ x ∈ Icc c ts, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    by_contra hne
    have hx0 : 0 ≤ x := hc0'.le.trans hx.1
    have hpos : 0 < v1 x - V1A ρ (p x) :=
      lt_of_le_of_ne (by linarith [hE.option x hx0]) (Ne.symm hne)
    have hxt : x < ts := lt_of_le_of_ne hx.2 fun h => hne (h ▸ hΔs ts le_rfl)
    have hsub : Icc x ts ⊆ Ici 0 := fun y hy => mem_Ici.2 (hx0.trans hy.1)
    have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc x ts) :=
      (hE.v1_cont.mono hsub).sub (continuousOn_const.sub (cE1A.comp (hB.cont.mono hsub)
        fun y hy => hpI y (hx0.trans hy.1)))
    have hb := image_le_of_deriv_right_lt_deriv_boundary'
      (f := fun s => -(v1 s - V1A ρ (p s)))
      (f' := fun s => -(Qd ρ (p s) (v0 s) (v1 s) - G (p s) * κd ρ (p s) (v1 s)))
      (a := x) (b := ts) (B := fun _ => -((v1 x - V1A ρ (p x)) / 2)) (B' := fun _ => 0)
      cΔ.neg
      (fun s hs => (delta_deriv hSM hρ hP (hx0.trans hs.1)
        (hbox (p s) (hboxx s ⟨hx.1.trans hs.1, hs.2⟩)).1).neg)
      (by linarith) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
      (fun s hs hfs => by
        have hs0 : 0 ≤ s := hx0.trans hs.1
        have hG0 : G (p s) = 0 := by
          rcases (hE.G_nonneg s hs0).lt_or_eq with h | h
          · have := hE.indiff s hs0 h; linarith
          · exact h.symm
        rw [hG0, zero_mul, sub_zero]
        linarith [(hin s ⟨hx.1.trans hs.1, hs.2⟩).2.1]) ⟨hxt.le, le_rfl⟩
    linarith [hΔs ts le_rfl]
  -- `w ≡ 0` on `[c, t*)`, hence `p` constant there: contradiction
  have hmc : ∀ y ∈ Ico c ts, w y ≤ w ts ∧ ∀ x ∈ Ico y ts, 0 ≤ w x ∧ 0 < dsdv ρ (p x) ∧
      HasDerivWithinAt p ((1 - p x) * (dsdv ρ (p x) * w x)) (Ici x) x := fun y hy =>
    hmixw y ts (hc0'.le.trans hy.1) hy.2.le (fun x hx => hΔc x ⟨hy.1.trans hx.1, hx.2⟩)
      (fun x hx => hboxx x ⟨hy.1.trans hx.1, hx.2⟩)
      fun x hx => (hin x ⟨hy.1.trans hx.1, hx.2⟩).2.2.2.le
  have hpc := hpconst c ts hc0'.le hcts.le fun x hx => by
    obtain ⟨h1, h2⟩ := hmc x hx
    obtain ⟨h3, h4, h5⟩ := h2 x ⟨le_rfl, hx.2⟩
    exact ⟨by rw [hwts] at h1; exact h1, h4, h5⟩
  rw [hpts] at hpc
  linarith [hbefore c hc0'.le hcts]

end

end RevealingRR.N7b
