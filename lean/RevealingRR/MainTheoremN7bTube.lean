import RevealingRR.N7bTubeInterface

/-!
# Proposition 8 `nprop:alleq` with N7(b) from tube pieces: the headlines (pieces H and K)

Interface: `N7bTubeInterface.lean`.


* **H** `genHeadline : GenHeadline`: Proposition 8 `nprop:alleq` from the three data certificates, the two root boxes
  and N7(b) in its weakest form (`hnorand`, `hx0`, `hsrc`). It calls
  `MainTheorem.prop_alleq_SM_N4z` directly: `hN7b` is derived as in `prop_alleq_SM'_N4z`, every
  other hypothesis is discharged as in `Unconditional.prop_alleq_tube_N4u` and `prop_alleq_F234'`.
* **K** `stage1Headline_of_pieces`: `Stage1Headline` from the six piece statements, through the
  generic `prop12_of_sets` (free ρ-ranges with a cover hypothesis) and the cover lemmas
  `stage1_cover`, `source_cover` for the ranges of `N7bTubeCert` and `Stage1Headline`.

If a certificate falls short of an endpoint, change the sets given to `prop12_of_sets` and
re-prove the cover (`stage1_cover` is a chain of `le_or_gt` splits); nothing else changes.

The stage-1 partition of `{ρ > 0 : Δ_I(ρ) ≤ 0} ⊆ (0.1706, ∞)` (by `Δ_I > 0` on `(0, 0.1706]`,
`(hth.hN3_signs hex).1`), all intervals closed, exact rationals as in the interface:

| ρ-range | certificate | slot | N7(b) step |
|---|---|---|---|
| `[853/5000, 1827/10000]` | `N7b.ConeCert` | `N7bTubeCert.cone` | `N7b.no_rand_of_cone` |
| `[363/2000, 43/50]` | `VConeCertReg` | `.vcone` | `NoRandVConeRegStatement` |
| `[43/50, 23/25]` | `N7b.StripCert3` | `hN7b_stripW` | `N7b.no_rand_of_strip3` |
| `[23/25, 36/25]` | `VConeCertReg` | `.vcone` | `NoRandVConeRegStatement` |
| `[36/25, 145477/100000]` | `N7b.StripCert3` | `hN7b_stripW` | `N7b.no_rand_of_strip3` |
| `[36369/25000, 145481/100000]` | `N7b.RhoXCert` | `hN7b_rhox` | `RhoXData.no_rand`, `no_rand_x0` |
| `[232769/160000, 291/200]` | `N7b.StripCert3` | `hN7b_stripW` | `N7b.no_rand_of_strip3` |
| `[291/200, ∞)` | `D > 0` on `[0, p*_S]` | `.nocand` | `N7b.no_rand_of_noZero` |

Source part: `[853/5000, 179/200] ∪ [91/100, ∞)` (`N7bTubeCert.source`, `SourcePieceStatement`)
and `[179/200, 91/100]` (`hN7b_sourceW`). Each seam is an overlap: the right end of each row is
`≥` the left end of the next (`0.1827 ≥ 0.1815`, `0.86`, `0.92`, `1.44`, `1.45477 ≥ 1.45476`,
`1.45481 ≥ 1.45480625`, `1.455`; source `0.895`, `0.91`).
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-! ## 1. N7(b) at one `ρ` -/

/-- **The orbit part of N7(b) at one `ρ`**: the `ρ_x` window certificate, or
`D(p*_S) ≠ 0` together with `NoRandStop ρ`. Every certificate outside the `ρ_x` window carries
`D(p*_S) ≠ 0` (`ConeCert.1`, `VConeCertReg.1`, `StripCert3.1`, `D > 0` on `[0, p*_S]`). -/
def OrbitAt (ρ : ℝ) : Prop := N7b.RhoXCert ρ ∨ (D ρ (pStarS ρ) ≠ 0 ∧ NoRandStop ρ)

variable {ρ : ℝ}

/-- `hnorand` of `GenHeadline` at `ρ` (the `ρ_x` case by `N7b.RhoXData.no_rand`). -/
theorem OrbitAt.norand (hρ : 0 < ρ) (h : OrbitAt ρ) (hδ : D ρ (pStarS ρ) ≠ 0) :
    NoRandStop ρ := by
  rcases h with ⟨u0, u, pK, XL, Xtl, XR, h', ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh,
    dl, dh, σl, σh, Ql, Qh, hd⟩ | h
  · exact fun _ _ _ _ _ _ hP hrand hstop =>
      hd.no_rand oneDimStableManifoldStatement hρ hδ hP hrand hstop
  · exact h.2

/-- `hx0` of `GenHeadline` at `ρ`: `D(p*_S) = 0` only in the `ρ_x` case. -/
theorem OrbitAt.x0 (h : OrbitAt ρ) (hδ : D ρ (pStarS ρ) = 0) : N7b.RhoXCert ρ :=
  h.resolve_right fun h' => h'.1 hδ

/-- The cone (`N7b.ConeCert`, `Δ_I ≤ 0`): `D < 0` on `[p*_{BA}, p*_S]`, `N7b.no_rand_of_cone`. -/
theorem orbitAt_cone (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) (h : N7b.ConeCert ρ) : OrbitAt ρ :=
  Or.inr ⟨(h.1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩).ne, fun _ _ _ _ _ _ hP hrand hstop =>
    N7b.no_rand_of_cone oneDimStableManifoldStatement hρ hI h hP hrand hstop⟩

/-- The v0-barrier (`VConeCertReg`, piece V2). -/
theorem orbitAt_vcone (hV2 : NoRandVConeRegStatement) (hρ : 0 < ρ) (h : VConeCertReg ρ) :
    OrbitAt ρ :=
  Or.inr ⟨h.1, hV2 ρ hρ h⟩

/-- The barrier strip (`N7b.StripCert3`, `N7b.no_rand_of_strip3`). -/
theorem orbitAt_strip3 (hρ : 0 < ρ) (h : N7b.StripCert3 ρ) : OrbitAt ρ :=
  Or.inr ⟨h.1, fun _ _ _ _ _ _ hP hrand hstop =>
    N7b.no_rand_of_strip3 oneDimStableManifoldStatement hρ h hP hrand hstop⟩

/-- No junction candidate (`D > 0` on `[0, p*_S]`, `N7b.no_rand_of_noZero`). -/
theorem orbitAt_pos (hρ : 0 < ρ) (h : ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p) : OrbitAt ρ :=
  Or.inr ⟨(h _ ⟨(pStarS_pos hρ).le, le_rfl⟩).ne', fun _ _ _ _ _ _ hP hrand hstop =>
    N7b.no_rand_of_noZero oneDimStableManifoldStatement hρ (fun q hq => (h q hq).ne') hP hrand
      hstop⟩

/-! ## 2. Piece H: the generic headline -/

/-- **Piece H** (`GenHeadline`): Proposition 8 `nprop:alleq` from the data
certificates `hex`, `hth`, `hf234`, the two `C¹` root boxes, and N7(b) as `hnorand`, `hx0`, `hsrc`.
`MainTheorem.prop_alleq_SM_N4z` with
* `hSM := oneDimStableManifoldStatement`; `hN1`, `hN1_tail`, `hN3`, `hN3_tail` from `hth`, `hex`
  and the root boxes (as `Unconditional.prop_alleq_tube_N4u`);
* `hN2`, `hN7_J2`, `hN5`, `hN5_low`, `hN5_hi`, and N4 below the zeros of `D` (`HN4u_of_HN4w`,
  `N7a.N4z_of_N4u` with N2P), from `F234.f234 (F234.dataToCert …)` (as `prop_alleq_F234'`);
* N7(a) by `N7a.n7a_of_certs_N4z`;
* `hN7b` as in `prop_alleq_SM'_N4z`: a randomizing path with `G(0) < E⁰(0)` is an `IsEqPath`;
  limits with positive hazard are excluded by `hsrc` (`N7b.no_steady`, `N7b.no_steady_cross` at
  `p*_{BA}`); if `D(p*_S) = 0`, `hx0` and `RhoXData.no_rand_x0`; otherwise the path stops revealing
  (`N7b.stops_of_noSteady`) and `hnorand` excludes it. -/
theorem genHeadline : GenHeadline := by
  intro hex hth hf234 hN1_root hN3_root hnorand hx0 hsrc
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hN2, hN7_J2, hN2P, hEta, hN5, hN5_low, hN5_hi, hN4w⟩ :=
    F234.f234 (F234.dataToCert _ _ _ _ _ hex hth hf234) (hth.hN3_signs hex).1
  have hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ :=
    ⟨(hth.hN1_signs hex).1, (hth.hN1_signs hex).2, hN1_root⟩
  have hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ :=
    ⟨(hth.hN3_signs hex).1, (hth.hN3_signs hex).2, hN3_root⟩
  have hN4z := N7a.N4z_of_N4u (F234.HN4u_of_HN4w hN4w) hN2P
  refine prop_alleq_SM_N4z hSM hN1 hex.hN1_tail hN2 hN3 (hth.hN3_tail hex) hN4z hN5 hN5_low
    hN7_J2 (N7a.n7a_of_certs_N4z hN1 hN2 hN3 (hth.hN3_tail hex) hN4z hN5 hN7_J2 hN2P hEta) ?_
    hN5_hi
  intro ρ hρ hI p E0 E1 G v0 v1 hM hv0c hcons hpw hrand
  refine le_of_not_gt fun hlt => ?_
  have hP : IsEqPath ρ p E0 E1 G v0 v1 :=
    ⟨hM, hv0c, hcons, by rwa [hM.belief.init] at hlt, hpw⟩
  -- Lemma F.3 (i) `nlem:mixing` for limits with positive hazard: they are sources (`hsrc`)
  have hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False :=
    fun P g hg hP0 hPX hΦ hGc hpP hG hs => by
      by_cases hPA : P = pStarA ρ
      · subst hPA
        exact N7b.no_steady_cross hSM hρ hP hg hpP hG hs hΦ hGc
          (hsrc ρ hρ hI _ ⟨hP0, hPX⟩ hΦ (hGc ▸ hg))
      · exact N7b.no_steady hSM hρ hP hg hP0 (by linarith) hPA hΦ
          (N7b.sourceCert_of_G (hsrc ρ hρ hI P ⟨hP0, hPX⟩ hΦ (hGc ▸ hg) _ _ _
            (Or.inl ⟨hPA, rfl, rfl, rfl⟩))) hpP hG hs
  by_cases hδ0 : D ρ (pStarS ρ) = 0
  · obtain ⟨u0, u, pK, XL, Xtl, XR, h', ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl,
      dh, σl, σh, Ql, Qh, hd⟩ := hx0 ρ hρ hI hδ0
    exact hd.no_rand_x0 hSM hρ hδ0 hP hsteady hrand
  exact hnorand ρ hρ hI hδ0 p E0 E1 G v0 v1 hP hrand
    (N7b.stops_of_noSteady hSM hρ hδ0 hP hsteady)

/-- **Piece H with N7(b) as one fact per `ρ`** (Proposition 8 `nprop:alleq`): `genHeadline` with
`hnorand`, `hx0` from `OrbitAt` (`OrbitAt.norand`, `OrbitAt.x0`). -/
theorem genHeadline_orbit (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (horb : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → OrbitAt ρ) (hsrc : HN7bSource) : F234.Prop12Conclusion :=
  genHeadline hex hth hf234 hN1_root hN3_root
    (fun ρ hρ hI hδ => (horb ρ hρ hI).norand hρ hδ) (fun ρ hρ hI hδ => (horb ρ hρ hI).x0 hδ) hsrc

/-! ## 3. The cover -/

/-- `Δ_I ≤ 0` forces `ρ > 0.1706` (`Δ_I > 0` on `(0, 0.1706]`, `prop:IR`). -/
theorem gt_of_deltaI_nonpos (hN3 : F234.HN3pos) (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) :
    853 / 5000 < ρ :=
  lt_of_not_ge fun h => (hN3 ρ ⟨hρ, by linarith⟩).not_ge hI

/-- **The orbit partition of stage 1** (Proposition 8 `nprop:alleq`, N7(b)): every
`ρ > 0.1706` lies in the cone range, the v0-barrier ranges, the strip windows, the `ρ_x` window or
the no-candidate range, with exactly the binders of `N7bTubeCert` and `Stage1Headline`. -/
theorem stage1_cover : ∀ ρ : ℝ, 853 / 5000 < ρ →
    ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000) ∨
      ρ ∈ Icc (363 / 2000 : ℝ) (43 / 50) ∪ Icc (23 / 25) (36 / 25) ∨
      ρ ∈ Icc (43 / 50 : ℝ) (23 / 25) ∪ Icc (36 / 25) (145477 / 100000) ∪
        Icc (232769 / 160000) (291 / 200) ∨
      ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000) ∨
      ρ ∈ Ici (291 / 200 : ℝ) := by
  intro ρ h0
  simp only [mem_union, mem_Icc, mem_Ici]
  rcases le_or_gt ρ (1827 / 10000) with h1 | h1
  · exact Or.inl ⟨h0.le, h1⟩
  rcases le_or_gt ρ (43 / 50) with h2 | h2
  · exact Or.inr (Or.inl (Or.inl ⟨by linarith, h2⟩))
  rcases le_or_gt ρ (23 / 25) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inl ⟨h2.le, h3⟩))))
  rcases le_or_gt ρ (36 / 25) with h4 | h4
  · exact Or.inr (Or.inl (Or.inr ⟨h3.le, h4⟩))
  rcases le_or_gt ρ (145477 / 100000) with h5 | h5
  · exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨h4.le, h5⟩))))
  rcases le_or_gt ρ (145481 / 100000) with h6 | h6
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h6⟩)))
  rcases le_or_gt ρ (291 / 200) with h7 | h7
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨by linarith, h7⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h7.le)))

/-- **The source partition of stage 1**: every `ρ > 0.1706` lies in
the source range of `N7bTubeCert` or in the window `[0.895, 0.91]` of `hN7b_sourceW`. -/
theorem source_cover : ∀ ρ : ℝ, 853 / 5000 < ρ →
    ρ ∈ Icc (853 / 5000 : ℝ) (179 / 200) ∪ Ici (91 / 100) ∨
      ρ ∈ Icc (179 / 200 : ℝ) (91 / 100) := by
  intro ρ h0
  simp only [mem_union, mem_Icc, mem_Ici]
  rcases le_or_gt ρ (179 / 200) with h1 | h1
  · exact Or.inl (Or.inl ⟨h0.le, h1⟩)
  rcases le_or_gt ρ (91 / 100) with h2 | h2
  · exact Or.inr ⟨h1.le, h2⟩
  · exact Or.inl (Or.inr h2.le)

/-- **Proposition 8 (`nprop:alleq`) from N7(b) certificates on free ρ-ranges**:
`genHeadline_orbit` with `OrbitAt` from the cone (`Scone`), the v0-barrier (`Svc`, with piece V2),
the strip (`Sst`), the `ρ_x` window (`Srx`) and no candidate (`Snc`), covering `(0.1706, ∞)`
(`hcover`), and the source property from `Ssrc` and the window `SsrcW` (`hcoverS`). The ranges are
hypotheses so that the integration step can move an endpoint by re-proving the cover only. -/
theorem prop12_of_sets (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (Scone Svc Sst Srx Snc Ssrc SsrcW : Set ℝ)
    (hcone : ∀ ρ ∈ Scone, 0 < ρ → N7b.ConeCert ρ)
    (hvc : ∀ ρ ∈ Svc, 0 < ρ → VConeCertReg ρ) (hV2 : NoRandVConeRegStatement)
    (hst : ∀ ρ ∈ Sst, N7b.StripCert3 ρ) (hrx : ∀ ρ ∈ Srx, N7b.RhoXCert ρ)
    (hnc : ∀ ρ ∈ Snc, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p)
    (hcover : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Scone ∨ ρ ∈ Svc ∨ ρ ∈ Sst ∨ ρ ∈ Srx ∨ ρ ∈ Snc)
    (hsrc : ∀ ρ ∈ Ssrc, 0 < ρ → SourceAt ρ) (hsrcW : ∀ ρ ∈ SsrcW, ΔI ρ ≤ 0 → SourceAt ρ)
    (hcoverS : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Ssrc ∨ ρ ∈ SsrcW) : F234.Prop12Conclusion := by
  have hgt := fun ρ (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) =>
    gt_of_deltaI_nonpos (hth.hN3_signs hex).1 hρ hI
  refine genHeadline_orbit hex hth hf234 hN1_root hN3_root (fun ρ hρ hI => ?_)
    (fun ρ hρ hI => ?_)
  · rcases hcover ρ (hgt ρ hρ hI) with h | h | h | h | h
    · exact orbitAt_cone hρ hI (hcone ρ h hρ)
    · exact orbitAt_vcone hV2 hρ (hvc ρ h hρ)
    · exact orbitAt_strip3 hρ (hst ρ h)
    · exact Or.inl (hrx ρ h)
    · exact orbitAt_pos hρ (hnc ρ h hρ)
  · rcases hcoverS ρ (hgt ρ hρ hI) with h | h
    · exact hsrc ρ h hρ
    · exact hsrcW ρ h hI

/-! ## 4. Piece K: the stage-1 headline -/

set_option linter.unusedVariables false in
/-- **Piece K** (`Stage1Headline`; Proposition 8 `nprop:alleq`): the stage-1
headline from the piece statements C (`ConePieceStatement`), V1 (`VConePieceStatement`), V2
(`NoRandVConeRegStatement`), N (`NoCandPieceStatement`) and S (`SourcePieceStatement`), by
`prop12_of_sets` with the ranges of `N7bTubeCert` and the ODE windows (`hN7b_stripW`, `hN7b_rhox`,
`hN7b_sourceW`) and the covers `stage1_cover`, `source_cover`. `hR` (piece R) is not used here:
it enters through the proofs of V1 and N; it stays a binder so that the headline lists every
piece. -/
theorem stage1Headline_of_pieces (hR : RhoSqStatement) (hC : ConePieceStatement)
    (hV1 : VConePieceStatement) (hV2 : NoRandVConeRegStatement) (hN : NoCandPieceStatement)
    (hS : SourcePieceStatement) : N7bT.Stage1Headline := by
  intro hex hth hf234 hN1_root hN3_root hT hN7b_stripW hN7b_rhox hN7b_sourceW
  refine prop12_of_sets hex hth hf234 hN1_root hN3_root _ _ _ _ _ _ _ (fun ρ h hρ => ?_)
    (fun ρ h hρ => ?_) hV2 hN7b_stripW hN7b_rhox (fun ρ h hρ => ?_) stage1_cover
    (fun ρ h hρ => ?_) hN7b_sourceW source_cover
  · obtain ⟨K, TS, TA, m, lo, hi, hρK, hK⟩ := hT.cone ρ h
    exact hC K TS TA m lo hi hK ρ hρK hρ
  · obtain ⟨K, TS, TA, pv, m, lo, hi, sg, hρK, hK⟩ := hT.vcone ρ h
    exact hV1 K TS TA pv m lo hi sg hK ρ hρK hρ
  · obtain ⟨K, TS, TA, hρK, hK⟩ := hT.nocand ρ h
    exact hN K TS TA hK ρ hρK hρ
  · obtain ⟨K, TA, hρK, hK⟩ := hT.source ρ h
    exact hS K TA hK ρ hρK hρ

end RevealingRR.N7bT
