import RevealingRR.N7bVConeT
import RevealingRR.N7bTubeStage1

/-!
# Proposition 8 `nprop:alleq` with N7(b) from tube pieces, stage 2: no window at `p*_{BA}`

Interface: `N7bTubeInterface.lean` §6 (`Stage2Headline`), §7 (`N7bTubeCert2`). N7(b) enters
Proposition 8 `nprop:alleq` through Lemma F.3 `nlem:mixing` (i) and (iv).


* `prop12_of_sets2`: the flexible cover lemma `prop12_of_sets` with the stage-2 v0-barrier
  certificate `VConeCert` (piece V2′ `noRandVCone`) and no source window.
* `stage2Headline_of_pieces`, **`stage2Headline : Stage2Headline`**: the strip window
  `[0.86, 0.92]` and the source window `[0.895, 0.91]` around `p*_{BA}` are gone; what stays ODE
  is `hN7b_stripX` (the `ρ_x` flanks) and `hN7b_rhox`.
* `Stage2HeadlineRhoX a b`, **`stage2HeadlineRhoX`**: the same with the `ρ_x` flanks and window
  replaced by one hypothesis `∀ ρ ∈ [a, b], N7b.RhoXCert ρ` for any `a ≤ 36/25`, `291/200 ≤ b`
  (a C¹ symmetric tube gives it on `[1.40, 1.50]`, `MainTheoremN7bTubeFull.lean`); with it,
  N7(b) has no ODE input at all.

Stage-2 partition of `{ρ > 0 : Δ_I(ρ) ≤ 0} ⊆ (0.1706, ∞)`:

| ρ-range | certificate | slot | N7(b) step |
|---|---|---|---|
| `[853/5000, 1827/10000]` | `N7b.ConeCert` | `N7bTubeCert2.cone` | `N7b.no_rand_of_cone` |
| `[363/2000, 36/25]` | `VConeCert` | `.vcone` (stage-1 or stage-2 piece) | `noRandVCone` |
| `[36/25, 145477/100000]` | `N7b.StripCert3` | `hN7b_stripX` | `N7b.no_rand_of_strip3` |
| `[232769/160000, 291/200]` | `N7b.StripCert3` | `hN7b_stripX` | `N7b.no_rand_of_strip3` |
| `[36369/25000, 145481/100000]` | `N7b.RhoXCert` | `hN7b_rhox` | `RhoXData.no_rand`, `no_rand_x0` |
| `[291/200, ∞)` | `D > 0` on `[0, p*_S]` | `.nocand` | `N7b.no_rand_of_noZero` |

Source: `[853/5000, ∞)` (`N7bTubeCert2.source`; `SourcePieceStatement` or
`SourcePiece1Statement`). In the `ρ_x`-free variant the rows `hN7b_stripX`, `hN7b_rhox` are
replaced by `[a, b]` (`hX`).
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

variable {ρ : ℝ}

/-! ## 1. The stage-2 v0-barrier in the orbit split -/

/-- A stage-1 v0-barrier certificate is a stage-2 one (drop the regularity condition). -/
theorem VConeCertReg.toCert (h : VConeCertReg ρ) : VConeCert ρ :=
  ⟨h.1, fun pb hpb hD => by
    obtain ⟨pv, m, hd, -⟩ := h.2 pb hpb hD
    exact ⟨pv, m, hd⟩⟩

/-- The v0-barrier through `p*_{BA}` (`VConeCert`, piece V2′). -/
theorem orbitAt_vconeT (hV2 : NoRandVConeStatement) (hρ : 0 < ρ) (h : VConeCert ρ) :
    OrbitAt ρ :=
  Or.inr ⟨h.1, hV2 ρ hρ h⟩

/-- **Proposition 8 (`nprop:alleq`) from N7(b) certificates on free ρ-ranges, stage 2**:
as `prop12_of_sets`, with the v0-barrier certificate `VConeCert` (piece V2′, region
through `p*_{BA}` allowed) and the source property on one set `Ssrc` covering `(0.1706, ∞)`. -/
theorem prop12_of_sets2 (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (Scone Svc Sst Srx Snc Ssrc : Set ℝ)
    (hcone : ∀ ρ ∈ Scone, 0 < ρ → N7b.ConeCert ρ)
    (hvc : ∀ ρ ∈ Svc, 0 < ρ → VConeCert ρ) (hV2 : NoRandVConeStatement)
    (hst : ∀ ρ ∈ Sst, N7b.StripCert3 ρ) (hrx : ∀ ρ ∈ Srx, N7b.RhoXCert ρ)
    (hnc : ∀ ρ ∈ Snc, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p)
    (hcover : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Scone ∨ ρ ∈ Svc ∨ ρ ∈ Sst ∨ ρ ∈ Srx ∨ ρ ∈ Snc)
    (hsrc : ∀ ρ ∈ Ssrc, 0 < ρ → SourceAt ρ) (hcoverS : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Ssrc) :
    F234.Prop12Conclusion := by
  have hgt := fun ρ (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) =>
    gt_of_deltaI_nonpos (hth.hN3_signs hex).1 hρ hI
  refine genHeadline_orbit hex hth hf234 hN1_root hN3_root (fun ρ hρ hI => ?_)
    (fun ρ hρ hI => hsrc ρ (hcoverS ρ (hgt ρ hρ hI)) hρ)
  rcases hcover ρ (hgt ρ hρ hI) with h | h | h | h | h
  · exact orbitAt_cone hρ hI (hcone ρ h hρ)
  · exact orbitAt_vconeT hV2 hρ (hvc ρ h hρ)
  · exact orbitAt_strip3 hρ (hst ρ h)
  · exact Or.inl (hrx ρ h)
  · exact orbitAt_pos hρ (hnc ρ h hρ)

/-! ## 2. The cover -/

/-- **The orbit partition of stage 2**: every `ρ > 0.1706` lies in the cone range,
the v0-barrier range `[0.1815, 1.44]`, the `ρ_x` strip flanks, the `ρ_x` window or the
no-candidate range, with the binders of `N7bTubeCert2` and `Stage2Headline`. -/
theorem stage2_cover : ∀ ρ : ℝ, 853 / 5000 < ρ →
    ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000) ∨ ρ ∈ Icc (363 / 2000 : ℝ) (36 / 25) ∨
      ρ ∈ Icc (36 / 25 : ℝ) (145477 / 100000) ∪ Icc (232769 / 160000) (291 / 200) ∨
      ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000) ∨ ρ ∈ Ici (291 / 200 : ℝ) := by
  intro ρ h0
  simp only [mem_union, mem_Icc, mem_Ici]
  rcases le_or_gt ρ (1827 / 10000) with h1 | h1
  · exact Or.inl ⟨h0.le, h1⟩
  rcases le_or_gt ρ (36 / 25) with h2 | h2
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  rcases le_or_gt ρ (145477 / 100000) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h2.le, h3⟩)))
  rcases le_or_gt ρ (145481 / 100000) with h4 | h4
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, h4⟩)))
  rcases le_or_gt ρ (291 / 200) with h5 | h5
  · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨by linarith, h5⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h5.le)))

/-- **The orbit partition without the `ρ_x` flanks** (`ρ_x`-free variant): for `a ≤ 36/25` and
`291/200 ≤ b`, every `ρ > 0.1706` lies in the cone range, the v0-barrier range, `[a, b]` or the
no-candidate range. -/
theorem stage2_coverX {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b) :
    ∀ ρ : ℝ, 853 / 5000 < ρ →
    ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000) ∨ ρ ∈ Icc (363 / 2000 : ℝ) (36 / 25) ∨
      ρ ∈ (∅ : Set ℝ) ∨ ρ ∈ Icc a b ∨ ρ ∈ Ici (291 / 200 : ℝ) := by
  intro ρ h0
  simp only [mem_Icc, mem_Ici, mem_empty_iff_false, false_or]
  rcases le_or_gt ρ (1827 / 10000) with h1 | h1
  · exact Or.inl ⟨h0.le, h1⟩
  rcases le_or_gt ρ (36 / 25) with h2 | h2
  · exact Or.inr (Or.inl ⟨by linarith, h2⟩)
  rcases le_or_gt ρ (291 / 200) with h3 | h3
  · exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩))
  · exact Or.inr (Or.inr (Or.inr h3.le))

/-! ## 3. The stage-2 certificate gives the four N7(b) facts -/

/-- **What `N7bTubeCert2` delivers**, from the piece statements: the cone, the
v0-barrier (stage-1 pieces through `VConeCertReg.toCert`), no candidate, and the source property
on `[0.1706, ∞)`. -/
theorem cert2_facts (hC : ConePieceStatement) (hV1 : VConePieceStatement)
    (hV1' : VConePiece1Statement) (hN : NoCandPieceStatement) (hS : SourcePieceStatement)
    (hS' : SourcePiece1Statement) (hT2 : N7bTubeCert2) :
    (∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), 0 < ρ → N7b.ConeCert ρ) ∧
      (∀ ρ ∈ Icc (363 / 2000 : ℝ) (36 / 25), 0 < ρ → VConeCert ρ) ∧
      (∀ ρ ∈ Ici (291 / 200 : ℝ), 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p) ∧
      (∀ ρ ∈ Ici (853 / 5000 : ℝ), 0 < ρ → SourceAt ρ) := by
  refine ⟨fun ρ h hρ => ?_, fun ρ h hρ => ?_, fun ρ h hρ => ?_, fun ρ h hρ => ?_⟩
  · obtain ⟨K, TS, TA, m, lo, hi, hρK, hK⟩ := hT2.cone ρ h
    exact hC K TS TA m lo hi hK ρ hρK hρ
  · rcases hT2.vcone ρ h with ⟨K, TS, TA, pv, m, lo, hi, sg, hρK, hK⟩ |
      ⟨K, TS, c, pmax, θ, pv, m, lo, hi, hρK, hK⟩
    · exact (hV1 K TS TA pv m lo hi sg hK ρ hρK hρ).toCert
    · exact hV1' K TS c pmax θ pv m lo hi hK ρ hρK hρ
  · obtain ⟨K, TS, TA, hρK, hK⟩ := hT2.nocand ρ h
    exact hN K TS TA hK ρ hρK hρ
  · rcases hT2.source ρ h with ⟨K, TA, hρK, hK⟩ | ⟨K, c, pmax, θ, hρK, hK⟩
    · exact hS K TA hK ρ hρK hρ
    · exact hS' K c pmax θ hK ρ hρK hρ

/-! ## 4. The stage-2 headline -/

/-- **The stage-2 headline from the pieces** (`Stage2Headline`; Proposition 8 `nprop:alleq`):
`prop12_of_sets2` with the ranges of `N7bTubeCert2` (`cert2_facts`), the ODE inputs
`hN7b_stripX`, `hN7b_rhox` and the cover `stage2_cover`. Pieces: C, V1 (stage-1 v0-barrier pieces),
V1′, V2′ (`NoRandVConeStatement`, which also serves the stage-1 pieces), N, S, S′. Piece R enters
through the proofs of V1, V1′ and N; it stays a binder so that the headline lists every piece. -/
theorem stage2Headline_of_pieces (_hR : RhoSqStatement) (hC : ConePieceStatement)
    (hV1 : VConePieceStatement) (hV1' : VConePiece1Statement) (hV2' : NoRandVConeStatement)
    (hN : NoCandPieceStatement) (hS : SourcePieceStatement) (hS' : SourcePiece1Statement) :
    Stage2Headline := by
  intro hex hth hf234 hN1_root hN3_root hT2 hN7b_stripX hN7b_rhox
  obtain ⟨hcone, hvc, hnc, hsrc⟩ := cert2_facts hC hV1 hV1' hN hS hS' hT2
  exact prop12_of_sets2 hex hth hf234 hN1_root hN3_root _ _ _ _ _ _ hcone hvc hV2' hN7b_stripX
    hN7b_rhox hnc stage2_cover hsrc fun _ h => le_of_lt h

/-- **Stage-2 headline of N7(b) by tubes** (Proposition 8 `nprop:alleq`): every piece
statement is proved (R `rhoSq`, C `conePiece`, V1 `vconePiece`, V1′ `vconePiece1`, V2′
`noRandVCone`, N `noCandPiece`, S `sourcePiece`, S′ `sourcePiece1`), so `Stage2Headline` holds
outright: the only ODE inputs left in N7(b) are `hN7b_stripX` and `hN7b_rhox` (the `ρ_x` window). -/
theorem stage2Headline : Stage2Headline :=
  stage2Headline_of_pieces N7bT.rhoSq N7bT.conePiece N7bT.vconePiece vconePiece1 noRandVCone
    N7bT.noCandPiece N7bT.sourcePiece sourcePiece1

/-! ## 5. The variant without the `ρ_x` flanks and window -/

set_option linter.unusedVariables false in
/-- **Stage-2 headline with the `ρ_x` window from one range certificate** (Proposition 8
`nprop:alleq`): as `Stage2Headline`, with `hN7b_stripX` and `hN7b_rhox` replaced by
`hX : ∀ ρ ∈ [a, b], N7b.RhoXCert ρ`. For `a ≤ 36/25`, `291/200 ≤ b` it holds
(`stage2HeadlineRhoX`); with `hX` proved from polynomial tube inequalities
(a C¹ symmetric tube on `[1.40, 1.50]`), N7(b) has no ODE input. -/
def Stage2HeadlineRhoX (a b : ℝ) : Prop :=
  ∀ (hex : Tube.Data_exclusive.Certificate) (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hT2 : N7bTubeCert2) (hX : ∀ ρ ∈ Icc a b, N7b.RhoXCert ρ), F234.Prop12Conclusion

/-- **The `ρ_x`-free stage-2 headline from the pieces** (Proposition 8 `nprop:alleq`):
`prop12_of_sets2` with `N7bTubeCert2` (`cert2_facts`), `hX` on `[a, b]` (`RhoXData.no_rand`
for `hnorand`, `hx0` immediate through `OrbitAt`), no strip slot, and the cover `stage2_coverX`. -/
theorem stage2HeadlineRhoX_of_pieces (_hR : RhoSqStatement) (hC : ConePieceStatement)
    (hV1 : VConePieceStatement) (hV1' : VConePiece1Statement) (hV2' : NoRandVConeStatement)
    (hN : NoCandPieceStatement) (hS : SourcePieceStatement) (hS' : SourcePiece1Statement)
    {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b) : Stage2HeadlineRhoX a b := by
  intro hex hth hf234 hN1_root hN3_root hT2 hX
  obtain ⟨hcone, hvc, hnc, hsrc⟩ := cert2_facts hC hV1 hV1' hN hS hS' hT2
  exact prop12_of_sets2 hex hth hf234 hN1_root hN3_root _ _ ∅ _ _ _ hcone hvc hV2'
    (fun _ h => h.elim) hX hnc (stage2_coverX ha hb) hsrc fun _ h => le_of_lt h

/-- **Stage-2 headline, `ρ_x`-free form, outright** (Proposition 8 `nprop:alleq`): every piece is
proved, so for any `a ≤ 36/25`, `291/200 ≤ b` Proposition 8 `nprop:alleq` follows from the data certificates, the
root boxes, `N7bTubeCert2` and `N7b.RhoXCert` on `[a, b]`. -/
theorem stage2HeadlineRhoX {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b) :
    Stage2HeadlineRhoX a b :=
  stage2HeadlineRhoX_of_pieces N7bT.rhoSq N7bT.conePiece N7bT.vconePiece vconePiece1 noRandVCone
    N7bT.noCandPiece N7bT.sourcePiece sourcePiece1 ha hb

end RevealingRR.N7bT
