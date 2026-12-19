import RevealingRR.MainTheoremRootBox
import RevealingRR.MainTheoremN7bTubeFull

/-!
# Proposition 8 `nprop:alleq` with N7(b) from polynomial tubes and the root boxes in two-point form

The twins of the stage-2 N7(b) tube chain (`MainTheoremN7bTube2.lean`,
`MainTheoremN7bTube2Data.lean`, `MainTheoremN7bTubeFull.lean`) with the two `C¹` root boxes
`hN1_root`, `hN3_root` replaced by their two-point forms `hN1_pair : HN1Pair`,
`hN3_pair : HN3Pair` (`RootBoxPair.lean` §3). The headline goes through `prop12_of_sets2`, not
through `prop_alleq_F234_data'`. No existing statement is changed.

As in `MainTheoremRootBox.lean`, the chain is re-entered at the thresholds: the root boxes enter
only through `ThresholdsAt`, which `thresholds_of_certs` gives from `hex`, `hth` and the two-point
forms. Reused unchanged: `genHeadline_orbit_thr` (`MainTheoremRootBox.lean` §4), the N7(b) facts
`N7bT.cert2_facts`, `N7bT.orbitAt_cone`, `N7bT.orbitAt_vconeT`, `N7bT.orbitAt_strip3`,
`N7bT.orbitAt_pos`, the cover `N7bT.stage2_coverX`, the proved pieces and the data lemmas
`N7bT.tubeCert2_of_data`, `N7bT.Data_rhox.rhoXRange`.

* `prop12_of_sets2_thr`: `N7bT.prop12_of_sets2` with `hN1_root`, `hN3_root` replaced by
  `hthr : ThresholdsAt` (same body, `genHeadline_orbit_thr` for `N7bT.genHeadline_orbit`);
* `Stage2HeadlineRhoX a b`, `stage2HeadlineRhoX`: the twin of `N7bT.Stage2HeadlineRhoX`,
  `N7bT.stage2HeadlineRhoX` (every piece proved);
* `prop_alleq_N7bTube2RhoX`: the twin of `Unconditional.prop_alleq_N7bTube2RhoX` (`hT2` from the
  three N7(b) data certificates);
* `prop_alleq_N7bTubeFull`: the twin of `Unconditional.prop_alleq_N7bTubeFull` (`hX` from the
  `ρ_x` data certificate): Proposition 8 `nprop:alleq` from `hex`, `hth`, `hf234`, `hN1_pair`, `hN3_pair` and the four
  N7(b) data certificates.
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-! ## 1. The flexible cover lemma of stage 2 at the thresholds -/

/-- **`N7bT.prop12_of_sets2` at the thresholds** (Proposition 8 `nprop:alleq`):
N7(b) certificates on free ρ-ranges with a cover of `(0.1706, ∞)`, the stage-2
v0-barrier certificate `N7bT.VConeCert` (piece V2′) and the source property on one set `Ssrc`;
the root boxes enter only through `hthr : ThresholdsAt`. -/
theorem prop12_of_sets2_thr (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hthr : ThresholdsAt) (Scone Svc Sst Srx Snc Ssrc : Set ℝ)
    (hcone : ∀ ρ ∈ Scone, 0 < ρ → N7b.ConeCert ρ)
    (hvc : ∀ ρ ∈ Svc, 0 < ρ → N7bT.VConeCert ρ) (hV2 : N7bT.NoRandVConeStatement)
    (hst : ∀ ρ ∈ Sst, N7b.StripCert3 ρ) (hrx : ∀ ρ ∈ Srx, N7b.RhoXCert ρ)
    (hnc : ∀ ρ ∈ Snc, 0 < ρ → ∀ p ∈ Icc 0 (pStarS ρ), 0 < D ρ p)
    (hcover : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Scone ∨ ρ ∈ Svc ∨ ρ ∈ Sst ∨ ρ ∈ Srx ∨ ρ ∈ Snc)
    (hsrc : ∀ ρ ∈ Ssrc, 0 < ρ → N7bT.SourceAt ρ)
    (hcoverS : ∀ ρ : ℝ, 853 / 5000 < ρ → ρ ∈ Ssrc) : F234.Prop12Conclusion := by
  have hgt := fun ρ (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) =>
    N7bT.gt_of_deltaI_nonpos (hth.hN3_signs hex).1 hρ hI
  refine genHeadline_orbit_thr hex hth hf234 hthr (fun ρ hρ hI => ?_)
    (fun ρ hρ hI => hsrc ρ (hcoverS ρ (hgt ρ hρ hI)) hρ)
  rcases hcover ρ (hgt ρ hρ hI) with h | h | h | h | h
  · exact N7bT.orbitAt_cone hρ hI (hcone ρ h hρ)
  · exact N7bT.orbitAt_vconeT hV2 hρ (hvc ρ h hρ)
  · exact N7bT.orbitAt_strip3 hρ (hst ρ h)
  · exact Or.inl (hrx ρ h)
  · exact N7bT.orbitAt_pos hρ (hnc ρ h hρ)

/-! ## 2. The `ρ_x`-free stage-2 headline in two-point form -/

set_option linter.unusedVariables false in
/-- **The `ρ_x`-free stage-2 headline with the root boxes in two-point form** (twin of
`N7bT.Stage2HeadlineRhoX`; Proposition 8 `nprop:alleq`): `N7bT.Stage2HeadlineRhoX a b` with `hN1_root`,
`hN3_root` replaced by `hN1_pair : HN1Pair`, `hN3_pair : HN3Pair`; every other binder verbatim
(`hT2 : N7bTubeCert2` and `hX : N7b.RhoXCert` on `[a, b]`). -/
def Stage2HeadlineRhoX (a b : ℝ) : Prop :=
  ∀ (hex : Tube.Data_exclusive.Certificate) (hth : Tube.Data_thresholds.Certificate)
    (hf234 : F234.Data_F234.Certificate) (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (hT2 : N7bT.N7bTubeCert2) (hX : ∀ ρ ∈ Icc a b, N7b.RhoXCert ρ), F234.Prop12Conclusion

/-- **The `ρ_x`-free stage-2 headline, two-point form, outright** (`Stage2HeadlineRhoX`; Proposition 8
`nprop:alleq`): for `a ≤ 36/25`, `291/200 ≤ b`, the proof of
`N7bT.stage2HeadlineRhoX_of_pieces` with the proved pieces (C `conePiece`, V1 `vconePiece`, V1′
`vconePiece1`, V2′ `noRandVCone`, N `noCandPiece`, S `sourcePiece`, S′ `sourcePiece1`, through
`N7bT.cert2_facts`), the cover `N7bT.stage2_coverX`, and `prop12_of_sets2_thr` with the thresholds
`thresholds_of_certs`. -/
theorem stage2HeadlineRhoX {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b) :
    Stage2HeadlineRhoX a b := by
  intro hex hth hf234 hN1 hN3 hT2 hX
  obtain ⟨hcone, hvc, hnc, hsrc⟩ := N7bT.cert2_facts N7bT.conePiece N7bT.vconePiece
    N7bT.vconePiece1 N7bT.noCandPiece N7bT.sourcePiece N7bT.sourcePiece1 hT2
  exact prop12_of_sets2_thr hex hth hf234 (thresholds_of_certs hex hth hN1 hN3) _ _ ∅ _ _ _
    hcone hvc N7bT.noRandVCone (fun _ h => h.elim) hX hnc (N7bT.stage2_coverX ha hb) hsrc
    fun _ h => le_of_lt h

/-! ## 3. The data level -/

/-- **Proposition 8 (`nprop:alleq`), stage 2 of N7(b) by tubes, root boxes in two-point form, from the
certified data** (twin of `Unconditional.prop_alleq_N7bTube2RhoX`): `stage2HeadlineRhoX` with
`hT2` from the three N7(b) data certificates `hsrcnc`, `horbit`, `hstage2`
(`N7bT.tubeCert2_of_data`). For any box `[a, b] ⊇ [36/25, 291/200]` the N7(b) input left is
`hX : N7b.RhoXCert` on `[a, b]`. -/
theorem prop_alleq_N7bTube2RhoX {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b)
    (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (hsrcnc : N7bT.Data_srcnc.Certificate) (horbit : N7bT.Data_orbit.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hX : ∀ ρ ∈ Icc a b, N7b.RhoXCert ρ) :
    F234.Prop12Conclusion :=
  stage2HeadlineRhoX ha hb hex hth hf234 hN1_pair hN3_pair
    (N7bT.tubeCert2_of_data hsrcnc horbit hstage2) hX

/-- **Proposition 8 (`nprop:alleq`) with N7(b) entirely from polynomial tube inequalities, root boxes
in two-point form** (twin of `Unconditional.prop_alleq_N7bTubeFull`): `prop_alleq_N7bTube2RhoX`
at `[a, b] = [7/5, 3/2]` with `hX` (Lemma F.3 `nlem:mixing` (iv)) from the `ρ_x` data certificate
(`N7bT.Data_rhox.rhoXRange`). Hypotheses: the box certificates `hex`, `hth`, `hf234`, the
two-point root boxes `hN1_pair`, `hN3_pair`, and the four N7(b) data certificates. -/
theorem prop_alleq_N7bTubeFull (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_pair : HN1Pair) (hN3_pair : HN3Pair)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate) :
    F234.Prop12Conclusion :=
  prop_alleq_N7bTube2RhoX (a := 7 / 5) (b := 3 / 2) (by norm_num) (by norm_num) hex hth hf234
    hN1_pair hN3_pair hsrcnc horbit hstage2 (N7bT.Data_rhox.rhoXRange hrhox hsrcnc)

end RevealingRR.RootBox
