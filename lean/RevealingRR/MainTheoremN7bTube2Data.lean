import RevealingRR.MainTheoremN7bTube2
import RevealingRR.N7bTubeDataStage2

/-!
# Proposition 8 `nprop:alleq` with N7(b) from polynomial tubes, stage 2, from the certified data

Interface: `N7bTubeInterface.lean` §7.

* `Unconditional.prop_alleq_N7bTube2` (Proposition 8 `nprop:alleq`): `N7bT.stage2Headline` with
  `hT2 : N7bTubeCert2` discharged by the three data certificates (`N7bT.tubeCert2_of_data`);
  remaining N7(b) hypotheses `hN7b_stripX` (the `ρ_x` flanks) and `hN7b_rhox`;
* `Unconditional.prop_alleq_N7bTube2RhoX`: `N7bT.stage2HeadlineRhoX` with `hT2` discharged the
  same way; the only N7(b) hypothesis left is `hX : N7b.RhoXCert` on a box `[a, b]` with
  `a ≤ 36/25`, `291/200 ≤ b`.

The data certificates: `N7bT.Data_srcnc.Certificate` (`N7bTubeDataSrcNc.lean`),
`N7bT.Data_orbit.Certificate` (`N7bTubeDataOrbit.lean`) and `N7bT.Data_stage2.Certificate`
(`N7bTubeDataStage2.lean`).
-/

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq`, stage 2 of N7(b) by tubes, from the certified data**:
`N7bT.Stage2Headline` (`N7bT.stage2Headline`) with the tube certificate
`hT2 : N7bTubeCert2` replaced by the three data certificates `hsrcnc`, `horbit`, `hstage2`
(through `N7bT.tubeCert2_of_data`). No window at `p*_{BA}` remains; what stays ODE is
`hN7b_stripX` (the `ρ_x` flanks `[1.44, 1.45477] ∪ [1.45480625, 1.455]`) and
`hN7b_rhox` (verbatim). Hypotheses otherwise as `prop_alleq_F234_data'`: the box certificates
`hex`, `hth`, `hf234` and the two `C¹` root boxes. -/
theorem prop_alleq_N7bTube2 (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hsrcnc : N7bT.Data_srcnc.Certificate) (horbit : N7bT.Data_orbit.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate)
    (hN7b_stripX : ∀ ρ ∈ Icc (36 / 25 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (291 / 200), N7b.StripCert3 ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ) :
    F234.Prop12Conclusion :=
  N7bT.stage2Headline hex hth hf234 hN1_root hN3_root
    (N7bT.tubeCert2_of_data hsrcnc horbit hstage2) hN7b_stripX hN7b_rhox

/-- **Proposition 8 `nprop:alleq`, stage 2, `ρ_x` window from one range certificate,
from the certified data**: `N7bT.Stage2HeadlineRhoX a b`
(`N7bT.stage2HeadlineRhoX`) with `hT2` replaced by the three data certificates. For any box
`[a, b] ⊇ [36/25, 291/200]` the only N7(b) input left is `hX : N7b.RhoXCert` on `[a, b]` (the
`ρ_x` certificate, supplied in `MainTheoremN7bTubeFull.lean`); every other hypothesis as
`prop_alleq_N7bTube2`. -/
theorem prop_alleq_N7bTube2RhoX {a b : ℝ} (ha : a ≤ 36 / 25) (hb : 291 / 200 ≤ b)
    (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hsrcnc : N7bT.Data_srcnc.Certificate) (horbit : N7bT.Data_orbit.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hX : ∀ ρ ∈ Icc a b, N7b.RhoXCert ρ) :
    F234.Prop12Conclusion :=
  N7bT.stage2HeadlineRhoX ha hb hex hth hf234 hN1_root hN3_root
    (N7bT.tubeCert2_of_data hsrcnc horbit hstage2) hX

end RevealingRR.Unconditional
