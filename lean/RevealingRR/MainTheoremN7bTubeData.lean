import RevealingRR.N7bTubeStage1
import RevealingRR.N7bTubeDataSrcNc
import RevealingRR.N7bTubeDataOrbit

/-!
# Proposition 8 `nprop:alleq` with N7(b) from polynomial tubes, from the certified data (stage 1)

Interface: `N7bTubeInterface.lean` §4, §6.

* `N7bT.tubeCert_of_data`: the tube certificate `N7bTubeCert` from the two data certificates,
  `N7bT.Data_srcnc.Certificate` (no candidate and source, `N7bTubeDataSrcNc.lean`; data
  `TubeDataN7bSrcNc.lean`) and `N7bT.Data_orbit.Certificate` (cone and v0-barrier,
  `N7bTubeDataOrbit.lean`; data `TubeDataN7bOrbit.lean`);
* `Unconditional.prop_alleq_N7bTube` (Proposition 8 `nprop:alleq`): `N7bT.stage1Headline` with
  `hT : N7bTubeCert` discharged by the two data certificates.
-/

namespace RevealingRR.N7bT

/-- **`N7bTubeCert` from the certified data** (Proposition 8 `nprop:alleq`):
`cone`, `vcone` from `Data_orbit.Certificate` (`Data_orbit.cone`, `Data_orbit.vcone`), `nocand`,
`source` from `Data_srcnc.Certificate` (`Data_srcnc.nocand`, `Data_srcnc.source`). -/
theorem tubeCert_of_data (hsrcnc : Data_srcnc.Certificate) (horbit : Data_orbit.Certificate) :
    N7bTubeCert :=
  Data_srcnc.tubeCert_of_cone_vcone hsrcnc (Data_orbit.cone horbit) (Data_orbit.vcone horbit)

end RevealingRR.N7bT

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq`, stage 1 of N7(b) by tubes, from the certified data**:
`N7bT.Stage1Headline` (`N7bT.stage1Headline`) with the tube certificate
`hT : N7bTubeCert` replaced by the two data certificates `hsrcnc : N7bT.Data_srcnc.Certificate`
(23 fields) and `horbit : N7bT.Data_orbit.Certificate` (94 fields), through
`N7bT.tubeCert_of_data`. Compared with `prop_alleq_F234_data'`, `hN7b_nocand`, `hN7b_cone` and
most of `hN7b_strip`, `hN7b_source` are gone; what stays ODE is `hN7b_stripW` (the `p*_{BA}`
window `[0.86, 0.92]` and the `ρ_x` flanks), `hN7b_rhox` (verbatim) and `hN7b_sourceW` (the source
property on `[0.895, 0.91]`). Hypotheses otherwise as `prop_alleq_F234_data'`: the three box
certificates `hex`, `hth`, `hf234` and the two `C¹` root boxes. -/
theorem prop_alleq_N7bTube (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hsrcnc : N7bT.Data_srcnc.Certificate) (horbit : N7bT.Data_orbit.Certificate)
    (hN7b_stripW : ∀ ρ ∈ Icc (43 / 50 : ℝ) (23 / 25) ∪ Icc (36 / 25) (145477 / 100000) ∪
      Icc (232769 / 160000) (291 / 200), N7b.StripCert3 ρ)
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    (hN7b_sourceW : ∀ ρ ∈ Icc (179 / 200 : ℝ) (91 / 100), ΔI ρ ≤ 0 →
      ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
        0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
        ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1) :
    F234.Prop12Conclusion :=
  N7bT.stage1Headline hex hth hf234 hN1_root hN3_root (N7bT.tubeCert_of_data hsrcnc horbit)
    hN7b_stripW hN7b_rhox hN7b_sourceW

end RevealingRR.Unconditional
