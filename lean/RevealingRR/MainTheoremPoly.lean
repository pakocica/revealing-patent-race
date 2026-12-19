import RevealingRR.MainTheoremRootBoxTube2
import RevealingRR.RootBoxDataCert

/-!
# Proposition 8 `nprop:alleq` from polynomial certificates only: no ODE input

`Unconditional.prop_alleq_poly` is `RootBox.prop_alleq_N7bTubeFull` (`MainTheoremRootBoxTube2.lean`,
the twin of `Unconditional.prop_alleq_N7bTubeFull` with the root boxes in two-point form) with
`hN1_pair : HN1Pair` and `hN3_pair : HN3Pair` discharged by the root-box data certificate
(`RootBox.Data_rootbox.hN1Pair`, `.hN3Pair`, through `RootBox.Data_rootbox.toChecks`). The last
ODE inputs of `prop_alleq_N7bTubeFull`, the `C¹` root boxes `hN1_root`, `hN3_root`, are gone. The
hypotheses are the polynomial/rational certificates:

* the box certificates `Tube.Data_exclusive.Certificate`, `Tube.Data_thresholds.Certificate`,
  `F234.Data_F234.Certificate`;
* the four N7(b) data certificates `N7bT.Data_orbit.Certificate` (`N7bTubeDataOrbit.lean`),
  `N7bT.Data_srcnc.Certificate` (`N7bTubeDataSrcNc.lean`), `N7bT.Data_stage2.Certificate`
  (`N7bTubeDataStage2.lean`), `N7bT.Data_rhox.Certificate` (`N7bTubeDataRhoX.lean`);
* the root-box data certificate `RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`).
-/

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq` from polynomial certificates, with no ODE input**:
`RootBox.prop_alleq_N7bTubeFull` with the two-point root boxes
`HN1Pair`, `HN3Pair` (N1, N3, `nlem:singleCrossing`, `prop:NR`, `prop:IR`) from the
root-box data certificate `hrootbox` (`RootBox.Data_rootbox.hN1Pair`, `.hN3Pair`). The hypotheses
are the box certificates `hex`, `hth`, `hf234`, the four N7(b) data certificates `horbit`,
`hsrcnc`, `hstage2`, `hrhox`, and `hrootbox`; none is certified by an ODE run. -/
theorem prop_alleq_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) :
    F234.Prop12Conclusion :=
  RootBox.prop_alleq_N7bTubeFull hex hth hf234 (RootBox.Data_rootbox.hN1Pair hrootbox)
    (RootBox.Data_rootbox.hN3Pair hrootbox) horbit hsrcnc hstage2 hrhox

end RevealingRR.Unconditional
