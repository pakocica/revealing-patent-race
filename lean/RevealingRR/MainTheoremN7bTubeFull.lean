import RevealingRR.MainTheoremN7bTube2Data
import RevealingRR.N7bTubeDataRhoX

/-!
# Proposition 8 `nprop:alleq` with N7(b) from polynomial tubes only: no ODE input in N7(b)

`Unconditional.prop_alleq_N7bTubeFull` (Proposition 8 `nprop:alleq`) is
`Unconditional.prop_alleq_N7bTube2RhoX` at `[a, b] = [7/5, 3/2]` with
`hX : RhoXRangeStatement (7/5) (3/2)` discharged by `N7bT.Data_rhox.rhoXRange`. Its hypotheses are
the box certificates `hex`, `hth`, `hf234`, the two `C¹` root boxes, and the four N7(b) data
certificates:

* `N7bT.Data_orbit.Certificate` (`N7bTubeDataOrbit.lean`);
* `N7bT.Data_srcnc.Certificate` (`N7bTubeDataSrcNc.lean`);
* `N7bT.Data_stage2.Certificate` (`N7bTubeDataStage2.lean`);
* `N7bT.Data_rhox.Certificate` (`N7bTubeDataRhoX.lean`).
-/

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq` with N7(b) entirely from polynomial tube inequalities**:
`prop_alleq_N7bTube2RhoX` with `a = 7/5`, `b = 3/2` and
`hX` (`N7b.RhoXCert` on `[7/5, 3/2]`, Lemma F.3 `nlem:mixing` (iv)) from the `ρ_x` data
certificate (`N7bT.Data_rhox.rhoXRange`, whose A tube is `Data_srcnc.tubeW3`). No N7(b) hypothesis
certified by an ODE run is left: the hypotheses are the box certificates `hex`, `hth`, `hf234`,
the two `C¹` root boxes, and the four N7(b) data certificates `horbit`, `hsrcnc`, `hstage2`,
`hrhox`. -/
theorem prop_alleq_N7bTubeFull (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate) :
    F234.Prop12Conclusion :=
  prop_alleq_N7bTube2RhoX (a := 7 / 5) (b := 3 / 2) (by norm_num) (by norm_num) hex hth hf234
    hN1_root hN3_root hsrcnc horbit hstage2 (N7bT.Data_rhox.rhoXRange hrhox hsrcnc)

end RevealingRR.Unconditional
