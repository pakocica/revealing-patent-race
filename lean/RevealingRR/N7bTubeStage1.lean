import RevealingRR.MainTheoremN7bTube
import RevealingRR.N7bTubeRho
import RevealingRR.N7bTubeCone
import RevealingRR.N7bTubeSource
import RevealingRR.N7bTubeVCone
import RevealingRR.N7bVCone

/-!
# N7(b) by tubes, stage 1: the pieces assembled

The stage-1 headline `N7bT.Stage1Headline`
(Proposition 8 `nprop:alleq`, with `hN7b_nocand`, `hN7b_cone` and most of `hN7b_strip`, `hN7b_source`
replaced by the tube certificate `N7bTubeCert`) follows from the six proved piece statements:

* R `N7bT.rhoSq` (`N7bTubeRho.lean`);
* C `N7bT.conePiece` (`N7bTubeCone.lean`);
* V1 `N7bT.vconePiece`, N `N7bT.noCandPiece` (`N7bTubeVCone.lean`);
* V2 `N7bT.noRandVConeReg` (`N7bVCone.lean`);
* S `N7bT.sourcePiece` (`N7bTubeSource.lean`);

through `N7bT.stage1Headline_of_pieces` (`MainTheoremN7bTube.lean`). The concrete certificate data
(`N7bTubeCert` from explicit rational tubes) is supplied separately.
-/

namespace RevealingRR.N7bT

/-- **Stage-1 headline of N7(b) by tubes** (Proposition 8 `nprop:alleq`):
every piece statement of `N7bTubeInterface` §5 used by stage 1 is proved, so `Stage1Headline`
holds outright. -/
theorem stage1Headline : Stage1Headline :=
  stage1Headline_of_pieces N7bT.rhoSq N7bT.conePiece N7bT.vconePiece N7bT.noRandVConeReg
    N7bT.noCandPiece N7bT.sourcePiece

end RevealingRR.N7bT
