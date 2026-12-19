import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group Q: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `sepQ00`, `juncQ00`, `regionQ00`, `sigmaQ00`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `SepIneq` `sepQ00`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepQ00_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 811067)) (.nat 10000000)) (.mul (.div (.nat 104) (.nat 125)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepQ00_0 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepQ00`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepQ00_1 : Goal :=
  (.lett (.add (.div (.neg (.nat 97987119)) (.nat 1210000000)) (.mul (.div (.nat 100671) (.nat 121000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepQ00_1 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `CJuncIneq` `juncQ00`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 20 shared lets). -/
def GjuncQ00_0 : Goal :=
  (.lett (.add (.div (.neg (.nat 811067)) (.nat 10000000)) (.mul (.div (.nat 104) (.nat 125)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.neg (.nat 97987119)) (.nat 1210000000)) (.mul (.div (.nat 100671) (.nat 121000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 13)))))
  (.lett (.sub (.var 0) (.mul (.var 10) (.var 2)))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 3) 2))
  (.lett (.sub .one (.var 12))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 12) (.var 10)) (.mul (.var 6) (.var 19)))
  (.lett (.mul (.var 14) (.var 0))
  (.lett (.sub (.var 6) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 17) (.var 0)) (.var 6))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 14) (.var 12)) (.mul (.var 8) (.var 22))) (.var 0))))))
  (.lett (.div (.add (.sub (.var 4) (.mul (.add (.var 18) (.var 6)) (.var 7))) (.mul (.var 5) (.var 0))) (.sub (.var 0) (.sub .one (.var 2))))
  (.lett (.sub (.var 6) (.var 0))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 17) (.var 15)) (.var 14))) (.add (.var 12) (.var 11))))
  (.and (.pos (.var 0))
  (.and (.pos (.sub (.mul (.add (.div (.nat 29281) (.nat 12100)) (.mul (.div (.neg (.nat 1000)) (.nat 121)) (.var 20))) (.var 18)) (.var 0)))
  (.pos (.var 1)))))))))))))))))))))))))

def boxjuncQ00_0 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `CRegionIneq` `regionQ00`, sub-goal `region` (variables rho, t, e0, e1, e2; 16 shared lets). -/
def GregionQ00_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 97987119)) (.nat 1210000000)) (.mul (.div (.nat 100671) (.nat 121000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 3) (.var 1)) (.mul (.var 0) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 5) (.var 3)) (.mul (.var 2) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 6) (.var 4)) (.mul (.var 3) (.var 10)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.pow (.var 1) 2)
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 1)) (.mul (.add (.var 12) (.var 5)) (.var 0)))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.sub (.div (.sub (.sub (.div (.var 3) (.nat 2)) (.mul (.var 14) (.var 2))) (.mul (.var 0) (.sub .one (.var 8)))) (.var 4)) (.var 0))
  (.lett (.sub .one (.var 14))
  (.and (.pos (.var 8))
  (.and (.pos (.var 6))
  (.and (.pos (.sub (.var 3) (.mul (.var 6) (.var 8))))
  (.and (.pos (.var 1))
  (.pos (.sub (.var 1) (.mul (.mul (.add (.div (.nat 29281) (.nat 12100)) (.mul (.div (.neg (.nat 1000)) (.nat 121)) (.var 16))) (.var 15)) (.add .one (.div .one (.div (.var 6) (.sub (.mul (.var 0) (.div (.var 3) (.mul (.var 0) (.var 8)))) (.var 6))))))))))))))))))))))))))))

def boxregionQ00_0 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SigmaZeroIneq` `sigmaQ00`, sub-goal `sigma` (variables rho, e0, e1; 5 shared lets). -/
def GsigmaQ00_0 : Goal :=
  (.lett (.add (.mul .zero (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1)) (.mul (.var 0) (.var 5)))
  (.pos (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.mul .zero (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 7))))) (.sub .one (.var 0))))))))))

def boxsigmaQ00_0 : List Ball :=
  [⟨60110880116583779570805124402821854554, 0, 2058708319871677703953416374962197681, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
