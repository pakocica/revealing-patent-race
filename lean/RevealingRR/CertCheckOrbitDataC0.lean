import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C0: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `sepC00`, `juncC00`, `regionC00`, `sepC01`, `juncC01`, `regionC01`, `sepC02`, `juncC02`, `regionC02`, `sepC03`, `juncC03`, `regionC03`, `sepC04`, `juncC04`, `regionC04`, `sepC05`, `juncC05`, `regionC05`, `sepC06`, `juncC06`, `regionC06`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `SepIneq` `sepC00`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC00_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 6303313)) (.nat 95000000)) (.mul (.div (.nat 17833) (.nat 23750)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC00_0 : List Ball :=
  [⟨66610273324773704222955579404768627393, 0, 4849023728623373104353088155902697015, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC00`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC00_1 : Goal :=
  (.lett (.add (.div (.neg (.nat 2504343)) (.nat 38000000)) (.mul (.div (.nat 17833) (.nat 23750)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC00_1 : List Ball :=
  [⟨66610273324773704222955579404768627393, 0, 4849023728623373104353088155902697015, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC00`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC00_0 : Goal :=
  (.lett (.mul (.div (.nat 17833) (.nat 23750)) (.var 0))
  (.lett (.add (.div (.neg (.nat 6303313)) (.nat 95000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.neg (.nat 2504343)) (.nat 38000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 80269) (.nat 190000)) (.mul (.div (.neg (.nat 59)) (.nat 57)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC00_0 : List Ball :=
  [⟨66610273324773704222955579404768627393, 0, 4849023728623373104353088155902697015, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC00`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC00_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 2504343)) (.nat 38000000)) (.mul (.div (.nat 17833) (.nat 23750)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 80269) (.nat 190000)) (.mul (.div (.neg (.nat 59)) (.nat 57)) (.var 21)))
  (.lett (.mul (.var 0) (.sub (.var 21) .zero))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 27) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul .one (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 28) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 28) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))))))))))

def boxregionC00_0 : List Ball :=
  [⟨66610273324773704222955579404768627393, 0, 4849023728623373104353088155902697015, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC01`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC01_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 55053)) (.nat 1250000)) (.mul (.div (.nat 19339) (.nat 30000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC01_0 : List Ball :=
  [⟨76563532557211154279259286672147847578, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC01`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC01_1 : Goal :=
  (.lett (.add (.div (.neg (.nat 436333)) (.nat 10000000)) (.mul (.div (.nat 193391) (.nat 300000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC01_1 : List Ball :=
  [⟨76563532557211154279259286672147847578, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC01`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncC01_0 : Goal :=
  (.lett (.add (.div (.neg (.nat 55053)) (.nat 1250000)) (.mul (.div (.nat 19339) (.nat 30000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.neg (.nat 436333)) (.nat 10000000)) (.mul (.div (.nat 193391) (.nat 300000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 22)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 20) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 25))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 22) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.div (.nat 2051) (.nat 10000)) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncC01_0 : List Ball :=
  [⟨76563532557211154279259286672147847578, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC01`, sub-goal `region` (variables rho, t, e0, e1, e2; 27 shared lets). -/
def GregionC01_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 436333)) (.nat 10000000)) (.mul (.div (.nat 193391) (.nat 300000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.mul (.div (.nat 2051) (.nat 10000)) (.sub (.var 20) .zero))
  (.lett (.add (.sub (.var 8) (.var 1)) (.var 0))
  (.lett (.sub (.var 2) (.var 5))
  (.lett (.div (.var 13) (.var 7))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 19) 2)) (.mul (.add (.var 26) (.var 16)) (.var 7))) (.var 11))
  (.and (.pos (.mul .one (.var 18)))
  (.and (.pos (.var 16))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 13) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 8) (.var 21)))) (.mul (.add (.add (.var 27) (.var 1)) (.var 9)) (.var 4)))) (.mul (.add (.sub (.neg (.var 11)) (.div (.sub (.mul (.sub (.add (.mul (.var 17) (.var 11)) (.mul (.var 27) (.var 11))) (.sub (.add (.mul (.var 17) (.var 8)) (.mul (.mul (.var 26) (.var 11)) (.var 8))) (.mul (.var 9) (.var 0)))) (.var 16)) (.mul (.var 7) (.sub (.var 0) (.var 11)))) (.pow (.var 16) 2))) (.div (.nat 2051) (.nat 10000))) (.mul (.var 15) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))

def boxregionC01_0 : List Ball :=
  [⟨76563532557211154279259286672147847578, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC02`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC02_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 28117)) (.nat 1250000)) (.mul (.div (.nat 83227) (.nat 150000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC02_0 : List Ball :=
  [⟨86772003564839308183160524895100893922, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC02`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC02_1 : Goal :=
  (.lett (.add (.div (.neg (.nat 110739)) (.nat 5000000)) (.mul (.div (.nat 83227) (.nat 150000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC02_1 : List Ball :=
  [⟨86772003564839308183160524895100893922, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC02`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC02_0 : Goal :=
  (.lett (.mul (.div (.nat 83227) (.nat 150000)) (.var 0))
  (.lett (.add (.div (.neg (.nat 28117)) (.nat 1250000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.neg (.nat 110739)) (.nat 5000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 623) (.nat 2000)) (.mul (.div (.neg (.nat 133)) (.nat 300)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC02_0 : List Ball :=
  [⟨86772003564839308183160524895100893922, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC02`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC02_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 110739)) (.nat 5000000)) (.mul (.div (.nat 83227) (.nat 150000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 623) (.nat 2000)) (.mul (.div (.neg (.nat 133)) (.nat 300)) (.var 21)))
  (.lett (.mul (.var 0) (.sub (.var 21) .zero))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 27) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul .one (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 28) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 28) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))))))))))

def boxregionC02_0 : List Ball :=
  [⟨86772003564839308183160524895100893922, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC03`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC03_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 23417)) (.nat 10000000)) (.mul (.div (.nat 48021) (.nat 100000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC03_0 : List Ball :=
  [⟨96980474572467462087061763118053940265, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC03`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC03_1 : Goal :=
  (.lett (.add (.div (.neg (.nat 1023)) (.nat 500000)) (.mul (.div (.nat 48021) (.nat 100000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC03_1 : List Ball :=
  [⟨96980474572467462087061763118053940265, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC03`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC03_0 : Goal :=
  (.lett (.mul (.div (.nat 48021) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.neg (.nat 23417)) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.neg (.nat 1023)) (.nat 500000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.div (.nat 959) (.nat 5000)) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC03_0 : List Ball :=
  [⟨96980474572467462087061763118053940265, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC03`, sub-goal `region` (variables rho, t, e0, e1, e2; 27 shared lets). -/
def GregionC03_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.neg (.nat 1023)) (.nat 500000)) (.mul (.div (.nat 48021) (.nat 100000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.mul (.div (.nat 959) (.nat 5000)) (.sub (.var 20) .zero))
  (.lett (.add (.sub (.var 8) (.var 1)) (.var 0))
  (.lett (.sub (.var 2) (.var 5))
  (.lett (.div (.var 13) (.var 7))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 19) 2)) (.mul (.add (.var 26) (.var 16)) (.var 7))) (.var 11))
  (.and (.pos (.mul .one (.var 18)))
  (.and (.pos (.var 16))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 13) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 8) (.var 21)))) (.mul (.add (.add (.var 27) (.var 1)) (.var 9)) (.var 4)))) (.mul (.add (.sub (.neg (.var 11)) (.div (.sub (.mul (.sub (.add (.mul (.var 17) (.var 11)) (.mul (.var 27) (.var 11))) (.sub (.add (.mul (.var 17) (.var 8)) (.mul (.mul (.var 26) (.var 11)) (.var 8))) (.mul (.var 9) (.var 0)))) (.var 16)) (.mul (.var 7) (.sub (.var 0) (.var 11)))) (.pow (.var 16) 2))) (.div (.nat 959) (.nat 5000))) (.mul (.var 15) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))

def boxregionC03_0 : List Ball :=
  [⟨96980474572467462087061763118053940265, 0, 5104235503814076951950619111476523173, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC04`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC04_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 192223) (.nat 10000000)) (.mul (.div (.nat 40833) (.nat 100000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC04_0 : List Ball :=
  [⟨108890357414700308308279874378165827666, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC04`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC04_1 : Goal :=
  (.lett (.add (.div (.nat 196359) (.nat 10000000)) (.mul (.div (.nat 40833) (.nat 100000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC04_1 : List Ball :=
  [⟨108890357414700308308279874378165827666, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC04`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC04_0 : Goal :=
  (.lett (.mul (.div (.nat 40833) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 192223) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 196359) (.nat 10000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 178) (.nat 625)) (.mul (.div (.neg (.nat 31)) (.nat 100)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC04_0 : List Ball :=
  [⟨108890357414700308308279874378165827666, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC04`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC04_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 196359) (.nat 10000000)) (.mul (.div (.nat 40833) (.nat 100000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 178) (.nat 625)) (.mul (.div (.neg (.nat 31)) (.nat 100)) (.var 21)))
  (.lett (.mul (.var 0) (.sub (.var 21) .zero))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 27) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul .one (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 28) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 28) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))))))))))

def boxregionC04_0 : List Ball :=
  [⟨108890357414700308308279874378165827666, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC05`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC05_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 26329) (.nat 625000)) (.mul (.div (.nat 68193) (.nat 200000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC05_0 : List Ball :=
  [⟨122501652091537846846814858675436556125, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC05`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC05_1 : Goal :=
  (.lett (.add (.div (.nat 849399) (.nat 20000000)) (.mul (.div (.nat 27277) (.nat 80000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC05_1 : List Ball :=
  [⟨122501652091537846846814858675436556125, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC05`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncC05_0 : Goal :=
  (.lett (.add (.div (.nat 26329) (.nat 625000)) (.mul (.div (.nat 68193) (.nat 200000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 849399) (.nat 20000000)) (.mul (.div (.nat 27277) (.nat 80000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 22)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 20) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 25))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 22) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 5381) (.nat 10000)) (.mul (.div (.neg (.nat 211)) (.nat 200)) (.var 23))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncC05_0 : List Ball :=
  [⟨122501652091537846846814858675436556125, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC05`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC05_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 849399) (.nat 20000000)) (.mul (.div (.nat 27277) (.nat 80000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 5381) (.nat 10000)) (.mul (.div (.neg (.nat 211)) (.nat 200)) (.var 21)))
  (.lett (.mul (.var 0) (.sub (.var 21) .zero))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 27) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul .one (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 28) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 28) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))))))))))

def boxregionC05_0 : List Ball :=
  [⟨122501652091537846846814858675436556125, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC06`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC06_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 3262071) (.nat 50000000)) (.mul (.div (.nat 35017) (.nat 125000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC06_0 : List Ball :=
  [⟨137814358602980077702666716009866125640, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC06`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC06_1 : Goal :=
  (.lett (.add (.div (.nat 3283021) (.nat 50000000)) (.mul (.div (.nat 35017) (.nat 125000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC06_1 : List Ball :=
  [⟨137814358602980077702666716009866125640, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC06`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC06_0 : Goal :=
  (.lett (.mul (.div (.nat 35017) (.nat 125000)) (.var 0))
  (.lett (.add (.div (.nat 3262071) (.nat 50000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 3283021) (.nat 50000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))
  (.lett (.mul (.div .one (.nat 62500000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 8199) (.nat 25000)) (.mul (.div (.neg (.nat 251)) (.nat 500)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC06_0 : List Ball :=
  [⟨137814358602980077702666716009866125640, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC06`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC06_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 3283021) (.nat 50000000)) (.mul (.div (.nat 35017) (.nat 125000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 2)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.mul (.div .one (.nat 62500000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 9)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 11)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 15) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 19) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 8199) (.nat 25000)) (.mul (.div (.neg (.nat 251)) (.nat 500)) (.var 21)))
  (.lett (.mul (.var 0) (.sub (.var 21) .zero))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 27) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul .one (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 28) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 28) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))))))))))

def boxregionC06_0 : List Ball :=
  [⟨137814358602980077702666716009866125640, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
