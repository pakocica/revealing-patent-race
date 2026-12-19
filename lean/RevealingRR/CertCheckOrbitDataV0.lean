import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V0: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `sepV00`, `juncV00`, `regionV00`, `sepV01`, `juncV01`, `regionV01`, `sepV02`, `juncV02`, `regionV02`, `sepV03`, `juncV03`, `regionV03`, `sepV04`, `juncV04`, `regionV04`, `sepV05`, `juncV05`, `regionV05`, `sepV06`, `juncV06`, `regionV06`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `SepIneq` `sepV00`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV00_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2197787) (.nat 10000000)) (.mul (.div (.nat 439) (.nat 25000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV00_0 : List Ball :=
  [⟨319865424905682155655572130985862118769, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV00`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV00_1 : Goal :=
  (.lett (.add (.div (.nat 2198517) (.nat 10000000)) (.mul (.div (.nat 439) (.nat 25000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV00_1 : List Ball :=
  [⟨319865424905682155655572130985862118769, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV00`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV00_0 : Goal :=
  (.lett (.mul (.div (.nat 439) (.nat 25000)) (.var 0))
  (.lett (.add (.div (.nat 2197787) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 2198517) (.nat 10000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 559) (.nat 100000)) (.mul (.div (.nat 839) (.nat 4000)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 306691) (.nat 1000000)) (.mul (.div (.neg (.nat 1677)) (.nat 20000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV00_0 : List Ball :=
  [⟨319865424905682155655572130985862118769, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV00`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV00_0 : Goal :=
  (.lett (.add (.div (.nat 306691) (.nat 1000000)) (.mul (.div (.neg (.nat 1677)) (.nat 20000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 2198517) (.nat 10000000)) (.mul (.div (.nat 439) (.nat 25000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 559) (.nat 100000)) (.mul (.div (.nat 839) (.nat 4000)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV00_0 : List Ball :=
  [⟨319865424905682155655572130985862118769, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV01`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV01_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2257163) (.nat 10000000)) (.mul (.div (.nat 91) (.nat 8000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV01_0 : List Ball :=
  [⟨333476719582519694194107115283132847227, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV01`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV01_1 : Goal :=
  (.lett (.add (.div (.nat 2257879) (.nat 10000000)) (.mul (.div (.nat 4549) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV01_1 : List Ball :=
  [⟨333476719582519694194107115283132847227, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV01`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncV01_0 : Goal :=
  (.lett (.add (.div (.nat 2257163) (.nat 10000000)) (.mul (.div (.nat 91) (.nat 8000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 2257879) (.nat 10000000)) (.mul (.div (.nat 4549) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 22)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 20) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 25))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 22) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 8217) (.nat 50000)) (.mul (.div (.nat 37) (.nat 800)) (.var 23))) (.sub (.var 21) (.add (.div (.nat 76293) (.nat 250000)) (.mul (.div (.neg (.nat 3289)) (.nat 40000)) (.var 23))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncV01_0 : List Ball :=
  [⟨333476719582519694194107115283132847227, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV01`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV01_0 : Goal :=
  (.lett (.add (.div (.nat 76293) (.nat 250000)) (.mul (.div (.neg (.nat 3289)) (.nat 40000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 2257879) (.nat 10000000)) (.mul (.div (.nat 4549) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 8217) (.nat 50000)) (.mul (.div (.nat 37) (.nat 800)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV01_0 : List Ball :=
  [⟨333476719582519694194107115283132847227, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV02`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV02_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2311813) (.nat 10000000)) (.mul (.div (.nat 591) (.nat 100000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV02_0 : List Ball :=
  [⟨347088014259357232732642099580403575686, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV02`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV02_1 : Goal :=
  (.lett (.add (.div (.nat 462489) (.nat 2000000)) (.mul (.div (.nat 473) (.nat 80000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV02_1 : List Ball :=
  [⟨347088014259357232732642099580403575686, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV02`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncV02_0 : Goal :=
  (.lett (.add (.div (.nat 2311813) (.nat 10000000)) (.mul (.div (.nat 591) (.nat 100000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 462489) (.nat 2000000)) (.mul (.div (.nat 473) (.nat 80000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 22)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 20) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 25))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 22) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 195059) (.nat 100000)) (.mul (.div (.neg (.nat 1389)) (.nat 800)) (.var 23))) (.sub (.var 21) (.add (.div (.nat 310709) (.nat 1000000)) (.mul (.div (.neg (.nat 351)) (.nat 4000)) (.var 23))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncV02_0 : List Ball :=
  [⟨347088014259357232732642099580403575686, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV02`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV02_0 : Goal :=
  (.lett (.add (.div (.nat 310709) (.nat 1000000)) (.mul (.div (.neg (.nat 351)) (.nat 4000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 462489) (.nat 2000000)) (.mul (.div (.nat 473) (.nat 80000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 195059) (.nat 100000)) (.mul (.div (.neg (.nat 1389)) (.nat 800)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV02_0 : List Ball :=
  [⟨347088014259357232732642099580403575686, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV03`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV03_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2362019) (.nat 10000000)) (.mul (.div (.nat 433) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV03_0 : List Ball :=
  [⟨360699308936194771271177083877674304144, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV03`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV03_1 : Goal :=
  (.lett (.add (.div (.nat 2362647) (.nat 10000000)) (.mul (.div (.nat 433) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV03_1 : List Ball :=
  [⟨360699308936194771271177083877674304144, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV03`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV03_0 : Goal :=
  (.lett (.mul (.div (.nat 433) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2362019) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 2362647) (.nat 10000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 8219) (.nat 6250)) (.mul (.div (.neg (.nat 2171)) (.nat 2000)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 13001) (.nat 50000)) (.mul (.div (.neg (.nat 141)) (.nat 4000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV03_0 : List Ball :=
  [⟨360699308936194771271177083877674304144, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV03`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV03_0 : Goal :=
  (.lett (.add (.div (.nat 13001) (.nat 50000)) (.mul (.div (.neg (.nat 141)) (.nat 4000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 2362647) (.nat 10000000)) (.mul (.div (.nat 433) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 8219) (.nat 6250)) (.mul (.div (.neg (.nat 2171)) (.nat 2000)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV03_0 : List Ball :=
  [⟨360699308936194771271177083877674304144, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV04`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV04_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2408189) (.nat 10000000)) (.mul (.div (.neg (.nat 1277)) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV04_0 : List Ball :=
  [⟨374310603613032309809712068174945032602, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV04`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV04_1 : Goal :=
  (.lett (.add (.div (.nat 2408791) (.nat 10000000)) (.mul (.div (.neg (.nat 1277)) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV04_1 : List Ball :=
  [⟨374310603613032309809712068174945032602, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV04`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV04_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 1277)) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2408189) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 2408791) (.nat 10000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 26039) (.nat 25000)) (.mul (.div (.neg (.nat 679)) (.nat 800)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 295641) (.nat 1000000)) (.mul (.div (.neg (.nat 281)) (.nat 4000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV04_0 : List Ball :=
  [⟨374310603613032309809712068174945032602, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV04`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV04_0 : Goal :=
  (.lett (.add (.div (.nat 295641) (.nat 1000000)) (.mul (.div (.neg (.nat 281)) (.nat 4000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 2408791) (.nat 10000000)) (.mul (.div (.neg (.nat 1277)) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 26039) (.nat 25000)) (.mul (.div (.neg (.nat 679)) (.nat 800)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV04_0 : List Ball :=
  [⟨374310603613032309809712068174945032602, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV05`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV05_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2450581) (.nat 10000000)) (.mul (.div (.neg (.nat 2791)) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV05_0 : List Ball :=
  [⟨387921898289869848348247052472215761060, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV05`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV05_1 : Goal :=
  (.lett (.add (.div (.nat 61279) (.nat 250000)) (.mul (.div (.neg (.nat 2791)) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV05_1 : List Ball :=
  [⟨387921898289869848348247052472215761060, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV05`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV05_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2791)) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2450581) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 61279) (.nat 250000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 6247) (.nat 25000)) (.mul (.div (.neg (.nat 607)) (.nat 4000)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 153809) (.nat 1000000)) (.mul (.div (.nat 431) (.nat 8000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV05_0 : List Ball :=
  [⟨387921898289869848348247052472215761060, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV05`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV05_0 : Goal :=
  (.lett (.add (.div (.nat 153809) (.nat 1000000)) (.mul (.div (.nat 431) (.nat 8000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 61279) (.nat 250000)) (.mul (.div (.neg (.nat 2791)) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 6247) (.nat 25000)) (.mul (.div (.neg (.nat 607)) (.nat 4000)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV05_0 : List Ball :=
  [⟨387921898289869848348247052472215761060, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV06`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV06_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2489499) (.nat 10000000)) (.mul (.div (.neg (.nat 4133)) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV06_0 : List Ball :=
  [⟨401533192966707386886782036769486489519, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV06`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV06_1 : Goal :=
  (.lett (.add (.div (.nat 1245029) (.nat 5000000)) (.mul (.div (.neg (.nat 4133)) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV06_1 : List Ball :=
  [⟨401533192966707386886782036769486489519, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV06`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV06_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 4133)) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2489499) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 1245029) (.nat 5000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 0))
  (.lett (.pow (.var 2) 1)
  (.lett (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 1))
  (.lett (.add (.var 3) (.mul (.var 0) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 1) (.var 8) (.var 6)) (.mul (.var 3) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.mul (.div .one (.nat 2)) (.var 0))
  (.lett (.sub .one (.var 15))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 15) (.var 13)) (.mul (.var 9) (.var 23)))
  (.lett (.mul (.var 17) (.var 0))
  (.lett (.sub (.var 9) (.mul (.var 2) (.div (.sub (.var 3) (.mul (.add (.var 21) (.var 0)) (.var 9))) (.mul (.var 2) (.sub (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 17) (.var 15)) (.mul (.var 11) (.var 26))) (.var 0))))))
  (.lett (.sub .one (.var 2))
  (.lett (.div (.add (.sub (.var 5) (.mul (.add (.var 23) (.var 9)) (.var 11))) (.mul (.var 7) (.var 1))) (.sub (.var 1) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 20) (.var 18)) (.var 17))) (.add (.var 15) (.var 14))))
  (.and (.pos (.sub (.var 8) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 23557) (.nat 50000)) (.mul (.div (.neg (.nat 109)) (.nat 400)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 202759) (.nat 1000000)) (.mul (.div (.nat 841) (.nat 40000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV06_0 : List Ball :=
  [⟨401533192966707386886782036769486489519, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV06`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV06_0 : Goal :=
  (.lett (.add (.div (.nat 202759) (.nat 1000000)) (.mul (.div (.nat 841) (.nat 40000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 1245029) (.nat 5000000)) (.mul (.div (.neg (.nat 4133)) (.nat 400000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.mul (.div (.nat 53) (.nat 100000000000000)) (.pow (.var 1) 1))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 2) (.var 3) (.var 1)) (.mul (.var 0) (.var 10)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 1) (.var 4) (.var 2)) (.mul (.var 1) (.var 10)))
  (.lett (.mul (.var 6) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 7) (.var 5)) (.mul (.var 4) (.var 12)))
  (.lett (.sub (.var 3) (.var 0))
  (.lett (.sub .one (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub .one (.var 3))
  (.lett (.mul (.var 2) (.var 5))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.add (.var 16) (.var 7)) (.var 1))) (.var 0))
  (.lett (.sub (.mul (.var 4) (.var 0)) (.var 5))
  (.lett (.mul (.var 16) (.var 7))
  (.lett (.sub .one (.var 11))
  (.lett (.sub (.sub (.div (.var 6) (.nat 2)) (.mul (.var 20) (.var 5))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 9))
  (.lett (.add (.div (.nat 23557) (.nat 50000)) (.mul (.div (.neg (.nat 109)) (.nat 400)) (.var 22)))
  (.lett (.mul (.var 0) (.sub (.var 21) (.var 22)))
  (.lett (.add (.sub (.var 9) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 14) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 20) 2)) (.mul (.add (.var 28) (.var 17)) (.var 8))) (.var 12))
  (.and (.pos (.mul (.neg .one) (.var 19)))
  (.and (.pos (.var 17))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 14) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.var 22)))) (.mul (.add (.add (.var 29) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 18) (.var 12)) (.mul (.var 29) (.var 12))) (.sub (.add (.mul (.var 18) (.var 9)) (.mul (.mul (.var 27) (.var 12)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 17)) (.mul (.var 8) (.sub (.var 0) (.var 12)))) (.pow (.var 17) 2))) (.var 6)) (.mul (.var 16) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))))))))))))

def boxregionV06_0 : List Ball :=
  [⟨401533192966707386886782036769486489519, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
