import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V1: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `sepV07`, `juncV07`, `regionV07`, `sepV08`, `juncV08`, `regionV08`, `sepV09`, `juncV09`, `regionV09`, `sepV10`, `juncV10`, `regionV10`, `sepV11`, `juncV11`, `regionV11`, `sepV12`, `juncV12`, `regionV12`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `SepIneq` `sepV07`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV07_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2525139) (.nat 10000000)) (.mul (.div (.neg (.nat 5321)) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV07_0 : List Ball :=
  [⟨415144487643544925425317021066757217977, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV07`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV07_1 : Goal :=
  (.lett (.add (.div (.nat 31571) (.nat 125000)) (.mul (.div (.neg (.nat 5321)) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV07_1 : List Ball :=
  [⟨415144487643544925425317021066757217977, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV07`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV07_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 5321)) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2525139) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 31571) (.nat 125000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 6477) (.nat 50000)) (.mul (.div (.neg (.nat 19)) (.nat 250)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 41463) (.nat 500000)) (.mul (.div (.nat 4043) (.nat 40000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV07_0 : List Ball :=
  [⟨415144487643544925425317021066757217977, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV07`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV07_0 : Goal :=
  (.lett (.add (.div (.nat 41463) (.nat 500000)) (.mul (.div (.nat 4043) (.nat 40000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 31571) (.nat 125000)) (.mul (.div (.neg (.nat 5321)) (.nat 400000)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 6477) (.nat 50000)) (.mul (.div (.neg (.nat 19)) (.nat 250)) (.var 22)))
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

def boxregionV07_0 : List Ball :=
  [⟨415144487643544925425317021066757217977, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV08`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV08_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2557813) (.nat 10000000)) (.mul (.div (.neg (.nat 51)) (.nat 3200)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV08_0 : List Ball :=
  [⟨428755782320382463963852005364027946435, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV08`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV08_1 : Goal :=
  (.lett (.add (.div (.nat 1279169) (.nat 5000000)) (.mul (.div (.neg (.nat 51)) (.nat 3200)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV08_1 : List Ball :=
  [⟨428755782320382463963852005364027946435, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV08`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV08_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 51)) (.nat 3200)) (.var 0))
  (.lett (.add (.div (.nat 2557813) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 1279169) (.nat 5000000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 14989) (.nat 25000)) (.mul (.div (.neg (.nat 56)) (.nat 125)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 432349) (.nat 1000000)) (.mul (.div (.neg (.nat 1763)) (.nat 10000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV08_0 : List Ball :=
  [⟨428755782320382463963852005364027946435, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV08`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV08_0 : Goal :=
  (.lett (.add (.div (.nat 432349) (.nat 1000000)) (.mul (.div (.neg (.nat 1763)) (.nat 10000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 1279169) (.nat 5000000)) (.mul (.div (.neg (.nat 51)) (.nat 3200)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 14989) (.nat 25000)) (.mul (.div (.neg (.nat 56)) (.nat 125)) (.var 22)))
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

def boxregionV08_0 : List Ball :=
  [⟨428755782320382463963852005364027946435, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV09`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV09_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2587669) (.nat 10000000)) (.mul (.div (.neg (.nat 1827)) (.nat 100000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV09_0 : List Ball :=
  [⟨442367076997220002502386989661298674893, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV09`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV09_1 : Goal :=
  (.lett (.add (.div (.nat 129409) (.nat 500000)) (.mul (.div (.neg (.nat 1827)) (.nat 100000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV09_1 : List Ball :=
  [⟨442367076997220002502386989661298674893, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV09`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV09_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 1827)) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 2587669) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 129409) (.nat 500000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 13049) (.nat 100000)) (.mul (.div (.neg (.nat 13)) (.nat 200)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 24919) (.nat 200000)) (.mul (.div (.nat 593) (.nat 8000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV09_0 : List Ball :=
  [⟨442367076997220002502386989661298674893, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV09`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV09_0 : Goal :=
  (.lett (.add (.div (.nat 24919) (.nat 200000)) (.mul (.div (.nat 593) (.nat 8000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 129409) (.nat 500000)) (.mul (.div (.neg (.nat 1827)) (.nat 100000)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 13049) (.nat 100000)) (.mul (.div (.neg (.nat 13)) (.nat 200)) (.var 22)))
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

def boxregionV09_0 : List Ball :=
  [⟨442367076997220002502386989661298674893, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV10`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV10_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2614927) (.nat 10000000)) (.mul (.div (.neg (.nat 4067)) (.nat 200000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV10_0 : List Ball :=
  [⟨455978371674057541040921973958569403352, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV10`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV10_1 : Goal :=
  (.lett (.add (.div (.nat 104617) (.nat 400000)) (.mul (.div (.neg (.nat 4067)) (.nat 200000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV10_1 : List Ball :=
  [⟨455978371674057541040921973958569403352, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV10`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV10_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 4067)) (.nat 200000)) (.var 0))
  (.lett (.add (.div (.nat 2614927) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 104617) (.nat 400000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 3669) (.nat 100000)) (.mul (.div (.neg (.nat 63)) (.nat 4000)) (.var 24))) (.sub (.var 21) (.add (.div (.neg (.nat 30197)) (.nat 250000)) (.mul (.div (.nat 2433) (.nat 10000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV10_0 : List Ball :=
  [⟨455978371674057541040921973958569403352, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV10`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV10_0 : Goal :=
  (.lett (.add (.div (.neg (.nat 30197)) (.nat 250000)) (.mul (.div (.nat 2433) (.nat 10000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 104617) (.nat 400000)) (.mul (.div (.neg (.nat 4067)) (.nat 200000)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 3669) (.nat 100000)) (.mul (.div (.neg (.nat 63)) (.nat 4000)) (.var 22)))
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

def boxregionV10_0 : List Ball :=
  [⟨455978371674057541040921973958569403352, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV11`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV11_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2639781) (.nat 10000000)) (.mul (.div (.neg (.nat 1773)) (.nat 80000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV11_0 : List Ball :=
  [⟨469589666350895079579456958255840131810, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV11`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV11_1 : Goal :=
  (.lett (.add (.div (.nat 660067) (.nat 2500000)) (.mul (.div (.neg (.nat 1773)) (.nat 80000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV11_1 : List Ball :=
  [⟨469589666350895079579456958255840131810, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV11`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV11_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 1773)) (.nat 80000)) (.var 0))
  (.lett (.add (.div (.nat 2639781) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 660067) (.nat 2500000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 14037) (.nat 100000)) (.mul (.div (.neg (.nat 389)) (.nat 4000)) (.var 24))) (.sub (.var 21) (.add (.div (.nat 36017) (.nat 125000)) (.mul (.div (.neg (.nat 583)) (.nat 8000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV11_0 : List Ball :=
  [⟨469589666350895079579456958255840131810, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV11`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV11_0 : Goal :=
  (.lett (.add (.div (.nat 36017) (.nat 125000)) (.mul (.div (.neg (.nat 583)) (.nat 8000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 660067) (.nat 2500000)) (.mul (.div (.neg (.nat 1773)) (.nat 80000)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 14037) (.nat 100000)) (.mul (.div (.neg (.nat 389)) (.nat 4000)) (.var 22)))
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

def boxregionV11_0 : List Ball :=
  [⟨469589666350895079579456958255840131810, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepV12`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepV12_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2662391) (.nat 10000000)) (.mul (.div (.neg (.nat 9511)) (.nat 400000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0)) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0)))))))))

def boxsepV12_0 : List Ball :=
  [⟨483200961027732618117991942553110860268, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepV12`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepV12_1 : Goal :=
  (.lett (.add (.div (.nat 665717) (.nat 2500000)) (.mul (.div (.neg (.nat 9511)) (.nat 400000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 25) (.nat 61))) (.div (.nat 25) (.nat 48))) (.sub (.div (.nat 25) (.nat 48)) (.div (.nat 25) (.nat 61))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_hi 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_hi 0) (.var 2) (.var 1))) (.mul (.div (.nat 67) (.nat 100000000000000)) (.var 0))) (.mul (.div (.nat 53) (.nat 100000000000000)) (.var 0))))))))))

def boxsepV12_1 : List Ball :=
  [⟨483200961027732618117991942553110860268, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncV12`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncV12_0 : Goal :=
  (.lett (.mul (.div (.neg (.nat 9511)) (.nat 400000)) (.var 0))
  (.lett (.add (.div (.nat 2662391) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 665717) (.nat 2500000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 979) (.nat 100000)) (.mul (.div (.neg .one) (.nat 250)) (.var 24))) (.sub (.var 21) (.add (.div (.neg (.nat 998753)) (.nat 1000000)) (.mul (.div (.nat 4231) (.nat 5000)) (.var 24))))) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncV12_0 : List Ball :=
  [⟨483200961027732618117991942553110860268, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionV12`, sub-goal `region` (variables rho, t, e0, e1, e2; 29 shared lets). -/
def GregionV12_0 : Goal :=
  (.lett (.add (.div (.neg (.nat 998753)) (.nat 1000000)) (.mul (.div (.nat 4231) (.nat 5000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 665717) (.nat 2500000)) (.mul (.div (.neg (.nat 9511)) (.nat 400000)) (.var 1))) (.var 0))))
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
  (.lett (.add (.div (.nat 979) (.nat 100000)) (.mul (.div (.neg .one) (.nat 250)) (.var 22)))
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

def boxregionV12_0 : List Ball :=
  [⟨483200961027732618117991942553110860268, 0, 6805647338418769269267492148635364231, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
