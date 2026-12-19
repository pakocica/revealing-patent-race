import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataOrbit

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C1: goals and boxes

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

The goals `G…` and boxes `box…` of the sub-goals of the fields `sepC07`, `juncC07`, `regionC07`, `sepC08`, `juncC08`, `regionC08`, `sepC09`, `juncC09`, `regionC09`, `sepC10`, `juncC10`, `regionC10`, `sepC11`, `juncC11`, `regionC11`, `sepC12`, `juncC12`, `regionC12`, `sepC13`, `juncC13`, `regionC13`.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

/-- `SepIneq` `sepC07`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC07_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2213019) (.nat 25000000)) (.mul (.div (.nat 112999) (.nat 500000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC07_0 : List Ball :=
  [⟨154828476949027000875835446381454536213, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC07`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC07_1 : Goal :=
  (.lett (.add (.div (.nat 4443083) (.nat 50000000)) (.mul (.div (.nat 112999) (.nat 500000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC07_1 : List Ball :=
  [⟨154828476949027000875835446381454536213, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC07`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC07_0 : Goal :=
  (.lett (.mul (.div (.nat 112999) (.nat 500000)) (.var 0))
  (.lett (.add (.div (.nat 2213019) (.nat 25000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 4443083) (.nat 50000000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 14377) (.nat 50000)) (.mul (.div (.neg (.nat 51)) (.nat 125)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC07_0 : List Ball :=
  [⟨154828476949027000875835446381454536213, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC07`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC07_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 4443083) (.nat 50000000)) (.mul (.div (.nat 112999) (.nat 500000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 14377) (.nat 50000)) (.mul (.div (.neg (.nat 51)) (.nat 125)) (.var 21)))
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

def boxregionC07_0 : List Ball :=
  [⟨154828476949027000875835446381454536213, 0, 8507059173023461586584365185794205288, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC08`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC08_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 555291) (.nat 5000000)) (.mul (.div (.nat 35809) (.nat 200000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC08_0 : List Ball :=
  [⟨173544007129678616366321049790201787843, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC08`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC08_1 : Goal :=
  (.lett (.add (.div (.nat 557199) (.nat 5000000)) (.mul (.div (.nat 35809) (.nat 200000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC08_1 : List Ball :=
  [⟨173544007129678616366321049790201787843, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC08`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC08_0 : Goal :=
  (.lett (.mul (.div (.nat 35809) (.nat 200000)) (.var 0))
  (.lett (.add (.div (.nat 555291) (.nat 5000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 557199) (.nat 5000000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 529) (.nat 2000)) (.mul (.div (.neg (.nat 9)) (.nat 25)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC08_0 : List Ball :=
  [⟨173544007129678616366321049790201787843, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC08`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC08_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 557199) (.nat 5000000)) (.mul (.div (.nat 35809) (.nat 200000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 529) (.nat 2000)) (.mul (.div (.neg (.nat 9)) (.nat 25)) (.var 21)))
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

def boxregionC08_0 : List Ball :=
  [⟨173544007129678616366321049790201787843, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC09`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC09_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 332199) (.nat 2500000)) (.mul (.div (.nat 27727) (.nat 200000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC09_0 : List Ball :=
  [⟨193960949144934924174123526236107880530, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC09`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC09_1 : Goal :=
  (.lett (.add (.div (.nat 41621) (.nat 312500)) (.mul (.div (.nat 27727) (.nat 200000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC09_1 : List Ball :=
  [⟨193960949144934924174123526236107880530, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC09`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC09_0 : Goal :=
  (.lett (.mul (.div (.nat 27727) (.nat 200000)) (.var 0))
  (.lett (.add (.div (.nat 332199) (.nat 2500000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 41621) (.nat 312500)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 1093) (.nat 5000)) (.mul (.div (.neg (.nat 11)) (.nat 40)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC09_0 : List Ball :=
  [⟨193960949144934924174123526236107880530, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC09`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC09_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 41621) (.nat 312500)) (.mul (.div (.nat 27727) (.nat 200000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 1093) (.nat 5000)) (.mul (.div (.neg (.nat 11)) (.nat 40)) (.var 21)))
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

def boxregionC09_0 : List Ball :=
  [⟨193960949144934924174123526236107880530, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC10`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC10_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 766713) (.nat 5000000)) (.mul (.div (.nat 10453) (.nat 100000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC10_0 : List Ball :=
  [⟨216079302994795924299242875719172814275, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC10`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC10_1 : Goal :=
  (.lett (.add (.div (.nat 5378361) (.nat 35000000)) (.mul (.div (.nat 7317) (.nat 70000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC10_1 : List Ball :=
  [⟨216079302994795924299242875719172814275, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC10`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncC10_0 : Goal :=
  (.lett (.add (.div (.nat 766713) (.nat 5000000)) (.mul (.div (.nat 10453) (.nat 100000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 5378361) (.nat 35000000)) (.mul (.div (.nat 7317) (.nat 70000)) (.var 1))) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 101) (.nat 625)) (.mul (.div (.neg (.nat 9)) (.nat 50)) (.var 23))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncC10_0 : List Ball :=
  [⟨216079302994795924299242875719172814275, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC10`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC10_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 5378361) (.nat 35000000)) (.mul (.div (.nat 7317) (.nat 70000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 101) (.nat 625)) (.mul (.div (.neg (.nat 9)) (.nat 50)) (.var 21)))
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

def boxregionC10_0 : List Ball :=
  [⟨216079302994795924299242875719172814275, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC11`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC11_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 12077801) (.nat 70000000)) (.mul (.div (.nat 26557) (.nat 350000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC11_0 : List Ball :=
  [⟨239899068679261616741679098239396589077, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC11`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC11_1 : Goal :=
  (.lett (.add (.div (.nat 6048041) (.nat 35000000)) (.mul (.div (.nat 53113) (.nat 700000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC11_1 : List Ball :=
  [⟨239899068679261616741679098239396589077, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC11`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncC11_0 : Goal :=
  (.lett (.add (.div (.nat 12077801) (.nat 70000000)) (.mul (.div (.nat 26557) (.nat 350000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 6048041) (.nat 35000000)) (.mul (.div (.nat 53113) (.nat 700000)) (.var 1))) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 1579) (.nat 14000)) (.mul (.div (.neg (.nat 3)) (.nat 28)) (.var 23))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncC11_0 : List Ball :=
  [⟨239899068679261616741679098239396589077, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC11`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC11_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 6048041) (.nat 35000000)) (.mul (.div (.nat 53113) (.nat 700000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 1579) (.nat 14000)) (.mul (.div (.neg (.nat 3)) (.nat 28)) (.var 21)))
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

def boxregionC11_0 : List Ball :=
  [⟨239899068679261616741679098239396589077, 0, 11909882842232846221218111260111887402, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC12`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC12_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 5641819) (.nat 30000000)) (.mul (.div (.nat 16471) (.nat 300000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC12_0 : List Ball :=
  [⟨262017422529122616866798447722461522822, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC12`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC12_1 : Goal :=
  (.lett (.add (.div (.nat 5646929) (.nat 30000000)) (.mul (.div (.nat 32941) (.nat 600000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC12_1 : List Ball :=
  [⟨262017422529122616866798447722461522822, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC12`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 23 shared lets). -/
def GjuncC12_0 : Goal :=
  (.lett (.add (.div (.nat 5641819) (.nat 30000000)) (.mul (.div (.nat 16471) (.nat 300000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 5646929) (.nat 30000000)) (.mul (.div (.nat 32941) (.nat 600000)) (.var 1))) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 491) (.nat 3750)) (.mul (.div (.neg (.nat 79)) (.nat 600)) (.var 23))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 23) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0))))))))))))))))))))))))))))

def boxjuncC12_0 : List Ball :=
  [⟨262017422529122616866798447722461522822, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC12`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC12_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 5646929) (.nat 30000000)) (.mul (.div (.nat 32941) (.nat 600000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 491) (.nat 3750)) (.mul (.div (.neg (.nat 79)) (.nat 600)) (.var 21)))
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

def boxregionC12_0 : List Ball :=
  [⟨262017422529122616866798447722461522822, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `SepIneq` `sepC13`, sub-goal `below` (variables rho, t; 4 shared lets). -/
def GsepC13_0 : Goal :=
  (.lett (.add (.mul (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2005313) (.nat 10000000)) (.mul (.div (.nat 7863) (.nat 200000)) (.var 0))) .zero))) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 1) 1)
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 3) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 3) (.var 1))) (.add (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0)) (.mul (.div .one (.nat 62500000000)) (.var 0)))))))))

def boxsepC13_0 : List Ball :=
  [⟨282434364544378924674600924168367615509, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `SepIneq` `sepC13`, sub-goal `above` (variables rho, t; 5 shared lets). -/
def GsepC13_1 : Goal :=
  (.lett (.add (.div (.nat 2006769) (.nat 10000000)) (.mul (.div (.nat 7863) (.nat 200000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.mul (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1)))) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.pow (.var 2) 1)
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_orbit.rowsT6S_lo 0) (.var 2) (.var 1)) (.hz (RevealingRR.N7bT.Data_orbit.rowsT6A_lo 0) (.var 2) (.var 1))) (.mul (.div (.nat 91) (.nat 1000000000000)) (.var 0))) (.mul (.div .one (.nat 62500000000)) (.var 0))))))))))

def boxsepC13_1 : List Ball :=
  [⟨282434364544378924674600924168367615509, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `VJuncIneq` `juncC13`, sub-goal `junc` (variables rho, t, eS1, eA0, eA1, eA2; 24 shared lets). -/
def GjuncC13_0 : Goal :=
  (.lett (.mul (.div (.nat 7863) (.nat 200000)) (.var 0))
  (.lett (.add (.div (.nat 2005313) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 2006769) (.nat 10000000)) (.var 1)) (.var 0))))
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
  (.and (.pos (.sub (.mul (.add (.div (.nat 188) (.nat 1875)) (.mul (.div (.neg (.nat 7)) (.nat 75)) (.var 24))) (.sub (.var 21) .zero)) (.sub (.var 11) (.sub (.var 12) (.div (.sub (.sub (.div (.var 7) (.nat 2)) (.mul (.var 24) (.var 12))) (.mul (.var 9) (.var 1))) (.sub (.var 4) (.var 13)))))))
  (.pos (.var 0)))))))))))))))))))))))))))))

def boxjuncC13_0 : List Ball :=
  [⟨282434364544378924674600924168367615509, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `VRegionIneq` `regionC13`, sub-goal `region` (variables rho, t, e0, e1, e2; 28 shared lets). -/
def GregionC13_0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2006769) (.nat 10000000)) (.mul (.div (.nat 7863) (.nat 200000)) (.var 0))) .zero)))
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
  (.lett (.add (.div (.nat 188) (.nat 1875)) (.mul (.div (.neg (.nat 7)) (.nat 75)) (.var 21)))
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

def boxregionC13_0 : List Ball :=
  [⟨282434364544378924674600924168367615509, 0, 10208471007628153903901238222953046345, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Orbit
