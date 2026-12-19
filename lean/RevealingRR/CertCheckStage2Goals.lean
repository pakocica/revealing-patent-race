import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeDataN7bStage2

/-!
# Stage-2 certificate in Lean: the goals and boxes of the 19 pointwise fields

For each pointwise field of
`N7bT.Data_stage2.Certificate` (`N7bTubeDataStage2.lean`) the `Goal`s and boxes (fixed-point scale
`P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is the hypothesis of
the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Stage2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_stage2
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `sepW00` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW000 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 517071) (.nat 2500000)) (.mul (.div (.nat 2399) (.nat 75000)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW000`. -/
def boxSepW000 : List Ball :=
  [⟨293493541469309424737160598909900082381, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW00` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW001 : Goal :=
  (.lett (.add (.div (.nat 1034401) (.nat 5000000)) (.mul (.div (.nat 1599) (.nat 50000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW001`. -/
def boxSepW001 : List Ball :=
  [⟨293493541469309424737160598909900082381, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW00` (`VJuncIneq1`), sub-goal `junc` (20 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW000 : Goal :=
  (.lett (.add (.div (.nat 517071) (.nat 2500000)) (.mul (.div (.nat 2399) (.nat 75000)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 1034401) (.nat 5000000)) (.mul (.div (.nat 1599) (.nat 50000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 21)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 21)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 19) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 847) (.nat 10000)) (.mul (.div (.neg (.nat 11)) (.nat 150)) (.var 20))) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 20) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0)))))))))))))))))))))))))

/-- The initial box of `GJuncW000`. -/
def boxJuncW000 : List Ball :=
  [⟨293493541469309424737160598909900082381, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW00` (`VRegionIneq1`), sub-goal `region` (21 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW000 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 1034401) (.nat 5000000)) (.mul (.div (.nat 1599) (.nat 50000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.add (.div (.nat 847) (.nat 10000)) (.mul (.div (.neg (.nat 11)) (.nat 150)) (.var 14)))
  (.lett (.mul (.var 0) (.sub (.var 14) .zero))
  (.lett (.add (.sub (.var 6) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 12) (.var 9))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 26)))
  (.and (.pos (.var 15))
  (.and (.pos (.var 12))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 11) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 19) (.var 18)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))))) (.mul (.add (.add (.var 21) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 13)) (.div (.sub (.mul (.sub (.add (.mul (.var 16) (.var 13)) (.mul (.var 21) (.var 13))) (.sub (.add (.mul (.var 16) (.var 9)) (.mul (.mul (.var 20) (.var 13)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 15)) (.mul (.var 8) (.sub (.var 0) (.var 13)))) (.pow (.var 15) 2))) (.var 6)) (.mul (.var 14) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))

/-- The initial box of `GRegionW000`. -/
def boxRegionW000 : List Ball :=
  [⟨293493541469309424737160598909900082381, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `sepW01` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW010 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 522697) (.nat 2500000)) (.mul (.div (.nat 147) (.nat 5000)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW010`. -/
def boxSepW010 : List Ball :=
  [⟨297747071055821155530452781502797185024, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW01` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW011 : Goal :=
  (.lett (.add (.div (.nat 1045607) (.nat 5000000)) (.mul (.div (.nat 147) (.nat 5000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW011`. -/
def boxSepW011 : List Ball :=
  [⟨297747071055821155530452781502797185024, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW01` (`VJuncIneq1`), sub-goal `junc` (21 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW010 : Goal :=
  (.lett (.mul (.div (.nat 147) (.nat 5000)) (.var 0))
  (.lett (.add (.div (.nat 522697) (.nat 2500000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 1045607) (.nat 5000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 20) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 1079) (.nat 10000)) (.mul (.div (.neg .one) (.nat 10)) (.var 21))) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 21) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0))))))))))))))))))))))))))

/-- The initial box of `GJuncW010`. -/
def boxJuncW010 : List Ball :=
  [⟨297747071055821155530452781502797185024, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW01` (`VRegionIneq1`), sub-goal `region` (21 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW010 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 1045607) (.nat 5000000)) (.mul (.div (.nat 147) (.nat 5000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.add (.div (.nat 1079) (.nat 10000)) (.mul (.div (.neg .one) (.nat 10)) (.var 14)))
  (.lett (.mul (.var 0) (.sub (.var 14) .zero))
  (.lett (.add (.sub (.var 6) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 12) (.var 9))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 26)))
  (.and (.pos (.var 15))
  (.and (.pos (.var 12))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 11) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 19) (.var 18)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))))) (.mul (.add (.add (.var 21) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 13)) (.div (.sub (.mul (.sub (.add (.mul (.var 16) (.var 13)) (.mul (.var 21) (.var 13))) (.sub (.add (.mul (.var 16) (.var 9)) (.mul (.mul (.var 20) (.var 13)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 15)) (.mul (.var 8) (.sub (.var 0) (.var 13)))) (.pow (.var 15) 2))) (.var 6)) (.mul (.var 14) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))

/-- The initial box of `GRegionW010`. -/
def boxRegionW010 : List Ball :=
  [⟨297747071055821155530452781502797185024, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `sepW02` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW020 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 21083) (.nat 100000)) (.mul (.div (.nat 2741) (.nat 100000)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW020`. -/
def boxSepW020 : List Ball :=
  [⟨301149894725030540165086527577114867139, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW02` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW021 : Goal :=
  (.lett (.add (.div (.nat 84349) (.nat 400000)) (.mul (.div (.nat 2741) (.nat 100000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW021`. -/
def boxSepW021 : List Ball :=
  [⟨301149894725030540165086527577114867139, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW02` (`VJuncIneq1`), sub-goal `junc` (21 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW020 : Goal :=
  (.lett (.mul (.div (.nat 2741) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 21083) (.nat 100000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 84349) (.nat 400000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 20) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 1079) (.nat 10000)) (.mul (.div (.neg .one) (.nat 10)) (.var 21))) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 21) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0))))))))))))))))))))))))))

/-- The initial box of `GJuncW020`. -/
def boxJuncW020 : List Ball :=
  [⟨301149894725030540165086527577114867139, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW02` (`VRegionIneq1`), sub-goal `region` (21 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW020 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 84349) (.nat 400000)) (.mul (.div (.nat 2741) (.nat 100000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.add (.div (.nat 1079) (.nat 10000)) (.mul (.div (.neg .one) (.nat 10)) (.var 14)))
  (.lett (.mul (.var 0) (.sub (.var 14) .zero))
  (.lett (.add (.sub (.var 6) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 12) (.var 9))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 26)))
  (.and (.pos (.var 15))
  (.and (.pos (.var 12))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 11) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 19) (.var 18)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))))) (.mul (.add (.add (.var 21) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 13)) (.div (.sub (.mul (.sub (.add (.mul (.var 16) (.var 13)) (.mul (.var 21) (.var 13))) (.sub (.add (.mul (.var 16) (.var 9)) (.mul (.mul (.var 20) (.var 13)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 15)) (.mul (.var 8) (.sub (.var 0) (.var 13)))) (.pow (.var 15) 2))) (.var 6)) (.mul (.var 14) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))

/-- The initial box of `GRegionW020`. -/
def boxRegionW020 : List Ball :=
  [⟨301149894725030540165086527577114867139, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `sepW03` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW030 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2125477) (.nat 10000000)) (.mul (.div (.nat 637) (.nat 25000)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW030`. -/
def boxSepW030 : List Ball :=
  [⟨304552718394239924799720273651432549254, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW03` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW031 : Goal :=
  (.lett (.add (.div (.nat 1062951) (.nat 5000000)) (.mul (.div (.nat 637) (.nat 25000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW031`. -/
def boxSepW031 : List Ball :=
  [⟨304552718394239924799720273651432549254, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW03` (`VJuncIneq1`), sub-goal `junc` (21 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW030 : Goal :=
  (.lett (.mul (.div (.nat 637) (.nat 25000)) (.var 0))
  (.lett (.add (.div (.nat 2125477) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 1062951) (.nat 5000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 20) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 99) (.nat 1000)) (.mul (.div (.neg (.nat 9)) (.nat 100)) (.var 21))) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 21) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0))))))))))))))))))))))))))

/-- The initial box of `GJuncW030`. -/
def boxJuncW030 : List Ball :=
  [⟨304552718394239924799720273651432549254, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW03` (`VRegionIneq1`), sub-goal `region` (21 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW030 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 1062951) (.nat 5000000)) (.mul (.div (.nat 637) (.nat 25000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.add (.div (.nat 99) (.nat 1000)) (.mul (.div (.neg (.nat 9)) (.nat 100)) (.var 14)))
  (.lett (.mul (.var 0) (.sub (.var 14) .zero))
  (.lett (.add (.sub (.var 6) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 12) (.var 9))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 26)))
  (.and (.pos (.var 15))
  (.and (.pos (.var 12))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 11) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 19) (.var 18)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))))) (.mul (.add (.add (.var 21) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 13)) (.div (.sub (.mul (.sub (.add (.mul (.var 16) (.var 13)) (.mul (.var 21) (.var 13))) (.sub (.add (.mul (.var 16) (.var 9)) (.mul (.mul (.var 20) (.var 13)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 15)) (.mul (.var 8) (.sub (.var 0) (.var 13)))) (.pow (.var 15) 2))) (.var 6)) (.mul (.var 14) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))

/-- The initial box of `GRegionW030`. -/
def boxRegionW030 : List Ball :=
  [⟨304552718394239924799720273651432549254, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `sepW04` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW040 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2142217) (.nat 10000000)) (.mul (.div (.nat 1181) (.nat 50000)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW040`. -/
def boxSepW040 : List Ball :=
  [⟨307955542063449309434354019725750231368, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW04` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW041 : Goal :=
  (.lett (.add (.div (.nat 2142641) (.nat 10000000)) (.mul (.div (.nat 1181) (.nat 50000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW041`. -/
def boxSepW041 : List Ball :=
  [⟨307955542063449309434354019725750231368, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW04` (`VJuncIneq1`), sub-goal `junc` (21 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW040 : Goal :=
  (.lett (.mul (.div (.nat 1181) (.nat 50000)) (.var 0))
  (.lett (.add (.div (.nat 2142217) (.nat 10000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 2142641) (.nat 10000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 4)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 13)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 14))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 22)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 20) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.div (.nat 9) (.nat 500)) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 21) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0))))))))))))))))))))))))))

/-- The initial box of `GJuncW040`. -/
def boxJuncW040 : List Ball :=
  [⟨307955542063449309434354019725750231368, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW04` (`VRegionIneq1`), sub-goal `region` (20 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW040 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2142641) (.nat 10000000)) (.mul (.div (.nat 1181) (.nat 50000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.mul (.div (.nat 9) (.nat 500)) (.sub (.var 13) .zero))
  (.lett (.add (.sub (.var 5) (.var 1)) (.var 0))
  (.lett (.sub (.var 2) (.var 5))
  (.lett (.div (.var 11) (.var 8))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 17) (.var 16)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))
  (.and (.pos (.var 14))
  (.and (.pos (.var 11))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 10) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 8) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 24)))))) (.mul (.add (.add (.var 20) (.var 1)) (.var 9)) (.var 4)))) (.mul (.add (.sub (.neg (.var 12)) (.div (.sub (.mul (.sub (.add (.mul (.var 15) (.var 12)) (.mul (.var 20) (.var 12))) (.sub (.add (.mul (.var 15) (.var 8)) (.mul (.mul (.var 19) (.var 12)) (.var 8))) (.mul (.var 9) (.var 0)))) (.var 14)) (.mul (.var 7) (.sub (.var 0) (.var 12)))) (.pow (.var 14) 2))) (.div (.nat 9) (.nat 500))) (.mul (.var 13) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1))))))))))))))))))))))))))

/-- The initial box of `GRegionW040`. -/
def boxRegionW040 : List Ball :=
  [⟨307955542063449309434354019725750231368, 0, 1701411834604692317316873037158841059, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `sepW05` (`SepIneq`), sub-goal `below` (2 shared lets; variables rho, t). -/
def GSepW050 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 2162783) (.nat 10000000)) (.mul (.div (.nat 267) (.nat 12500)) (.var 0))) .zero)))
  (.lett (.div .one (.add .one (.var 1)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.add (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 0) 1)) (.div (.nat 31) (.nat 10000000000)))))))

/-- The initial box of `GSepW050`. -/
def boxSepW050 : List Ball :=
  [⟨312209071649961040227646202318647334011, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `sepW05` (`SepIneq`), sub-goal `above` (3 shared lets; variables rho, t). -/
def GSepW051 : Goal :=
  (.lett (.add (.div (.nat 6489517) (.nat 30000000)) (.mul (.div (.nat 641) (.nat 30000)) (.var 0)))
  (.lett (.div .one (.add .one (.var 1)))
  (.lett (.add (.var 1) (.mul (.var 3) (.sub (.mul (.div (.nat 3) (.nat 5)) (.var 0)) (.var 1))))
  (.pos (.neg (.add (.add (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.mul (.nat 2) (.var 1)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))) (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one))) (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 1) 1))) (.div (.nat 31) (.nat 10000000000))))))))

/-- The initial box of `GSepW051`. -/
def boxSepW051 : List Ball :=
  [⟨312209071649961040227646202318647334011, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `juncW05` (`VJuncIneq1`), sub-goal `junc` (20 shared lets; variables rho, t, eS1, eA0, eA1, eA3). -/
def GJuncW050 : Goal :=
  (.lett (.add (.div (.nat 2162783) (.nat 10000000)) (.mul (.div (.nat 267) (.nat 12500)) (.var 0)))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.add (.div (.nat 6489517) (.nat 30000000)) (.mul (.div (.nat 641) (.nat 30000)) (.var 1))) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 2))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div .one (.add .one (.var 3)))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.var 0)) (.div (.nat 40) (.nat 77))) (.div (.nat 200) (.nat 371))) (.sub (.div (.nat 200) (.nat 371)) (.div (.nat 40) (.nat 77))))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 39) (.nat 50000000000000)) (.pow (.var 4) 1))
  (.lett (.add (.var 1) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 1) (.var 8) (.var 6)) (.mul (.var 2) (.var 13))))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 11) (.var 3))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.pow (.var 5) 2)
  (.lett (.sub (.var 5) (.mul (.sub .one (.var 14)) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 21)))))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 11) (.var 10)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 21)))
  (.lett (.sub .one (.var 0))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 19) (.var 6)) (.var 8))) (.mul (.var 4) (.var 2))) (.sub (.var 2) (.var 0)))
  (.or (.pos (.sub (.abs (.sub (.hz (RevealingRR.N7bT.Data_stage2.rowsT6S_w 0) (.var 17) (.var 15)) (.var 12))) (.add (.var 11) (.div (.nat 31) (.nat 10000000000)))))
  (.and (.pos (.sub (.var 5) (.var 0)))
  (.and (.pos (.sub (.mul (.add (.div (.nat 1271) (.nat 15000)) (.mul (.div (.neg (.nat 11)) (.nat 150)) (.var 20))) (.sub (.var 18) .zero)) (.sub (.var 8) (.sub (.var 9) (.div (.sub (.sub (.div (.var 4) (.nat 2)) (.mul (.var 20) (.var 9))) (.mul (.var 6) (.var 1))) (.sub (.var 2) (.var 10)))))))
  (.pos (.var 0)))))))))))))))))))))))))

/-- The initial box of `GJuncW050`. -/
def boxJuncW050 : List Ball :=
  [⟨312209071649961040227646202318647334011, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `regionW05` (`VRegionIneq1`), sub-goal `region` (21 shared lets; variables rho, t, e0, e1, e2, e3, e4). -/
def GRegionW050 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 6489517) (.nat 30000000)) (.mul (.div (.nat 641) (.nat 30000)) (.var 0))) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 2) (.var 1)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 6)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.sub .one (.var 5))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 5) (.var 4)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 12)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 2))
  (.lett (.sub .one (.var 4))
  (.lett (.mul (.var 9) (.var 5))
  (.lett (.sub .one (.var 7))
  (.lett (.sub (.sub (.div (.pow (.var 7) 2) (.nat 2)) (.mul (.var 12) (.var 2))) (.mul (.var 1) (.var 0)))
  (.lett (.div (.var 0) (.var 7))
  (.lett (.add (.div (.nat 1271) (.nat 15000)) (.mul (.div (.neg (.nat 11)) (.nat 150)) (.var 14)))
  (.lett (.mul (.var 0) (.sub (.var 14) .zero))
  (.lett (.add (.sub (.var 6) (.var 2)) (.var 0))
  (.lett (.sub (.var 3) (.var 6))
  (.lett (.div (.var 12) (.var 9))
  (.lett (.sub (.var 1) (.mul (.var 3) (.add (.var 0) .one)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 18) (.var 17)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 26)))
  (.and (.pos (.var 15))
  (.and (.pos (.var 12))
  (.and (.pos (.sub (.neg (.sub (.add (.div (.pow (.sub (.var 11) (.var 4)) 2) (.nat 2)) (.mul (.var 1) (.sub (.var 9) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 19) (.var 18)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 25)))))) (.mul (.add (.add (.var 21) (.var 1)) (.var 10)) (.var 4)))) (.mul (.add (.sub (.neg (.var 13)) (.div (.sub (.mul (.sub (.add (.mul (.var 16) (.var 13)) (.mul (.var 21) (.var 13))) (.sub (.add (.mul (.var 16) (.var 9)) (.mul (.mul (.var 20) (.var 13)) (.var 9))) (.mul (.var 10) (.var 0)))) (.var 15)) (.mul (.var 8) (.sub (.var 0) (.var 13)))) (.pow (.var 15) 2))) (.var 6)) (.mul (.var 14) (.mul (.var 2) (.var 5))))))
  (.and (.pos (.var 3))
  (.pos (.var 1)))))))))))))))))))))))))))

/-- The initial box of `GRegionW050`. -/
def boxRegionW050 : List Ball :=
  [⟨312209071649961040227646202318647334011, 0, 2552117751907038475975309555738261587, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `decSW0` (`SourceDecIneq1`), sub-goal `dec` (26 shared lets; variables rho, t, e0, e1, e2, e3, e4, e5). -/
def GDecSW00 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 0) (.var 1) (.var 0)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 1) (.var 3) (.var 2)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 8)))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.var 1) (.var 3))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.mul (.var 7) (.var 2))) (.var 1))) (.var 0))
  (.lett (.add (.var 8) (.var 0))
  (.lett (.add (.mul (.var 9) (.var 3)) (.var 1))
  (.lett (.sub .one (.var 5))
  (.lett (.sub (.var 0) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 2) (.var 10) (.var 9)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 16))))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub (.add (.div (.pow (.var 4) 2) (.nat 2)) (.mul (.var 3) (.var 1))) (.mul (.add (.add (.var 14) (.var 3)) (.var 0)) (.sub (.var 7) (.var 4))))
  (.lett (.sub .one (.var 14))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 3) (.var 14) (.var 13)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 21)))
  (.lett (.sub (.mul (.var 1) (.var 0)) (.var 9))
  (.lett (.sub (.sub (.div (.var 13) (.nat 2)) (.mul (.var 18) (.var 11))) (.mul (.var 4) (.var 6)))
  (.lett (.div (.var 0) (.var 11))
  (.lett (.div (.var 12) (.var 2))
  (.lett (.sub (.var 14) (.var 1))
  (.lett (.mul (.var 6) (.var 1))
  (.lett (.mul (.var 22) (.var 6))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 4) (.var 22) (.var 21)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 30)))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 21) (.var 8)) (.mul (.var 25) (.var 8))) (.sub (.add (.mul (.var 21) (.var 13)) (.mul (.var 1) (.var 13))) (.mul (.var 11) (.var 0)))) (.var 17)) (.mul (.var 6) (.sub (.var 0) (.var 8)))) (.pow (.var 17) 2))
  (.or (.or (.pos (.var 11))
  (.pos (.neg (.var 11))))
  (.or (.pos (.neg (.var 15)))
  (.and (.pos (.var 18))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 6)) (.var 26)) (.mul (.add .one (.var 5)) (.sub (.var 13) (.var 4)))) (.mul (.var 3) (.sub (.neg (.var 9)) (.var 0)))))
  (.pos (.mul (.var 3) (.add (.sub (.sub (.add (.mul (.var 6) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 22)) (.var 2)) (.var 13))) (.mul (.sub (.var 6) (.var 12)) (.add (.var 1) (.add (.hz (RevealingRR.N7bT.Data_stage2.rowsTE 5) (.var 24) (.var 23)) (.mul (.div (.nat 31) (.nat 10000000000)) (.var 33)))))) (.mul (.var 0) (.var 4))) (.mul (.add (.var 26) (.var 6)) (.add (.var 9) (.var 0)))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecSW00`. -/
def boxDecSW00 : List Ball :=
  [⟨307104836146146963275695583207170810840, 0, 4253529586511730793292182592897102645, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Stage2
