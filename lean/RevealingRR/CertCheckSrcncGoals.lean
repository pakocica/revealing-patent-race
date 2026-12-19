import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeDataN7bSrcNc

/-!
# The source/no-candidate (`srcnc`) certificate in Lean: goals and boxes of the checked fields

`N7bT.Data_srcnc.Certificate` (`N7bTubeDataSrcNc.lean`): the five bounded `SourceDecIneq`
fields `decW1`–`decW5` (pieces `S_W1`–`S_W5`).

For each field the `Goal`s and boxes (fixed-point scale `P = 128`) built by
`families.field` from the Lean definitions (`Goal.holds` is the hypothesis of the field's
`Fam.<family>_of` theorem by `rfl`). Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.Srcnc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `decW1` (`SourceDecIneq`), sub-goal `dec` (33 shared lets; variables rho, t, e0, e1, e2). -/
def GDecW10 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 853) (.nat 5000)))) (.sub (.div .one (.nat 2)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW1 0) (.var 1) (.var 0)) (.mul (.div (.nat 13) (.nat 100000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW1 1) (.var 3) (.var 2)) (.mul (.div (.nat 13) (.nat 100000000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.var 1)) (.var 0)))
  (.lett (.sub (.var 3) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 10) (.var 0))
  (.lett (.add (.mul (.var 11) (.var 4)) (.var 1))
  (.lett (.sub .one (.var 7))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW1 2) (.var 12) (.var 11)) (.mul (.div (.nat 13) (.nat 100000000)) (.var 18)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 15) (.var 12))
  (.lett (.sub (.add (.div (.pow (.var 5) 2) (.nat 2)) (.mul (.var 4) (.var 1))) (.mul (.add (.add (.var 17) (.var 4)) (.var 0)) (.sub (.var 9) (.var 5))))
  (.lett (.sub (.var 3) (.var 11))
  (.lett (.sub .one (.var 18))
  (.lett (.mul (.var 0) (.var 1))
  (.lett (.div (.var 12) (.var 0))
  (.lett (.sub (.mul (.var 2) (.var 0)) (.var 12))
  (.lett (.sub (.sub (.div (.var 18) (.nat 2)) (.mul (.var 23) (.var 15))) (.mul (.var 6) (.var 9)))
  (.lett (.div (.var 0) (.var 14))
  (.lett (.div (.var 15) (.var 2))
  (.lett (.sub (.var 18) (.var 1))
  (.lett (.mul (.var 7) (.var 1))
  (.lett (.mul (.var 27) (.var 6))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 23) 2))
  (.lett (.add (.var 30) (.var 26))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 17))) (.var 10))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 28) (.var 10)) (.mul (.var 32) (.var 10))) (.sub (.add (.mul (.var 28) (.var 18)) (.mul (.var 3) (.var 18))) (.mul (.var 15) (.var 0)))) (.var 22)) (.mul (.var 8) (.sub (.var 0) (.var 10)))) (.pow (.var 22) 2))
  (.or (.or (.pos (.var 15))
  (.pos (.neg (.var 15))))
  (.or (.pos (.neg (.var 20)))
  (.and (.or (.pos (.var 14))
  (.pos (.neg (.var 14))))
  (.and (.pos (.var 23))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 8)) (.var 33)) (.mul (.add .one (.var 7)) (.sub (.var 17) (.var 6)))) (.mul (.var 5) (.sub (.neg (.var 11)) (.var 0)))))
  (.pos (.mul (.var 5) (.add (.sub (.sub (.add (.mul (.var 8) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 29)) (.var 4)) (.var 17))) (.mul (.sub (.var 8) (.var 16)) (.add (.var 1) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 18) 2)) (.var 3)) (.mul (.var 2) (.var 18))) (.var 12))))) (.mul (.var 0) (.var 6))) (.mul (.add (.var 33) (.var 8)) (.add (.var 11) (.var 0)))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecW10`. -/
def boxDecW10 : List Ball :=
  [⟨114096677628590666799269505871871881302, 0, 56044505831878564932417797844012224428, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `decW2` (`SourceDecIneq`), sub-goal `dec` (33 shared lets; variables rho, t, e0, e1, e2). -/
def GDecW20 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div .one (.nat 2)))) (.sub (.div (.nat 179) (.nat 200)) (.div .one (.nat 2)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW2 0) (.var 1) (.var 0)) (.mul (.div (.nat 89) (.nat 10000000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW2 1) (.var 3) (.var 2)) (.mul (.div (.nat 89) (.nat 10000000000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.var 1)) (.var 0)))
  (.lett (.sub (.var 3) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 10) (.var 0))
  (.lett (.add (.mul (.var 11) (.var 4)) (.var 1))
  (.lett (.sub .one (.var 7))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW2 2) (.var 12) (.var 11)) (.mul (.div (.nat 89) (.nat 10000000000)) (.var 18)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 15) (.var 12))
  (.lett (.sub (.add (.div (.pow (.var 5) 2) (.nat 2)) (.mul (.var 4) (.var 1))) (.mul (.add (.add (.var 17) (.var 4)) (.var 0)) (.sub (.var 9) (.var 5))))
  (.lett (.sub (.var 3) (.var 11))
  (.lett (.sub .one (.var 18))
  (.lett (.mul (.var 0) (.var 1))
  (.lett (.div (.var 12) (.var 0))
  (.lett (.sub (.mul (.var 2) (.var 0)) (.var 12))
  (.lett (.sub (.sub (.div (.var 18) (.nat 2)) (.mul (.var 23) (.var 15))) (.mul (.var 6) (.var 9)))
  (.lett (.div (.var 0) (.var 14))
  (.lett (.div (.var 15) (.var 2))
  (.lett (.sub (.var 18) (.var 1))
  (.lett (.mul (.var 7) (.var 1))
  (.lett (.mul (.var 27) (.var 6))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 23) 2))
  (.lett (.add (.var 30) (.var 26))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 17))) (.var 10))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 28) (.var 10)) (.mul (.var 32) (.var 10))) (.sub (.add (.mul (.var 28) (.var 18)) (.mul (.var 3) (.var 18))) (.mul (.var 15) (.var 0)))) (.var 22)) (.mul (.var 8) (.sub (.var 0) (.var 10)))) (.pow (.var 22) 2))
  (.or (.or (.pos (.var 15))
  (.pos (.neg (.var 15))))
  (.or (.pos (.neg (.var 20)))
  (.and (.or (.pos (.var 14))
  (.pos (.neg (.var 14))))
  (.and (.pos (.var 23))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 8)) (.var 33)) (.mul (.add .one (.var 7)) (.sub (.var 17) (.var 6)))) (.mul (.var 5) (.sub (.neg (.var 11)) (.var 0)))))
  (.pos (.mul (.var 5) (.add (.sub (.sub (.add (.mul (.var 8) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 29)) (.var 4)) (.var 17))) (.mul (.sub (.var 8) (.var 16)) (.add (.var 1) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 18) 2)) (.var 3)) (.mul (.var 2) (.var 18))) (.var 12))))) (.mul (.var 0) (.var 6))) (.mul (.add (.var 33) (.var 8)) (.add (.var 11) (.var 0)))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecW20`. -/
def boxDecW20 : List Ball :=
  [⟨237346950927354578265703788683658327491, 0, 67205767466885346534016484967774221764, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `decW3` (`SourceDecIneq`), sub-goal `dec` (33 shared lets; variables rho, t, e0, e1, e2). -/
def GDecW30 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.var 1)) (.var 0)))
  (.lett (.sub (.var 3) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 10) (.var 0))
  (.lett (.add (.mul (.var 11) (.var 4)) (.var 1))
  (.lett (.sub .one (.var 7))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 12) (.var 11)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 18)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 15) (.var 12))
  (.lett (.sub (.add (.div (.pow (.var 5) 2) (.nat 2)) (.mul (.var 4) (.var 1))) (.mul (.add (.add (.var 17) (.var 4)) (.var 0)) (.sub (.var 9) (.var 5))))
  (.lett (.sub (.var 3) (.var 11))
  (.lett (.sub .one (.var 18))
  (.lett (.mul (.var 0) (.var 1))
  (.lett (.div (.var 12) (.var 0))
  (.lett (.sub (.mul (.var 2) (.var 0)) (.var 12))
  (.lett (.sub (.sub (.div (.var 18) (.nat 2)) (.mul (.var 23) (.var 15))) (.mul (.var 6) (.var 9)))
  (.lett (.div (.var 0) (.var 14))
  (.lett (.div (.var 15) (.var 2))
  (.lett (.sub (.var 18) (.var 1))
  (.lett (.mul (.var 7) (.var 1))
  (.lett (.mul (.var 27) (.var 6))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 23) 2))
  (.lett (.add (.var 30) (.var 26))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 17))) (.var 10))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 28) (.var 10)) (.mul (.var 32) (.var 10))) (.sub (.add (.mul (.var 28) (.var 18)) (.mul (.var 3) (.var 18))) (.mul (.var 15) (.var 0)))) (.var 22)) (.mul (.var 8) (.sub (.var 0) (.var 10)))) (.pow (.var 22) 2))
  (.or (.or (.pos (.var 15))
  (.pos (.neg (.var 15))))
  (.or (.pos (.neg (.var 20)))
  (.and (.or (.pos (.var 14))
  (.pos (.neg (.var 14))))
  (.and (.pos (.var 23))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 8)) (.var 33)) (.mul (.add .one (.var 7)) (.sub (.var 17) (.var 6)))) (.mul (.var 5) (.sub (.neg (.var 11)) (.var 0)))))
  (.pos (.mul (.var 5) (.add (.sub (.sub (.add (.mul (.var 8) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 29)) (.var 4)) (.var 17))) (.mul (.sub (.var 8) (.var 16)) (.add (.var 1) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 18) 2)) (.var 3)) (.mul (.var 2) (.var 18))) (.var 12))))) (.mul (.var 0) (.var 6))) (.mul (.add (.var 33) (.var 8)) (.add (.var 11) (.var 0)))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecW30`. -/
def boxDecW30 : List Ball :=
  [⟨495110843869965464339210053813222747669, 0, 185453889971911462587539161050313675245, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `decW4` (`SourceDecIneq`), sub-goal `dec` (33 shared lets; variables rho, t, e0, e1, e2). -/
def GDecW40 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.nat 2))) (.sub (.div (.nat 9) (.nat 2)) (.nat 2))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW4 0) (.var 1) (.var 0)) (.mul (.div (.nat 23) (.nat 500000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW4 1) (.var 3) (.var 2)) (.mul (.div (.nat 23) (.nat 500000000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.var 1)) (.var 0)))
  (.lett (.sub (.var 3) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 10) (.var 0))
  (.lett (.add (.mul (.var 11) (.var 4)) (.var 1))
  (.lett (.sub .one (.var 7))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW4 2) (.var 12) (.var 11)) (.mul (.div (.nat 23) (.nat 500000000)) (.var 18)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 15) (.var 12))
  (.lett (.sub (.add (.div (.pow (.var 5) 2) (.nat 2)) (.mul (.var 4) (.var 1))) (.mul (.add (.add (.var 17) (.var 4)) (.var 0)) (.sub (.var 9) (.var 5))))
  (.lett (.sub (.var 3) (.var 11))
  (.lett (.sub .one (.var 18))
  (.lett (.mul (.var 0) (.var 1))
  (.lett (.div (.var 12) (.var 0))
  (.lett (.sub (.mul (.var 2) (.var 0)) (.var 12))
  (.lett (.sub (.sub (.div (.var 18) (.nat 2)) (.mul (.var 23) (.var 15))) (.mul (.var 6) (.var 9)))
  (.lett (.div (.var 0) (.var 14))
  (.lett (.div (.var 15) (.var 2))
  (.lett (.sub (.var 18) (.var 1))
  (.lett (.mul (.var 7) (.var 1))
  (.lett (.mul (.var 27) (.var 6))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 23) 2))
  (.lett (.add (.var 30) (.var 26))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 17))) (.var 10))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 28) (.var 10)) (.mul (.var 32) (.var 10))) (.sub (.add (.mul (.var 28) (.var 18)) (.mul (.var 3) (.var 18))) (.mul (.var 15) (.var 0)))) (.var 22)) (.mul (.var 8) (.sub (.var 0) (.var 10)))) (.pow (.var 22) 2))
  (.or (.or (.pos (.var 15))
  (.pos (.neg (.var 15))))
  (.or (.pos (.neg (.var 20)))
  (.and (.or (.pos (.var 14))
  (.pos (.neg (.var 14))))
  (.and (.pos (.var 23))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 8)) (.var 33)) (.mul (.add .one (.var 7)) (.sub (.var 17) (.var 6)))) (.mul (.var 5) (.sub (.neg (.var 11)) (.var 0)))))
  (.pos (.mul (.var 5) (.add (.sub (.sub (.add (.mul (.var 8) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 29)) (.var 4)) (.var 17))) (.mul (.sub (.var 8) (.var 16)) (.add (.var 1) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 18) 2)) (.var 3)) (.mul (.var 2) (.var 18))) (.var 12))))) (.mul (.var 0) (.var 6))) (.mul (.add (.var 33) (.var 8)) (.add (.var 11) (.var 0)))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecW40`. -/
def boxDecW40 : List Ball :=
  [⟨1105917692493050006255967474153246687232, 0, 425352958651173079329218259289710264322, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `decW5` (`SourceDecIneq`), sub-goal `dec` (33 shared lets; variables rho, t, e0, e1, e2). -/
def GDecW50 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div (.nat 19) (.nat 20)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 2) (.div (.nat 9) (.nat 2)))) (.sub (.nat 10) (.div (.nat 9) (.nat 2)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW5 0) (.var 1) (.var 0)) (.mul (.div (.nat 29) (.nat 500000000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW5 1) (.var 3) (.var 2)) (.mul (.div (.nat 29) (.nat 500000000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.sub .one (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 3)) (.mul (.add (.var 8) (.var 1)) (.var 0)))
  (.lett (.sub (.var 3) (.var 5))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.add (.var 10) (.var 0))
  (.lett (.add (.mul (.var 11) (.var 4)) (.var 1))
  (.lett (.sub .one (.var 7))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW5 2) (.var 12) (.var 11)) (.mul (.div (.nat 29) (.nat 500000000)) (.var 18)))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.mul (.var 15) (.var 12))
  (.lett (.sub (.add (.div (.pow (.var 5) 2) (.nat 2)) (.mul (.var 4) (.var 1))) (.mul (.add (.add (.var 17) (.var 4)) (.var 0)) (.sub (.var 9) (.var 5))))
  (.lett (.sub (.var 3) (.var 11))
  (.lett (.sub .one (.var 18))
  (.lett (.mul (.var 0) (.var 1))
  (.lett (.div (.var 12) (.var 0))
  (.lett (.sub (.mul (.var 2) (.var 0)) (.var 12))
  (.lett (.sub (.sub (.div (.var 18) (.nat 2)) (.mul (.var 23) (.var 15))) (.mul (.var 6) (.var 9)))
  (.lett (.div (.var 0) (.var 14))
  (.lett (.div (.var 15) (.var 2))
  (.lett (.sub (.var 18) (.var 1))
  (.lett (.mul (.var 7) (.var 1))
  (.lett (.mul (.var 27) (.var 6))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 23) 2))
  (.lett (.add (.var 30) (.var 26))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 17))) (.var 10))
  (.lett (.div (.sub (.mul (.sub (.add (.mul (.var 28) (.var 10)) (.mul (.var 32) (.var 10))) (.sub (.add (.mul (.var 28) (.var 18)) (.mul (.var 3) (.var 18))) (.mul (.var 15) (.var 0)))) (.var 22)) (.mul (.var 8) (.sub (.var 0) (.var 10)))) (.pow (.var 22) 2))
  (.or (.or (.pos (.var 15))
  (.pos (.neg (.var 15))))
  (.or (.pos (.neg (.var 20)))
  (.and (.or (.pos (.var 14))
  (.pos (.neg (.var 14))))
  (.and (.pos (.var 23))
  (.and (.pos (.var 10))
  (.and (.pos (.sub (.add (.add (.mul (.nat 2) (.var 8)) (.var 33)) (.mul (.add .one (.var 7)) (.sub (.var 17) (.var 6)))) (.mul (.var 5) (.sub (.neg (.var 11)) (.var 0)))))
  (.pos (.mul (.var 5) (.add (.sub (.sub (.add (.mul (.var 8) (.var 0)) (.mul (.sub (.sub (.var 0) (.var 29)) (.var 4)) (.var 17))) (.mul (.sub (.var 8) (.var 16)) (.add (.var 1) (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 18) 2)) (.var 3)) (.mul (.var 2) (.var 18))) (.var 12))))) (.mul (.var 0) (.var 6))) (.mul (.add (.var 33) (.var 8)) (.add (.var 11) (.var 0)))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GDecW50`. -/
def boxDecW50 : List Ball :=
  [⟨2467047160176803860109465903880319533056, 0, 935776509032580774524280170437362581506, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Srcnc
