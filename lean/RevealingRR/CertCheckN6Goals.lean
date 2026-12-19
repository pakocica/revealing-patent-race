import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.TubeDataF234
import RevealingRR.TubeDataThresholds

/-!
# The N6 certificate in Lean: goals and boxes of the checked fields

`N6.Data_n6.Certificate` (`N6DataCert.lean`): `haz`, `j3lo`, and the pieces of `dposhi`, `j3hi`
on both sides of `ρ = 31/200`, where `P_lo = max 0 (4/5 (ρ − 31/200))` changes formula
(assembled in `CertCheckN6.lean`).

For each field the `Goal`s and boxes (fixed-point scale `P = 128`) built by
`families.field` from the Lean definitions (`Goal.holds` is the hypothesis of the field's
`Fam.<family>_of` theorem by `rfl`). Generated file;
do not edit.
-/

namespace RevealingRR.CertInLean.N6Fields

open Set RevealingRR.Tube RevealingRR.F234
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `haz` (`N6.HazIneq`), sub-goal `haz` (50 shared lets; variables rho, t, e0, e1, e2). -/
def GHaz0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div .one (.nat 8)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 2)) (.nat 1707)) .one)
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 0) (.var 1) (.var 0)) (.mul (.div (.nat 9) (.nat 100000)) (.var 5)))
  (.lett (.pow (.var 0) 2)
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 1) (.var 3) (.var 2)) (.mul (.div (.nat 9) (.nat 100000)) (.var 8)))
  (.lett (.mul (.var 5) (.var 0))
  (.lett (.add (.var 7) (.var 0))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 4)) (.mul (.var 1) (.var 0)))
  (.lett (.sub .one (.var 9))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 2) (.var 9) (.var 8)) (.mul (.div (.nat 9) (.nat 100000)) (.var 15)))
  (.lett (.sub (.var 0) (.var 5))
  (.lett (.mul (.var 2) (.var 0))
  (.lett (.div (.var 4) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.mul (.var 12) (.var 1))
  (.lett (.sub .one (.var 11))
  (.lett (.mul (.var 17) (.var 3))
  (.lett (.mul (.var 18) (.var 15))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 14) 2))
  (.lett (.add (.var 21) (.var 17))
  (.lett (.div (.sub (.var 1) (.mul (.var 0) (.var 4))) (.var 8))
  (.lett (.sub (.var 17) (.var 19))
  (.lett (.sub (.sub (.div (.var 19) (.nat 2)) (.mul (.var 24) (.var 15))) (.mul (.var 4) (.var 6)))
  (.lett (.sub (.var 2) (.var 10))
  (.lett (.pow (.var 2) 2)
  (.lett (.sub (.var 11) (.div (.sub (.mul (.sub (.add (.var 10) (.mul (.var 27) (.var 12))) (.sub (.add (.mul (.var 23) (.var 9)) (.mul (.var 8) (.var 9))) (.mul (.var 7) (.var 4)))) (.var 3)) (.mul (.var 2) (.var 1))) (.var 0)))
  (.lett (.div (.var 18) (.var 4))
  (.lett (.add (.var 28) (.var 0))
  (.lett (.add (.var 24) (.mul (.var 29) (.var 7)))
  (.lett (.mul (.var 0) (.var 22))
  (.lett (.mul (.var 24) (.var 17))
  (.lett (.div (.sub (.mul (.add (.sub (.var 16) (.var 1)) (.var 0)) (.var 9)) (.mul (.var 23) (.var 7))) (.var 6))
  (.lett (.add .one (.var 0))
  (.lett (.add (.sub (.var 26) (.var 16)) (.var 1))
  (.lett (.sub (.var 18) (.var 24))
  (.lett (.add (.mul (.var 36) (.var 28)) (.var 8))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 26) 2)) (.var 17)) (.mul (.var 16) (.var 26))) (.var 24))
  (.lett (.sub (.var 30) (.var 9))
  (.lett (.add (.add (.var 40) (.var 2)) (.var 20))
  (.lett (.sub (.mul (.var 30) (.var 26)) (.var 17))
  (.lett (.div (.var 18) (.var 0))
  (.lett (.sub (.add (.div (.pow (.var 13) 2) (.nat 2)) (.mul (.var 5) (.var 6))) (.mul (.var 2) (.var 3)))
  (.lett (.div (.sub (.mul (.var 18) (.var 2)) (.mul (.var 20) (.sub (.add (.var 28) (.mul (.var 33) (.div (.sub (.mul (.sub (.add (.var 27) (.var 11)) (.var 12)) (.var 30)) (.mul (.var 34) (.add (.neg (.var 31)) (.mul (.var 33) (.sub (.var 5) (.var 13)))))) (.pow (.var 30) 2)))) (.var 18)))) (.pow (.var 2) 2))
  (.lett (.pow (.var 2) 2)
  (.lett (.div (.var 21) (.var 22))
  (.lett (.add (.var 4) .one)
  (.lett (.add (.add .one (.mul (.sub (.sub (.mul (.neg (.nat 2)) (.var 1)) (.var 48)) (.mul (.var 0) (.sub (.var 11) (.sub (.var 39) (.var 1))))) (.div (.nat 3) (.var 5)))) (.div (.mul (.mul (.add (.var 5) (.div (.nat 3) (.nat 2))) (.pow (.nat 3) 2)) (.var 4)) (.var 2)))
  (.lett (.mul (.var 38) (.nat 3))
  (.and (.pos (.add (.add (.var 22) (.div (.mul (.nat 3) (.sub (.mul (.sub (.sub (.add (.add (.mul (.var 20) (.var 15)) (.mul (.var 14) (.var 13))) (.mul (.var 12) (.sub (.neg (.var 27)) (.var 11)))) (.mul (.add (.add (.var 14) (.var 46)) (.var 31)) (.var 10))) (.mul (.var 9) (.sub (.var 34) (.var 15)))) (.var 7)) (.mul (.var 6) (.var 5)))) (.var 4))) (.div (.var 1) (.var 0))))
  (.pos (.neg (.add (.mul (.var 0) (.sub (.add (.sub (.mul (.neg (.add .one (.var 49))) (.var 35)) (.var 46)) (.mul (.var 7) (.var 22))) (.mul (.var 5) (.div (.mul (.nat 3) (.var 6)) (.var 7))))) (.mul (.var 2) (.var 1))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GHaz0`. -/
def boxHaz0 : List Ball :=
  [⟨47979813735852323348335819647879317816, 0, 10106386297551872364862225840723515882, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `j3lo` (`N6.J3Ineq`), sub-goal `j3` (17 shared lets; variables rho, t, eS1, eA0, eA1, eA2). -/
def GJ3lo0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div .one (.nat 8)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 2)) (.nat 1707)) .one)
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 0) (.var 1) (.var 0)) (.mul (.div (.nat 9) (.nat 100000)) (.var 6)))
  (.lett (.pow (.var 0) 2)
  (.lett (.sub .one (.var 1))
  (.lett (.mul (.var 5) (.var 2))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 1) (.var 5) (.var 4)) (.mul (.div (.nat 9) (.nat 100000)) (.var 11)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 1) (.var 5))
  (.lett (.sub .one (.var 9))
  (.lett (.mul (.var 10) (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 7)) (.mul (.add (.var 12) (.var 0)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 2) (.var 11) (.var 10)) (.mul (.div (.nat 9) (.nat 100000)) (.var 18)))
  (.lett (.div (.var 1) (.var 4))
  (.lett (.add (.var 14) (.var 0))
  (.lett (.add (.mul (.var 15) (.var 10)) (.var 1))
  (.pos (.sub (.div (.sub (.sub (.sub (.div (.var 12) (.nat 2)) (.mul (.var 17) (.var 11))) (.mul (.var 10) (.var 8))) (.mul (.var 7) (.add (.hz (RevealingRR.Tube.Data_thresholds.rowsSn 1) (.add (.mul (.var 16) (.div (.mul (.nat 2) (.add .one (.var 17))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 17))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))) (.mul (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.div .one (.add .one (.var 17))) 1)) (.var 19))))) (.sub (.mul (.var 6) (.div (.var 4) (.mul (.var 6) (.sub (.var 3) (.var 5))))) (.var 7))) (.mul (.nat 3) (.sub (.add (.div (.pow (.var 1) 2) (.nat 2)) (.mul (.var 0) (.sub (.var 8) (.var 3)))) (.mul (.add (.add (.var 17) (.var 0)) (.var 10)) (.sub (.var 11) (.var 1))))))))))))))))))))))))

/-- The initial box of `GJ3lo0`. -/
def boxJ3lo0 : List Ball :=
  [⟨43242597070645830024834983148704201786, 0, 5369169632345379041361389341548399852, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dposhiB` (`N6.DPosIneq`), sub-goal `dpos` (1 shared lets; variables rho, t). -/
def GDposhiB0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.mul (.div (.nat 4) (.nat 5)) (.sub (.var 0) (.div (.nat 31) (.nat 200)))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.Tube.Data_exclusive.rowsS 0) (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 1))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))) (.hz (RevealingRR.F234.Data_F234.rowsT5 0) (.add (.mul (.var 0) (.div (.nat 40) (.nat 19))) (.neg .one)) (.sub (.div (.mul (.nat 20000) (.var 1)) (.nat 1707)) .one))) (.add (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 1))) 5)) (.div (.nat 9) (.nat 100000))))))

/-- The initial box of `GDposhiB0`. -/
def boxDposhiB0 : List Ball :=
  [⟨55414983453074828775010554820263453236, 0, 2671216580329366938187490668339380461, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `j3hiA` (`N6.J3Ineq`), sub-goal `j3` (17 shared lets; variables rho, t, eS1, eA0, eA1, eA2). -/
def GJ3hiA0 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.div .one (.nat 8)) .zero)))
  (.lett (.add (.mul (.var 0) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 2)) (.nat 1707)) .one)
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 0) (.var 1) (.var 0)) (.mul (.div (.nat 9) (.nat 100000)) (.var 6)))
  (.lett (.pow (.var 0) 2)
  (.lett (.sub .one (.var 1))
  (.lett (.mul (.var 5) (.var 2))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 1) (.var 5) (.var 4)) (.mul (.div (.nat 9) (.nat 100000)) (.var 11)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 1) (.var 5))
  (.lett (.sub .one (.var 9))
  (.lett (.mul (.var 10) (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 7)) (.mul (.add (.var 12) (.var 0)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 2) (.var 11) (.var 10)) (.mul (.div (.nat 9) (.nat 100000)) (.var 18)))
  (.lett (.div (.var 1) (.var 4))
  (.lett (.add (.var 14) (.var 0))
  (.lett (.add (.mul (.var 15) (.var 10)) (.var 1))
  (.pos (.sub (.div (.sub (.sub (.sub (.div (.var 12) (.nat 2)) (.mul (.var 17) (.var 11))) (.mul (.var 10) (.var 8))) (.mul (.var 7) (.add (.hz (RevealingRR.Tube.Data_exclusive.rowsS 1) (.add (.mul (.var 16) (.div (.mul (.nat 2) (.add .one (.var 17))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 17))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))) (.mul (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 17))) 5)) (.var 19))))) (.sub (.mul (.var 6) (.div (.var 4) (.mul (.var 6) (.sub (.var 3) (.var 5))))) (.var 7))) (.mul (.nat 3) (.sub (.add (.div (.pow (.var 1) 2) (.nat 2)) (.mul (.var 0) (.sub (.var 8) (.var 3)))) (.mul (.add (.add (.var 17) (.var 0)) (.var 10)) (.sub (.var 11) (.var 1))))))))))))))))))))))))

/-- The initial box of `GJ3hiA0`. -/
def boxJ3hiA0 : List Ball :=
  [⟨50677766787868335451509718321088337207, 0, 2066000084877126385313345830835735571, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `j3hiB` (`N6.J3Ineq`), sub-goal `j3` (18 shared lets; variables rho, t, eS1, eA0, eA1, eA2). -/
def GJ3hiB0 : Goal :=
  (.lett (.mul (.div (.nat 4) (.nat 5)) (.sub (.var 0) (.div (.nat 31) (.nat 200))))
  (.lett (.add (.var 0) (.mul (.var 2) (.sub (.div .one (.nat 8)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 3)) (.nat 1707)) .one)
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 0) (.var 1) (.var 0)) (.mul (.div (.nat 9) (.nat 100000)) (.var 7)))
  (.lett (.pow (.var 0) 2)
  (.lett (.sub .one (.var 1))
  (.lett (.mul (.var 5) (.var 2))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 1) (.var 5) (.var 4)) (.mul (.div (.nat 9) (.nat 100000)) (.var 12)))
  (.lett (.sub .one (.var 0))
  (.lett (.sub (.var 1) (.var 5))
  (.lett (.sub .one (.var 9))
  (.lett (.mul (.var 10) (.var 3))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 7)) (.mul (.add (.var 13) (.var 0)) (.var 6)))
  (.lett (.add (.hz (RevealingRR.F234.Data_F234.rowsT5 2) (.var 11) (.var 10)) (.mul (.div (.nat 9) (.nat 100000)) (.var 19)))
  (.lett (.div (.var 1) (.var 4))
  (.lett (.add (.var 14) (.var 0))
  (.lett (.add (.mul (.var 15) (.var 10)) (.var 1))
  (.pos (.sub (.div (.sub (.sub (.sub (.div (.var 12) (.nat 2)) (.mul (.var 18) (.var 11))) (.mul (.var 10) (.var 8))) (.mul (.var 7) (.add (.hz (RevealingRR.Tube.Data_exclusive.rowsS 1) (.add (.mul (.var 16) (.div (.mul (.nat 2) (.add .one (.var 18))) (.div (.nat 3) (.nat 5)))) (.neg .one)) (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 18))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))) (.mul (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 18))) 5)) (.var 20))))) (.sub (.mul (.var 6) (.div (.var 4) (.mul (.var 6) (.sub (.var 3) (.var 5))))) (.var 7))) (.mul (.nat 3) (.sub (.add (.div (.pow (.var 1) 2) (.nat 2)) (.mul (.var 0) (.sub (.var 8) (.var 3)))) (.mul (.add (.add (.var 18) (.var 0)) (.var 10)) (.sub (.var 11) (.var 1)))))))))))))))))))))))))

/-- The initial box of `GJ3hiB0`. -/
def boxJ3hiB0 : List Ball :=
  [⟨55414983453074828775010554820263453236, 0, 2671216580329366938187490668339380461, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.N6Fields
