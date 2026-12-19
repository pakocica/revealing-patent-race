import RevealingRR.CertCheckAA
import RevealingRR.CertCheckFam
import RevealingRR.N7bTubeDataRhoX

/-!
# rho_x certificate in Lean: the goals and boxes of the bounded pointwise fields

For each bounded pointwise field of `N7bT.Data_rhox.Certificate` the `Goal`s and boxes
(fixed-point scale `P = 128`) built by `families.field` from the Lean definitions (`Goal.holds` is
the hypothesis of the field's `Fam.<family>_of` theorem by `rfl`). Generated file; do not edit.
-/

namespace RevealingRR.CertInLean.Rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_rhox
open RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false


/-- `dPosLowX00` (`RhoX.D_pos_low`), sub-goal `dposlow` (1 shared lets; variables rho, t). -/
def GDPosLowX000 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 361466349) (.nat 1000000000)) (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDPosLowX000`. -/
def boxDPosLowX000 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `dUPosX00` (`RhoX.D_u_pos`), sub-goal `dupos` (1 shared lets; variables rho). -/
def GDUPosX000 : Goal :=
  (.lett (.add (.div (.nat 371466349) (.nat 1000000000)) (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDUPosX000`. -/
def boxDUPosX000 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `dDX00` (`RhoX.dD`), sub-goal `dD1` (8 shared lets; variables rho, t, eS2, eA0, eA1, eA2). -/
def GDDX000 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 361466349) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 95370753) (.nat 250000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.mul (.var 2) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 9))))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 10)))
  (.and (.pos (.neg (.var 1)))
  (.pos (.neg (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.add (.mul (.var 5) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 10))) (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 8) (.var 2)) (.sub .one (.var 0)))) (.mul (.sub .one (.var 5)) (.var 1)))))))))))))))

/-- The initial box of `GDDX000`. -/
def boxDDX000 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dDX00` (`RhoX.dD`), sub-goal `dD2` (17 shared lets; variables rho, t, eS0, eS2, eS3, eA0, eA1, eA2). -/
def GDDX001 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 371466349) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 95370753) (.nat 250000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.var 1) (.var 0)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 8)))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 15)))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 12) (.var 1)) (.sub .one (.var 3)))) (.mul (.var 0) (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 5) (.var 4)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 19))) (.var 1))))
  (.lett (.sub (.var 7) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.var 10) (.var 9)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 16)))
  (.lett (.sub (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 3) (.var 11) (.var 10)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 19))) (.var 0)) (.mul (.var 12) (.var 9)))
  (.lett (.div (.sub (.mul (.var 4) (.var 10)) (.sub (.var 6) (.var 1))) (.sub (.mul (.var 4) (.var 3)) (.sub (.var 6) (.var 7))))
  (.and (.pos (.sub (.var 3) (.div (.neg (.nat 225107)) (.nat 80000000))))
  (.and (.pos (.sub (.div (.neg (.nat 3305317)) (.nat 1250000000)) (.var 3)))
  (.and (.pos (.sub (.var 1) (.div (.neg (.nat 42929719)) (.nat 50000000))))
  (.and (.pos (.sub (.div (.neg (.nat 85603741)) (.nat 100000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 25900177) (.nat 200000000))))
  (.pos (.sub (.div (.nat 142659163) (.nat 1000000000)) (.var 0)))))))))))))))))))))))))

/-- The initial box of `GDDX001`. -/
def boxDDX001 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `coeffsX00` (`RhoX.coeffs`), sub-goal `coeffs` (51 shared lets; variables rho, t, t2, e0, e1, e2). -/
def GCoeffsX000 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 366466349) (.nat 1000000000)) (.var 0))
  (.lett (.add (.div (.nat 95370753) (.nat 250000000)) (.var 1))
  (.lett (.add (.var 1) (.mul (.var 4) (.sub (.var 0) (.var 1))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.mul (.var 4) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 6) (.var 5)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 14)))
  (.lett (.sub (.var 4) (.var 0))
  (.lett (.sub .one (.var 9))
  (.lett (.pow (.var 2) 2)
  (.lett (.add (.var 15) (.var 6))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.var 1) (.var 0)))
  (.lett (.mul (.var 4) (.var 8))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.sub (.mul (.var 6) (.var 0)) (.var 7))
  (.lett (.div (.var 8) (.var 0))
  (.lett (.div (.var 4) (.var 9))
  (.lett (.add (.var 19) (.var 0))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 17) 2))
  (.lett (.add (.var 26) (.var 14))
  (.lett (.sub .one (.var 19))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 9))
  (.lett (.add (.var 21) (.mul (.var 25) (.var 0)))
  (.lett (.mul (.var 0) (.var 13))
  (.lett (.mul (.var 15) (.var 11))
  (.lett (.sub (.var 3) (.var 12))
  (.lett (.pow (.var 20) 2)
  (.lett (.div (.sub (.mul (.add (.sub (.var 9) (.var 3)) (.var 2)) (.var 21)) (.mul (.var 16) (.var 1))) (.var 0))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 32) (.var 16))
  (.lett (.add (.sub (.var 20) (.var 0)) (.var 2))
  (.lett (.sub (.var 10) (.var 31))
  (.lett (.add (.mul (.var 35) (.var 22)) (.var 16))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 33) 2)) (.var 14)) (.mul (.var 13) (.var 33))) (.var 21))
  (.lett (.mul (.var 37) (.var 29))
  (.lett (.neg (.var 22))
  (.lett (.sub (.sub (.add (.add (.mul (.var 19) (.var 7)) (.mul (.var 5) (.var 4))) (.mul (.var 3) (.sub (.neg (.var 14)) (.var 2)))) (.mul (.add (.add (.var 5) (.var 31)) (.var 6)) (.sub (.var 26) (.var 19)))) (.mul (.add (.add (.var 43) (.var 3)) (.var 1)) (.sub (.var 0) (.var 7))))
  (.lett (.sub (.sub (.div (.var 29) (.nat 2)) (.mul (.var 44) (.var 27))) (.mul (.var 2) (.var 16)))
  (.lett (.div (.sub (.mul (.sub (.add (.var 20) (.mul (.var 45) (.var 25))) (.sub (.add (.mul (.var 33) (.var 17)) (.mul (.var 8) (.var 17))) (.mul (.var 3) (.var 16)))) (.var 32)) (.mul (.var 0) (.var 12))) (.var 11))
  (.lett (.sub (.sub (.var 0) (.var 34)) (.var 9))
  (.lett (.div (.var 2) (.var 34))
  (.lett (.add .zero (.mul (.var 50) (.sub (.mul (.mul (.sub (.var 45) (.add (.div (.nat 371466349) (.nat 1000000000)) (.var 47))) (.neg (.div (.neg (.nat 225107)) (.nat 80000000)))) (.nat 150)) .zero)))
  (.lett (.div (.var 0) (.var 27))
  (.lett (.add (.add (.sub (.add (.mul (.nat 2) (.var 2)) (.var 50)) (.div (.var 0) (.nat 2))) (.mul (.add .one (.var 28)) (.sub (.sub (.var 11) (.sub (.var 33) (.var 2))) (.var 0)))) (.mul (.var 36) (.sub (.mul (.div (.div (.sub (.mul (.var 17) (.var 29)) (.mul (.var 37) (.sub (.add (.var 7) (.mul (.var 36) (.div (.sub (.mul (.sub (.add (.var 25) (.var 18)) (.var 19)) (.var 31)) (.mul (.var 32) (.add (.var 39) (.mul (.var 36) (.sub (.var 9) (.var 20)))))) (.pow (.var 31) 2)))) (.var 17)))) (.pow (.var 29) 2)) (.var 28)) (.var 1)) (.mul (.var 28) (.sub (.var 7) (.var 4))))))
  (.and (.pos (.var 40))
  (.and (.pos (.var 38))
  (.and (.pos (.var 30))
  (.and (.pos (.sub (.var 29) (.div (.nat 16535440091) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.nat 16971551309) (.nat 1000000000)) (.var 29)))
  (.and (.pos (.sub (.var 7) (.div (.nat 68294131) (.nat 250000000))))
  (.and (.pos (.sub (.div (.nat 4310009) (.nat 15625000)) (.var 7)))
  (.and (.pos (.sub (.var 4) (.div (.neg (.nat 708453639)) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.neg (.nat 703290207)) (.nat 1000000000)) (.var 4)))
  (.and (.pos (.sub (.var 0) (.div (.nat 746727241) (.nat 200000000))))
  (.pos (.sub (.div (.nat 237687257) (.nat 62500000)) (.var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GCoeffsX000`. -/
def boxCoeffsX000 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `phigamX00` (`RhoX.phigam`), sub-goal `phigam` (23 shared lets; variables rho, t, ta, e1, e2). -/
def GPhigamX000 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2060773)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 381466349) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 95370753) (.nat 250000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 3) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one))
  (.lett (.sub (.var 0) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 4) (.var 3))
  (.lett (.sub (.var 0) (.div (.nat 3) (.nat 200000000)))
  (.lett (.div (.sub (.add (.var 2) (.var 0)) (.abs (.sub (.var 2) (.var 0)))) (.nat 2))
  (.lett (.add (.var 4) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.add (.var 3) (.div (.nat 3) (.nat 200000000)))
  (.lett (.add (.var 2) (.mul (.var 15) (.sub (.div (.add (.add (.var 1) (.var 0)) (.abs (.sub (.var 1) (.var 0)))) (.nat 2)) (.var 2))))
  (.lett (.sub (.var 8) (.var 0))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 17) (.var 1)) (.var 0)))
  (.lett (.div (.var 0) (.var 3))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.div (.add (.mul (.add (.add (.var 6) (.var 20)) (.var 4)) (.var 5)) (.var 2)) (.pow (.var 5) 2))
  (.lett (.add (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.sub (.var 0) (.var 18)) (.sub (.sub .one (.var 15)) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 17) (.var 16)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 25)))))) (.mul (.var 0) (.sub (.var 4) (.var 1)))) (.mul (.add (.add (.var 21) (.add (.mul (.var 18) (.var 4)) (.var 2))) (.mul (.var 18) (.var 7))) (.add .one (.var 0))))
  (.lett (.add (.neg (.var 19)) (.var 1))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.var 1) (.div (.nat 103804195451) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.nat 54211978507) (.nat 500000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 28728688257) (.nat 500000000))))
  (.pos (.sub (.div (.nat 7405866617) (.nat 125000000)) (.var 0))))))))))))))))))))))))))))))

/-- The initial box of `GPhigamX000`. -/
def boxPhigamX000 : List Ball :=
  [⟨479798137358523233483358196478793178153, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dPosLowX01` (`RhoX.D_pos_low`), sub-goal `dposlow` (1 shared lets; variables rho, t). -/
def GDPosLowX010 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 359096941) (.nat 1000000000)) (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDPosLowX010`. -/
def boxDPosLowX010 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `dUPosX01` (`RhoX.D_u_pos`), sub-goal `dupos` (1 shared lets; variables rho). -/
def GDUPosX010 : Goal :=
  (.lett (.add (.div (.nat 369096941) (.nat 1000000000)) (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDUPosX010`. -/
def boxDUPosX010 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `dDX01` (`RhoX.dD`), sub-goal `dD1` (8 shared lets; variables rho, t, eS2, eA0, eA1, eA2). -/
def GDDX010 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 359096941) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 11847291) (.nat 31250000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.mul (.var 2) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 9))))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 10)))
  (.and (.pos (.neg (.var 1)))
  (.pos (.neg (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.add (.mul (.var 5) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 10))) (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 8) (.var 2)) (.sub .one (.var 0)))) (.mul (.sub .one (.var 5)) (.var 1)))))))))))))))

/-- The initial box of `GDDX010`. -/
def boxDDX010 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dDX01` (`RhoX.dD`), sub-goal `dD2` (17 shared lets; variables rho, t, eS0, eS2, eS3, eA0, eA1, eA2). -/
def GDDX011 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 369096941) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 11847291) (.nat 31250000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.var 1) (.var 0)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 8)))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 15)))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 12) (.var 1)) (.sub .one (.var 3)))) (.mul (.var 0) (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 5) (.var 4)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 19))) (.var 1))))
  (.lett (.sub (.var 7) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.var 10) (.var 9)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 16)))
  (.lett (.sub (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 3) (.var 11) (.var 10)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 19))) (.var 0)) (.mul (.var 12) (.var 9)))
  (.lett (.div (.sub (.mul (.var 4) (.var 10)) (.sub (.var 6) (.var 1))) (.sub (.mul (.var 4) (.var 3)) (.sub (.var 6) (.var 7))))
  (.and (.pos (.sub (.var 3) (.div (.neg (.nat 1373771)) (.nat 500000000))))
  (.and (.pos (.sub (.div (.neg (.nat 25816643)) (.nat 10000000000)) (.var 3)))
  (.and (.pos (.sub (.var 1) (.div (.neg (.nat 429686669)) (.nat 500000000))))
  (.and (.pos (.sub (.div (.neg (.nat 171368899)) (.nat 200000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 127430957) (.nat 1000000000))))
  (.pos (.sub (.div (.nat 35139759) (.nat 250000000)) (.var 0)))))))))))))))))))))))))

/-- The initial box of `GDDX011`. -/
def boxDDX011 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `coeffsX01` (`RhoX.coeffs`), sub-goal `coeffs` (51 shared lets; variables rho, t, t2, e0, e1, e2). -/
def GCoeffsX010 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 364096941) (.nat 1000000000)) (.var 0))
  (.lett (.add (.div (.nat 11847291) (.nat 31250000)) (.var 1))
  (.lett (.add (.var 1) (.mul (.var 4) (.sub (.var 0) (.var 1))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.mul (.var 4) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 6) (.var 5)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 14)))
  (.lett (.sub (.var 4) (.var 0))
  (.lett (.sub .one (.var 9))
  (.lett (.pow (.var 2) 2)
  (.lett (.add (.var 15) (.var 6))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.var 1) (.var 0)))
  (.lett (.mul (.var 4) (.var 8))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.sub (.mul (.var 6) (.var 0)) (.var 7))
  (.lett (.div (.var 8) (.var 0))
  (.lett (.div (.var 4) (.var 9))
  (.lett (.add (.var 19) (.var 0))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 17) 2))
  (.lett (.add (.var 26) (.var 14))
  (.lett (.sub .one (.var 19))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 9))
  (.lett (.add (.var 21) (.mul (.var 25) (.var 0)))
  (.lett (.mul (.var 0) (.var 13))
  (.lett (.mul (.var 15) (.var 11))
  (.lett (.sub (.var 3) (.var 12))
  (.lett (.pow (.var 20) 2)
  (.lett (.div (.sub (.mul (.add (.sub (.var 9) (.var 3)) (.var 2)) (.var 21)) (.mul (.var 16) (.var 1))) (.var 0))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 32) (.var 16))
  (.lett (.add (.sub (.var 20) (.var 0)) (.var 2))
  (.lett (.sub (.var 10) (.var 31))
  (.lett (.add (.mul (.var 35) (.var 22)) (.var 16))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 33) 2)) (.var 14)) (.mul (.var 13) (.var 33))) (.var 21))
  (.lett (.mul (.var 37) (.var 29))
  (.lett (.neg (.var 22))
  (.lett (.sub (.sub (.add (.add (.mul (.var 19) (.var 7)) (.mul (.var 5) (.var 4))) (.mul (.var 3) (.sub (.neg (.var 14)) (.var 2)))) (.mul (.add (.add (.var 5) (.var 31)) (.var 6)) (.sub (.var 26) (.var 19)))) (.mul (.add (.add (.var 43) (.var 3)) (.var 1)) (.sub (.var 0) (.var 7))))
  (.lett (.sub (.sub (.div (.var 29) (.nat 2)) (.mul (.var 44) (.var 27))) (.mul (.var 2) (.var 16)))
  (.lett (.div (.sub (.mul (.sub (.add (.var 20) (.mul (.var 45) (.var 25))) (.sub (.add (.mul (.var 33) (.var 17)) (.mul (.var 8) (.var 17))) (.mul (.var 3) (.var 16)))) (.var 32)) (.mul (.var 0) (.var 12))) (.var 11))
  (.lett (.sub (.sub (.var 0) (.var 34)) (.var 9))
  (.lett (.div (.var 2) (.var 34))
  (.lett (.add .zero (.mul (.var 50) (.sub (.mul (.mul (.sub (.var 45) (.add (.div (.nat 369096941) (.nat 1000000000)) (.var 47))) (.neg (.div (.neg (.nat 1373771)) (.nat 500000000)))) (.nat 150)) .zero)))
  (.lett (.div (.var 0) (.var 27))
  (.lett (.add (.add (.sub (.add (.mul (.nat 2) (.var 2)) (.var 50)) (.div (.var 0) (.nat 2))) (.mul (.add .one (.var 28)) (.sub (.sub (.var 11) (.sub (.var 33) (.var 2))) (.var 0)))) (.mul (.var 36) (.sub (.mul (.div (.div (.sub (.mul (.var 17) (.var 29)) (.mul (.var 37) (.sub (.add (.var 7) (.mul (.var 36) (.div (.sub (.mul (.sub (.add (.var 25) (.var 18)) (.var 19)) (.var 31)) (.mul (.var 32) (.add (.var 39) (.mul (.var 36) (.sub (.var 9) (.var 20)))))) (.pow (.var 31) 2)))) (.var 17)))) (.pow (.var 29) 2)) (.var 28)) (.var 1)) (.mul (.var 28) (.sub (.var 7) (.var 4))))))
  (.and (.pos (.var 40))
  (.and (.pos (.var 38))
  (.and (.pos (.var 30))
  (.and (.pos (.sub (.var 29) (.div (.nat 8394404123) (.nat 500000000))))
  (.and (.pos (.sub (.div (.nat 3445532501) (.nat 200000000)) (.var 29)))
  (.and (.pos (.sub (.var 7) (.div (.nat 13711229) (.nat 50000000))))
  (.and (.pos (.sub (.div (.nat 13844629) (.nat 50000000)) (.var 7)))
  (.and (.pos (.sub (.var 4) (.div (.neg (.nat 71002747)) (.nat 100000000))))
  (.and (.pos (.sub (.div (.neg (.nat 704906187)) (.nat 1000000000)) (.var 4)))
  (.and (.pos (.sub (.var 0) (.div (.nat 3770229963) (.nat 1000000000))))
  (.pos (.sub (.div (.nat 1919776143) (.nat 500000000)) (.var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GCoeffsX010`. -/
def boxCoeffsX010 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `phigamX01` (`RhoX.phigam`), sub-goal `phigam` (23 shared lets; variables rho, t, ta, e1, e2). -/
def GPhigamX010 : Goal :=
  (.lett (.mul (.div (.neg (.nat 2027399)) (.nat 20000000)) (.var 0))
  (.lett (.add (.div (.nat 379096941) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 11847291) (.nat 31250000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 3) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one))
  (.lett (.sub (.var 0) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 4) (.var 3))
  (.lett (.sub (.var 0) (.div (.nat 3) (.nat 200000000)))
  (.lett (.div (.sub (.add (.var 2) (.var 0)) (.abs (.sub (.var 2) (.var 0)))) (.nat 2))
  (.lett (.add (.var 4) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.add (.var 3) (.div (.nat 3) (.nat 200000000)))
  (.lett (.add (.var 2) (.mul (.var 15) (.sub (.div (.add (.add (.var 1) (.var 0)) (.abs (.sub (.var 1) (.var 0)))) (.nat 2)) (.var 2))))
  (.lett (.sub (.var 8) (.var 0))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 17) (.var 1)) (.var 0)))
  (.lett (.div (.var 0) (.var 3))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.div (.add (.mul (.add (.add (.var 6) (.var 20)) (.var 4)) (.var 5)) (.var 2)) (.pow (.var 5) 2))
  (.lett (.add (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.sub (.var 0) (.var 18)) (.sub (.sub .one (.var 15)) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 17) (.var 16)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 25)))))) (.mul (.var 0) (.sub (.var 4) (.var 1)))) (.mul (.add (.add (.var 21) (.add (.mul (.var 18) (.var 4)) (.var 2))) (.mul (.var 18) (.var 7))) (.add .one (.var 0))))
  (.lett (.add (.neg (.var 19)) (.var 1))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.var 1) (.div (.nat 53468004067) (.nat 500000000))))
  (.and (.pos (.sub (.div (.nat 55701100349) (.nat 500000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 58611867989) (.nat 1000000000))))
  (.pos (.sub (.div (.nat 15093552221) (.nat 250000000)) (.var 0))))))))))))))))))))))))))))))

/-- The initial box of `GPhigamX010`. -/
def boxPhigamX010 : List Ball :=
  [⟨486603784696942002752625688627428542383, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dPosLowX02` (`RhoX.D_pos_low`), sub-goal `dposlow` (1 shared lets; variables rho, t). -/
def GDPosLowX020 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 361749523) (.nat 1000000000)) (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDPosLowX020`. -/
def boxDPosLowX020 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `dUPosX02` (`RhoX.D_u_pos`), sub-goal `dupos` (1 shared lets; variables rho). -/
def GDUPosX020 : Goal :=
  (.lett (.add (.div (.nat 371749523) (.nat 1000000000)) (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDUPosX020`. -/
def boxDUPosX020 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `dDX02` (`RhoX.dD`), sub-goal `dD1` (8 shared lets; variables rho, t, eS2, eA0, eA1, eA2). -/
def GDDX020 : Goal :=
  (.lett (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0))
  (.lett (.add (.div (.nat 361749523) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 37676561) (.nat 100000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.mul (.var 2) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 9))))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 10)))
  (.and (.pos (.neg (.var 1)))
  (.pos (.neg (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.add (.mul (.var 5) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 10))) (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 8) (.var 2)) (.sub .one (.var 0)))) (.mul (.sub .one (.var 5)) (.var 1)))))))))))))))

/-- The initial box of `GDDX020`. -/
def boxDDX020 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dDX02` (`RhoX.dD`), sub-goal `dD2` (17 shared lets; variables rho, t, eS0, eS2, eS3, eA0, eA1, eA2). -/
def GDDX021 : Goal :=
  (.lett (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0))
  (.lett (.add (.div (.nat 371749523) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 37676561) (.nat 100000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.var 1) (.var 0)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 8)))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 15)))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 12) (.var 1)) (.sub .one (.var 3)))) (.mul (.var 0) (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 5) (.var 4)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 19))) (.var 1))))
  (.lett (.sub (.var 7) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.var 10) (.var 9)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 16)))
  (.lett (.sub (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 3) (.var 11) (.var 10)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 19))) (.var 0)) (.mul (.var 12) (.var 9)))
  (.lett (.div (.sub (.mul (.var 4) (.var 10)) (.sub (.var 6) (.var 1))) (.sub (.mul (.var 4) (.var 3)) (.sub (.var 6) (.var 7))))
  (.and (.pos (.sub (.var 3) (.div (.neg (.nat 1658833)) (.nat 625000000))))
  (.and (.pos (.sub (.div (.neg (.nat 3153037)) (.nat 1250000000)) (.var 3)))
  (.and (.pos (.sub (.var 1) (.div (.neg (.nat 172022119)) (.nat 200000000))))
  (.and (.pos (.sub (.div (.neg (.nat 214556597)) (.nat 250000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 32378583) (.nat 250000000))))
  (.pos (.sub (.div (.nat 138269091) (.nat 1000000000)) (.var 0)))))))))))))))))))))))))

/-- The initial box of `GDDX021`. -/
def boxDDX021 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `coeffsX02` (`RhoX.coeffs`), sub-goal `coeffs` (51 shared lets; variables rho, t, t2, e0, e1, e2). -/
def GCoeffsX020 : Goal :=
  (.lett (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0))
  (.lett (.add (.div (.nat 369249523) (.nat 1000000000)) (.var 0))
  (.lett (.add (.div (.nat 37676561) (.nat 100000000)) (.var 1))
  (.lett (.add (.var 1) (.mul (.var 4) (.sub (.var 0) (.var 1))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.mul (.var 4) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 6) (.var 5)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 14)))
  (.lett (.sub (.var 4) (.var 0))
  (.lett (.sub .one (.var 9))
  (.lett (.pow (.var 2) 2)
  (.lett (.add (.var 15) (.var 6))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.var 1) (.var 0)))
  (.lett (.mul (.var 4) (.var 8))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.sub (.mul (.var 6) (.var 0)) (.var 7))
  (.lett (.div (.var 8) (.var 0))
  (.lett (.div (.var 4) (.var 9))
  (.lett (.add (.var 19) (.var 0))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 17) 2))
  (.lett (.add (.var 26) (.var 14))
  (.lett (.sub .one (.var 19))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 9))
  (.lett (.add (.var 21) (.mul (.var 25) (.var 0)))
  (.lett (.mul (.var 0) (.var 13))
  (.lett (.mul (.var 15) (.var 11))
  (.lett (.sub (.var 3) (.var 12))
  (.lett (.pow (.var 20) 2)
  (.lett (.div (.sub (.mul (.add (.sub (.var 9) (.var 3)) (.var 2)) (.var 21)) (.mul (.var 16) (.var 1))) (.var 0))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 32) (.var 16))
  (.lett (.add (.sub (.var 20) (.var 0)) (.var 2))
  (.lett (.sub (.var 10) (.var 31))
  (.lett (.add (.mul (.var 35) (.var 22)) (.var 16))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 33) 2)) (.var 14)) (.mul (.var 13) (.var 33))) (.var 21))
  (.lett (.mul (.var 37) (.var 29))
  (.lett (.neg (.var 22))
  (.lett (.sub (.sub (.add (.add (.mul (.var 19) (.var 7)) (.mul (.var 5) (.var 4))) (.mul (.var 3) (.sub (.neg (.var 14)) (.var 2)))) (.mul (.add (.add (.var 5) (.var 31)) (.var 6)) (.sub (.var 26) (.var 19)))) (.mul (.add (.add (.var 43) (.var 3)) (.var 1)) (.sub (.var 0) (.var 7))))
  (.lett (.sub (.sub (.div (.var 29) (.nat 2)) (.mul (.var 44) (.var 27))) (.mul (.var 2) (.var 16)))
  (.lett (.div (.sub (.mul (.sub (.add (.var 20) (.mul (.var 45) (.var 25))) (.sub (.add (.mul (.var 33) (.var 17)) (.mul (.var 8) (.var 17))) (.mul (.var 3) (.var 16)))) (.var 32)) (.mul (.var 0) (.var 12))) (.var 11))
  (.lett (.sub (.sub (.var 0) (.var 34)) (.var 9))
  (.lett (.div (.var 2) (.var 34))
  (.lett (.add .zero (.mul (.var 50) (.sub (.mul (.mul (.sub (.var 45) (.add (.div (.nat 371749523) (.nat 1000000000)) (.var 47))) (.neg (.div (.neg (.nat 1658833)) (.nat 625000000)))) (.nat 150)) .zero)))
  (.lett (.div (.var 0) (.var 27))
  (.lett (.add (.add (.sub (.add (.mul (.nat 2) (.var 2)) (.var 50)) (.div (.var 0) (.nat 2))) (.mul (.add .one (.var 28)) (.sub (.sub (.var 11) (.sub (.var 33) (.var 2))) (.var 0)))) (.mul (.var 36) (.sub (.mul (.div (.div (.sub (.mul (.var 17) (.var 29)) (.mul (.var 37) (.sub (.add (.var 7) (.mul (.var 36) (.div (.sub (.mul (.sub (.add (.var 25) (.var 18)) (.var 19)) (.var 31)) (.mul (.var 32) (.add (.var 39) (.mul (.var 36) (.sub (.var 9) (.var 20)))))) (.pow (.var 31) 2)))) (.var 17)))) (.pow (.var 29) 2)) (.var 28)) (.var 1)) (.mul (.var 28) (.sub (.var 7) (.var 4))))))
  (.and (.pos (.var 40))
  (.and (.pos (.var 38))
  (.and (.pos (.var 30))
  (.and (.pos (.sub (.var 29) (.div (.nat 4261172773) (.nat 250000000))))
  (.and (.pos (.sub (.div (.nat 17466367997) (.nat 1000000000)) (.var 29)))
  (.and (.pos (.sub (.var 7) (.div (.nat 275377479) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.nat 13896457) (.nat 50000000)) (.var 7)))
  (.and (.pos (.sub (.var 4) (.div (.neg (.nat 355764743)) (.nat 500000000))))
  (.and (.pos (.sub (.div (.neg (.nat 141507801)) (.nat 200000000)) (.var 4)))
  (.and (.pos (.sub (.var 0) (.div (.nat 952390151) (.nat 250000000))))
  (.pos (.sub (.div (.nat 242177629) (.nat 62500000)) (.var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GCoeffsX020`. -/
def boxCoeffsX020 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `phigamX02` (`RhoX.phigam`), sub-goal `phigam` (23 shared lets; variables rho, t, ta, e1, e2). -/
def GPhigamX020 : Goal :=
  (.lett (.mul (.div (.neg (.nat 997397)) (.nat 10000000)) (.var 0))
  (.lett (.add (.div (.nat 376749523) (.nat 1000000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 37676561) (.nat 100000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 3) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one))
  (.lett (.sub (.var 0) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 4) (.var 3))
  (.lett (.sub (.var 0) (.div (.nat 3) (.nat 200000000)))
  (.lett (.div (.sub (.add (.var 2) (.var 0)) (.abs (.sub (.var 2) (.var 0)))) (.nat 2))
  (.lett (.add (.var 4) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.add (.var 3) (.div (.nat 3) (.nat 200000000)))
  (.lett (.add (.var 2) (.mul (.var 15) (.sub (.div (.add (.add (.var 1) (.var 0)) (.abs (.sub (.var 1) (.var 0)))) (.nat 2)) (.var 2))))
  (.lett (.sub (.var 8) (.var 0))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 17) (.var 1)) (.var 0)))
  (.lett (.div (.var 0) (.var 3))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.div (.add (.mul (.add (.add (.var 6) (.var 20)) (.var 4)) (.var 5)) (.var 2)) (.pow (.var 5) 2))
  (.lett (.add (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.sub (.var 0) (.var 18)) (.sub (.sub .one (.var 15)) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 17) (.var 16)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 25)))))) (.mul (.var 0) (.sub (.var 4) (.var 1)))) (.mul (.add (.add (.var 21) (.add (.mul (.var 18) (.var 4)) (.var 2))) (.mul (.var 18) (.var 7))) (.add .one (.var 0))))
  (.lett (.add (.neg (.var 19)) (.var 1))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.var 1) (.div (.nat 110136338541) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.nat 57224968183) (.nat 500000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 29890403851) (.nat 500000000))))
  (.pos (.sub (.div (.nat 12303355291) (.nat 200000000)) (.var 0))))))))))))))))))))))))))))))

/-- The initial box of `GPhigamX020`. -/
def boxPhigamX020 : List Ball :=
  [⟨493409432035360772021893180776063906612, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dPosLowX03` (`RhoX.D_pos_low`), sub-goal `dposlow` (1 shared lets; variables rho, t). -/
def GDPosLowX030 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 179711977) (.nat 500000000)) (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDPosLowX030`. -/
def boxDPosLowX030 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `dUPosX03` (`RhoX.D_u_pos`), sub-goal `dupos` (1 shared lets; variables rho). -/
def GDUPosX030 : Goal :=
  (.lett (.add (.div (.nat 184711977) (.nat 500000000)) (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDUPosX030`. -/
def boxDUPosX030 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `dDX03` (`RhoX.dD`), sub-goal `dD1` (8 shared lets; variables rho, t, eS2, eA0, eA1, eA2). -/
def GDDX030 : Goal :=
  (.lett (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0))
  (.lett (.add (.div (.nat 179711977) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 74887953) (.nat 200000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.mul (.var 2) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 9))))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 10)))
  (.and (.pos (.neg (.var 1)))
  (.pos (.neg (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.add (.mul (.var 5) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 10))) (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 8) (.var 2)) (.sub .one (.var 0)))) (.mul (.sub .one (.var 5)) (.var 1)))))))))))))))

/-- The initial box of `GDDX030`. -/
def boxDDX030 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dDX03` (`RhoX.dD`), sub-goal `dD2` (17 shared lets; variables rho, t, eS0, eS2, eS3, eA0, eA1, eA2). -/
def GDDX031 : Goal :=
  (.lett (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0))
  (.lett (.add (.div (.nat 184711977) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 74887953) (.nat 200000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.var 1) (.var 0)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 8)))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 15)))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 12) (.var 1)) (.sub .one (.var 3)))) (.mul (.var 0) (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 5) (.var 4)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 19))) (.var 1))))
  (.lett (.sub (.var 7) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.var 10) (.var 9)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 16)))
  (.lett (.sub (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 3) (.var 11) (.var 10)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 19))) (.var 0)) (.mul (.var 12) (.var 9)))
  (.lett (.div (.sub (.mul (.var 4) (.var 10)) (.sub (.var 6) (.var 1))) (.sub (.mul (.var 4) (.var 3)) (.sub (.var 6) (.var 7))))
  (.and (.pos (.sub (.var 3) (.div (.neg (.nat 12961159)) (.nat 5000000000))))
  (.and (.pos (.sub (.div (.neg (.nat 12315849)) (.nat 5000000000)) (.var 3)))
  (.and (.pos (.sub (.var 1) (.div (.neg (.nat 86087289)) (.nat 100000000))))
  (.and (.pos (.sub (.div (.neg (.nat 859006971)) (.nat 1000000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 127534521) (.nat 1000000000))))
  (.pos (.sub (.div (.nat 136253561) (.nat 1000000000)) (.var 0)))))))))))))))))))))))))

/-- The initial box of `GDDX031`. -/
def boxDDX031 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `coeffsX03` (`RhoX.coeffs`), sub-goal `coeffs` (51 shared lets; variables rho, t, t2, e0, e1, e2). -/
def GCoeffsX030 : Goal :=
  (.lett (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0))
  (.lett (.add (.div (.nat 183461977) (.nat 500000000)) (.var 0))
  (.lett (.add (.div (.nat 74887953) (.nat 200000000)) (.var 1))
  (.lett (.add (.var 1) (.mul (.var 4) (.sub (.var 0) (.var 1))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.mul (.var 4) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 6) (.var 5)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 14)))
  (.lett (.sub (.var 4) (.var 0))
  (.lett (.sub .one (.var 9))
  (.lett (.pow (.var 2) 2)
  (.lett (.add (.var 15) (.var 6))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.var 1) (.var 0)))
  (.lett (.mul (.var 4) (.var 8))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.sub (.mul (.var 6) (.var 0)) (.var 7))
  (.lett (.div (.var 8) (.var 0))
  (.lett (.div (.var 4) (.var 9))
  (.lett (.add (.var 19) (.var 0))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 17) 2))
  (.lett (.add (.var 26) (.var 14))
  (.lett (.sub .one (.var 19))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 9))
  (.lett (.add (.var 21) (.mul (.var 25) (.var 0)))
  (.lett (.mul (.var 0) (.var 13))
  (.lett (.mul (.var 15) (.var 11))
  (.lett (.sub (.var 3) (.var 12))
  (.lett (.pow (.var 20) 2)
  (.lett (.div (.sub (.mul (.add (.sub (.var 9) (.var 3)) (.var 2)) (.var 21)) (.mul (.var 16) (.var 1))) (.var 0))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 32) (.var 16))
  (.lett (.add (.sub (.var 20) (.var 0)) (.var 2))
  (.lett (.sub (.var 10) (.var 31))
  (.lett (.add (.mul (.var 35) (.var 22)) (.var 16))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 33) 2)) (.var 14)) (.mul (.var 13) (.var 33))) (.var 21))
  (.lett (.mul (.var 37) (.var 29))
  (.lett (.neg (.var 22))
  (.lett (.sub (.sub (.add (.add (.mul (.var 19) (.var 7)) (.mul (.var 5) (.var 4))) (.mul (.var 3) (.sub (.neg (.var 14)) (.var 2)))) (.mul (.add (.add (.var 5) (.var 31)) (.var 6)) (.sub (.var 26) (.var 19)))) (.mul (.add (.add (.var 43) (.var 3)) (.var 1)) (.sub (.var 0) (.var 7))))
  (.lett (.sub (.sub (.div (.var 29) (.nat 2)) (.mul (.var 44) (.var 27))) (.mul (.var 2) (.var 16)))
  (.lett (.div (.sub (.mul (.sub (.add (.var 20) (.mul (.var 45) (.var 25))) (.sub (.add (.mul (.var 33) (.var 17)) (.mul (.var 8) (.var 17))) (.mul (.var 3) (.var 16)))) (.var 32)) (.mul (.var 0) (.var 12))) (.var 11))
  (.lett (.sub (.sub (.var 0) (.var 34)) (.var 9))
  (.lett (.div (.var 2) (.var 34))
  (.lett (.add .zero (.mul (.var 50) (.sub (.mul (.mul (.sub (.var 45) (.add (.div (.nat 184711977) (.nat 500000000)) (.var 47))) (.neg (.div (.neg (.nat 12961159)) (.nat 5000000000)))) (.nat 150)) .zero)))
  (.lett (.div (.var 0) (.var 27))
  (.lett (.add (.add (.sub (.add (.mul (.nat 2) (.var 2)) (.var 50)) (.div (.var 0) (.nat 2))) (.mul (.add .one (.var 28)) (.sub (.sub (.var 11) (.sub (.var 33) (.var 2))) (.var 0)))) (.mul (.var 36) (.sub (.mul (.div (.div (.sub (.mul (.var 17) (.var 29)) (.mul (.var 37) (.sub (.add (.var 7) (.mul (.var 36) (.div (.sub (.mul (.sub (.add (.var 25) (.var 18)) (.var 19)) (.var 31)) (.mul (.var 32) (.add (.var 39) (.mul (.var 36) (.sub (.var 9) (.var 20)))))) (.pow (.var 31) 2)))) (.var 17)))) (.pow (.var 29) 2)) (.var 28)) (.var 1)) (.mul (.var 28) (.sub (.var 7) (.var 4))))))
  (.and (.pos (.var 40))
  (.and (.pos (.var 38))
  (.and (.pos (.var 30))
  (.and (.pos (.sub (.var 29) (.div (.nat 8650495781) (.nat 500000000))))
  (.and (.pos (.sub (.div (.nat 17725425503) (.nat 1000000000)) (.var 29)))
  (.and (.pos (.sub (.var 7) (.div (.nat 138204429) (.nat 500000000))))
  (.and (.pos (.sub (.div (.nat 139481123) (.nat 500000000)) (.var 7)))
  (.and (.pos (.sub (.var 4) (.div (.neg (.nat 178269457)) (.nat 250000000))))
  (.and (.pos (.sub (.div (.neg (.nat 709111483)) (.nat 1000000000)) (.var 4)))
  (.and (.pos (.sub (.var 0) (.div (.nat 1923100381) (.nat 500000000))))
  (.pos (.sub (.div (.nat 3911503873) (.nat 1000000000)) (.var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GCoeffsX030`. -/
def boxCoeffsX030 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `phigamX03` (`RhoX.phigam`), sub-goal `phigam` (23 shared lets; variables rho, t, ta, e1, e2). -/
def GPhigamX030 : Goal :=
  (.lett (.mul (.div (.neg (.nat 392587)) (.nat 4000000)) (.var 0))
  (.lett (.add (.div (.nat 187211977) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 74887953) (.nat 200000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 3) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one))
  (.lett (.sub (.var 0) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 4) (.var 3))
  (.lett (.sub (.var 0) (.div (.nat 3) (.nat 200000000)))
  (.lett (.div (.sub (.add (.var 2) (.var 0)) (.abs (.sub (.var 2) (.var 0)))) (.nat 2))
  (.lett (.add (.var 4) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.add (.var 3) (.div (.nat 3) (.nat 200000000)))
  (.lett (.add (.var 2) (.mul (.var 15) (.sub (.div (.add (.add (.var 1) (.var 0)) (.abs (.sub (.var 1) (.var 0)))) (.nat 2)) (.var 2))))
  (.lett (.sub (.var 8) (.var 0))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 17) (.var 1)) (.var 0)))
  (.lett (.div (.var 0) (.var 3))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.div (.add (.mul (.add (.add (.var 6) (.var 20)) (.var 4)) (.var 5)) (.var 2)) (.pow (.var 5) 2))
  (.lett (.add (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.sub (.var 0) (.var 18)) (.sub (.sub .one (.var 15)) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 17) (.var 16)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 25)))))) (.mul (.var 0) (.sub (.var 4) (.var 1)))) (.mul (.add (.add (.var 21) (.add (.mul (.var 18) (.var 4)) (.var 2))) (.mul (.var 18) (.var 7))) (.add .one (.var 0))))
  (.lett (.add (.neg (.var 19)) (.var 1))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.var 1) (.div (.nat 56621658653) (.nat 500000000))))
  (.and (.pos (.sub (.div (.nat 117736809833) (.nat 1000000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 30467226293) (.nat 500000000))))
  (.pos (.sub (.div (.nat 62705371303) (.nat 1000000000)) (.var 0))))))))))))))))))))))))))))))

/-- The initial box of `GPhigamX030`. -/
def boxPhigamX030 : List Ball :=
  [⟨500215079373779541291160672924699270841, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dPosLowX04` (`RhoX.D_pos_low`), sub-goal `dposlow` (1 shared lets; variables rho, t). -/
def GDPosLowX040 : Goal :=
  (.lett (.add .zero (.mul (.var 1) (.sub (.add (.div (.nat 178560049) (.nat 500000000)) (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0))) .zero)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDPosLowX040`. -/
def boxDPosLowX040 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩]

/-- `dUPosX04` (`RhoX.D_u_pos`), sub-goal `dupos` (1 shared lets; variables rho). -/
def GDUPosX040 : Goal :=
  (.lett (.add (.div (.nat 183560049) (.nat 500000000)) (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0)))
  (.pos (.sub (.sub (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one))) (.add (.div (.nat 11) (.nat 500000000000)) (.div (.nat 3) (.nat 200000000))))))

/-- The initial box of `GDUPosX040`. -/
def boxDUPosX040 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩]

/-- `dDX04` (`RhoX.dD`), sub-goal `dD1` (8 shared lets; variables rho, t, eS2, eA0, eA1, eA2). -/
def GDDX040 : Goal :=
  (.lett (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 178560049) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 372135641) (.nat 1000000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.mul (.var 2) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 9))))
  (.lett (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11))) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 3) (.var 2)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 10)))
  (.and (.pos (.neg (.var 1)))
  (.pos (.neg (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.add (.mul (.var 5) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 8) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 10))) (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 8) (.var 2)) (.sub .one (.var 0)))) (.mul (.sub .one (.var 5)) (.var 1)))))))))))))))

/-- The initial box of `GDDX040`. -/
def boxDDX040 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `dDX04` (`RhoX.dD`), sub-goal `dD2` (17 shared lets; variables rho, t, eS0, eS2, eS3, eA0, eA1, eA2). -/
def GDDX041 : Goal :=
  (.lett (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 183560049) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 372135641) (.nat 1000000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 2) (.var 1) (.var 0)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 8)))
  (.lett (.add (.mul (.var 3) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 7) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 13)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 15)))
  (.lett (.mul (.var 7) (.var 0))
  (.lett (.sub .one (.var 8))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 12) (.var 1)) (.sub .one (.var 3)))) (.mul (.var 0) (.sub (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 5) (.var 4)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 19))) (.var 1))))
  (.lett (.sub (.var 7) (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.var 10) (.var 9)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 16)))
  (.lett (.sub (.sub (.add (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 3) (.var 11) (.var 10)) (.mul (.div (.nat 11) (.nat 500000000000)) (.var 19))) (.var 0)) (.mul (.var 12) (.var 9)))
  (.lett (.div (.sub (.mul (.var 4) (.var 10)) (.sub (.var 6) (.var 1))) (.sub (.mul (.var 4) (.var 3)) (.sub (.var 6) (.var 7))))
  (.and (.pos (.sub (.var 3) (.div (.neg (.nat 25320257)) (.nat 10000000000))))
  (.and (.pos (.sub (.div (.neg (.nat 24055123)) (.nat 10000000000)) (.var 3)))
  (.and (.pos (.sub (.var 1) (.div (.neg (.nat 861626839)) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.neg (.nat 214944711)) (.nat 250000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 62797657) (.nat 500000000))))
  (.pos (.sub (.div (.nat 13427939) (.nat 100000000)) (.var 0)))))))))))))))))))))))))

/-- The initial box of `GDDX041`. -/
def boxDDX041 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `coeffsX04` (`RhoX.coeffs`), sub-goal `coeffs` (51 shared lets; variables rho, t, t2, e0, e1, e2). -/
def GCoeffsX040 : Goal :=
  (.lett (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 182310049) (.nat 500000000)) (.var 0))
  (.lett (.add (.div (.nat 372135641) (.nat 1000000000)) (.var 1))
  (.lett (.add (.var 1) (.mul (.var 4) (.sub (.var 0) (.var 1))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 11)))
  (.lett (.mul (.var 4) (.var 0))
  (.lett (.sub (.var 2) (.var 0))
  (.lett (.neg (.var 0))
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 6) (.var 5)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 14)))
  (.lett (.sub (.var 4) (.var 0))
  (.lett (.sub .one (.var 9))
  (.lett (.pow (.var 2) 2)
  (.lett (.add (.var 15) (.var 6))
  (.lett (.sub .one (.var 4))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.var 2)) (.mul (.var 1) (.var 0)))
  (.lett (.mul (.var 4) (.var 8))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.sub (.mul (.var 6) (.var 0)) (.var 7))
  (.lett (.div (.var 8) (.var 0))
  (.lett (.div (.var 4) (.var 9))
  (.lett (.add (.var 19) (.var 0))
  (.lett (.mul (.var 12) (.var 4))
  (.lett (.mul (.div .one (.nat 2)) (.pow (.var 17) 2))
  (.lett (.add (.var 26) (.var 14))
  (.lett (.sub .one (.var 19))
  (.lett (.div (.sub (.var 2) (.mul (.var 1) (.var 0))) (.var 9))
  (.lett (.add (.var 21) (.mul (.var 25) (.var 0)))
  (.lett (.mul (.var 0) (.var 13))
  (.lett (.mul (.var 15) (.var 11))
  (.lett (.sub (.var 3) (.var 12))
  (.lett (.pow (.var 20) 2)
  (.lett (.div (.sub (.mul (.add (.sub (.var 9) (.var 3)) (.var 2)) (.var 21)) (.mul (.var 16) (.var 1))) (.var 0))
  (.lett (.add .one (.var 0))
  (.lett (.mul (.var 32) (.var 16))
  (.lett (.add (.sub (.var 20) (.var 0)) (.var 2))
  (.lett (.sub (.var 10) (.var 31))
  (.lett (.add (.mul (.var 35) (.var 22)) (.var 16))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 33) 2)) (.var 14)) (.mul (.var 13) (.var 33))) (.var 21))
  (.lett (.mul (.var 37) (.var 29))
  (.lett (.neg (.var 22))
  (.lett (.sub (.sub (.add (.add (.mul (.var 19) (.var 7)) (.mul (.var 5) (.var 4))) (.mul (.var 3) (.sub (.neg (.var 14)) (.var 2)))) (.mul (.add (.add (.var 5) (.var 31)) (.var 6)) (.sub (.var 26) (.var 19)))) (.mul (.add (.add (.var 43) (.var 3)) (.var 1)) (.sub (.var 0) (.var 7))))
  (.lett (.sub (.sub (.div (.var 29) (.nat 2)) (.mul (.var 44) (.var 27))) (.mul (.var 2) (.var 16)))
  (.lett (.div (.sub (.mul (.sub (.add (.var 20) (.mul (.var 45) (.var 25))) (.sub (.add (.mul (.var 33) (.var 17)) (.mul (.var 8) (.var 17))) (.mul (.var 3) (.var 16)))) (.var 32)) (.mul (.var 0) (.var 12))) (.var 11))
  (.lett (.sub (.sub (.var 0) (.var 34)) (.var 9))
  (.lett (.div (.var 2) (.var 34))
  (.lett (.add .zero (.mul (.var 50) (.sub (.mul (.mul (.sub (.var 45) (.add (.div (.nat 183560049) (.nat 500000000)) (.var 47))) (.neg (.div (.neg (.nat 25320257)) (.nat 10000000000)))) (.nat 150)) .zero)))
  (.lett (.div (.var 0) (.var 27))
  (.lett (.add (.add (.sub (.add (.mul (.nat 2) (.var 2)) (.var 50)) (.div (.var 0) (.nat 2))) (.mul (.add .one (.var 28)) (.sub (.sub (.var 11) (.sub (.var 33) (.var 2))) (.var 0)))) (.mul (.var 36) (.sub (.mul (.div (.div (.sub (.mul (.var 17) (.var 29)) (.mul (.var 37) (.sub (.add (.var 7) (.mul (.var 36) (.div (.sub (.mul (.sub (.add (.var 25) (.var 18)) (.var 19)) (.var 31)) (.mul (.var 32) (.add (.var 39) (.mul (.var 36) (.sub (.var 9) (.var 20)))))) (.pow (.var 31) 2)))) (.var 17)))) (.pow (.var 29) 2)) (.var 28)) (.var 1)) (.mul (.var 28) (.sub (.var 7) (.var 4))))))
  (.and (.pos (.var 40))
  (.and (.pos (.var 38))
  (.and (.pos (.var 30))
  (.and (.pos (.sub (.var 29) (.div (.nat 17558820807) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.nat 2248266909) (.nat 125000000)) (.var 29)))
  (.and (.pos (.sub (.var 7) (.div (.nat 55486021) (.nat 200000000))))
  (.and (.pos (.sub (.div (.nat 34998083) (.nat 125000000)) (.var 7)))
  (.and (.pos (.sub (.var 4) (.div (.neg (.nat 714613853)) (.nat 1000000000))))
  (.and (.pos (.sub (.div (.neg (.nat 355335201)) (.nat 500000000)) (.var 4)))
  (.and (.pos (.sub (.var 0) (.div (.nat 3882894009) (.nat 1000000000))))
  (.pos (.sub (.div (.nat 3948218773) (.nat 1000000000)) (.var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- The initial box of `GCoeffsX040`. -/
def boxCoeffsX040 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- `phigamX04` (`RhoX.phigam`), sub-goal `phigam` (23 shared lets; variables rho, t, ta, e1, e2). -/
def GPhigamX040 : Goal :=
  (.lett (.mul (.div (.neg (.nat 9659)) (.nat 100000)) (.var 0))
  (.lett (.add (.div (.nat 186060049) (.nat 500000000)) (.var 0))
  (.lett (.add (.var 0) (.mul (.var 3) (.sub (.add (.div (.nat 372135641) (.nat 1000000000)) (.var 1)) (.var 0))))
  (.lett (.add (.mul (.var 0) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 1) (.var 1) (.var 0)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 8)))
  (.lett (.hz (RevealingRR.N7bT.Data_rhox.rowsSE 0) (.add (.mul (.var 3) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 6) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one))
  (.lett (.sub (.var 0) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 0) (.var 4) (.var 3))
  (.lett (.sub (.var 0) (.div (.nat 3) (.nat 200000000)))
  (.lett (.div (.sub (.add (.var 2) (.var 0)) (.abs (.sub (.var 2) (.var 0)))) (.nat 2))
  (.lett (.add (.var 4) (.div (.nat 11) (.nat 500000000000)))
  (.lett (.add (.var 3) (.div (.nat 3) (.nat 200000000)))
  (.lett (.add (.var 2) (.mul (.var 15) (.sub (.div (.add (.add (.var 1) (.var 0)) (.abs (.sub (.var 1) (.var 0)))) (.nat 2)) (.var 2))))
  (.lett (.sub (.var 8) (.var 0))
  (.lett (.mul (.var 12) (.var 9))
  (.lett (.sub .one (.var 2))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 17) (.var 1)) (.var 0)))
  (.lett (.div (.var 0) (.var 3))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.div (.add (.mul (.add (.add (.var 6) (.var 20)) (.var 4)) (.var 5)) (.var 2)) (.pow (.var 5) 2))
  (.lett (.add (.sub (.add (.mul (.var 1) (.var 0)) (.mul (.sub (.var 0) (.var 18)) (.sub (.sub .one (.var 15)) (.add (.hz (RevealingRR.N7bT.Data_srcnc.rowsW3 2) (.var 17) (.var 16)) (.mul (.div (.nat 3) (.nat 200000000)) (.var 25)))))) (.mul (.var 0) (.sub (.var 4) (.var 1)))) (.mul (.add (.add (.var 21) (.add (.mul (.var 18) (.var 4)) (.var 2))) (.mul (.var 18) (.var 7))) (.add .one (.var 0))))
  (.lett (.add (.neg (.var 19)) (.var 1))
  (.and (.pos (.var 8))
  (.and (.pos (.sub (.var 1) (.div (.nat 3636339423) (.nat 31250000))))
  (.and (.pos (.sub (.div (.nat 60577588813) (.nat 500000000)) (.var 1)))
  (.and (.pos (.sub (.var 0) (.div (.nat 7761592111) (.nat 125000000))))
  (.pos (.sub (.div (.nat 15979925901) (.nat 250000000)) (.var 0))))))))))))))))))))))))))))))

/-- The initial box of `GPhigamX040`. -/
def boxPhigamX040 : List Ball :=
  [⟨507020726712198310560428165073334635070, 0, 3402823669209384634633746074317682116, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105730, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

end RevealingRR.CertInLean.Rhox
