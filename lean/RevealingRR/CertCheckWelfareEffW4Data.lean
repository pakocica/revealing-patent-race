import RevealingRR.CertCheckAA
import RevealingRR.WelfareEffInterface

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W4: data (fit, boxes, objects)

Generated file. Do not edit.
-/

namespace RevealingRR.CertCheck.WelfareEffW4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- The fit of `e⁰¹_C` as a polynomial in `u = (2τ − τa − τb)/(τb − τa)` (degree 12). -/
noncomputable def Yf (τ : ℝ) : ℝ :=
  (((282203294100333/2251799813685248 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-6690761504089075/288230376151711744 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-3507383686567745/9223372036854775808 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((2682967005765335/73786976294838206464 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-1876771480862629/1180591620717411303424 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((881507472041857/9444732965739290427392 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-5045251252291507/604462909807314587353088 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((6239164710414479/9671406556917033397649408 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-247063670471141/4835703278458516698824704 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((5831574485187755/1237940039285380274899124224 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((-1391974925228091/2475880078570760549798248448 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * (((4162009980568055/79228162514264337593543950336 : ℚ) : ℝ) + ((2 * τ - ((8471 / 10000) + (8969 / 10000))) / ((8969 / 10000) - (8471 / 10000))) * ((5883663846539705/158456325028528675187087900672 : ℚ) : ℝ)))))))))))))

/-- Lower bracket of `e⁰¹_C`. -/
noncomputable def Lf (τ : ℝ) : ℝ := Yf τ - (1 / 10000000000)

/-- Upper bracket of `e⁰¹_C`. -/
noncomputable def Uf (τ : ℝ) : ℝ := Yf τ + (1 / 10000000000)

end RevealingRR.CertCheck.WelfareEffW4

namespace RevealingRR.CertCheck.WelfareEffW4.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.var 1))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = Lf τ := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW4.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.sub (.sub .one (.var 5)) (.var 0)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - τ - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW4.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = phiC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW4.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.sub .one (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW4.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.neg (.lett (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 2)) (.var 0))) (.mul (.var 2) (.var 6))) (.var 5)))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = -DC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_DL

namespace RevealingRR.CertCheck.WelfareEffW4.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.lett (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 1)) (.var 0))) (.mul (.var 1) (.var 6))) (.var 5))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = DC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_DU

namespace RevealingRR.CertCheck.WelfareEffW4.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.var 10) (.add (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = τ - (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 + chartθ' (9 / 10000) 4 (Rτ τ)) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_f4

namespace RevealingRR.CertCheck.WelfareEffW4.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 - chartθ' (9 / 10000) 4 (Rτ τ) - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_f1

namespace RevealingRR.CertCheck.WelfareEffW4.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 5))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 - chartθ' (9 / 10000) 4 (Rτ τ) - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_f2

namespace RevealingRR.CertCheck.WelfareEffW4.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW4

def box0 : List Ball :=
  [⟨296726223955058340140062657680501880390, 0, 8473030936331367740238027725051028467, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 8471) (.nat 10000)) (.div (.nat 8969) (.nat 10000)))) (.sub (.div (.nat 8969) (.nat 10000)) (.div (.nat 8471) (.nat 10000))))
  (.lett (.add (.rat (282203294100333/2251799813685248 : ℚ)) (.mul (.var 0) (.add (.rat (-6690761504089075/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-3507383686567745/9223372036854775808 : ℚ)) (.mul (.var 0) (.add (.rat (2682967005765335/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (-1876771480862629/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (881507472041857/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (-5045251252291507/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (6239164710414479/9671406556917033397649408 : ℚ)) (.mul (.var 0) (.add (.rat (-247063670471141/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (5831574485187755/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-1391974925228091/2475880078570760549798248448 : ℚ)) (.mul (.var 0) (.add (.rat (4162009980568055/79228162514264337593543950336 : ℚ)) (.mul (.var 0) (.rat (5883663846539705/158456325028528675187087900672 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 10000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 10000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.neg (.add (.sub (.add (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) 2)) (.mul (.sub (.var 9) (.var 10)) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) (.var 9)) (.mul (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)) (.add (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 9)))) (.mul (.var 6) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) .zero))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = -(3 / 2 * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) ^ 2 + (Rτ τ - τ) * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) - Rτ τ + phiC (Rτ τ) τ (Uf τ) * ((Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + Rτ τ) - Lf τ * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + 0) := rfl

end RevealingRR.CertCheck.WelfareEffW4.F_f3
