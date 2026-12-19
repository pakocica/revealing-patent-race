import RevealingRR.CertCheckAA
import RevealingRR.WelfareEffInterface

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W3: data (fit, boxes, objects)

Generated file. Do not edit.
-/

namespace RevealingRR.CertCheck.WelfareEffW3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- The fit of `e⁰¹_C` as a polynomial in `u = (2τ − τa − τb)/(τb − τa)` (degree 12). -/
noncomputable def Yf (τ : ℝ) : ℝ :=
  (((6568323153338521/36028797018963968 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-4696563780093211/144115188075855872 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-8883061375266531/4611686018427387904 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((4811515474294323/18446744073709551616 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-2090089917325161/73786976294838206464 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((2567098323057895/590295810358705651712 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-7109888109779331/9444732965739290427392 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((5110007162737217/37778931862957161709568 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-3885064055915657/151115727451828646838272 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((3000484753917989/604462909807314587353088 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((-4722087983052913/4835703278458516698824704 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * (((8762281635834559/38685626227668133590597632 : ℚ) : ℝ) + ((2 * τ - ((307 / 400) + (1059 / 1250))) / ((1059 / 1250) - (307 / 400))) * ((-900931383284783/19342813113834066795298816 : ℚ) : ℝ)))))))))))))

/-- Lower bracket of `e⁰¹_C`. -/
noncomputable def Lf (τ : ℝ) : ℝ := Yf τ - (1 / 1000000000)

/-- Upper bracket of `e⁰¹_C`. -/
noncomputable def Uf (τ : ℝ) : ℝ := Yf τ + (1 / 1000000000)

end RevealingRR.CertCheck.WelfareEffW3

namespace RevealingRR.CertCheck.WelfareEffW3.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.var 1))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = Lf τ := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW3.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.sub (.sub .one (.var 5)) (.var 0)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - τ - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW3.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = phiC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW3.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.sub .one (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW3.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.neg (.lett (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 2)) (.var 0))) (.mul (.var 2) (.var 6))) (.var 5)))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = -DC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_DL

namespace RevealingRR.CertCheck.WelfareEffW3.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.lett (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 1)) (.var 0))) (.mul (.var 1) (.var 6))) (.var 5))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = DC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_DU

namespace RevealingRR.CertCheck.WelfareEffW3.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.var 10) (.add (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = τ - (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 + chartθ' (9 / 10000) 4 (Rτ τ)) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_f4

namespace RevealingRR.CertCheck.WelfareEffW3.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 - chartθ' (9 / 10000) 4 (Rτ τ) - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_f1

namespace RevealingRR.CertCheck.WelfareEffW3.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 5))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 - chartθ' (9 / 10000) 4 (Rτ τ) - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_f2

namespace RevealingRR.CertCheck.WelfareEffW3.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def box0 : List Ball :=
  [⟨274726968933619668477155489310038065520, 0, 13560252321799397769015478106155963228, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 307) (.nat 400)) (.div (.nat 1059) (.nat 1250)))) (.sub (.div (.nat 1059) (.nat 1250)) (.div (.nat 307) (.nat 400))))
  (.lett (.add (.rat (6568323153338521/36028797018963968 : ℚ)) (.mul (.var 0) (.add (.rat (-4696563780093211/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-8883061375266531/4611686018427387904 : ℚ)) (.mul (.var 0) (.add (.rat (4811515474294323/18446744073709551616 : ℚ)) (.mul (.var 0) (.add (.rat (-2090089917325161/73786976294838206464 : ℚ)) (.mul (.var 0) (.add (.rat (2567098323057895/590295810358705651712 : ℚ)) (.mul (.var 0) (.add (.rat (-7109888109779331/9444732965739290427392 : ℚ)) (.mul (.var 0) (.add (.rat (5110007162737217/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (-3885064055915657/151115727451828646838272 : ℚ)) (.mul (.var 0) (.add (.rat (3000484753917989/604462909807314587353088 : ℚ)) (.mul (.var 0) (.add (.rat (-4722087983052913/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (8762281635834559/38685626227668133590597632 : ℚ)) (.mul (.var 0) (.rat (-900931383284783/19342813113834066795298816 : ℚ))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.neg (.add (.sub (.add (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) 2)) (.mul (.sub (.var 9) (.var 10)) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) (.var 9)) (.mul (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)) (.add (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 9)))) (.mul (.var 6) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) .zero))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = -(3 / 2 * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) ^ 2 + (Rτ τ - τ) * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) - Rτ τ + phiC (Rτ τ) τ (Uf τ) * ((Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + Rτ τ) - Lf τ * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + 0) := rfl

end RevealingRR.CertCheck.WelfareEffW3.F_f3
