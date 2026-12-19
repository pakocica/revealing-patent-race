import RevealingRR.CertCheckAA
import RevealingRR.WelfareEffInterface

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W6: data (fit, boxes, objects)

Generated file. Do not edit.
-/

namespace RevealingRR.CertCheck.WelfareEffW6

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- The fit of `e⁰¹_C` as a polynomial in `u = (2τ − τa − τb)/(τb − τa)` (degree 14). -/
noncomputable def Yf (τ : ℝ) : ℝ :=
  (((8213240537904609/144115188075855872 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-4388282658543891/288230376151711744 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-1862761019102569/36893488147419103232 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((6447193021951837/1180591620717411303424 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-5051568318047101/37778931862957161709568 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((8612386402958407/4835703278458516698824704 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-237205190400979/2417851639229258349412352 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((6721537051576375/1237940039285380274899124224 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-4716424038472283/158456325028528675187087900672 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((3155547181093195/4951760157141521099596496896 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-3790752772588845/39614081257132168796771975168 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((-10348037339089/19342813113834066795298816 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((7198676423248497/1267650600228229401496703205376 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * (((3387320279418743/19807040628566084398385987584 : ℚ) : ℝ) + ((2 * τ - ((4637 / 5000) + (4791 / 5000))) / ((4791 / 5000) - (4637 / 5000))) * ((8439200473745097/633825300114114700748351602688 : ℚ) : ℝ)))))))))))))))

/-- Lower bracket of `e⁰¹_C`. -/
noncomputable def Lf (τ : ℝ) : ℝ := Yf τ - (1 / 1000000000000)

/-- Upper bracket of `e⁰¹_C`. -/
noncomputable def Uf (τ : ℝ) : ℝ := Yf τ + (1 / 1000000000000)

end RevealingRR.CertCheck.WelfareEffW6

namespace RevealingRR.CertCheck.WelfareEffW6.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.var 1))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = Lf τ := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW6.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.sub (.sub .one (.var 5)) (.var 0)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - τ - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW6.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4)))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = phiC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW6.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.sub .one (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = 1 - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW6.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.neg (.lett (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 2)) (.var 0))) (.mul (.var 2) (.var 6))) (.var 5)))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = -DC (Rτ τ) τ (Lf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_DL

namespace RevealingRR.CertCheck.WelfareEffW6.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.lett (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 1)) (.var 0))) (.mul (.var 1) (.var 6))) (.var 5))))))))

theorem reify (τ : ℝ) :
    E.eval [τ] = DC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_DU

namespace RevealingRR.CertCheck.WelfareEffW6.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.var 10) (.add (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = τ - (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 + chartθ' (9 / 10000) 4 (Rτ τ)) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_f4

namespace RevealingRR.CertCheck.WelfareEffW6.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 - chartθ' (9 / 10000) 4 (Rτ τ) - phiC (Rτ τ) τ (Uf τ) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_f1

namespace RevealingRR.CertCheck.WelfareEffW6.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 5))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 - chartθ' (9 / 10000) 4 (Rτ τ) - Uf τ := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_f2

namespace RevealingRR.CertCheck.WelfareEffW6.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def box0 : List Ball :=
  [⟨320818215533060783353269579886671069761, 0, 5240348450582452337335968954449230458, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 4637) (.nat 5000)) (.div (.nat 4791) (.nat 5000)))) (.sub (.div (.nat 4791) (.nat 5000)) (.div (.nat 4637) (.nat 5000))))
  (.lett (.add (.rat (8213240537904609/144115188075855872 : ℚ)) (.mul (.var 0) (.add (.rat (-4388282658543891/288230376151711744 : ℚ)) (.mul (.var 0) (.add (.rat (-1862761019102569/36893488147419103232 : ℚ)) (.mul (.var 0) (.add (.rat (6447193021951837/1180591620717411303424 : ℚ)) (.mul (.var 0) (.add (.rat (-5051568318047101/37778931862957161709568 : ℚ)) (.mul (.var 0) (.add (.rat (8612386402958407/4835703278458516698824704 : ℚ)) (.mul (.var 0) (.add (.rat (-237205190400979/2417851639229258349412352 : ℚ)) (.mul (.var 0) (.add (.rat (6721537051576375/1237940039285380274899124224 : ℚ)) (.mul (.var 0) (.add (.rat (-4716424038472283/158456325028528675187087900672 : ℚ)) (.mul (.var 0) (.add (.rat (3155547181093195/4951760157141521099596496896 : ℚ)) (.mul (.var 0) (.add (.rat (-3790752772588845/39614081257132168796771975168 : ℚ)) (.mul (.var 0) (.add (.rat (-10348037339089/19342813113834066795298816 : ℚ)) (.mul (.var 0) (.add (.rat (7198676423248497/1267650600228229401496703205376 : ℚ)) (.mul (.var 0) (.add (.rat (3387320279418743/19807040628566084398385987584 : ℚ)) (.mul (.var 0) (.rat (8439200473745097/633825300114114700748351602688 : ℚ))))))))))))))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 1000000000000)))
  (.lett (.add (.var 1) (.div .one (.nat 1000000000000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.neg (.add (.sub (.add (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) 2)) (.mul (.sub (.var 9) (.var 10)) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) (.var 9)) (.mul (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)) (.add (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 9)))) (.mul (.var 6) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) .zero))))))))))))

theorem reify (τ t : ℝ) :
    E.eval [τ, t] = -(3 / 2 * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) ^ 2 + (Rτ τ - τ) * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) - Rτ τ + phiC (Rτ τ) τ (Uf τ) * ((Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + Rτ τ) - Lf τ * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + 0) := rfl

end RevealingRR.CertCheck.WelfareEffW6.F_f3
