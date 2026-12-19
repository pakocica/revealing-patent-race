import RevealingRR.CertCheckAA
import RevealingRR.WelfareEffInterface

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W2: tube `Sex`, `τ = e¹¹_C ∈ [(3531 / 5000), (96 / 125)]`

The eleven fields of `WelfareEffInterface.lean` (Section 7.4, welfare; Figure `fig:ET`) on this
piece, proved by the kernel with affine arithmetic (`CertCheckAA.lean`, `checkA_sound`).
Environment `[τ]` (bracket of `e⁰¹_C`) or `[τ, t]` (tube fields), `ρ = Rτ τ`,
`p = t · (3/5)/(1 + ρ)`.

Generated file (leaves: Lpos: 1, LU: 25, Uc: 1, phiL: 1, phiU: 2, DL: 64, DU: 64, f4: 1, f1: 25, f2: 1, f3: 32).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.WelfareEffW2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- The fit of `e⁰¹_C` as a polynomial in `u = (2τ − τa − τb)/(τb − τa)` (degree 8). -/
noncomputable def Yf (τ : ℝ) : ℝ :=
  ((186346313681 / 803350558033) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * (-(13035922417 / 750114628265) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * (-(1145268763 / 446312271743) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * ((354826846 / 984463218701) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * (-(59426407 / 971205080695) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * ((8681152 / 678555222327) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * (-(775097 / 266349800272) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * ((492002 / 605363399173) + ((2 * τ - ((3531 / 5000) + (96 / 125))) / ((96 / 125) - (3531 / 5000))) * -(202136 / 984553260099)))))))))

/-- Lower bracket of `e⁰¹_C`. -/
noncomputable def Lf (τ : ℝ) : ℝ := Yf τ - (1 / 100000)

/-- Upper bracket of `e⁰¹_C`. -/
noncomputable def Uf (τ : ℝ) : ℝ := Yf τ + (1 / 100000)

def box1 : List Ball :=
  [⟨250822132657423741418853423137956348665, 0, 10514725137856998521018275369641637735, 0⟩]

def box2 : List Ball :=
  [⟨250822132657423741418853423137956348665, 0, 10514725137856998521018275369641637735, 0⟩, ⟨170141183460469231731687303715884105728, 0, 170141183460469231731687303715884105729, 0⟩]

def E_Lpos : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.var 1))))))

def T_Lpos : Tree :=
  .leaf

theorem chk_Lpos : checkA 128 E_Lpos T_Lpos box1 = true := by decide +kernel

theorem reify_Lpos (τ : ℝ) :
    E_Lpos.eval [τ] = Lf τ := rfl

def E_LU : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.sub (.var 0) (.var 1)))))))

def T_LU : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))

theorem chk_LU : checkA 128 E_LU T_LU box1 = true := by decide +kernel

theorem reify_LU (τ : ℝ) :
    E_LU.eval [τ] = Uf τ - Lf τ := rfl

def E_Uc : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.sub (.sub .one (.var 5)) (.var 0)))))))

def T_Uc : Tree :=
  .leaf

theorem chk_Uc : checkA 128 E_Uc T_Uc box1 = true := by decide +kernel

theorem reify_Uc (τ : ℝ) :
    E_Uc.eval [τ] = 1 - τ - Uf τ := rfl

def E_phiL : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4)))))))

def T_phiL : Tree :=
  .leaf

theorem chk_phiL : checkA 128 E_phiL T_phiL box1 = true := by decide +kernel

theorem reify_phiL (τ : ℝ) :
    E_phiL.eval [τ] = phiC (Rτ τ) τ (Lf τ) := rfl

def E_phiU : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.sub .one (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))))))))

def T_phiU : Tree :=
  (.node 0 .leaf .leaf)

theorem chk_phiU : checkA 128 E_phiU T_phiU box1 = true := by decide +kernel

theorem reify_phiU (τ : ℝ) :
    E_phiU.eval [τ] = 1 - phiC (Rτ τ) τ (Uf τ) := rfl

def E_DL : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.neg (.lett (.sub (.div (.pow (.var 1) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 1)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 2)) (.var 0))) (.mul (.var 2) (.var 6))) (.var 5)))))))))

def T_DL : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem chk_DL : checkA 128 E_DL T_DL box1 = true := by decide +kernel

theorem reify_DL (τ : ℝ) :
    E_DL.eval [τ] = -DC (Rτ τ) τ (Lf τ) := rfl

def E_DU : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.lett (.sub (.div (.pow (.var 0) 2) (.mul (.nat 2) (.sub (.sub .one (.var 5)) (.var 0)))) (.var 4))
  (.sub (.sub (.add (.mul (.div .one (.nat 2)) (.pow (.var 0) 2)) (.mul (.add (.var 5) (.var 1)) (.var 0))) (.mul (.var 1) (.var 6))) (.var 5))))))))

def T_DU : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem chk_DU : checkA 128 E_DU T_DU box1 = true := by decide +kernel

theorem reify_DU (τ : ℝ) :
    E_DU.eval [τ] = DC (Rτ τ) τ (Uf τ) := rfl

def E_f4 : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.var 10) (.add (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))))))))))))

def T_f4 : Tree :=
  .leaf

theorem chk_f4 : checkA 128 E_f4 T_f4 box2 = true := by decide +kernel

theorem reify_f4 (τ t : ℝ) :
    E_f4.eval [τ, t] = τ - (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 + chartθ' (9 / 10000) 4 (Rτ τ)) := rfl

def E_f1 : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 1) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)))))))))))))

def T_f1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem chk_f1 : checkA 128 E_f1 T_f1 box2 = true := by decide +kernel

theorem reify_f1 (τ t : ℝ) :
    E_f1.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 - chartθ' (9 / 10000) 4 (Rτ τ) - phiC (Rτ τ) τ (Uf τ) := rfl

def E_f2 : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.sub (.sub (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 5))))))))))))

def T_f2 : Tree :=
  .leaf

theorem chk_f2 : checkA 128 E_f2 T_f2 box2 = true := by decide +kernel

theorem reify_f2 (τ t : ℝ) :
    E_f2.eval [τ, t] = Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 - chartθ' (9 / 10000) 4 (Rτ τ) - Uf τ := rfl

def E_f3 : Ex :=
  (.lett (.div (.mul (.var 0) (.sub (.mul (.div (.nat 3) (.nat 2)) (.var 0)) .one)) (.sub .one (.var 0)))
  (.lett (.div (.sub (.mul (.nat 2) (.var 1)) (.add (.div (.nat 3531) (.nat 5000)) (.div (.nat 96) (.nat 125)))) (.sub (.div (.nat 96) (.nat 125)) (.div (.nat 3531) (.nat 5000))))
  (.lett (.add (.div (.nat 186346313681) (.nat 803350558033)) (.mul (.var 0) (.add (.neg (.div (.nat 13035922417) (.nat 750114628265))) (.mul (.var 0) (.add (.neg (.div (.nat 1145268763) (.nat 446312271743))) (.mul (.var 0) (.add (.div (.nat 354826846) (.nat 984463218701)) (.mul (.var 0) (.add (.neg (.div (.nat 59426407) (.nat 971205080695))) (.mul (.var 0) (.add (.div (.nat 8681152) (.nat 678555222327)) (.mul (.var 0) (.add (.neg (.div (.nat 775097) (.nat 266349800272))) (.mul (.var 0) (.add (.div (.nat 492002) (.nat 605363399173)) (.mul (.var 0) (.neg (.div (.nat 202136) (.nat 984553260099)))))))))))))))))))
  (.lett (.sub (.var 0) (.div .one (.nat 100000)))
  (.lett (.add (.var 1) (.div .one (.nat 100000)))
  (.lett (.mul (.var 6) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 4)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 6))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.hz (Data_exclusive.rowsS 0) (.var 1) (.var 0))
  (.lett (.hz (Data_exclusive.rowsS 1) (.var 2) (.var 1))
  (.neg (.add (.sub (.add (.sub (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) 2)) (.mul (.sub (.var 9) (.var 10)) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) (.var 9)) (.mul (.sub (.div (.pow (.var 5) 2) (.mul (.nat 2) (.sub (.sub .one (.var 10)) (.var 5)))) (.var 9)) (.add (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))) (.var 9)))) (.mul (.var 6) (.add (.var 0) (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 9))) 5))))) .zero))))))))))))

def T_f3 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem chk_f3 : checkA 128 E_f3 T_f3 box2 = true := by decide +kernel

theorem reify_f3 (τ t : ℝ) :
    E_f3.eval [τ, t] = -(3 / 2 * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) ^ 2 + (Rτ τ - τ) * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) - Rτ τ + phiC (Rτ τ) τ (Uf τ) * ((Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + Rτ τ) - Lf τ * (Data_exclusive.centerS.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + chartθ' (9 / 10000) 4 (Rτ τ)) + 0) := rfl

/-- **The bracket of `e⁰¹_C`** on this piece (`BracketFields`), by the kernel. -/
theorem bracket : BracketFields (Icc (3531 / 5000) (96 / 125)) Lf Uf := by
  intro τ hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_Lpos T_Lpos box1 chk_Lpos _ henv
    rw [reify_Lpos] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_LU T_LU box1 chk_LU _ henv
    rw [reify_LU] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_Uc T_Uc box1 chk_Uc _ henv
    rw [reify_Uc] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_phiL T_phiL box1 chk_phiL _ henv
    rw [reify_phiL] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_phiU T_phiU box1 chk_phiU _ henv
    rw [reify_phiU] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_DL T_DL box1 chk_DL _ henv
    rw [reify_DL] at key
    linarith
  · have henv : EnvMem 128 [τ] box1 := by
      simp only [box1]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 E_DU T_DU box1 chk_DU _ henv
    rw [reify_DU] at key
    linarith

/-- **The tube fields** on this piece (`TubeFields`), by the kernel. -/
theorem fields : TubeFields (Icc (3531 / 5000) (96 / 125)) Data_exclusive.centerS (chartθ' (9 / 10000) 4) Lf Uf := by
  intro τ hτ t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ, t] box2 := by
      simp only [box2]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 E_f4 T_f4 box2 chk_f4 _ henv
    rw [reify_f4] at key
    linarith
  · have henv : EnvMem 128 [τ, t] box2 := by
      simp only [box2]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 E_f1 T_f1 box2 chk_f1 _ henv
    rw [reify_f1] at key
    linarith
  · have henv : EnvMem 128 [τ, t] box2 := by
      simp only [box2]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 E_f2 T_f2 box2 chk_f2 _ henv
    rw [reify_f2] at key
    linarith
  · have henv : EnvMem 128 [τ, t] box2 := by
      simp only [box2]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (3531 / 5000)) (hi := (96 / 125)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 E_f3 T_f3 box2 chk_f3 _ henv
    rw [reify_f3] at key
    linarith

end RevealingRR.CertCheck.WelfareEffW2
