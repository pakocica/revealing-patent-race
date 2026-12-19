import RevealingRR.CertCheckFamChart
import RevealingRR.CertCheckAA
import RevealingRR.TubeMain

/-!
# `Data_exclusive.Certificate.nPos` in Lean (chart, unbounded `ρ`)

Generated file.
Do not edit. `NPosIneq (Ici (1/7)) …` (Theorem S, `Δ_N > 0` on `[1/7, ∞)`) from
`FamChart.nPos_chart_of`: `Z_S,0 − Z_A,0 = s⁵ Q(s)` at `p = 0` (`hQNPosEx`, kernel)
and `Q(s) > θ_S,z + θ_A,z` on `s ∈ [0, 7/8]` (`chk`, kernel).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.ChartNPosEx

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamChart RevealingRR.Tube.Data_exclusive

/-- The exact quotient (checked by `hQNPosEx`). -/
def QNPosEx : List (List ℚ) :=
  [[(131085/524288 : ℚ), (-201195/229376 : ℚ), (3149919/1605632 : ℚ), (-6796771/1605632 : ℚ), (78693079/9834496 : ℚ), (-378928157/34420736 : ℚ), (291902965/30118144 : ℚ), (-307/64 : ℚ), (1 : ℚ)]]

/-- The exact division, by the kernel (`polyIdChk_sound`). -/
theorem hQNPosEx :
    polyIdChk (.sub (.hz (rowsS 0) (.rat (-1)) (.add (.mul (.rat (16 / 7 : ℚ)) (.var 1)) (.rat (-1 : ℚ)))) (.hz (rowsA 0) (.rat (-1)) (.add (.mul (.rat (2 : ℚ)) (.var 1)) (.rat (-1 : ℚ))))) [X2, Y2] (Dpoly 0 1) (4 + 1) QNPosEx = true := by
  decide +kernel

/-- The bounded goal (0 shared lets; variables s). -/
def G : Goal :=
  (.pos (.sub (.hz (QNPosEx) .zero (.var 0)) (.add (.div (.nat 9) (.nat 10000)) (.div (.nat 49) (.nat 100000)))))

def box0 : List Ball :=
  [⟨8070450532247928832, 0, 8070450532247928834, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))))

theorem chk : checkGA 64 G T box0 = true := by decide +kernel

/-- The `v` map of the S tube is affine in `s`. -/
theorem hvS : ∀ ρ : ℝ, -1 < ρ → vS ρ = ((16 / 7 : ℚ) : ℝ) * sChart ρ + ((-1 : ℚ) : ℝ) := by
  intro ρ h
  have h1 : (1 + ρ) ≠ 0 := by linarith
  simp only [vS, sChart]
  push_cast
  field_simp
  ring

/-- The `v` map of the A tube is affine in `s`. -/
theorem hvA : ∀ ρ : ℝ, -1 < ρ → vA ρ = ((2 : ℚ) : ℝ) * sChart ρ + ((-1 : ℚ) : ℝ) := by
  intro ρ h
  have h1 : (1 + ρ) ≠ 0 := by linarith
  simp only [vA, sChart]
  push_cast
  field_simp
  ring

/-- The certificate field, proved in Lean (chart glue `FamChart`, exact division and affine
checker in the kernel). -/
theorem nPos_field :
    NPosIneq (Ici (1 / 7)) centerS centerA (chartθ' (9 / 10000) 4) (chartθ' (49 / 100000) 4) :=
  nPos_chart_of (K := Ici (1 / 7 : ℝ)) (a := (1 / 7 : ℝ)) (sK := (7 / 8 : ℝ)) (θSz := 9 / 10000) (θAz := 49 / 100000) (k := 4) (αS := (16 / 7 : ℚ)) (βS := (-1 : ℚ)) (αA := (2 : ℚ)) (βA := (-1 : ℚ))
    (fun _ h => h) (by norm_num) (by norm_num [sChart]) rowsS rowsA wS wA vS vA QNPosEx
    hvS hvA hQNPosEx
    (fun s hs => checkGA_sound 64 G T box0 chk [s]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <| .nil))

end RevealingRR.CertCheck.ChartNPosEx
