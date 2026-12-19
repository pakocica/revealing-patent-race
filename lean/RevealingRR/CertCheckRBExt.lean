import RevealingRR.CertCheckRBLib
import RevealingRR.CertCheckRBPiQ

/-!
# `RootBox.Data_rootbox.Certificate`: `σ_pos` and `ext_I` in Lean

Generated file. Do not edit.
The extraction fields of `HN3Pair` on `J_I` (N3, `prop:IR`, `nlem:singleCrossing`; Proposition 8
`nprop:alleq`), each from one affine kernel check at scale `P = 128`:
* `σ_pos` (`chks`, 1 leaves): `σ > 0` on the clock-1 cube at `p = 0`, reified by `rfl`;
* `ext_I` (`chkI`, 1 leaves): `PiDD = piQ` for `h ≠ 0` (`piDD_eq`), the `ZA0`
  coordinates as exact divided differences (`RBLib.zaEx`, bound in front of `coreI` by
  `extIGoal`), on the closed box `ρ₁ ∈ J_I`, `h ∈ [0, b − a]` (a superset of `(0, b − ρ₁]`),
  `η ∈ [−1, 1]`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBExt

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.RBLib
  RevealingRR.CertCheck.Fam RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-! ## `σ_pos` -/

/-- The goal of `σ_pos` (env `[ρ, η₀, η₁]`, `δ = θ₁ η`). -/
def Gs : Goal :=
  (.pos (.sub (.mul (.div .one (.nat 2)) (.pow (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 0) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 0) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 1))) 2)) (.mul (.add (.var 0) (.mul .zero (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 1) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 0) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 2))))) (.sub .one (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 0) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 0) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 1)))))))

def boxs : List Ball :=
  [⟨58069185915058148790024876758231245285, 0, 17014118346046923173168730371588412, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

def Ts : Tree :=
  .leaf

theorem chks : checkGA 128 Gs Ts boxs = true := by decide +kernel

/-- **`σ_pos`**, the certificate field verbatim, proved in Lean. -/
theorem sigma_field : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ₁AI) →
    0 < sigmaI ρ (cAI.Z 0 ρ 0 + δ 0) (cAI.Z 0 ρ 1 + δ 1) := by
  intro ρ hρ δ hδ
  have key : 0 < sigmaI ρ (cAI.Z 0 ρ 0 + θ₁AI * (δ 0 / θ₁AI)) (cAI.Z 0 ρ 1 + θ₁AI * (δ 1 / θ₁AI)) :=
    checkGA_sound 128 Gs Ts boxs chks [ρ, δ 0 / θ₁AI, δ 1 / θ₁AI]
      (by simp only [boxs]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδ 0)).1.1 (cube_eta (hδ 0)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδ 1)).1.1 (cube_eta (hδ 1)).1.2) <| .nil)
  rwa [(cube_eta (hδ 0)).2, (cube_eta (hδ 1)).2] at key

/-! ## `ext_I` -/

/-- The goal shape of `ext_I`: the three `ZA0` coordinates (exact divided differences) in front of
`core` (box env `[ρ₁, h, η₀, η₁, η₂, ηw₀, ηw₁, ηw₂]`). -/
def extIGoal (rows : Fin 6 → List (List ℚ)) (ρa ρb : ℚ) (core : Goal) : Goal :=
  .lett (zaEx (rows 0) ρa ρb (.var 0) (.var 1))
    (.lett (zaEx (rows 1) ρa ρb (.var 1) (.var 2)) (.lett (zaEx (rows 2) ρa ρb (.var 2) (.var 3)) core))

/-- The core of `ext_I` (env `[zw2, zw1, zw0, rho1, h, d0, d1, d2, dw0, dw1, dw2]`). -/
def coreI : Goal :=
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 0) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 3) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 5)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 1) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 7)))
  (.lett (.add (.hz (RevealingRR.RootBox.Data_rootbox.rowsAI 2) (.add (.mul .zero (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one)) (.sub (.div (.mul (.nat 2) (.sub (.var 5) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)) (.mul (.div .one (.nat 200000000000)) (.var 9)))
  (.lett (.add (.var 5) (.mul (.div .one (.nat 100000)) (.var 11)))
  (.lett (.add (.var 5) (.mul (.div .one (.nat 100000)) (.var 13)))
  (.lett (.add (.var 5) (.mul (.div .one (.nat 100000)) (.var 15)))
  (.lett (.add (.add (.sub (.sub (.sub (.sub (.sub (.sub (.add (.sub (.sub (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.add (.add (.add (.add (.sub (.add (.add (.add (.add (.add (.add (.sub (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.add (.sub (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.add (.add (.add (.add (.add (.sub (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.add (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.add (.add (.sub (.mul (.mul (.mul (.mul (.neg (.div .one (.nat 2))) (.pow (.var 10) 3)) (.pow (.var 2) 2)) (.var 1)) (.var 0)) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 3)) (.pow (.var 2) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 3)) (.pow (.var 2) 3)) (.var 0))) (.mul (.mul (.pow (.var 10) 3) (.pow (.var 2) 3)) (.var 1))) (.mul (.mul (.div .one (.nat 8)) (.pow (.var 10) 3)) (.pow (.var 2) 4))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.var 3)) (.pow (.var 2) 2)) (.var 1))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.var 3)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.var 4)) (.pow (.var 2) 2)) (.var 0))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 4)) (.pow (.var 2) 2)) (.var 1))) (.mul (.mul (.pow (.var 10) 2) (.var 4)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 2)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 10) 2)) (.var 5)) (.pow (.var 2) 2)) (.var 0))) (.mul (.mul (.mul (.mul (.nat 3) (.pow (.var 10) 2)) (.var 5)) (.pow (.var 2) 2)) (.var 1))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.var 5)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.pow (.var 10) 3) (.var 2)) (.var 1)) (.var 0))) (.mul (.mul (.pow (.var 10) 3) (.pow (.var 2) 2)) (.var 0))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 3)) (.pow (.var 2) 2)) (.var 1))) (.mul (.pow (.var 10) 3) (.pow (.var 2) 3))) (.mul (.mul (.mul (.mul (.var 9) (.pow (.var 10) 2)) (.var 2)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.var 9) (.pow (.var 10) 2)) (.pow (.var 2) 2)) (.var 0))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.var 9)) (.pow (.var 10) 2)) (.pow (.var 2) 2)) (.var 1))) (.mul (.mul (.var 9) (.pow (.var 10) 2)) (.pow (.var 2) 3))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.var 4)) (.var 3)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.pow (.var 4) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.var 10) (.var 5)) (.var 3)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.mul (.div (.nat 3) (.nat 2)) (.var 10)) (.var 5)) (.var 3)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.var 10) (.var 5)) (.var 4)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 10)) (.var 5)) (.var 4)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.mul (.nat 3) (.var 10)) (.var 5)) (.var 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.pow (.var 5) 2)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.pow (.var 5) 2)) (.pow (.var 1) 2))) (.mul (.mul (.mul (.mul (.div (.nat 3) (.nat 2)) (.var 10)) (.pow (.var 5) 2)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.mul (.nat 3) (.var 10)) (.pow (.var 5) 2)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.div (.nat 3) (.nat 4)) (.var 10)) (.pow (.var 5) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 3)) (.var 2)) (.var 1))) (.mul (.mul (.pow (.var 10) 2) (.var 3)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 4)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.var 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.nat 2) (.pow (.var 10) 2)) (.var 5)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.nat 3) (.pow (.var 10) 2)) (.var 5)) (.pow (.var 2) 2))) (.mul (.mul (.pow (.var 10) 3) (.var 2)) (.var 1))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 10) 3)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.var 9) (.var 10)) (.var 3)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.var 9) (.var 10)) (.var 3)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.var 9) (.var 10)) (.var 4)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.mul (.div .one (.nat 2)) (.var 9)) (.var 10)) (.var 4)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.var 9) (.var 10)) (.var 5)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 10)) (.var 5)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.mul (.var 9) (.var 10)) (.var 5)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.mul (.nat 3) (.var 9)) (.var 10)) (.var 5)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.pow (.var 10) 2)) (.var 2)) (.var 1))) (.mul (.mul (.var 9) (.pow (.var 10) 2)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.pow (.var 9) 2) (.var 10)) (.var 2)) (.var 1))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 9) 2)) (.var 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.var 5) (.var 4)) (.var 3)) (.var 2))) (.mul (.mul (.var 5) (.pow (.var 4) 2)) (.var 2))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.var 3)) (.var 1))) (.mul (.mul (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 5) 2)) (.var 3)) (.var 2))) (.mul (.mul (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.var 4)) (.var 0))) (.mul (.mul (.pow (.var 5) 2) (.var 4)) (.var 1))) (.mul (.mul (.mul (.nat 3) (.pow (.var 5) 2)) (.var 4)) (.var 2))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 5) 3)) (.var 0))) (.mul (.pow (.var 5) 3) (.var 1))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 5) 3)) (.var 2))) (.mul (.mul (.mul (.var 10) (.var 4)) (.var 3)) (.var 2))) (.mul (.mul (.mul (.var 10) (.var 5)) (.var 3)) (.var 1))) (.mul (.mul (.mul (.mul (.nat 2) (.var 10)) (.var 5)) (.var 3)) (.var 2))) (.mul (.mul (.mul (.var 10) (.var 5)) (.var 4)) (.var 0))) (.mul (.mul (.mul (.var 10) (.var 5)) (.var 4)) (.var 2))) (.mul (.mul (.var 10) (.pow (.var 5) 2)) (.var 0))) (.mul (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.pow (.var 5) 2)) (.var 1))) (.mul (.mul (.mul (.nat 3) (.var 10)) (.pow (.var 5) 2)) (.var 2))) (.mul (.mul (.pow (.var 10) 2) (.var 1)) (.var 0))) (.mul (.mul (.pow (.var 10) 2) (.var 2)) (.var 0))) (.mul (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 10) 2)) (.pow (.var 2) 2))) (.mul (.mul (.pow (.var 10) 2) (.var 4)) (.var 2))) (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 1))) (.mul (.mul (.pow (.var 10) 2) (.var 5)) (.var 2))) (.mul (.mul (.mul (.var 9) (.var 4)) (.var 3)) (.var 2))) (.mul (.mul (.mul (.var 9) (.var 5)) (.var 3)) (.var 1))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 5)) (.var 3)) (.var 2))) (.mul (.mul (.mul (.var 9) (.var 5)) (.var 4)) (.var 0))) (.mul (.mul (.mul (.var 9) (.var 5)) (.var 4)) (.var 2))) (.mul (.mul (.var 9) (.pow (.var 5) 2)) (.var 0))) (.mul (.mul (.mul (.div .one (.nat 2)) (.var 9)) (.pow (.var 5) 2)) (.var 1))) (.mul (.mul (.mul (.nat 3) (.var 9)) (.pow (.var 5) 2)) (.var 2))) (.mul (.mul (.mul (.var 9) (.var 10)) (.var 1)) (.var 0))) (.mul (.mul (.mul (.var 9) (.var 10)) (.var 2)) (.var 0))) (.mul (.mul (.mul (.div (.nat 3) (.nat 2)) (.var 9)) (.var 10)) (.pow (.var 2) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 10)) (.var 4)) (.var 2))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 10)) (.var 5)) (.var 1))) (.mul (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 10)) (.var 5)) (.var 2))) (.mul (.mul (.pow (.var 9) 2) (.var 4)) (.var 2))) (.mul (.mul (.pow (.var 9) 2) (.var 5)) (.var 1))) (.mul (.mul (.pow (.var 9) 2) (.var 5)) (.var 2))) (.mul (.mul (.var 5) (.var 4)) (.var 3))) (.mul (.pow (.var 5) 2) (.var 3))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.var 4))) (.pow (.var 5) 3)) (.mul (.mul (.var 10) (.var 3)) (.var 1))) (.mul (.mul (.var 10) (.var 3)) (.var 2))) (.mul (.mul (.var 10) (.var 4)) (.var 0))) (.mul (.mul (.var 10) (.var 5)) (.var 0))) (.mul (.mul (.mul (.nat 3) (.var 10)) (.var 5)) (.var 2))) (.mul (.mul (.var 10) (.var 5)) (.var 4))) (.mul (.mul (.div .one (.nat 2)) (.var 10)) (.pow (.var 5) 2))) (.mul (.pow (.var 10) 2) (.var 1))) (.mul (.mul (.nat 2) (.pow (.var 10) 2)) (.var 2))) (.mul (.mul (.var 9) (.var 3)) (.var 1))) (.mul (.mul (.var 9) (.var 3)) (.var 2))) (.mul (.mul (.var 9) (.var 4)) (.var 0))) (.mul (.mul (.var 9) (.var 5)) (.var 0))) (.mul (.mul (.mul (.nat 3) (.var 9)) (.var 5)) (.var 2))) (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 5)) (.var 4))) (.mul (.var 9) (.pow (.var 5) 2))) (.mul (.mul (.mul (.nat 2) (.var 9)) (.var 10)) (.var 1))) (.mul (.mul (.mul (.nat 4) (.var 9)) (.var 10)) (.var 2))) (.mul (.pow (.var 9) 2) (.var 1))) (.mul (.mul (.nat 2) (.pow (.var 9) 2)) (.var 2))) (.mul (.var 4) (.var 3))) (.mul (.var 5) (.var 3))) (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 5) 2))) (.mul (.var 10) (.var 4))) (.mul (.mul (.nat 2) (.var 10)) (.var 5))) (.mul (.mul (.nat 2) (.var 9)) (.var 4))) (.mul (.mul (.nat 4) (.var 9)) (.var 5))) (.mul (.div (.nat 3) (.nat 2)) (.var 10))) (.mul (.nat 3) (.var 9)))
  (.and (.pos (.sub (.neg (.var 0)) (.div (.nat 119) (.nat 25000))))
  (.pos (.sub (.div (.nat 483) (.nat 100000)) (.neg (.var 0))))))))))))

def GI : Goal :=
  extIGoal rowsAI (853 / 5000 : ℚ) (427 / 2500 : ℚ) coreI

def boxI : List Ball :=
  [⟨58069185915058148790024876758231245285, 0, 17014118346046923173168730371588412, 0⟩, ⟨17014118346046923173168730371588411, 0, 17014118346046923173168730371588412, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

def TI : Tree :=
  .leaf

theorem chkI : checkGA 128 GI TI boxI = true := by decide +kernel

set_option maxRecDepth 20000 in
/-- **`ext_I`**, the certificate field verbatim, proved in Lean. -/
theorem extI_field : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1707 / 10000 - ρ₁), ∀ δ
    δw : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ₁AI) → (∀ i, |δw i| ≤ θAI) → mI ≤ -PiDD ρ₁ h (Z1A cAI ρ₁ + δ)
    (ZA0 cAI ρ₁ h + δw) ∧ -PiDD ρ₁ h (Z1A cAI ρ₁ + δ) (ZA0 cAI ρ₁ h + δw) ≤ MI := by
  intro ρ₁ hρ h hh δ δw hδ hδw
  have hh0 : h ≠ 0 := hh.1.ne'
  have hh' : h ∈ Icc (0 : ℝ) (1707 / 10000 - 1706 / 10000) := ⟨hh.1.le, by linarith [hh.2, hρ.1]⟩
  have key := checkGA_sound 128 GI TI boxI chkI [ρ₁, h, δ 0 / θ₁AI, δ 1 / θ₁AI, δ 2 / θ₁AI, δw 0 / θAI,
      δw 1 / θAI, δw 2 / θAI]
    (by simp only [boxI]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hh'.1 hh'.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδ 0)).1.1 (cube_eta (hδ 0)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδ 1)).1.1 (cube_eta (hδ 1)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδ 2)).1.1 (cube_eta (hδ 2)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδw 0)).1.1 (cube_eta (hδw 0)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδw 1)).1.1 (cube_eta (hδw 1)).1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) (cube_eta (hδw 2)).1.1 (cube_eta (hδw 2)).1.2) <| .nil)
  set env : List ℝ := [ρ₁, h, δ 0 / θ₁AI, δ 1 / θ₁AI, δ 2 / θ₁AI, δw 0 / θAI, δw 1 / θAI, δw 2 / θAI]
    with henv
  have hpm : pmaxAI ≠ 0 := by norm_num [pmaxAI]
  have ha : ρaAI = ((853 / 5000 : ℚ) : ℝ) := by norm_num [ρaAI]
  have hb : ρbAI = ((427 / 2500 : ℚ) : ℝ) := by norm_num [ρbAI]
  have hab : (427 / 2500 : ℚ) - 853 / 5000 ≠ 0 := by norm_num
  have e0 : (zaEx (rowsAI 0) (853 / 5000 : ℚ) (427 / 2500 : ℚ) (.var 0) (.var 1)).eval env =
      ZA0 cAI ρ₁ h 0 := zaEx_eval rowsAI 0 hpm ha hb hab rfl rfl hh0
  have e1 : (zaEx (rowsAI 1) (853 / 5000 : ℚ) (427 / 2500 : ℚ) (.var 1) (.var 2)).eval
      (ZA0 cAI ρ₁ h 0 :: env) = ZA0 cAI ρ₁ h 1 := zaEx_eval rowsAI 1 hpm ha hb hab rfl rfl hh0
  have e2 : (zaEx (rowsAI 2) (853 / 5000 : ℚ) (427 / 2500 : ℚ) (.var 2) (.var 3)).eval
      (ZA0 cAI ρ₁ h 1 :: ZA0 cAI ρ₁ h 0 :: env) = ZA0 cAI ρ₁ h 2 :=
    zaEx_eval rowsAI 2 hpm ha hb hab rfl rfl hh0
  simp only [GI, extIGoal, Goal.holds] at key
  rw [e0, e1, e2] at key
  have a : 0 < -piQ ρ₁ h (fun i => Z1A cAI ρ₁ i + θ₁AI * (δ i / θ₁AI))
        (fun i => ZA0 cAI ρ₁ h i + θAI * (δw i / θAI)) - mI ∧
      0 < MI - -piQ ρ₁ h (fun i => Z1A cAI ρ₁ i + θ₁AI * (δ i / θ₁AI))
        (fun i => ZA0 cAI ρ₁ h i + θAI * (δw i / θAI)) := key
  have hx : (fun i => Z1A cAI ρ₁ i + θ₁AI * (δ i / θ₁AI)) = Z1A cAI ρ₁ + δ :=
    funext fun i => by rw [(cube_eta (hδ i)).2]; rfl
  have hw : (fun i => ZA0 cAI ρ₁ h i + θAI * (δw i / θAI)) = ZA0 cAI ρ₁ h + δw :=
    funext fun i => by rw [(cube_eta (hδw i)).2]; rfl
  rw [hx, hw, ← piDD_eq _ _ hh0] at a
  exact ⟨by linarith [a.1], by linarith [a.2]⟩

end RevealingRR.CertCheck.RBExt
