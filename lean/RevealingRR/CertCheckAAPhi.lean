import RevealingRR.CertCheckAA
import RevealingRR.CertCheckPhiData

/-!
# The field `phi` of `F234.Data`, proved in Lean by the kernel with affine arithmetic

`PhiIneq (Ioc 0 (1707/10000)) (centerT5 rowsT5) (fun _ => θ'T5) (1/8) (19/20)`, the statement of
`CertCheck.F234Phi.phi_field`, now by the affine checker of `CertCheckAA.lean`: 111 leaf boxes (one
`decide +kernel`), against 44,781 with plain balls (`CertCheckPhi.lean`). Same expression
`F234Phi.E` and box `F234Phi.box0` (`CertCheckPhiData.lean`).
-/

namespace RevealingRR.CertCheck.AAPhi

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def T : Tree :=
    (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))))) (.node 1 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))))))

theorem chk : checkA 64 F234Phi.E T F234Phi.box0 = true := by decide +kernel

theorem reify (ρ p η0 η1 η2 : ℝ) :
    F234Phi.E.eval [ρ, p, η0, η1, η2] =
      (let y := (centerT5 Data_F234.rowsT5).Z p ρ +
          ![Data_F234.θ'T5 * η0, Data_F234.θ'T5 * η1, Data_F234.θ'T5 * η2]
       NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p) := rfl

/-- **`F234.Data.phi`, proved in Lean by affine arithmetic** (no external certificate). -/
theorem phi_field :
    PhiIneq (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => Data_F234.θ'T5)
      (1 / 8) (19 / 20) := by
  intro ρ hρ p hp δ hδ
  have hθ : 0 < Data_F234.θ'T5 := by unfold Data_F234.θ'T5; norm_num
  set θ := Data_F234.θ'T5 with hθdef
  have hη : ∀ i, -1 ≤ δ i / θ ∧ δ i / θ ≤ 1 := by
    intro i
    have := hδ i
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hθ]; linarith
    · rw [div_le_iff₀ hθ]; linarith
  have henv : EnvMem 64 [ρ, p, δ 0 / θ, δ 1 / θ, δ 2 / θ] F234Phi.box0 := by
    simp only [F234Phi.box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 0) (hi := 1707 / 10000) (by norm_num) (by norm_num)
        hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 1 / 8) (hi := 19 / 20) (by norm_num) (by norm_num) hp.1 hp.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 0).1 (hη 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 1).1 (hη 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 2).1 (hη 2).2
  have key := checkA_sound 64 F234Phi.E T F234Phi.box0 chk _ henv
  rw [reify, ← hθdef] at key
  have hy : (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [hy] at key
  exact key

end RevealingRR.CertCheck.AAPhi
