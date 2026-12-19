import RevealingRR.CertCheck
import RevealingRR.F234Interface

/-!
# CertCheck prototype: the field `n4` of `F234.Data`, proved in Lean by the kernel

`N4Ineq (Icc (1113/10000) (1707/10000)) Data_exclusive.centerA (chartθ' (49/100000) 4)`: on the
cube of the design-(a) A tube, `c − p b > 0` and `MS > 0` (a conjunction: a `Goal`). Environment
`[ρ, p, η₀, η₁, η₂]`, `δᵢ = θ(ρ) ηᵢ`. Generated file.
-/

namespace RevealingRR.CertCheck.F234N4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck

set_option linter.style.longLine false

def G : Goal :=
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.div .one (.add .one (.var 0))) 5))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 53) (.nat 100)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) .one) (.sub .one .zero))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 0) (.add (.mul (.var 4) (.var 1)) (.neg .one)) (.var 0)) (.mul (.var 2) (.var 5)))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 1) (.add (.mul (.var 5) (.var 2)) (.neg .one)) (.var 1)) (.mul (.var 3) (.var 7)))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 2) (.add (.mul (.var 6) (.var 3)) (.neg .one)) (.var 2)) (.mul (.var 4) (.var 9)))
  (.and (.pos (.sub (.var 0) (.mul (.var 7) (.var 1))))
  (.pos (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 6) (.mul (.var 7) (.var 1))) (.sub .one (.var 2)))) (.mul (.sub (.var 1) (.var 2)) (.sub (.var 0) (.mul (.var 7) (.var 1)))))))))))))

def box0 : List Ball :=
  [⟨2600990914393046778, 0, 547868298989173684, 0⟩, ⟨1152921504606846976, 0, 1152921504606846977, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf))))) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (ρ p η0 η1 η2 : ℝ) :
    G.holds [ρ, p, η0, η1, η2] ↔
      (let y := Data_exclusive.centerA.Z p ρ + ![chartθ' (49 / 100000) 4 ρ * η0,
          chartθ' (49 / 100000) 4 ρ * η1, chartθ' (49 / 100000) 4 ρ * η2]
       0 < y 2 - p * y 1 ∧ 0 < MS ρ p y) := Iff.rfl

/-- **`F234.Data.n4`, proved in Lean** (no external certificate). -/
theorem n4_field :
    N4Ineq (Icc (1113 / 10000) (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4) := by
  intro ρ hρ p hp δ hδ
  have hθ : 0 < chartθ' (49 / 100000) 4 ρ := by
    unfold chartθ' sChart; have := hρ.1; positivity
  set θ := chartθ' (49 / 100000) 4 ρ with hθdef
  have hη : ∀ i, -1 ≤ δ i / θ ∧ δ i / θ ≤ 1 := by
    intro i
    have := hδ i
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hθ]; linarith
    · rw [div_le_iff₀ hθ]; linarith
  have henv : EnvMem 64 [ρ, p, δ 0 / θ, δ 1 / θ, δ 2 / θ] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 1113 / 10000) (hi := 1707 / 10000) (by norm_num) (by norm_num)
        hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1 / 8) (by norm_num) (by norm_num) hp.1 hp.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 0).1 (hη 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 1).1 (hη 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 2).1 (hη 2).2
  have key := (reify ρ p _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  have hy : (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [← hθdef, hy] at key
  exact key

end RevealingRR.CertCheck.F234N4
