import RevealingRR.CertCheck
import RevealingRR.F234Interface

/-!
# CertCheck prototype: the field `sigma` of `F234.Data`, proved in Lean by the kernel

`F234.Data.sigma` is `SigmaZeroIneq (Ioc 0 (1707/10000)) Data_exclusive.centerA
(chartθ' (49/100000) 4)`: `σ^{1,A}(0) > 0` on the cube of the design-(a) A tube at `p = 0`.
Here it is a Lean theorem: the expression `E` (generated, with environment `[ρ, η₀, η₁]`,
`δᵢ = θ(ρ) ηᵢ`) is checked positive on the leaves of the bisection tree `T` by `CertCheck.check`,
run by the kernel (`decide +kernel`); `reify` (by `rfl`) identifies `E` with the Lean statement.
-/

namespace RevealingRR.CertCheck.F234Sigma

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck

set_option linter.style.longLine false

def E : Ex :=
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.div .one (.add .one (.var 0))) 5))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 53) (.nat 100)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) .one) (.sub .one .zero))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 0) (.add (.mul .zero (.var 1)) (.neg .one)) (.var 0)) (.mul (.var 2) (.var 4)))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 1) (.add (.mul .zero (.var 2)) (.neg .one)) (.var 1)) (.mul (.var 3) (.var 6)))
  (.sub (.mul (.div .one (.nat 2)) (.pow (.var 1) 2)) (.mul (.add (.var 5) (.mul .zero (.var 0))) (.sub .one (.var 1)))))))))

def T : Tree :=
  (.node 0 .leaf .leaf)

def box0 : List Ball :=
  [⟨1574429606691110231, 0, 1574429606691110232, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

theorem chk : check 64 E T box0 = true := by decide +kernel

theorem reify (ρ η0 η1 : ℝ) :
    E.eval [ρ, η0, η1] =
      sigmaI ρ (Data_exclusive.centerA.Z 0 ρ 0 + chartθ' (49 / 100000) 4 ρ * η0)
        (Data_exclusive.centerA.Z 0 ρ 1 + chartθ' (49 / 100000) 4 ρ * η1) := rfl

/-- **`F234.Data.sigma`, proved in Lean** (no external certificate). -/
theorem sigma_field :
    SigmaZeroIneq (Ioc 0 (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4) := by
  intro ρ hρ δ hδ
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
  have henv : EnvMem 64 [ρ, δ 0 / θ, δ 1 / θ] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    · exact mem_of_bounds (lo := 0) (hi := 1707 / 10000) (by norm_num) (by norm_num) hρ.1.le hρ.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 0).1 (hη 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 1).1 (hη 1).2
  have key := check_sound 64 E T box0 chk _ henv
  rw [reify] at key
  have e0 : θ * (δ 0 / θ) = δ 0 := by field_simp
  have e1 : θ * (δ 1 / θ) = δ 1 := by field_simp
  rw [e0, e1] at key
  exact key

end RevealingRR.CertCheck.F234Sigma
