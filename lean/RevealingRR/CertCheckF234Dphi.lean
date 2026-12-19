import RevealingRR.CertCheckAA
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

/-!
# The field `dphi` of `F234.Data`, proved in Lean by the kernel with affine arithmetic

`DPhiIneq (Ioc 0 (1707/10000)) Data_exclusive.centerA (chartθ' (49/10⁵) 4)` (F4, P1): `Φ′ > 0` on
`[0, 1/8]` on the cube of the design-(a) A tube (`dPhiS`, rational; denominators `F^p`, `b − a`
enclosed away from `0` by the checker). Environment `[ρ, p, η₀, η₁, η₂]`, `δᵢ = θ(ρ) ηᵢ`; closed
box `ρ ∈ [0, 0.1707]`.

Generated file (witness, reification and glue): 33 leaf boxes of affine arithmetic
(`CertCheckAA.lean`), one `decide +kernel`. Soundness: `checkA_sound` /
`checkGA_sound`; a wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.AADphi

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def E : Ex :=
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.div .one (.add .one (.var 0))) 5))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 53) (.nat 100)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) .one) (.sub .one .zero))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 0) (.add (.mul (.var 4) (.var 1)) (.neg .one)) (.var 0)) (.mul (.var 2) (.var 5)))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 1) (.add (.mul (.var 5) (.var 2)) (.neg .one)) (.var 1)) (.mul (.var 3) (.var 7)))
  (.lett (.add (.hz (Tube.Data_exclusive.rowsA 2) (.add (.mul (.var 6) (.var 3)) (.neg .one)) (.var 2)) (.mul (.var 4) (.var 9)))
  (.lett (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 6) (.mul (.var 7) (.var 1))) (.sub .one (.var 2))))
  (.lett (.mul (.sub .one (.var 8)) (.sub (.var 1) (.mul (.var 8) (.var 2))))
  (.lett (.div (.var 1) (.var 0))
  (.lett (.div (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 9) (.var 5)) (.sub .one (.var 4)))) (.var 1))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 5) 2))) (.mul (.add (.var 10) (.var 6)) (.var 4))) (.var 2))
  (.lett (.add (.sub (.mul (.var 7) (.var 2)) (.mul (.add (.var 6) (.mul (.var 12) (.var 1))) (.sub .one (.var 7)))) (.mul (.add (.var 11) (.mul (.var 12) (.var 6))) (.var 2)))
  (.lett (.div (.sub (.mul (.var 0) (.sub (.var 7) (.var 8))) (.mul (.var 5) (.sub (.var 2) (.var 3)))) (.pow (.sub (.var 7) (.var 8)) 2))
  (.lett (.add (.sub (.sub .one (.var 9)) (.mul (.var 14) (.var 4))) (.var 0))
  (.lett (.div (.var 7) (.sub (.var 9) (.var 10)))
  (.lett (.add (.var 16) (.var 0))
  (.lett (.add (.mul (.var 17) (.sub .one (.var 12))) (.var 1))
  (.sub (.sub (.add (.add (.mul (.var 1) (.add .one (.var 4))) (.mul (.var 3) (.sub (.sub .one (.var 12)) (.var 11)))) (.mul (.var 0) (.sub (.neg (.var 7)) (.var 6)))) (.mul (.add (.add (.var 3) (.var 13)) (.mul (.var 18) (.var 8))) (.sub (.sub .one (.var 13)) (.var 1)))) (.mul (.add (.add (.var 17) (.var 0)) (.mul (.var 18) (.var 13))) (.sub (.neg (.var 8)) (.add .one (.var 4))))))))))))))))))))))

def box0 : List Ball :=
  [⟨1574429606691110231, 0, 1574429606691110232, 0⟩, ⟨1152921504606846976, 0, 1152921504606846977, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem chk : checkA 64 E T box0 = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem reify (ρ p η0 η1 η2 : ℝ) :
    E.eval [ρ, p, η0, η1, η2] =
      (let y := Data_exclusive.centerA.Z p ρ + ![chartθ' (49 / 100000) 4 ρ * η0,
          chartθ' (49 / 100000) 4 ρ * η1, chartθ' (49 / 100000) 4 ρ * η2]
       dPhiS ρ p (y 0) (y 1) (y 2)) := rfl

/-- **`F234.Data.dphi`, proved in Lean by affine arithmetic** (no external certificate). -/
theorem dphi_field :
    DPhiIneq (Ioc 0 (1707 / 10000)) Data_exclusive.centerA (chartθ' (49 / 100000) 4) := by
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
    · exact mem_of_bounds (lo := 0) (hi := 1707 / 10000) (by norm_num) (by norm_num)
        hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1 / 8) (by norm_num) (by norm_num) hp.1 hp.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 0).1 (hη 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 1).1 (hη 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 2).1 (hη 2).2
  have key := checkA_sound 64 E T box0 chk _ henv
  rw [reify, ← hθdef] at key
  have hy : (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [hy] at key
  exact key

end RevealingRR.CertCheck.AADphi
