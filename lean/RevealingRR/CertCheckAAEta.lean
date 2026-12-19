import RevealingRR.CertCheckAA
import RevealingRR.F234Interface

/-!
# The field `eta` of `F234.Data`, proved in Lean by the kernel with affine arithmetic

`EtaIneq (Icc (1113/10000) (1707/10000)) Data_exclusive.centerA (chartθ' (49/100000) 4)`: on the
cube of the design-(a) A tube, for `p ∈ [0, 1/8]`, `etaPS ρ p y > 0` (H_g, a rational function with
the 25 named state forms of `F234.etaPS` as shared `let`s; every denominator is enclosed away from
`0` by the checker). Environment `[ρ, p, η₀, η₁, η₂]`, `δᵢ = θ(ρ) ηᵢ`. 94 leaf boxes of affine
arithmetic (one `decide +kernel`); plain balls needed more than 307,000.
Generated file.
-/

namespace RevealingRR.CertCheck.AAEta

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
  (.lett (.sub (.add (.mul (.var 7) (.var 2)) (.mul (.add (.var 11) (.mul (.var 12) (.var 6))) (.var 2))) (.mul (.add (.var 6) (.mul (.var 12) (.var 1))) (.sub .one (.var 7))))
  (.lett (.add (.neg (.sub (.var 6) (.mul (.var 13) (.var 7)))) (.mul (.sub .one (.var 13)) (.sub (.var 1) (.add (.var 7) (.mul (.var 13) (.var 2))))))
  (.lett (.div (.sub (.mul (.var 1) (.var 5)) (.mul (.var 6) (.var 0))) (.pow (.var 5) 2))
  (.lett (.sub (.mul (.sub .one (.var 15)) (.var 5)) (.sub (.var 9) (.var 10)))
  (.lett (.div (.sub (.var 10) (.var 11)) (.var 0))
  (.lett (.sub (.sub (.div (.pow (.var 12) 2) (.nat 2)) (.mul (.var 16) (.sub .one (.var 12)))) (.mul (.mul (.var 17) (.var 12)) (.sub .one (.var 11))))
  (.lett (.div (.var 0) (.sub (.var 12) (.var 13)))
  (.lett (.sub (.sub .one (.var 14)) (.var 0))
  (.lett (.sub (.add (.neg (.var 10)) (.mul (.sub .one (.var 20)) (.var 5))) (.sub (.var 9) (.var 10)))
  (.lett (.div (.sub (.mul (.sub (.var 10) (.var 11)) (.var 5)) (.mul (.sub (.var 15) (.var 16)) (.var 0))) (.pow (.var 5) 2))
  (.lett (.sub (.add (.mul (.var 17) (.var 12)) (.mul (.var 21) (.var 12))) (.sub (.add (.mul (.var 17) (.sub .one (.var 16))) (.mul (.mul (.var 22) (.var 12)) (.sub .one (.var 16)))) (.mul (.mul (.var 22) (.var 17)) (.var 11))))
  (.lett (.div (.sub (.mul (.var 0) (.sub (.var 17) (.var 18))) (.mul (.var 5) (.sub (.var 12) (.var 13)))) (.pow (.sub (.var 17) (.var 18)) 2))
  (.lett (.sub (.neg (.var 14)) (.var 0))
  (.lett (.add (.var 5) (.div (.sub (.sub (.sub .one (.var 20)) (.var 5)) (.mul (.var 25) (.var 20))) (.add (.var 8) .one)))
  (.lett (.add (.var 1) (.div (.sub (.mul (.sub (.sub (.sub (.neg (.var 16)) (.var 1)) (.var 21)) (.mul (.var 26) (.var 16))) (.add (.var 9) .one)) (.mul (.sub (.sub (.sub .one (.var 21)) (.var 6)) (.mul (.var 26) (.var 21))) (.var 4))) (.pow (.add (.var 9) .one) 2)))
  (.lett (.sub (.sub .one (.var 22)) (.mul (.sub .one (.var 27)) (.var 17)))
  (.lett (.sub (.sub .one (.var 23)) (.var 2))
  (.lett (.div (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 24) 2)) (.mul (.add (.var 28) (.var 0)) (.sub .one (.var 24)))) (.mul (.sub (.var 0) (.mul (.var 29) (.var 24))) (.var 1))) (.sub (.var 1) (.sub .one (.var 23))))
  (.lett (.sub (.sub (.var 1) (.mul (.var 30) (.var 25))) (.var 0))
  (.lett (.div (.neg (.sub (.add (.div (.pow (.var 2) 2) (.nat 2)) (.mul (.var 1) (.sub (.sub .one (.var 25)) (.var 24)))) (.mul (.add (.add (.var 30) (.var 1)) (.mul (.var 31) (.var 26))) (.var 5)))) (.mul (.sub .one (.var 31)) (.var 0)))
  (.sub (.var 0) (.var 5)))))))))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨2600990914393046778, 0, 547868298989173684, 0⟩, ⟨1152921504606846976, 0, 1152921504606846977, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))

theorem chk : checkA 64 E T box0 = true := by decide +kernel

set_option maxRecDepth 20000 in
theorem reify (ρ p η0 η1 η2 : ℝ) :
    E.eval [ρ, p, η0, η1, η2] =
      (let y := Data_exclusive.centerA.Z p ρ + ![chartθ' (49 / 100000) 4 ρ * η0,
          chartθ' (49 / 100000) 4 ρ * η1, chartθ' (49 / 100000) 4 ρ * η2]
       etaPS ρ p (y 0) (y 1) (y 2)) := rfl

/-- **`F234.Data.eta`, proved in Lean by affine arithmetic** (no external certificate). -/
theorem eta_field :
    EtaIneq (Icc (1113 / 10000) (1707 / 10000)) Data_exclusive.centerA
      (chartθ' (49 / 100000) 4) := by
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
  have key := checkA_sound 64 E T box0 chk _ henv
  rw [reify, ← hθdef] at key
  have hy : (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [hy] at key
  exact key

end RevealingRR.CertCheck.AAEta
