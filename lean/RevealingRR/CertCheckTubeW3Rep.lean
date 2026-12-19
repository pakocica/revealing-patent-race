import RevealingRR.CertCheckTubeSplit
import RevealingRR.N7bTubeDataSrcNc

set_option linter.style.longLine false

/-!
# W3, field `boxW3.repulsion` of `N7bT.Data_srcnc.Certificate`, by the kernel

(H2′) `symA.pdTest (symA.J ρ (Z + δ) p Z_p) μ` (`GershTest ∨ Sylv3`) for `ρ ∈ [91/100, 2]`,
`p ∈ [0, 19/20]`, `|δᵢ| ≤ R/2`, `μ = 8/5`, `R = 1/1000`: a ball `Goal` on the environment
`[ρ, p, η₀, η₁, η₂]`, `δᵢ = (R/2) ηᵢ`, the strict atoms `TubeCert.Pd3Atoms`; 37 leaves.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeW3Rep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 91) (.nat 100)))) (.sub (.nat 2) (.div (.nat 91) (.nat 100)))) .one)
  (.lett (.add (.hz (rowsW3 0) (.var 1) (.var 0)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 4)))
  (.lett (.add (.hz (rowsW3 1) (.var 2) (.var 1)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 6)))
  (.lett (.add (.hz (rowsW3 2) (.var 3) (.var 2)) (.mul (.div (.div .one (.nat 1000)) (.nat 2)) (.var 8)))
  (.lett (.mul (.hzD (rowsW3 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.mul (.hzD (rowsW3 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 19) (.nat 20))))
  (.lett (.add (.add (.var 5) (.var 8)) (.mul (.var 9) (.var 4)))
  (.lett (.div (.sub (.add (.mul (.neg (.var 10)) (.sub .one (.var 6))) (.mul (.mul (.var 10) (.sub .one (.var 10))) (.var 3))) (.sub .one (.var 5))) (.nat 2))
  (.lett (.div (.add (.mul (.neg (.sub .one (.var 11))) (.var 4)) (.var 5)) (.nat 2))
  (.lett (.add (.add (.add (.var 7) (.var 11)) (.var 8)) (.mul (.mul (.var 12) (.sub .one (.var 12))) (.var 4)))
  (.lett (.div (.add (.sub (.mul (.neg (.sub .one (.var 13))) (.var 5)) (.var 8)) (.mul (.mul (.var 13) (.sub .one (.var 13))) (.var 4))) (.nat 2))
  (.lett (.sub (.add (.add (.var 8) (.var 13)) (.var 10)) (.mul (.sub .one (.var 14)) (.var 5)))
  (.or (.and (.pos (.sub (.sub (.sub (.var 5) (.div (.nat 8) (.nat 5))) (.abs (.var 4))) (.abs (.var 3))))
  (.and (.pos (.sub (.sub (.sub (.var 2) (.div (.nat 8) (.nat 5))) (.abs (.var 4))) (.abs (.var 1))))
  (.pos (.sub (.sub (.sub (.var 0) (.div (.nat 8) (.nat 5))) (.abs (.var 3))) (.abs (.var 1))))))
  (.and (.pos (.sub (.var 5) (.div (.nat 8) (.nat 5))))
  (.and (.pos (.sub (.mul (.sub (.var 5) (.div (.nat 8) (.nat 5))) (.sub (.var 2) (.div (.nat 8) (.nat 5)))) (.pow (.var 4) 2)))
  (.pos (.add (.sub (.mul (.sub (.var 5) (.div (.nat 8) (.nat 5))) (.sub (.mul (.sub (.var 2) (.div (.nat 8) (.nat 5))) (.sub (.var 0) (.div (.nat 8) (.nat 5)))) (.pow (.var 1) 2))) (.mul (.var 4) (.sub (.mul (.var 4) (.sub (.var 0) (.div (.nat 8) (.nat 5)))) (.mul (.var 1) (.var 3))))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.sub (.var 2) (.div (.nat 8) (.nat 5))) (.var 3)))))))))))))))))))))))

def box0 : List Ball :=
  [⟨26840012627247397602, 0, 10053475520171705632, 0⟩, ⟨8762203435012037018, 0, 8762203435012037019, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (ρ p η0 η1 η2 : ℝ) :
    G.holds [ρ, p, η0, η1, η2] ↔
      Pd3Atoms (symA.J ρ ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Z p ρ + ![RW3 / 2 * η0,
        RW3 / 2 * η1, RW3 / 2 * η2]) p ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Zp p ρ))
        μW3 := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.boxW3.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc (91 / 100 : ℝ) (2), ∀ p ∈ Icc 0 ((fun _ => (19 / 20 : ℝ)) ρ),
    ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ (fun _ => RW3) ρ / 2) →
      symA.pdTest (symA.J ρ ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Z p ρ + δ) p
        ((centerPlain rowsW3 (19 / 20) (91 / 100) (2)).Zp p ρ)) ((fun _ => μW3) ρ) := by
  intro ρ hρ p hp δ hδ
  have hθ : (0 : ℝ) < RW3 / 2 := by norm_num [RW3]
  have henv : EnvMem 64 [ρ, p, δ 0 / (RW3 / 2), δ 1 / (RW3 / 2), δ 2 / (RW3 / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0))
      (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2))
        List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 91 / 100) (hi := 2) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 19 / 20) (by norm_num) (by norm_num) hp.1 hp.2
  have key := (reify ρ p _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta3_eq hθ.ne' δ] at key
  exact pd3_of_atoms key

end RevealingRR.CertCheck.TubeW3Rep
