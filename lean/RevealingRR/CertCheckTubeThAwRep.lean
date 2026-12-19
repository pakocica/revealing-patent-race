import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeThresholds

set_option linter.style.longLine false

/-!
# Threshold tube Aw: field `boxA.repulsion` of `Tube.Data_thresholds.Certificate`, by the kernel

(H2′) on a bounded chart tube (`ρ ∈ [1/10, 19/100]`, `μ = (403/1000)(1 + ρ)`, `|δᵢ| ≤ s/200`): a ball
`Goal` on the literal Lean terms, environment `[ρ, t, η₀, η₁, η₂]`, `p = t · chartPmax (1/2) ρ`,
`δᵢ = (chartR (1/100) ρ / 2) ηᵢ`; 14 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeThAwRep

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.var 1) (.mul (.div .one (.nat 2)) (.div .one (.add .one (.var 0)))))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div .one (.nat 2)))
  (.lett (.add (.mul (.var 1) (.var 0)) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 3))) (.div (.nat 100) (.nat 119))) (.div (.nat 10) (.nat 11))) (.sub (.div (.nat 10) (.nat 11)) (.div (.nat 100) (.nat 119))))
  (.lett (.div (.mul (.div .one (.nat 100)) (.div .one (.add .one (.var 4)))) (.nat 2))
  (.lett (.add (.hz (Data_thresholds.rowsAw 0) (.var 2) (.var 1)) (.mul (.var 0) (.var 7)))
  (.lett (.add (.hz (Data_thresholds.rowsAw 1) (.var 3) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.add (.hz (Data_thresholds.rowsAw 2) (.var 4) (.var 3)) (.mul (.var 2) (.var 11)))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 0) (.var 5) (.var 4)) (.var 6))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 1) (.var 6) (.var 5)) (.var 7))
  (.lett (.mul (.hzD (Data_thresholds.rowsAw 2) (.var 7) (.var 6)) (.var 8))
  (.lett (.add (.add (.var 5) (.var 11)) (.mul (.var 10) (.var 4)))
  (.lett (.div (.sub (.add (.mul (.neg (.var 11)) (.sub .one (.var 6))) (.mul (.mul (.var 11) (.sub .one (.var 11))) (.var 3))) (.sub .one (.var 5))) (.nat 2))
  (.lett (.div (.add (.mul (.neg (.sub .one (.var 12))) (.var 4)) (.var 5)) (.nat 2))
  (.lett (.add (.add (.add (.var 7) (.var 14)) (.var 8)) (.mul (.mul (.var 13) (.sub .one (.var 13))) (.var 4)))
  (.lett (.div (.add (.sub (.mul (.neg (.sub .one (.var 14))) (.var 5)) (.var 8)) (.mul (.mul (.var 14) (.sub .one (.var 14))) (.var 4))) (.nat 2))
  (.lett (.sub (.add (.add (.var 8) (.var 16)) (.var 10)) (.mul (.sub .one (.var 15)) (.var 5)))
  (.or (.and (.pos (.sub (.sub (.sub (.var 5) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.abs (.var 4))) (.abs (.var 3))))
  (.and (.pos (.sub (.sub (.sub (.var 2) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.abs (.var 4))) (.abs (.var 1))))
  (.pos (.sub (.sub (.sub (.var 0) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.abs (.var 3))) (.abs (.var 1))))))
  (.and (.pos (.sub (.var 5) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))))
  (.and (.pos (.sub (.mul (.sub (.var 5) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.sub (.var 2) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17))))) (.pow (.var 4) 2)))
  (.pos (.add (.sub (.mul (.sub (.var 5) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.sub (.mul (.sub (.var 2) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.sub (.var 0) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17))))) (.pow (.var 1) 2))) (.mul (.var 4) (.sub (.mul (.var 4) (.sub (.var 0) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17))))) (.mul (.var 1) (.var 3))))) (.mul (.var 3) (.sub (.mul (.var 4) (.var 1)) (.mul (.sub (.var 2) (.mul (.div (.nat 403) (.nat 1000)) (.add .one (.var 17)))) (.var 3))))))))))))))))))))))))))

def box0 : List Ball :=
  [⟨2674777890687884985, 0, 830103483316929824, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (ρ t η0 η1 η2 : ℝ) :
    G.holds [ρ, t, η0, η1, η2] ↔
      Pd3Atoms (symA.J ρ (Data_thresholds.centerAw.Z (t * chartPmax (1 / 2) ρ) ρ +
        ![chartR (1 / 100) ρ / 2 * η0, chartR (1 / 100) ρ / 2 * η1, chartR (1 / 100) ρ / 2 * η2])
        (t * chartPmax (1 / 2) ρ) (Data_thresholds.centerAw.Zp (t * chartPmax (1 / 2) ρ) ρ))
        (chartμ (403 / 1000) ρ) := Iff.rfl

/-- **`Data_thresholds.Certificate.boxA.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc (1 / 10 : ℝ) (19 / 100), ∀ p ∈ Icc 0 (chartPmax (1 / 2) ρ),
    ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ chartR (1 / 100) ρ / 2) →
      symA.pdTest (symA.J ρ (Data_thresholds.centerAw.Z p ρ + δ) p
        (Data_thresholds.centerAw.Zp p ρ)) (chartμ (403 / 1000) ρ) := by
  intro ρ hρ p hp δ hδ
  have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
  have hφ : 0 < chartPmax (1 / 2) ρ := by unfold chartPmax sChart; positivity
  have hθ : 0 < chartR (1 / 100) ρ / 2 := by unfold chartR sChart; positivity
  set t := p / chartPmax (1 / 2) ρ with ht
  have ht0 : 0 ≤ t := div_nonneg hp.1 hφ.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hφ]; exact hp.2
  have hpt : t * chartPmax (1 / 2) ρ = p := by rw [ht]; field_simp
  have henv : EnvMem 64 [ρ, t, δ 0 / (chartR (1 / 100) ρ / 2), δ 1 / (chartR (1 / 100) ρ / 2),
      δ 2 / (chartR (1 / 100) ρ / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0))
      (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2))
        List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 1 / 10) (hi := 19 / 100) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := (reify ρ t _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta3_eq hθ.ne' δ, hpt] at key
  exact pd3_of_atoms key

end RevealingRR.CertCheck.TubeThAwRep
