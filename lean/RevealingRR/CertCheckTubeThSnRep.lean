import RevealingRR.CertCheckTubeChart
import RevealingRR.TubeThresholds

set_option linter.style.longLine false

/-!
# Threshold tube Sn: field `boxS.repulsion` of `Tube.Data_thresholds.Certificate`, by the kernel

(H2′) on the bounded chart tube `Sn` (`ρ ∈ (0, 1/7]`, checked on `[0, 1/7]`, `μ = (183/2500)(1 + ρ)`,
`|δᵢ| ≤ s/200`): a ball `Goal` on the literal Lean terms (`Pd2Atoms`), environment `[ρ, t, η₀, η₁]`,
`p = t · chartPmax (3/5) ρ`, `δᵢ = (chartR (1/100) ρ / 2) ηᵢ`; 67 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeThSnRep

open Set RevealingRR.Tube RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def G : Goal :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))
  (.lett (.add (.mul (.var 1) (.var 0)) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 3))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.lett (.div (.mul (.div .one (.nat 100)) (.div .one (.add .one (.var 4)))) (.nat 2))
  (.lett (.add (.hz (Data_thresholds.rowsSn 0) (.var 2) (.var 1)) (.mul (.var 0) (.var 7)))
  (.lett (.add (.hz (Data_thresholds.rowsSn 1) (.var 3) (.var 2)) (.mul (.var 1) (.var 9)))
  (.lett (.mul (.hzD (Data_thresholds.rowsSn 0) (.var 4) (.var 3)) (.var 5))
  (.lett (.mul (.hzD (Data_thresholds.rowsSn 1) (.var 5) (.var 4)) (.var 6))
  (.lett (.add (.add (.sub (.add (.var 3) (.var 9)) (.var 8)) (.mul (.mul (.nat 2) (.var 8)) (.var 3))) (.mul (.mul (.var 8) (.sub .one (.var 8))) (.var 1)))
  (.lett (.div (.add (.add (.sub (.mul (.neg (.sub .one (.var 9))) (.var 2)) (.var 4)) (.mul (.var 9) (.var 3))) (.mul (.mul (.var 9) (.sub .one (.var 9))) (.var 1))) (.nat 2))
  (.lett (.sub (.add (.add (.var 4) (.var 11)) (.mul (.var 10) (.var 5))) (.mul (.sub .one (.var 10)) (.var 2)))
  (.or (.and (.pos (.sub (.sub (.var 2) (.mul (.div (.nat 183) (.nat 2500)) (.add .one (.var 12)))) (.abs (.var 1))))
  (.pos (.sub (.sub (.var 0) (.mul (.div (.nat 183) (.nat 2500)) (.add .one (.var 12)))) (.abs (.var 1)))))
  (.and (.pos (.sub (.var 2) (.mul (.div (.nat 183) (.nat 2500)) (.add .one (.var 12)))))
  (.pos (.sub (.mul (.sub (.var 2) (.mul (.div (.nat 183) (.nat 2500)) (.add .one (.var 12)))) (.sub (.var 0) (.mul (.div (.nat 183) (.nat 2500)) (.add .one (.var 12))))) (.pow (.var 1) 2)))))))))))))))))

def box0 : List Ball :=
  [⟨1317624576693539402, 0, 1317624576693539403, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 1 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf .leaf))) (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))))

theorem chk : checkG 64 G T box0 = true := by decide +kernel

theorem reify (ρ t η0 η1 : ℝ) :
    G.holds [ρ, t, η0, η1] ↔
      Pd2Atoms (symS.J ρ (Data_thresholds.centerSn.Z (t * chartPmax (3 / 5) ρ) ρ +
        ![chartR (1 / 100) ρ / 2 * η0, chartR (1 / 100) ρ / 2 * η1])
        (t * chartPmax (3 / 5) ρ) (Data_thresholds.centerSn.Zp (t * chartPmax (3 / 5) ρ) ρ))
        (chartμ (183 / 2500) ρ) := Iff.rfl

/-- `θ ηᵢ = δᵢ` in two coordinates. -/
theorem eta2_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 2 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ)] : Fin 2 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`Data_thresholds.Certificate.boxS.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 7), ∀ p ∈ Icc 0 (chartPmax (3 / 5) ρ),
    ∀ δ : Fin 2 → ℝ, (∀ i, |δ i| ≤ chartR (1 / 100) ρ / 2) →
      symS.pdTest (symS.J ρ (Data_thresholds.centerSn.Z p ρ + δ) p
        (Data_thresholds.centerSn.Zp p ρ)) (chartμ (183 / 2500) ρ) := by
  intro ρ hρ p hp δ hδ
  have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
  have hφ : 0 < chartPmax (3 / 5) ρ := by unfold chartPmax sChart; positivity
  have hθ : 0 < chartR (1 / 100) ρ / 2 := by unfold chartR sChart; positivity
  set t := p / chartPmax (3 / 5) ρ with ht
  have ht0 : 0 ≤ t := div_nonneg hp.1 hφ.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hφ]; exact hp.2
  have hpt : t * chartPmax (3 / 5) ρ = p := by rw [ht]; field_simp
  have henv : EnvMem 64 [ρ, t, δ 0 / (chartR (1 / 100) ρ / 2), δ 1 / (chartR (1 / 100) ρ / 2)]
      box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0))
      (List.Forall₂.cons (mem_eta hθ (hδ 1)) List.Forall₂.nil)))
    · exact mem_of_bounds (lo := 0) (hi := 1 / 7) (by norm_num) (by norm_num) hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := (reify ρ t _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta2_eq hθ.ne' δ, hpt] at key
  exact pd2_of_atoms key

end RevealingRR.CertCheck.TubeThSnRep
