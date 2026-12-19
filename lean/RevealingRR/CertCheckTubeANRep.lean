import RevealingRR.CertCheckTubeANRepPart0

set_option linter.style.longLine false

/-!
# AN, field `.repulsion` of `RootBox.Data_rootbox.Certificate.AN_tube_box`, by the kernel

(H2′) `(N7bT.symAEw dAN).pdTest (J ρ (Z + δ) p Z_p) μ` for `ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000)`, `p ∈ [0, p_max]`, `|δᵢ| ≤ R/2`
(`μ = 11/50`, `R = 1/10000`): a ball `Goal` on `[ρ, p, η₀, …]`, `δᵢ = (R/2) ηᵢ`, whose atoms are the strict
weighted Gershgorin rows (`TubeCert.WGersh6Atoms`) of the symmetric part of `D_x h`;
9 leaves in 1 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeANRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (ρ p η0 η1 η2 η3 η4 η5 : ℝ) :
    G.holds [ρ, p, η0, η1, η2, η3, η4, η5] ↔
      WGersh6Atoms dAN ((N7bT.symAEw dAN).J ρ ((cAN).Z p ρ + ![RAN / 2 * η0, RAN / 2 * η1, RAN / 2 * η2, RAN / 2 * η3, RAN / 2 * η4, RAN / 2 * η5]) p
        ((cAN).Zp p ρ)) μAN := Iff.rfl

theorem eta6_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 6 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ), θ * (δ 3 / θ), θ * (δ 4 / θ), θ * (δ 5 / θ)] : Fin 6 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`RootBox.Data_rootbox.Certificate.AN_tube_box.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ p ∈ Icc 0 ((fun _ => pmaxAN) ρ),
    ∀ δ : Fin 6 → ℝ, (∀ i, |δ i| ≤ (fun _ => RAN) ρ / 2) →
      (N7bT.symAEw dAN).pdTest ((N7bT.symAEw dAN).J ρ ((cAN).Z p ρ + δ) p ((cAN).Zp p ρ))
        ((fun _ => μAN) ρ) := by
  intro ρ hρ p hp δ hδ
  have hθ : (0 : ℝ) < RAN / 2 := by norm_num [RAN]
  have henv : EnvMem 64 [ρ, p, δ 0 / (RAN / 2), δ 1 / (RAN / 2), δ 2 / (RAN / 2), δ 3 / (RAN / 2), δ 4 / (RAN / 2), δ 5 / (RAN / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2)) (List.Forall₂.cons (mem_eta hθ (hδ 3)) (List.Forall₂.cons (mem_eta hθ (hδ 4)) (List.Forall₂.cons (mem_eta hθ (hδ 5)) List.Forall₂.nil)))))))
    · exact mem_of_bounds (lo := 1113 / 10000) (hi := 1114 / 10000) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 4083547 / 10000000) (by norm_num) (by norm_num) hp.1 hp.2
  have key := (reify ρ p _ _ _ _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta6_eq hθ.ne' δ] at key
  exact wgersh6_of_atoms key

end RevealingRR.CertCheck.TubeANRep
