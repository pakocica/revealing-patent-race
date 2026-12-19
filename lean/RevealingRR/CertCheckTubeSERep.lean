import RevealingRR.CertCheckTubeSERepPart0

set_option linter.style.longLine false

/-!
# SE, field `.repulsion` of `N7bT.Data_rhox.Certificate.boxSE`, by the kernel

(H2′) `(symSE).pdTest (J ρ (Z + δ) p Z_p) μ` for `ρ ∈ Icc (7 / 5 : ℝ) (3 / 2)`, `p ∈ [0, p_max]`, `|δᵢ| ≤ R/2`
(`μ = 4/5`, `R = 1/1000`): a ball `Goal` on `[ρ, p, η₀, …]`, `δᵢ = (R/2) ηᵢ`, whose atoms are the strict
Gershgorin rows (`TubeCert.Gersh4Atoms`) of the symmetric part of `D_x h`;
2 leaves in 1 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeSERep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (ρ p η0 η1 η2 η3 : ℝ) :
    G.holds [ρ, p, η0, η1, η2, η3] ↔
      Gersh4Atoms ((symSE).J ρ ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Z p ρ + ![RSE / 2 * η0, RSE / 2 * η1, RSE / 2 * η2, RSE / 2 * η3]) p
        ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Zp p ρ)) μSE := Iff.rfl

theorem eta4_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 4 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ), θ * (δ 3 / θ)] : Fin 4 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`N7bT.Data_rhox.Certificate.boxSE.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc (7 / 5 : ℝ) (3 / 2), ∀ p ∈ Icc 0 ((fun _ => 1 / 4) ρ),
    ∀ δ : Fin 4 → ℝ, (∀ i, |δ i| ≤ (fun _ => RSE) ρ / 2) →
      (symSE).pdTest ((symSE).J ρ ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Z p ρ + δ) p ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Zp p ρ))
        ((fun _ => μSE) ρ) := by
  intro ρ hρ p hp δ hδ
  have hθ : (0 : ℝ) < RSE / 2 := by norm_num [RSE]
  have henv : EnvMem 64 [ρ, p, δ 0 / (RSE / 2), δ 1 / (RSE / 2), δ 2 / (RSE / 2), δ 3 / (RSE / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2)) (List.Forall₂.cons (mem_eta hθ (hδ 3)) List.Forall₂.nil)))))
    · exact mem_of_bounds (lo := 7 / 5) (hi := 3 / 2) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1 / 4) (by norm_num) (by norm_num) hp.1 hp.2
  have key := (reify ρ p _ _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta4_eq hθ.ne' δ] at key
  exact gersh4_of_atoms key

end RevealingRR.CertCheck.TubeSERep
