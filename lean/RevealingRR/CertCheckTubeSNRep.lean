import RevealingRR.CertCheckTubeSNRepPart0

set_option linter.style.longLine false

/-!
# SN, field `.repulsion` of `RootBox.Data_rootbox.Certificate.SN_tube_box`, by the kernel

(H2′) `(N7bT.symSEw dSN).pdTest (J ρ (Z + δ) p Z_p) μ` for `ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000)`, `p ∈ [0, p_max]`, `|δᵢ| ≤ R/2`
(`μ = 23/250`, `R = 1/10000`): a ball `Goal` on `[ρ, p, η₀, …]`, `δᵢ = (R/2) ηᵢ`, whose atoms are the strict
weighted Gershgorin rows (`TubeCert.WGersh4Atoms`) of the symmetric part of `D_x h`;
18 leaves in 1 chunk theorems. Generated file.
-/

namespace RevealingRR.CertCheck.TubeSNRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (ρ p η0 η1 η2 η3 : ℝ) :
    G.holds [ρ, p, η0, η1, η2, η3] ↔
      WGersh4Atoms dSN ((N7bT.symSEw dSN).J ρ ((cSN).Z p ρ + ![RSN / 2 * η0, RSN / 2 * η1, RSN / 2 * η2, RSN / 2 * η3]) p
        ((cSN).Zp p ρ)) μSN := Iff.rfl

theorem eta4_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 4 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ), θ * (δ 3 / θ)] : Fin 4 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`RootBox.Data_rootbox.Certificate.SN_tube_box.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ p ∈ Icc 0 ((fun _ => pmaxSN) ρ),
    ∀ δ : Fin 4 → ℝ, (∀ i, |δ i| ≤ (fun _ => RSN) ρ / 2) →
      (N7bT.symSEw dSN).pdTest ((N7bT.symSEw dSN).J ρ ((cSN).Z p ρ + δ) p ((cSN).Zp p ρ))
        ((fun _ => μSN) ρ) := by
  intro ρ hρ p hp δ hδ
  have hθ : (0 : ℝ) < RSN / 2 := by norm_num [RSN]
  have henv : EnvMem 64 [ρ, p, δ 0 / (RSN / 2), δ 1 / (RSN / 2), δ 2 / (RSN / 2), δ 3 / (RSN / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2)) (List.Forall₂.cons (mem_eta hθ (hδ 3)) List.Forall₂.nil)))))
    · exact mem_of_bounds (lo := 1113 / 10000) (hi := 1114 / 10000) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 5174917 / 10000000) (by norm_num) (by norm_num) hp.1 hp.2
  have key := (reify ρ p _ _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta4_eq hθ.ne' δ] at key
  exact wgersh4_of_atoms key

end RevealingRR.CertCheck.TubeSNRep
