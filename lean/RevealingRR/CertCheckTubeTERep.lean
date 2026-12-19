import RevealingRR.CertCheckTubeTERepPart0

set_option linter.style.longLine false

/-!
# TE: field `boxTE.repulsion` of `N7bT.Data_stage2.Certificate`, by the kernel

(H2′) for the C¹ tube `TE` (system `symAE`, `GershTest`, `6 × 6`, `μ = 13/20`, `|δᵢ| ≤ R/2 = 1/2000`) on
`ρ ∈ [171/200, 37/40]`, `p ∈ [0, 19/20]`: a ball `Goal` on the literal Lean terms (`DhAE` transcribed),
environment `[ρ, p, η₀, …, η₅]`, `δᵢ = (R/2) ηᵢ`, the six strict rows of `gersh6_of`;
3 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeTERep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

/-- The six strict Gershgorin rows of `gersh6_of`. -/
def Gersh6Atoms (M : Fin 6 → Fin 6 → ℝ) (μ : ℝ) : Prop :=
  (0 < M 0 0 - μ - |M 0 1| - |M 0 2| - |M 0 3| - |M 0 4| - |M 0 5|) ∧ (0 < M 1 1 - μ - |M 1 0| - |M 1 2| - |M 1 3| - |M 1 4| - |M 1 5|) ∧ (0 < M 2 2 - μ - |M 2 0| - |M 2 1| - |M 2 3| - |M 2 4| - |M 2 5|) ∧ (0 < M 3 3 - μ - |M 3 0| - |M 3 1| - |M 3 2| - |M 3 4| - |M 3 5|) ∧ (0 < M 4 4 - μ - |M 4 0| - |M 4 1| - |M 4 2| - |M 4 3| - |M 4 5|) ∧ (0 < M 5 5 - μ - |M 5 0| - |M 5 1| - |M 5 2| - |M 5 3| - |M 5 4|)

theorem reify (ρ p η0 η1 η2 η3 η4 η5 : ℝ) :
    G.holds [ρ, p, η0, η1, η2, η3, η4, η5] ↔
      Gersh6Atoms (symAE.J ρ (Data_stage2.centerTE.Z p ρ + ![Data_stage2.RFTE ρ / 2 * η0, Data_stage2.RFTE ρ / 2 * η1, Data_stage2.RFTE ρ / 2 * η2, Data_stage2.RFTE ρ / 2 * η3, Data_stage2.RFTE ρ / 2 * η4, Data_stage2.RFTE ρ / 2 * η5]) p (Data_stage2.centerTE.Zp p ρ)) (Data_stage2.μFTE ρ) := Iff.rfl

/-- `θ ηᵢ = δᵢ` (six coordinates). -/
theorem eta6_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 6 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ), θ * (δ 3 / θ), θ * (δ 4 / θ), θ * (δ 5 / θ)] :
      Fin 6 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`Data_stage2.Certificate.boxTE.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Data_stage2.JTE, ∀ p ∈ Icc 0 (Data_stage2.pmaxFTE ρ),
    ∀ δ : Fin 6 → ℝ, (∀ i, |δ i| ≤ Data_stage2.RFTE ρ / 2) →
      symAE.pdTest (symAE.J ρ (Data_stage2.centerTE.Z p ρ + δ) p (Data_stage2.centerTE.Zp p ρ)) (Data_stage2.μFTE ρ) := by
  intro ρ hρ p hp δ hδ
  have hθ : (0 : ℝ) < Data_stage2.RFTE ρ / 2 := by norm_num [Data_stage2.RFTE, Data_stage2.RTE]
  have henv : EnvMem 64 [ρ, p, δ 0 / (Data_stage2.RFTE ρ / 2), δ 1 / (Data_stage2.RFTE ρ / 2), δ 2 / (Data_stage2.RFTE ρ / 2), δ 3 / (Data_stage2.RFTE ρ / 2), δ 4 / (Data_stage2.RFTE ρ / 2), δ 5 / (Data_stage2.RFTE ρ / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1)) (List.Forall₂.cons (mem_eta hθ (hδ 2)) (List.Forall₂.cons (mem_eta hθ (hδ 3)) (List.Forall₂.cons (mem_eta hθ (hδ 4)) (List.Forall₂.cons (mem_eta hθ (hδ 5)) List.Forall₂.nil)))))))
    · exact mem_of_bounds (lo := 171 / 200) (hi := 37 / 40)
        (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 19 / 20) (by norm_num) (by norm_num)
        hp.1 hp.2
  have key := (reify ρ p _ _ _ _ _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta6_eq hθ.ne' δ] at key
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := key
  exact gersh6_of h0 h1 h2 h3 h4 h5

end RevealingRR.CertCheck.TubeTERep
