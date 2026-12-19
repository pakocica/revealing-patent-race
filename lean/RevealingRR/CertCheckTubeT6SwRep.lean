import RevealingRR.CertCheckTubeT6SwRepPart0

set_option linter.style.longLine false

/-!
# T6S_w: field `boxT6S_w.repulsion` of `N7bT.Data_stage2.Certificate`, by the kernel

(H2′) on the bounded chart tube `T6S_w` (`ρ ∈ [171 / 200, 37 / 40]`, `μ = (11 / 25)(1 + ρ)`,
`|δᵢ| ≤ chartR (1/10000) ρ / 2`): a ball `Goal` on the literal Lean terms, environment `[ρ, t, η…]`,
`p = t · chartPmax (3/5) ρ`, `δᵢ = (chartR (1/10000) ρ / 2) ηᵢ`; 5 leaves. Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_wRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (ρ t η0 η1 : ℝ) :
    G.holds [ρ, t, η0, η1] ↔
      Pd2Atoms (symS.J ρ ((centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w).Z (t * chartPmax Data_stage2.qmaxT6S_w ρ) ρ +
        ![chartR Data_stage2.RzT6S_w ρ / 2 * η0, chartR Data_stage2.RzT6S_w ρ / 2 * η1])
        (t * chartPmax Data_stage2.qmaxT6S_w ρ) ((centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w).Zp (t * chartPmax Data_stage2.qmaxT6S_w ρ) ρ))
        (chartμ Data_stage2.μzT6S_w ρ) := Iff.rfl

/-- `θ ηᵢ = δᵢ` (two coordinates). -/
theorem eta2_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 2 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ)] : Fin 2 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- **`N7bT.Data_stage2.Certificate.boxT6S_w.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Icc Data_stage2.ρaT6S_w Data_stage2.ρbT6S_w, ∀ p ∈ Icc 0 (chartPmax Data_stage2.qmaxT6S_w ρ),
    ∀ δ : Fin 2 → ℝ, (∀ i, |δ i| ≤ chartR Data_stage2.RzT6S_w ρ / 2) →
      symS.pdTest (symS.J ρ ((centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w).Z p ρ + δ) p ((centerChart Data_stage2.rowsT6S_w Data_stage2.qmaxT6S_w Data_stage2.saT6S_w Data_stage2.sbT6S_w).Zp p ρ)) (chartμ Data_stage2.μzT6S_w ρ) := by
  intro ρ hρ p hp δ hδ
  have hρ1 : (171 / 200 : ℝ) ≤ ρ := hρ.1
  have hρ2 : ρ ≤ (37 / 40 : ℝ) := hρ.2
  have h1 : (0 : ℝ) < 1 + ρ := by linarith
  have hφ : 0 < chartPmax Data_stage2.qmaxT6S_w ρ := by
    unfold chartPmax sChart Data_stage2.qmaxT6S_w; positivity
  have hθ : 0 < chartR Data_stage2.RzT6S_w ρ / 2 := by unfold chartR sChart Data_stage2.RzT6S_w; positivity
  set t := p / chartPmax Data_stage2.qmaxT6S_w ρ with ht
  have ht0 : 0 ≤ t := div_nonneg hp.1 hφ.le
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hφ]; exact hp.2
  have hpt : t * chartPmax Data_stage2.qmaxT6S_w ρ = p := by rw [ht]; field_simp
  have henv : EnvMem 64 [ρ, t, δ 0 / (chartR Data_stage2.RzT6S_w ρ / 2), δ 1 / (chartR Data_stage2.RzT6S_w ρ / 2)] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1)) List.Forall₂.nil)))
    · exact mem_of_bounds (lo := 171 / 200) (hi := 37 / 40) (by norm_num) (by norm_num) hρ1 hρ2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := (reify ρ t _ _).1 (checkG_sound 64 G T box0 chk _ henv)
  rw [eta2_eq hθ.ne' δ, hpt] at key
  exact pd2_of_atoms key

end RevealingRR.CertCheck.TubeT6S_wRep
