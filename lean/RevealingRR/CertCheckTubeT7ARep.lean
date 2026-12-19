import RevealingRR.CertCheckTubeT7ARepPart0

set_option linter.style.longLine false

/-!
# T7A, field `boxT7A.repulsion` of `N7bT.Data_srcnc.Certificate`, by the kernel

(H2′) on the unbounded chart tube T7A (`J = Ici (291 / 200 : ℝ)`, `μ = chartμ μ_z`, `μ_z = 4/5`, `|δᵢ| ≤ R_z s/2`,
`R_z = 1/100`), by `TubeCert.repulsion_chartA`: the positivity tests of `s · J` (polynomial in the chart
variables because `s ρ = 1 − s`) with `μ_z`, a ball `Goal` on the **closed** box `s ∈ [0, 1/2]`
(`ρ = ∞` is the face `s = 0`); 28 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT7ARep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (s t η0 η1 η2 : ℝ) :
    G.holds [s, t, η0, η1, η2] ↔
      Pd3Atoms (JAz s (t * (3 / 5 * s))
        ![hz2 (rowsT7A 0) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) + RzT7A * s / 2 * η0,
          hz2 (rowsT7A 1) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) + RzT7A * s / 2 * η1,
          hz2 (rowsT7A 2) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) + RzT7A * s / 2 * η2]
        ![hz2D (rowsT7A 0) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) * (2 / (3 / 5)),
          hz2D (rowsT7A 1) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) * (2 / (3 / 5)),
          hz2D (rowsT7A 2) (2 * t - 1) ((2 * s - (0) - (1 / 2)) / ((1 / 2) - (0))) * (2 / (3 / 5))]) μzT7A := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.boxT7A.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Ici (291 / 200 : ℝ), ∀ p ∈ Icc 0 (chartPmax (3 / 5) ρ),
    ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ chartR RzT7A ρ / 2) →
      symA.pdTest (symA.J ρ ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Z p ρ + δ) p ((centerChart rowsT7A (3 / 5) (0) (1 / 2)).Zp p ρ)) (chartμ μzT7A ρ) := by
  refine repulsion_chartA rowsT7A (sK := 1 / 2) (centerChart_form rowsT7A _ _ _) (centerChart_formD rowsT7A _ _ _) (by norm_num)
    (by norm_num [RzT7A]) (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
    (fun ρ hρ => by
    have h := mem_Ici.1 hρ
    unfold sChart
    rw [div_le_iff₀ (by linarith)]
    linarith) fun s t η0 η1 η2 hs0 hs1 ht0 ht1 h0 h1 h2 => ?_
  have henv : EnvMem 64 [s, t, η0, η1, η2] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_etaBall h0) (List.Forall₂.cons (mem_etaBall h1) (List.Forall₂.cons (mem_etaBall h2) List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 0) (hi := 1 / 2) (by norm_num) (by norm_num) hs0 hs1
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  exact (reify s t η0 η1 η2).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT7ARep
