import RevealingRR.CertCheckTubeExARepPart0

set_option linter.style.longLine false

/-!
# ExA, field `boxA.repulsion` of `Tube.Data_exclusive.Certificate`, by the kernel

(H2′) on the unbounded chart tube ExA (`J = Ioi (0 : ℝ)`, `μ = chartμ μ_z`, `μ_z = 273/1000`, `|δᵢ| ≤ R_z s/2`,
`R_z = 1/100`), by `TubeCert.repulsion_chartA`: the positivity tests of `s · J` (polynomial in the chart
variables because `s ρ = 1 − s`) with `μ_z`, a ball `Goal` on the **closed** box `s ∈ [0, 1]`
(`ρ = ∞` is the face `s = 0`); 37 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeExARep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (s t η0 η1 η2 : ℝ) :
    G.holds [s, t, η0, η1, η2] ↔
      Pd3Atoms (JAz s (t * (53 / 100 * s))
        ![hz2 (Data_exclusive.rowsA 0) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) + (1 / 100) * s / 2 * η0,
          hz2 (Data_exclusive.rowsA 1) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) + (1 / 100) * s / 2 * η1,
          hz2 (Data_exclusive.rowsA 2) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) + (1 / 100) * s / 2 * η2]
        ![hz2D (Data_exclusive.rowsA 0) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) * (2 / (53 / 100)),
          hz2D (Data_exclusive.rowsA 1) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) * (2 / (53 / 100)),
          hz2D (Data_exclusive.rowsA 2) (2 * t - 1) ((2 * s - (0) - (1)) / ((1) - (0))) * (2 / (53 / 100))]) (273 / 1000) := Iff.rfl

/-- **`Tube.Data_exclusive.Certificate.boxA.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ),
    ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ chartR (1 / 100) ρ / 2) →
      symA.pdTest (symA.J ρ ((Data_exclusive.centerA).Z p ρ + δ) p ((Data_exclusive.centerA).Zp p ρ)) (chartμ (273 / 1000) ρ) := by
  refine repulsion_chartA Data_exclusive.rowsA (sK := 1) (designA_form Data_exclusive.rowsA (53 / 100) (0) (1))
    (designA_formD Data_exclusive.rowsA (53 / 100) (0) (1)) (by norm_num)
    (by norm_num) (fun _ hρ => (mem_Ioi.1 hρ).le)
    (fun ρ hρ => by
    have h := mem_Ioi.1 hρ
    unfold sChart
    rw [div_le_iff₀ (by linarith)]
    linarith) fun s t η0 η1 η2 hs0 hs1 ht0 ht1 h0 h1 h2 => ?_
  have henv : EnvMem 64 [s, t, η0, η1, η2] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_etaBall h0) (List.Forall₂.cons (mem_etaBall h1) (List.Forall₂.cons (mem_etaBall h2) List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) hs0 hs1
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  exact (reify s t η0 η1 η2).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeExARep
