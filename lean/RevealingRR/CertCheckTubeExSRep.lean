import RevealingRR.CertCheckTubeExSRepPart0

set_option linter.style.longLine false

/-!
# ExS, field `boxS.repulsion` of `Tube.Data_exclusive.Certificate`, by the kernel

(H2′) on the unbounded chart tube ExS (`J = Ici (1 / 7 : ℝ)`, `μ = chartμ μ_z`, `μ_z = 19/100`, `|δᵢ| ≤ R_z s/2`,
`R_z = 1/100`), by `TubeCert.repulsion_chartS`: the positivity tests of `s · J` (polynomial in the chart
variables because `s ρ = 1 − s`) with `μ_z`, a ball `Goal` on the **closed** box `s ∈ [0, 7/8]`
(`ρ = ∞` is the face `s = 0`); 44 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeExSRep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (s t η0 η1 : ℝ) :
    G.holds [s, t, η0, η1] ↔
      Pd2Atoms (JSz s (t * (3 / 5 * s))
        ![hz2 (Data_exclusive.rowsS 0) (2 * t - 1) ((2 * s - (0) - (7 / 8)) / ((7 / 8) - (0))) + (1 / 100) * s / 2 * η0,
          hz2 (Data_exclusive.rowsS 1) (2 * t - 1) ((2 * s - (0) - (7 / 8)) / ((7 / 8) - (0))) + (1 / 100) * s / 2 * η1]
        ![hz2D (Data_exclusive.rowsS 0) (2 * t - 1) ((2 * s - (0) - (7 / 8)) / ((7 / 8) - (0))) * (2 / (3 / 5)),
          hz2D (Data_exclusive.rowsS 1) (2 * t - 1) ((2 * s - (0) - (7 / 8)) / ((7 / 8) - (0))) * (2 / (3 / 5))]) (19 / 100) := Iff.rfl

/-- **`Tube.Data_exclusive.Certificate.boxS.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Ici (1 / 7 : ℝ), ∀ p ∈ Icc 0 (chartPmax (3 / 5) ρ),
    ∀ δ : Fin 2 → ℝ, (∀ i, |δ i| ≤ chartR (1 / 100) ρ / 2) →
      symS.pdTest (symS.J ρ ((Data_exclusive.centerS).Z p ρ + δ) p ((Data_exclusive.centerS).Zp p ρ)) (chartμ (19 / 100) ρ) := by
  refine repulsion_chartS Data_exclusive.rowsS (sK := 7 / 8) (designA_form Data_exclusive.rowsS (3 / 5) (0) (7 / 8))
    (designA_formD Data_exclusive.rowsS (3 / 5) (0) (7 / 8)) (by norm_num)
    (by norm_num) (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
    (fun ρ hρ => by
    have h := mem_Ici.1 hρ
    unfold sChart
    rw [div_le_iff₀ (by linarith)]
    linarith) fun s t η0 η1 hs0 hs1 ht0 ht1 h0 h1 => ?_
  have henv : EnvMem 64 [s, t, η0, η1] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_etaBall h0) (List.Forall₂.cons (mem_etaBall h1) List.Forall₂.nil)))
    · exact mem_of_bounds (lo := 0) (hi := 7 / 8) (by norm_num) (by norm_num) hs0 hs1
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  exact (reify s t η0 η1).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeExSRep
