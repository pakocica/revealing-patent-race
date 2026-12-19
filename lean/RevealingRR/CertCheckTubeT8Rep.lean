import RevealingRR.CertCheckTubeT8RepPart0

set_option linter.style.longLine false

/-!
# T8, field `boxT8.repulsion` of `N7bT.Data_srcnc.Certificate`, by the kernel

(H2′) on the unbounded chart tube T8 (`J = Ici (10 : ℝ)`, `μ = chartμ μ_z`, `μ_z = 19/20`, `|δᵢ| ≤ R_z s/2`,
`R_z = 1/100`), by `TubeCert.repulsion_fixedPA`: the positivity tests of `s · J` (polynomial in the chart
variables because `s ρ = 1 − s`) with `μ_z`, a ball `Goal` on the **closed** box `s ∈ [0, 1/11]`
(`ρ = ∞` is the face `s = 0`); 9 leaves in 1 chunk theorems.
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT8Rep

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.FamChart RevealingRR.N7bT.Data_srcnc
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

def T : Tree :=
  T0

theorem chk : checkG 64 G T box0 = true :=
  c0

theorem reify (s p η0 η1 η2 : ℝ) :
    G.holds [s, p, η0, η1, η2] ↔
      Pd3Atoms (JAz s p
        ![hz2 (rowsT8 0) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) + RzT8 * s / 2 * η0,
          hz2 (rowsT8 1) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) + RzT8 * s / 2 * η1,
          hz2 (rowsT8 2) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) + RzT8 * s / 2 * η2]
        ![s * (hz2D (rowsT8 0) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) * (2 / (19 / 20))),
          s * (hz2D (rowsT8 1) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) * (2 / (19 / 20))),
          s * (hz2D (rowsT8 2) (p * (2 / (19 / 20)) + -1) (2 * s / (1 / 11) - 1) * (2 / (19 / 20)))]) μzT8 := Iff.rfl

/-- **`N7bT.Data_srcnc.Certificate.boxT8.repulsion`, proved in Lean** (no external certificate). -/
theorem repulsion_field : ∀ ρ ∈ Ici (10 : ℝ), ∀ p ∈ Icc 0 ((fun _ => (19 / 20 : ℝ)) ρ),
    ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ chartR RzT8 ρ / 2) →
      symA.pdTest (symA.J ρ ((centerFixedP rowsT8 (1 / 11)).Z p ρ + δ) p ((centerFixedP rowsT8 (1 / 11)).Zp p ρ)) (chartμ μzT8 ρ) := by
  refine repulsion_fixedPA rowsT8 (sK := 1 / 11) (by norm_num [RzT8]) (fun _ hρ => le_trans (by norm_num) (mem_Ici.1 hρ))
    (fun ρ hρ => by
    have h := mem_Ici.1 hρ
    unfold sChart
    rw [div_le_iff₀ (by linarith)]
    linarith) fun s p η0 η1 η2 hs0 hs1 hp0 hp1 h0 h1 h2 => ?_
  have henv : EnvMem 64 [s, p, η0, η1, η2] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons (mem_etaBall h0) (List.Forall₂.cons (mem_etaBall h1) (List.Forall₂.cons (mem_etaBall h2) List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 0) (hi := 1 / 11) (by norm_num) (by norm_num) hs0 hs1
    · exact mem_of_bounds (lo := 0) (hi := 19 / 20) (by norm_num) (by norm_num) hp0 hp1
  exact (reify s p η0 η1 η2).1 (checkG_sound 64 G T box0 chk _ henv)

end RevealingRR.CertCheck.TubeT8Rep
