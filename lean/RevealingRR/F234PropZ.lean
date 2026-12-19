import RevealingRR.F234Interface

/-!
# F2–F4, piece B: Lemma P and Proposition Z

* `lemmaP : LemmaPStatement`: `p*_{BA} > 1/8` for `ρ ∈ (0, 2]`. Not by monotonicity of `ρ_A`:
  if `q = p*_{BA} ≤ 1/8`, then `K(q) > 3` and `ρ = K(q) − a > 2` (`a < 1`), using the closed form
  of the asymmetric critical point (`Tube.critA_q`, `critA_spec`).
* `propZ : PropZStatement`: the zero-free F2 facts (F2-a), (F2-b) on `(0, 0.1707]` give
  `hN2`, `hN7_J2` (the N2 input of Lemma F.1 `nlem:crossingPoint`; the junction (J2)) and
  `N7a.N2PCert` verbatim, with Lemma P and `pStarA_lt_pStarS` (`prop:compSS`).
-/

namespace RevealingRR.F234

open Set RevealingRR.MainTheorem RevealingRR.Tube

/-- The elementary bound behind Lemma P: on `(0, 1/8]`, `K(q) > 3`, so `K(q) − a > 2` for
`a < 1`. -/
theorem two_lt_Kq_sub {q a : ℝ} (hq : 0 < q) (hq8 : q ≤ 1 / 8) (ha : a < 1) : 2 < Kq q - a := by
  have hden : 0 < 2 * q * (1 + q - q ^ 2) := by
    have : 0 < 1 + q - q ^ 2 := by nlinarith
    positivity
  have hK : 3 < Kq q := by
    unfold Kq
    rw [lt_div_iff₀ hden]
    nlinarith [mul_pos hq hq, sq_nonneg q]
  linarith

/-- **Lemma P** (crude form `ρ ≤ 2`): `p*_{BA} > 1/8`. The
critical point of the asymmetric system (`prop:compSS`) satisfies `ρ = K(p*_{BA}) − a*` with
`a* < 1` (`Tube.critA_q`), and `K(q) − a > 2` for `q ≤ 1/8`. -/
theorem lemmaP : LemmaPStatement := by
  intro ρ hρ h2
  have hc := critA_spec hρ
  obtain ⟨-, -, hK, -⟩ := critA_q hc
  by_contra h
  push Not at h
  have hK' : ρ = Kq (pStarA ρ) - (critA ρ).1 := hK
  linarith [two_lt_Kq_sub (pStarA_pos hρ) h hc.e1A_lt]

/-- A zero of `D` below `p*_{BA}` lies below `1/8` under (F2-a) (Proposition Z,
part (ii)): otherwise it lies in `[1/8, p*_S]` (`p*_{BA} < p*_S`, `prop:compSS`), where
`D < 0`. -/
theorem lt_eighth_of_D_zero {ρ p : ℝ} (hρ : 0 < ρ)
    (hFa : ∀ p ∈ Icc (1 / 8 : ℝ) (pStarS ρ), D ρ p < 0) (hp : p ∈ Ico 0 (pStarA ρ))
    (hD : D ρ p = 0) : p < 1 / 8 := by
  by_contra h
  push Not at h
  have := hFa p ⟨h, hp.2.le.trans (pStarA_lt_pStarS hρ).le⟩
  linarith

/-- **Proposition Z**: the zero-free F2
facts on `(0, 0.1707]` give `hN2` (the N2 input of Lemma F.1 `nlem:crossingPoint`), `hN7_J2`
(J2) and `N7a.N2PCert` verbatim. (i) `[p*_{BA}, p*_S] ⊆ [1/8, p*_S]` by Lemma P; (ii) a zero
`p < p*_{BA}` of `D` lies below `1/8` (`lt_eighth_of_D_zero`), where (F2-b) applies; `N2PCert` is
(F2-a) restricted to `[0.1113, 0.1707]`. -/
theorem propZ : PropZStatement := by
  intro hF
  refine ⟨fun ρ hρ => ⟨fun p hp => ?_, fun p hp hD => ?_⟩, fun ρ hρ p hp hD => ?_,
    fun ρ hρ p hp => ?_⟩
  · have h8 := lemmaP ρ hρ.1 (by linarith [hρ.2])
    exact (hF ρ hρ).1 p ⟨h8.le.trans hp.1, hp.2⟩
  · have h8 := lt_eighth_of_D_zero hρ.1 (hF ρ hρ).1 hp hD
    exact ((hF ρ hρ).2 p ⟨hp.1, h8.le⟩).1
  · have h8 := lt_eighth_of_D_zero hρ.1 (hF ρ hρ).1 hp hD
    exact ((hF ρ hρ).2 p ⟨hp.1, h8.le⟩).2
  · have hρ' : ρ ∈ Ioc (0 : ℝ) (1707 / 10000) := ⟨by linarith [hρ.1], hρ.2⟩
    exact (hF ρ hρ').1 p hp

end RevealingRR.F234
