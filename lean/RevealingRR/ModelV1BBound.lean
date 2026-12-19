import RevealingRR.ModelAsymCrit

/-!
# Proposition 9 `prop:NRS`, first part, along every asymmetric solution: `v^{11}_C < v^{1,B}_t`

For P10 (`PostExistenceStatement`): the hypothesis `∀ t, 0 ≤ t → v11 < v1B t` of P7.2 (`nrs_sufficiency`, `ModelNRS.lean`) for the
paper's values: along the solution `solA ρ p̂` of Problem S1 `prob:ODE1pe` (for every prior
`p̂ ∈ [0, 1)`, the critical prior `p*_{BA}` included), firm `B`'s withholding value
`v^{1,B}_t = 1 − e^{1,B}_t` exceeds the complete‑information value `v^{11}_C = v11C ρ` at every
date `t ≥ 0` (Proposition `prop:NRS`, first part).

## The argument (the paper's proof of `prop:NRS`, first part, made uniform in `t`)

1. **The belief stays below `p̄ := max(p̂, p*_{BA}) < 1`** (`belief_le`). Under Markov strategies
   the belief is monotone (`monotoneOn_or_antitoneOn_of_autonomous`) and converges to `p*_{BA}`
   (Lemma SE.2 `lem:convSS1p`, via Lemma SE.10 `lem:alltoSS1p`): if it rises it
   stays below its limit `p*_{BA}`, if it falls it stays below `p̂`.
2. **Lemma SE.3 `lem:EAB` (ii)** along the trajectory (`Asymmetric.lem_EAB_ii`) gives
   `e^{1,B}_t ≤ φ^{1,B}(p̄)`, and `φ^{1,B}` is strictly increasing on `[0, 1]`
   (`lem_EAB_strictMono`), so `e^{1,B}_t < φ^{1,B}(1)`.
3. **`φ^{1,B}(1) = z* = e^{11}_C`** (`phiB_one`): `z*`, the fixed point of `ψ` (Lemma SD.1 `lem:psi`),
   is the fixed point of `Υ` at `p = 1`; and `z*` is the complete‑information effort `e^{11}_C` of
   Proposition 1 `prop:pub` (`Asymmetric.zstar_eq_of_effortSystem`), so `v11C ρ = 1 − z*` (`v11C_eq`; the
   first‑order condition `eq:effort` at `(1,1)`).

Hence `v^{1,B}_t = 1 − e^{1,B}_t > 1 − e^{11}_C = v^{11}_C`. This is `Revelation.prop_NRS_part1`
(`hEAB` is step 2 with `S` the beliefs on the path, `hφ1` is step 3); it is restated here directly
because only the inequality on the effort is needed.

**No numerical input.** Part 1 needs H0 for beliefs `> p*_{BA}` only for the *existence* of the
solution above `p*_{BA}`, now `AsymCrit.solA_spec_all` (H0 via the
stable‑manifold theorem `oneDimStableManifoldStatement`, `SMProof.lean`; the constant critical
solution at `p*_{BA}`). Given a solution, steps 1–3 hold for any solution of Problem S1
`prob:ODE1pe` (`v11C_lt_of_problemSol`); no certificate (F2–F4 T5, exclusivity, N7(b) tubes) is
used.

## Results

* `Model.V1B.v11C_lt_of_problemSol`: every solution `x` of Problem S1 `prob:ODE1pe` has
  `v11C ρ < 1 − x t 1` for all `t ≥ 0`; `v11C_lt_of_values`: the same for any `v1B` with
  `v1B t = 1 − x t 1` (the form of P6.2's `AsymSufficiencyStatement` output).
* `Model.v11C_lt_v1B_solA` (**the input of P10**): `v11C ρ < 1 − solA ρ p̂ t 1` for all `ρ > 0`,
  `p̂ ∈ [0, 1)`, `t ≥ 0` — with `v1B := fun t => 1 − solA ρ p̂ t 1` (P6.2, `asym_mpbe_of_sol`)
  this is the hypothesis `∀ t, 0 ≤ t → v11 < v1B t` of `nrs_sufficiency` at `v11 = v11C ρ`.
* `Model.v11C_lt_V1B`: `v11C ρ < V1B ρ p` for every belief `p ∈ [0, 1)` (belief form, through
  `xA_eq_solA`); `V1B.v11C_lt_V1B_path`: `v11C ρ < V1B ρ (x t 3)` along every solution.

## Premises

`critA_spec` (Lemma E.1 `lem:uniqueSS1p`), `pStarA_lt_one`; `Asymmetric.lem_convSS1p` (Lemma SE.2
`lem:convSS1p`: `lem_alltoSS1p`, Lemmas SE.10 `lem:alltoSS1p`, SE.3 `lem:EAB` and SD.3 `lem:bothConv`
(`lem_bothConv`); no model input, no stable‑manifold hypothesis);
`IsProblemSol.autonomous` and `monotoneOn_or_antitoneOn_of_autonomous`;
`Asymmetric.lem_EAB_ii`, `lem_EAB_strictMono`, `phiB_eq` (Lemma SE.3 `lem:EAB`); `zstar_spec`
(`lem:psi`); `CompleteInfo.exists_unique_isSymMPE`, `isSymMPE_iff`, `pubSystem_iff` (Proposition 1
`prop:pub`, Lemma B.1 `lem:epubest`), `zstar_eq_of_effortSystem`; for the `solA` and belief forms
`AsymCrit.solA_spec_all`, `xA_eq_solA` (Proposition 4 `prop:uniqeq1p` and H0 through the proved
stable‑manifold theorem; Lemma SE.2 `lem:convSS1p` at `p*_{BA}`). No hypotheses; axioms `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace RevealingRR.Model.V1B

open Set Filter Topology
open RevealingRR.Asymmetric (IsProblemSol phiB zStar)
open RevealingRR.MainTheorem (critA_spec pStarA pStarA_lt_one)

/-! ## The complete‑information value and `φ^{1,B}(1)` -/

/-- `pubProfile ρ` is the symmetric MPE of the complete‑information race (Proposition 1
`prop:pub`, Lemma B.1 `lem:epubest`: `CompleteInfo.exists_unique_isSymMPE`). -/
theorem pubProfile_spec {ρ : ℝ} (hρ : 0 < ρ) : CompleteInfo.IsSymMPE ρ (pubProfile ρ) :=
  Classical.epsilon_spec (CompleteInfo.exists_unique_isSymMPE hρ).exists

/-- **`v^{11}_C = 1 − z*`.** The first‑order condition `eq:effort` at `(1,1)` gives
`e^{11}_C = 1 − v^{11}_C`, and `e^{11}_C = z*`, the positive fixed point of `ψ` (Lemma SD.1
`lem:psi`; `Asymmetric.zstar_eq_of_effortSystem`, Proposition 1 `prop:pub`). -/
theorem v11C_eq {ρ : ℝ} (hρ : 0 < ρ) : v11C ρ = 1 - zStar ρ := by
  have h := (CompleteInfo.isSymMPE_iff hρ).1 (pubProfile_spec hρ)
  have hz := Asymmetric.zstar_eq_of_effortSystem hρ (CompleteInfo.pubSystem_iff.1 h.1)
  have he : CompleteInfo.effort (pubProfile ρ).V 1 1 = 1 - (pubProfile ρ).V 1 1 := by
    simp [CompleteInfo.effort]
  unfold v11C
  linarith

/-- **`φ^{1,B}(1) = z* = e^{11}_C`** (Lemma SE.3 `lem:EAB`: at `p = 1` the fixed point of
`Υ(z) = ψ⁻¹(ψ⁻¹(z))` is the fixed point `z*` of `ψ`, Lemma SD.1 `lem:psi`). This is the input
`hφ1` of `Revelation.prop_NRS_part1` (`prop:NRS`). -/
theorem phiB_one {ρ : ℝ} (hρ : 0 < ρ) : phiB ρ 1 = zStar ρ := by
  obtain ⟨hz0, hz1, hfix, -⟩ := Asymmetric.zstar_spec hρ
  refine Asymmetric.phiB_eq hρ zero_le_one le_rfl ⟨hz0.le, hz1, ?_, ?_, ?_⟩
  · rw [hfix]; exact hz0.le
  · rw [hfix]; exact hz1
  · rw [hfix, hfix, one_mul]

/-! ## Along a solution of Problem S1 `prob:ODE1pe` -/

/-- **The belief stays below `max(p̂, p*_{BA})`.** Along a solution of Problem S1 `prob:ODE1pe`
the belief is monotone (Markov) and converges to `p*_{BA}` (Lemma SE.2
`lem:convSS1p`); a rising belief stays below its limit, a falling one below `p̂`. -/
theorem belief_le {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol ρ ph x) :
    ∀ t, 0 ≤ t → x t 3 ≤ max ph (pStarA ρ) := by
  have hlim := (Asymmetric.lem_convSS1p hρ (critA_spec hρ) hx).1
  have hp : Tendsto (fun t => x t 3) atTop (𝓝 (pStarA ρ)) := by
    have := (tendsto_pi_nhds.1 hlim) 3
    simpa [pStarA] using this
  obtain ⟨Φ, hΦ⟩ := hx.autonomous
  have hmono := RevealingRR.monotoneOn_or_antitoneOn_of_autonomous (hx.sol.coord_cont 3) hΦ
  intro t ht
  rcases hmono with hm | hm
  · have h2 : x t 3 ≤ pStarA ρ := ge_of_tendsto hp (eventually_atTop.2 ⟨t, fun s hs =>
      hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)
    exact h2.trans (le_max_right _ _)
  · have h1 : x t 3 ≤ x 0 3 := hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
    rw [hx.init] at h1
    exact h1.trans (le_max_left _ _)

/-- **`e^{1,B}_t < e^{11}_C`** along every solution of Problem S1 `prob:ODE1pe`: Lemma SE.3
`lem:EAB` (ii) with `p̄ = max(p̂, p*_{BA}) < 1` (`belief_le`) gives `e^{1,B}_t ≤ φ^{1,B}(p̄)`,
and `φ^{1,B}(p̄) < φ^{1,B}(1) = z*` (strict monotonicity, `phiB_one`). -/
theorem e1B_lt_zStar {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol ρ ph x) :
    ∀ t, 0 ≤ t → x t 1 < zStar ρ := by
  have h00 := (hx.adm 0 le_rfl).p_nonneg
  have h01 := (hx.adm 0 le_rfl).p_lt
  rw [hx.init] at h00 h01
  have hphi0 : 0 ≤ max ph (pStarA ρ) := h00.trans (le_max_left _ _)
  have hphi1 : max ph (pStarA ρ) < 1 := max_lt h01 (pStarA_lt_one hρ)
  have hb := belief_le hρ hx
  have H := Asymmetric.lem_EAB_ii hρ (t₀ := 0) (p := fun u => x u 3) hphi0 hphi1.le
    (hx.sol.coord_cont 0) (hx.sol.coord_cont 1)
    (fun u hu => hx.sol.chi_A hu) (fun u hu => hx.sol.chi_B hu)
    (fun u hu => ⟨(hx.adm u hu).e1A_pos.le, (hx.adm u hu).e1A_lt⟩)
    (fun u hu => ⟨(hx.adm u hu).e1B_pos.le, (hx.adm u hu).e1B_lt⟩)
    (fun u hu => ⟨(hx.adm u hu).p_nonneg, hb u hu⟩)
  have hlt : phiB ρ (max ph (pStarA ρ)) < phiB ρ 1 :=
    (Asymmetric.lem_EAB_strictMono hρ).1 ⟨hphi0, hphi1.le⟩ ⟨zero_le_one, le_rfl⟩ hphi1
  intro t ht
  rw [← phiB_one hρ]
  exact (H t ht).2.trans_lt hlt

/-- **Proposition `prop:NRS`, first part, along every solution of Problem S1 `prob:ODE1pe`:**
`v^{11}_C < v^{1,B}_t = 1 − e^{1,B}_t` for all `t ≥ 0` (`e1B_lt_zStar`, `v11C_eq`; Lemmas
SE.3 `lem:EAB` (ii), SE.2 `lem:convSS1p`, Proposition 1 `prop:pub`). No numerical input. -/
theorem v11C_lt_of_problemSol {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol ρ ph x) : ∀ t, 0 ≤ t → v11C ρ < 1 - x t 1 := by
  intro t ht
  rw [v11C_eq hρ]
  linarith [e1B_lt_zStar hρ hx t ht]

/-- `prop:NRS`, first part, for any value path `v1B` with `v1B t = 1 − x t 1` (the output form of
P6.2, `AsymSufficiencyStatement`): `v11C ρ < v1B t` for all `t ≥ 0`. -/
theorem v11C_lt_of_values {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : IsProblemSol ρ ph x) {v1B : ℝ → ℝ} (hv : ∀ t, 0 ≤ t → v1B t = 1 - x t 1) :
    ∀ t, 0 ≤ t → v11C ρ < v1B t := fun t ht => by
  rw [hv t ht]; exact v11C_lt_of_problemSol hρ hx t ht

end RevealingRR.Model.V1B

namespace RevealingRR.Model

open RevealingRR.MainTheorem (solA)

/-- **Proposition `prop:NRS`, first part, along the asymmetric solutions (input of P10,
`PostExistenceStatement`).** For every `ρ > 0`, every prior `p̂ ∈ [0, 1)` (the critical prior
`p*_{BA}` included) and every date `t ≥ 0`, `v^{11}_C < v^{1,B}_t = 1 − e^{1,B}_t` along
`solA ρ p̂`. With `v1B := fun t => 1 − solA ρ p̂ t 1` (P6.2, `asym_mpbe_of_sol`) this is the
hypothesis `∀ t, 0 ≤ t → v11 < v1B t` of P7.2 (`nrs_sufficiency`) at `v11 = v11C ρ`.

Proof: `solA ρ p̂` solves Problem S1 `prob:ODE1pe` (`AsymCrit.solA_spec_all`: Proposition 4
`prop:uniqeq1p`, H0, Lemma E.1 `lem:uniqueSS1p` at `p*_{BA}`), and `V1B.v11C_lt_of_problemSol`
(Lemmas SE.3 `lem:EAB` (ii), SE.2 `lem:convSS1p`; Proposition 1 `prop:pub`). No hypotheses, no
numerical input. -/
theorem v11C_lt_v1B_solA {ρ ph : ℝ} (hρ : 0 < ρ) (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    ∀ t, 0 ≤ t → v11C ρ < 1 - solA ρ ph t 1 :=
  V1B.v11C_lt_of_problemSol hρ (AsymCrit.solA_spec_all hρ hph0 hph1)

/-- **Belief form of `prop:NRS`, first part:** `v^{11}_C < V^{1,B}_A(p)` for every belief
`p ∈ [0, 1)` (`V1B ρ p = 1 − xA ρ p 1`, `xA ρ p = solA ρ p 0` by `AsymCrit.xA_eq_solA`). -/
theorem v11C_lt_V1B {ρ p : ℝ} (hρ : 0 < ρ) (hp0 : 0 ≤ p) (hp1 : p < 1) :
    v11C ρ < MainTheorem.V1B ρ p := by
  have h := v11C_lt_v1B_solA hρ hp0 hp1 0 le_rfl
  rw [← AsymCrit.xA_eq_solA hρ hp0 hp1] at h
  exact h

/-- `prop:NRS`, first part, in the belief form along every solution of Problem S1 `prob:ODE1pe`:
`v^{11}_C < V^{1,B}_A(p_t)` for all `t ≥ 0` (`v11C_lt_V1B`; the belief stays in `[0, 1)`). -/
theorem V1B.v11C_lt_V1B_path {ρ ph : ℝ} (hρ : 0 < ρ) {x : ℝ → Fin 4 → ℝ}
    (hx : Asymmetric.IsProblemSol ρ ph x) : ∀ t, 0 ≤ t → v11C ρ < MainTheorem.V1B ρ (x t 3) :=
  fun t ht => v11C_lt_V1B hρ (hx.adm t ht).p_nonneg (hx.adm t ht).p_lt

end RevealingRR.Model
