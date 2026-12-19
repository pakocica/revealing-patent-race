import RevealingRR.F234Interface

/-!
# F2–F4, piece A: the branch state at every prior lies in the tube

Piece A is the first premise of C2, C3, C4.

`TubeAtZero.lean` applied Lemma T′ along the equilibrium paths with prior `p̂ = 0`. Here the prior
`p̂` is arbitrary, and the state at `p̂` is the start of the path with prior `p̂`:
* symmetric (`PriorInTubeS`): for `p̂ < p*_S`, the path `solS ρ p̂` solves Problem 1 `prob:ODEsyme`
  (Proposition 2 `prop:uniqeq`, `solS_spec`) and its belief increases to `p*_S` (Lemma D.3
  `lem:SalltoSS`), so the monotone form `Tube.path_in_tube` applies; at `p̂ = p*_S` the state is the
  critical point (Lemma D.1 `lem:uniqueSSpp`), which is in the tube by `critInTube_symS`;
* asymmetric (`PriorInTubeA`): for `p̂ ≠ p*_{BA}` the path `solA ρ p̂` solves Problem S1
  `prob:ODE1pe` (Proposition 4 `prop:uniqeq1p` below `p*_{BA}`, H0 `Asymmetric.H0_upper` above;
  `solA_spec`); its belief is monotone towards `p*_{BA}` (Lemma SE.2 `lem:convSS1p`), so it stays in
  `[0, max(p̂, p*_{BA})] ⊆ [0, p_max]`, and Lemma T′ applies in the range form
  `path_in_tube_of_range`; at `p̂ = p*_{BA}` the state is the critical point (Lemma E.1
  `lem:uniqueSS1p`, `D4ii.xA_crit`), which is in the tube by `critInTube_symA`.

Main results: `priorInTubeS : PriorInTubeS`, `priorInTubeA : PriorInTubeA`.
-/

namespace RevealingRR.F234

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

/-- **Lemma T′ along a path whose belief stays in `[0, p_max]`** (the range
form of `Tube.path_in_tube`): a solution on `[0, ∞)` converging to the critical
point, with `p(t) ∈ [0, p_max]` for all `t ≥ 0`, stays in the open tube. The belief need not be
monotone increasing (the upper branch of H0 has it decreasing). -/
theorem path_in_tube_of_range {m : ℕ} {S : TubeSystem m} (hB : BoundaryStatement S)
    (hC : CritInTubeStatement S) {J : Set ℝ} {c : TubeCenter m} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs S J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    {e : ℝ → Fin m → ℝ} {p : ℝ → ℝ} {estar : Fin m → ℝ} {pstar : ℝ}
    (hce : ∀ i, ContinuousOn (fun t => e t i) (Ici 0)) (hcp : ContinuousOn p (Ici 0))
    (hde : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => e s i) (S.Fe ρ (e t) (p t) i) (Ici t) t)
    (hdp : ∀ t, 0 ≤ t → HasDerivWithinAt p (S.Fp ρ (e t) (p t)) (Ici t) t)
    (hpr : ∀ t, 0 ≤ t → p t ∈ Icc 0 (pmax ρ))
    (hel : ∀ i, Tendsto (fun t => e t i) atTop (𝓝 (estar i)))
    (hpl : Tendsto p atTop (𝓝 pstar)) (hcrit : S.crit ρ estar pstar) :
    ∀ t, 0 ≤ t → sqDist (e t) (c.Z (p t) ρ) < θ' ρ ^ 2 := by
  obtain ⟨-, hin⟩ := hC J c pmax θ₀ μ θ' R hT ρ hρJ estar pstar hcrit
  exact tubeLemma m (S.Fe ρ) (S.Fp ρ) (fun q => c.Z q ρ) (fun q => c.Zp q ρ) (pmax ρ) (θ' ρ)
    (fun q i => hc ρ q i)
    (fun q hq e' he' => hB J c pmax θ₀ μ θ' R hT ρ hρJ q hq e' he')
    e p estar pstar hce hcp hde hdp hpr hel hpl hin

/-- **Symmetric lower branch** (Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`):
for a prior `p̂ ∈ [0, p*_S)` the initial efforts of `solS ρ p̂` are in the open tube. -/
theorem lowerS_in_tube {J : Set ℝ} {c : TubeCenter 2} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symS J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) {ph : ℝ} (hph : ph ∈ Ico 0 (pStarS ρ)) :
    sqDist ![(solS ρ ph).1 0, (solS ρ ph).2.1 0] (c.Z ph ρ) < θ' ρ ^ 2 := by
  have h := solS_spec RevealingRR.oneDimStableManifoldStatement hρ hph
  have hcs := critS_spec hρ
  obtain ⟨hcr, he1, -, -, -, hps0, hps1⟩ := id hcs
  obtain ⟨he1l, he0l, hpl, hmono⟩ := Symmetric.lem_SalltoSS hρ h hcr he1 hps0.le hps1
  have hpath := path_in_tube (S := symS)
    (e := fun t => ![(solS ρ ph).1 t, (solS ρ ph).2.1 t]) (p := (solS ρ ph).2.2)
    (estar := ![(critS ρ).1, (critS ρ).2.1]) (pstar := (critS ρ).2.2)
    tubeLemma boundary_symS critInTube_symS hc hT hρJ ?_ h.cont_p ?_ ?_
    (fun t ht => (h.cons t ht).2.2.2.2.1) (hmono hph.2).monotoneOn ?_ hpl hcs 0 le_rfl
  · rwa [h.init] at hpath
  · intro i
    fin_cases i
    · exact h.cont_e1
    · exact h.cont_e0
  · intro t ht i
    fin_cases i
    · exact (h.d1 t ht).mono (Ici_subset_Ici.2 ht)
    · exact (h.d0 t ht).mono (Ici_subset_Ici.2 ht)
  · intro t ht
    exact (h.dp t ht).mono (Ici_subset_Ici.2 ht)
  · intro i
    fin_cases i
    · exact he1l
    · exact he0l

/-- **Piece A1, symmetric** (`PriorInTubeS`): for every certified symmetric
tube and every prior `p ∈ [0, p*_S]`, `(E¹_S(p), E⁰_S(p))` lies in the open tube. Below `p*_S`:
Proposition 2 `prop:uniqeq` and Lemma D.3 `lem:SalltoSS` (`lowerS_in_tube`); at `p*_S`: the critical
point of Lemma D.1 `lem:uniqueSSpp` (`critInTube_symS`). -/
theorem priorInTubeS : PriorInTubeS := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ p hp
  rcases hp.2.lt_or_eq with hlt | heq
  · have hst : stS ρ p = ![(solS ρ p).1 0, (solS ρ p).2.1 0] := by
      simp [stS, E1S, E0S, hlt.ne]
    rw [hst]
    exact lowerS_in_tube hc hT hρJ hρ ⟨hp.1, hlt⟩
  · have hst : stS ρ p = ![(critS ρ).1, (critS ρ).2.1] := by
      simp [stS, E1S, E0S, heq]
    rw [hst, heq]
    exact (critInTube_symS J c pmax θ₀ μ θ' R hT ρ hρJ ![(critS ρ).1, (critS ρ).2.1]
      (critS ρ).2.2 (critS_spec hρ)).2

/-- **Asymmetric state off the critical point** (Proposition 4 `prop:uniqeq1p` for `p̂ < p*_{BA}`, H0
`Asymmetric.H0_upper` for `p̂ > p*_{BA}`, both through `solA_spec`; Lemma SE.2 `lem:convSS1p`):
for a prior `p̂ ∈ [0, p_max]`, `p̂ < 1`, `p̂ ≠ p*_{BA}`, the initial efforts
of `solA ρ p̂` are in the open tube. The belief is increasing to `p*_{BA} ≤ p_max` below the
critical belief and decreasing from `p̂ ≤ p_max` above it, so it stays in `[0, p_max]`. -/
theorem offCritA_in_tube {J : Set ℝ} {c : TubeCenter 3} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symA J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) {ph : ℝ} (hph0 : 0 ≤ ph) (hphm : ph ≤ pmax ρ) (hph1 : ph < 1)
    (hne : ph ≠ pStarA ρ) :
    sqDist (fun i => solA ρ ph 0 i.castSucc) (c.Z ph ρ) < θ' ρ ^ 2 := by
  have hx := solA_spec RevealingRR.oneDimStableManifoldStatement hρ hph0 hph1 hne
  have hcs := critA_spec hρ
  have hconv := Asymmetric.lem_convSS1p hρ hcs hx
  have hlim := tendsto_pi_nhds.1 hconv.1
  have hpmax : (critA ρ).2.2.2 ≤ pmax ρ :=
    (critInTube_symA J c pmax θ₀ μ θ' R hT ρ hρJ
      ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1] (critA ρ).2.2.2 hcs).1
  have h3 : solA ρ ph 0 3 = ph := hx.init
  have hpath := path_in_tube_of_range (S := symA) (e := fun t i => solA ρ ph t i.castSucc)
    (p := fun t => solA ρ ph t 3)
    (estar := ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1]) (pstar := (critA ρ).2.2.2)
    boundary_symA critInTube_symA hc hT hρJ (fun i => hx.sol.coord_cont i.castSucc)
    (hx.sol.coord_cont 3) ?_ ?_ ?_ ?_ (hlim 3) hcs 0 le_rfl
  · simpa [h3] using hpath
  · intro t ht i
    have := hx.sol.coord i.castSucc ht
    rwa [field_castSucc] at this
  · intro t ht
    exact hx.sol.coord 3 ht
  · intro t ht
    refine ⟨(hx.adm t ht).p_nonneg, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := (hconv.2.1 hlt).monotoneOn
      have hle : solA ρ ph t 3 ≤ (critA ρ).2.2.2 :=
        ge_of_tendsto (hlim 3) (eventually_atTop.2 ⟨t, fun u hu =>
          hmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu⟩)
      exact hle.trans hpmax
    · have := (hconv.2.2 hgt).antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      linarith
  · intro i
    fin_cases i
    · exact hlim 0
    · exact hlim 1
    · exact hlim 2

/-- **Piece A2, asymmetric, both branches** (`PriorInTubeA`): for every
certified asymmetric tube and every prior `p ∈ [0, p_max]` with `p < 1`,
`(E^{1,A}_A(p), E^{1,B}_A(p), E^{0,B}_A(p))` lies in the open tube. Off `p*_{BA}`: Proposition 4
`prop:uniqeq1p` (lower branch) or H0 (upper branch) with Lemma SE.2 `lem:convSS1p`
(`offCritA_in_tube`); at `p*_{BA}`: the critical point of Lemma E.1 `lem:uniqueSS1p`
(`D4ii.xA_crit`, `critInTube_symA`). -/
theorem priorInTubeA : PriorInTubeA := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ p hp hp1
  by_cases hne : p = pStarA ρ
  · have hst : stA ρ p = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1] := by
      simp [stA, E1A, E1B, E0B, hne, D4ii.xA_crit]
    rw [hst, hne]
    exact (critInTube_symA J c pmax θ₀ μ θ' R hT ρ hρJ
      ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1] (critA ρ).2.2.2 (critA_spec hρ)).2
  · have hst : stA ρ p = fun i => solA ρ p 0 i.castSucc := by
      funext i
      fin_cases i <;> simp [stA, E1A, E1B, E0B, xA, hne]
    rw [hst]
    exact offCritA_in_tube hc hT hρJ hρ hp.1 hp.2 hp1 hne

end RevealingRR.F234
