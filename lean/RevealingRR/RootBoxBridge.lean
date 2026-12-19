import RevealingRR.RootBoxInterface

/-!
# The pair tube: parameter bridge, centre derivative, limit gap

Statements P2-S, P2-A, P3a, P4-S, P4-A, fixed in `RootBoxInterface.lean`.

All three parts rest on the closed form of the critical points in `q` (`Tube.critS_q`,
`Tube.critA_q`): at `ρ > 0` the critical point of Problem 1 `prob:ODEsyme` (Lemma D.1
`lem:uniqueSSpp`) is `(E1(q), q E1(q), q)` with `ρ = ρ_S(q)`, `q = p*_S(ρ)`, and that of Problem S1
`prob:ODE1pe` (Lemma E.1 `lem:uniqueSS1p`) is `(x, E1(q), q E1(q), q)` with `ρ = K(q) − x`,
`x² − 2(1 + M(q))x + 2M(q) = 0`, `x ∈ (0, 1)`, `q = p*_{BA}(ρ)`. So the true critical beliefs and
their divided differences are rational functions of the long-run belief, and the certificate's boxes
in `q` (`BridgeQS`, `BridgeQA`, `CritPairQS`, `CritPairQA`) transfer to the true parameters.

Main results: **`bridgeS : BridgeSStatement`**, **`bridgeA : BridgeAStatement`** (P2);
**`zwSDeriv : ZwSDerivStatement`**, **`zwADeriv : ZwADerivStatement`** (P3a);
**`hlimS : HlimSStatement`**, **`hlimA : HlimAStatement`** (P4). Used for the root boxes of the
thresholds of Proposition 8 (`nprop:alleq`; N1, N3, `nlem:singleCrossing`).
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

noncomputable section

/-! ## 1. The closed form in `q` at the true critical points -/

/-- The symmetric critical point in closed form (Lemma D.1 `lem:uniqueSSpp`,
`critS_q`): `p*_S ∈ (0, 1)`, `ρ_S(p*_S) = ρ`, `(e¹_*, e⁰_*) = (E1(p*_S), p*_S E1(p*_S))`. -/
theorem critS_closed {ρ : ℝ} (hρ : 0 < ρ) :
    pStarS ρ ∈ Ioo (0 : ℝ) 1 ∧ rhoSq (pStarS ρ) = ρ ∧
      critSv ρ = ![E1q (pStarS ρ), pStarS ρ * E1q (pStarS ρ)] := by
  obtain ⟨hC, he1, he1', -, -, hp, hp1⟩ := critS_spec hρ
  obtain ⟨h1, h2, h3⟩ := critS_q hC he1 he1' hp hp1
  refine ⟨⟨hp, hp1⟩, h3.symm, ?_⟩
  funext i
  fin_cases i
  · simp [critSv, h2, pStarS]
  · simp [critSv, h1, h2, pStarS]

/-- The asymmetric critical point in closed form (Lemma E.1 `lem:uniqueSS1p`,
`critA_q`): with `x = e^{1,A}_*`, `q = p*_{BA}`: `q, x ∈ (0, 1)`, `x` on the curve,
`K(q) − x = ρ`, `(e^{1,A}_*, e^{1,B}_*, e^{0,B}_*) = (x, E1(q), q E1(q))`. -/
theorem critA_closed {ρ : ℝ} (hρ : 0 < ρ) :
    pStarA ρ ∈ Ioo (0 : ℝ) 1 ∧ (critA ρ).1 ∈ Ioo (0 : ℝ) 1 ∧
      (critA ρ).1 ^ 2 - 2 * (1 + Mq (pStarA ρ)) * (critA ρ).1 + 2 * Mq (pStarA ρ) = 0 ∧
      Kq (pStarA ρ) - (critA ρ).1 = ρ ∧
      critAv ρ = ![(critA ρ).1, E1q (pStarA ρ), pStarA ρ * E1q (pStarA ρ)] := by
  have hc := critA_spec hρ
  obtain ⟨h1, h2, h3, h4⟩ := critA_q hc
  refine ⟨⟨hc.p_pos, hc.p_lt⟩, ⟨hc.e1A_pos, hc.e1A_lt⟩, h4, h3.symm, ?_⟩
  funext i
  fin_cases i
  · simp [critAv]
  · simp [critAv, h2, pStarA]
  · simp [critAv, h1, h2, pStarA]

/-! ## 2. P2: the parameter bridge -/

/-- **P2-S** (closed form in `q`): the boxes in the long-run belief `q` (`BridgeQS`) give
the boxes of the true `p*_S(ρ₁)` and of the divided difference `(p*_S(ρ₂) − p*_S(ρ₁))/(ρ₂ − ρ₁)`
(`ρ = ρ_S(p*_S)`, Lemma D.1 `lem:uniqueSSpp`, and `ρ₁ ≠ ρ₂` forces `p*_S(ρ₁) ≠ p*_S(ρ₂)`;
N1, N3 `nlem:singleCrossing`). -/
theorem bridgeS : BridgeSStatement := by
  intro a b qlo qhi πlo πhi ha ⟨hq, hπ⟩ ρ₁ hρ₁ ρ₂ hρ₂ hlt
  obtain ⟨p1, r1, -⟩ := critS_closed (ha.trans_le hρ₁.1)
  obtain ⟨p2, r2, -⟩ := critS_closed (ha.trans_le hρ₂.1)
  have hq1 := hq _ p1 (by rw [r1]; exact hρ₁)
  have hq2 := hq _ p2 (by rw [r2]; exact hρ₂)
  refine ⟨hq1, ?_⟩
  have hne : pStarS ρ₁ ≠ pStarS ρ₂ := by
    intro h
    rw [h] at r1
    linarith
  have := hπ _ hq1 _ hq2 hne
  rwa [r1, r2] at this

/-- **P2-A** (closed form in `q`): as `bridgeS` on the curve of `critA_q`
(`ρ = K(q) − x`, Lemma E.1 `lem:uniqueSS1p`; `nlem:singleCrossing`). -/
theorem bridgeA : BridgeAStatement := by
  intro a b qlo qhi πlo πhi ha ⟨hq, hπ⟩ ρ₁ hρ₁ ρ₂ hρ₂ hlt
  obtain ⟨p1, x1, c1, k1, -⟩ := critA_closed (ha.trans_le hρ₁.1)
  obtain ⟨p2, x2, c2, k2, -⟩ := critA_closed (ha.trans_le hρ₂.1)
  have hq1 := hq _ p1 _ x1 c1 (by rw [k1]; exact hρ₁)
  have hq2 := hq _ p2 _ x2 c2 (by rw [k2]; exact hρ₂)
  refine ⟨hq1, ?_⟩
  have hne : pStarA ρ₁ ≠ pStarA ρ₂ := by
    intro h
    have hx : (critA ρ₁).1 = (critA ρ₂).1 := by
      -- both are the root in `(0, 1)` of the same quadratic: the other root exceeds `1`
      rw [h] at c1
      have hM : 0 < Mq (pStarA ρ₂) := by
        have hq0 := p2.1
        have hq1' := p2.2
        unfold Mq
        apply div_pos
        · nlinarith [pow_lt_one₀ hq0.le hq1' (by norm_num : 4 ≠ 0)]
        · have : 0 < 1 + pStarA ρ₂ - pStarA ρ₂ ^ 2 := by nlinarith
          positivity
      have hfac : ((critA ρ₁).1 - (critA ρ₂).1) *
          ((critA ρ₁).1 + (critA ρ₂).1 - 2 * (1 + Mq (pStarA ρ₂))) = 0 := by
        linear_combination c1 - c2
      rcases mul_eq_zero.1 hfac with h0 | h0
      · linarith
      · nlinarith [x1.2, x2.2]
    have : ρ₁ = ρ₂ := by rw [← k1, ← k2, h, hx]
    linarith
  have := hπ _ hq1 _ x1 _ hq2 _ x2 c1 c2 hne
  rwa [k1, k2] at this

/-! ## 3. P3a: the derivative of the derived `w` centre -/

/-- The divided difference of a centre coordinate along `v ↦ (v P₂, v P₁)` has the expected
derivative (chain rule, `c.IsDeriv`; root boxes of `nlem:singleCrossing`). -/
theorem hasDerivAt_ddCentre {m : ℕ} {c : TubeCenter m} (hc : c.IsDeriv) (ρ₁ h P₁ π v : ℝ)
    (k : Fin m) :
    HasDerivAt (fun x => (c.Z (x * (P₁ + h * π)) (ρ₁ + h) k - c.Z (x * P₁) ρ₁ k) / h)
      (((P₁ + h * π) * c.Zp (v * (P₁ + h * π)) (ρ₁ + h) k - P₁ * c.Zp (v * P₁) ρ₁ k) / h) v := by
  have h1 := (hc (ρ₁ + h) (v * (P₁ + h * π)) k).comp v (hasDerivAt_mul_const (P₁ + h * π))
  have h2 := (hc ρ₁ (v * P₁) k).comp v (hasDerivAt_mul_const P₁)
  refine ((h1.sub h2).div_const h).congr_deriv ?_
  ring

/-- `ZwQS` has derivative `ZwQS'` in `v` (box parameters; `nlem:singleCrossing`). -/
theorem zwQS_deriv {c : TubeCenter 4} (hc : c.IsDeriv) (ρ₁ h P₁ π v : ℝ) (i : Fin 2) :
    HasDerivAt (fun x => ZwQS c ρ₁ h P₁ π x i) (ZwQS' c ρ₁ h P₁ π v i) v := by
  fin_cases i
  · exact hasDerivAt_ddCentre hc ρ₁ h P₁ π v 0
  · exact hasDerivAt_ddCentre hc ρ₁ h P₁ π v 1

/-- **P3a (S)**: the derived `w` centre `ZwS` has derivative `ZwS'`
(`nlem:singleCrossing`, Proposition 8 `nprop:alleq`). -/
theorem zwSDeriv : ZwSDerivStatement := fun _ hc ρ₁ h v i => zwQS_deriv hc ρ₁ h _ _ v i

/-- `ZwQA` has derivative `ZwQA'` in `v` (box parameters; `nlem:singleCrossing`). -/
theorem zwQA_deriv {c : TubeCenter 6} (hc : c.IsDeriv) (ρ₁ h P₁ π v : ℝ) (i : Fin 3) :
    HasDerivAt (fun x => ZwQA c ρ₁ h P₁ π x i) (ZwQA' c ρ₁ h P₁ π v i) v :=
  hasDerivAt_ddCentre hc ρ₁ h P₁ π v _

/-- **P3a (A)**: the derived `w` centre `ZwA` has derivative `ZwA'`
(`nlem:singleCrossing`, Proposition 8 `nprop:alleq`). -/
theorem zwADeriv : ZwADerivStatement := fun _ hc ρ₁ h v i => zwQA_deriv hc ρ₁ h _ _ v i

/-! ## 4. P4: the limit gap at `v = 1` in closed form -/

/-- **P4-S** (closed form in `q`): the closed-form check `CritPairQS` on the `q` box gives
the limit gap `hlim` of `ddAtZeroS` at every pair of `[a, b]` (`critSv ρ = e*(p*_S(ρ))`,
`ρ = ρ_S(p*_S(ρ))`, Lemma D.1 `lem:uniqueSSpp`, `p*_S(ρ) ∈ [q_lo, q_hi]` by the first half of
`BridgeQS`; `nlem:singleCrossing`). -/
theorem hlimS : HlimSStatement := by
  intro a b qlo qhi πlo πhi θ c ha hbr hcp ρ₁ hρ₁ ρ₂ hρ₂ hlt
  obtain ⟨p1, r1, e1⟩ := critS_closed (ha.trans_le hρ₁.1)
  obtain ⟨p2, r2, e2⟩ := critS_closed (ha.trans_le hρ₂.1)
  have hq1 := hbr.1 _ p1 (by rw [r1]; exact hρ₁)
  have hq2 := hbr.1 _ p2 (by rw [r2]; exact hρ₂)
  have h := hcp _ hq1 _ hq2 (by rw [r1]; exact hρ₁) (by rw [r2]; exact hρ₂)
    (by rw [r1, r2]; exact hlt)
  rw [r1, r2] at h
  have hadd : ρ₁ + (ρ₂ - ρ₁) = ρ₂ := by ring
  simp only [ZwS, hadd, e1, e2]
  exact h

/-- **P4-A** (closed form in `q`): as `hlimS` on the curve of `critA_q` (Lemma E.1
`lem:uniqueSS1p`; `nlem:singleCrossing`). -/
theorem hlimA : HlimAStatement := by
  intro a b qlo qhi πlo πhi θ c ha hbr hcp ρ₁ hρ₁ ρ₂ hρ₂ hlt
  obtain ⟨p1, x1, c1, k1, e1⟩ := critA_closed (ha.trans_le hρ₁.1)
  obtain ⟨p2, x2, c2, k2, e2⟩ := critA_closed (ha.trans_le hρ₂.1)
  have hq1 := hbr.1 _ p1 _ x1 c1 (by rw [k1]; exact hρ₁)
  have hq2 := hbr.1 _ p2 _ x2 c2 (by rw [k2]; exact hρ₂)
  have h := hcp _ hq1 _ x1 _ hq2 _ x2 c1 c2 (by rw [k1]; exact hρ₁) (by rw [k2]; exact hρ₂)
    (by rw [k1, k2]; exact hlt)
  rw [k1, k2] at h
  have hadd : ρ₁ + (ρ₂ - ρ₁) = ρ₂ := by ring
  simp only [ZwA, hadd, e1, e2]
  exact h

end

end RevealingRR.RootBox
