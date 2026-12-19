import RevealingRR.Asymmetric

/-!
# One firm known to have a breakthrough: comparisons (Propositions 6, 7) and Lemma SE.6

Supplementary Appendix SE `SA:I` (see `Asymmetric.lean` for the setting).

* Proposition 7 `prop:compSS`: `prop_compSS`, for any critical point of the symmetric
  system (`Symmetric.IsCritical`, with `e¹ > 0`, `p ∈ [0, 1)`; by `Symmetric.critical_unique` it
  is the one of Lemma D.1 `lem:uniqueSSpp`).
* Proposition 6 `prop:e1Ae1B` along a trajectory: `prop_e1Ae1B_efforts` (claims 1–2),
  `prop_e1Ae1B` (all three claims) and `prop_e1Ae1B_of_bounded` (the informed-perspective value as
  the *bounded* solution of its equation), by the comparison principle `pos_of_eventually_pos`
  (`Common.lean`; the paper's "last time the inequality fails" argument). The value
  `v^{1,A/B}` (firm `A`'s value from an informed party's perspective) solves equation (35)
  `eq:vAB`, `−v̇ = χ(e^{1,A}) − (r + e^{1,A} + e^{1,B}) v` with
  `χ(z) = z − z²/2`. Derivatives are taken within
  `[0, ∞)` (right derivative at `t = 0`), so that the theorem applies to solutions of Problem S1
  `prob:ODE1pe` (`prop_e1Ae1B_sol` in `AsymmetricDynamics.lean`, `prop_e1Ae1B_of_SM` in
  `Bridge.lean`).
* Lemma SE.6 `lem:constraints1p` along a trajectory: `lem_constraints1p`; the conclusions of
  Lemmas SE.4 `lem:e1ABinc`, SE.5 `lem:e0Bdec` that it uses at `t = 0` are hypotheses.
-/

namespace RevealingRR.Asymmetric

open Set

noncomputable section

/-! ### Proposition 7 `prop:compSS` -/

/-- **Proposition 7 `prop:compSS`.** Comparison of the critical points of the asymmetric
game (`IsCrit`) and the symmetric private-information game (`Symmetric.IsCritical`, with
`e¹ > 0` and `p ∈ [0, 1)`; by `Symmetric.critical_unique` this is the critical point of Lemma
D.1 `lem:uniqueSSpp`): `e^{1,A}_{A,*} < e^1_{S,*} < e^{1,B}_{A,*}`, `e^{0,B}_{A,*} < e^0_{S,*}` and
`p^B_{A,*} < p_{S,*}`. -/
theorem prop_compSS {r e1A e1B e0B pB e1 e0 pS : ℝ} (hr : 0 < r)
    (hA : IsCrit r e1A e1B e0B pB) (hS : Symmetric.IsCritical r e1 e0 pS) (he1 : 0 < e1)
    (hpS0 : 0 ≤ pS) (hpS1 : pS < 1) :
    e1A < e1 ∧ e1 < e1B ∧ e0B < e0 ∧ pB < pS := by
  obtain ⟨⟨-, -, hAh, hAB⟩, -, -⟩ := lem_e1ASS hr hA
  -- the symmetric critical point (Lemmas D.1 `lem:uniqueSSpp`, SD.1 `lem:psi`,
  -- SD.2 `lem:ppSSineq`), kept in one conjunction so that `nlinarith` below does not see it
  have hSf : e0 = pS * e1 ∧ 2 * (r + e0) * (1 - e1) = e1 ^ 2 ∧ psi r e1 = e0 ∧
      (e0 / e1) ^ 2 + e0 / (1 - e1) = 1 ∧ 0 < e0 := by
    obtain ⟨hg, hp1, -⟩ := hS.eqs hpS1
    obtain ⟨-, he0, -, -⟩ := hS.region hr he1 hpS0 hpS1
    obtain ⟨hpsi, hPhi, -⟩ := hS.psi_phi hr he1 hpS0 hpS1
    refine ⟨hg, hp1.symm, hpsi.symm, ?_, he0⟩
    unfold Symmetric.Phi at hPhi; rwa [← hpsi] at hPhi
  have hS1 : 1 / 2 < e1 := (Symmetric.lem_ppSSineq hr hS he1 hpS0 hpS1).1.1
  have hS1' : e1 < 1 := (hS.region hr he1 hpS0 hpS1).1
  have hpS : 0 < pS := (hS.region hr he1 hpS0 hpS1).2.2.2
  clear hpS0 hpS1
  have hB1 := hA.e1B_lt; have hc0 := hA.e0B_pos
  have hpB := hA.p_pos
  -- `η(p, e) = p² + p e/(1 − e)`: both critical points satisfy `η = 1`
  have etaA : pB ^ 2 + pB * (e1B / (1 - e1B)) = 1 := by
    have := hA.eq3
    rwa [hA.e0B_eq, mul_div_cancel_right₀ _ hA.e1B_pos.ne', mul_div_assoc] at this
  have etaS : pS ^ 2 + pS * (e1 / (1 - e1)) = 1 := by
    have := hSf.2.2.2.1
    rwa [hSf.1, mul_div_cancel_right₀ _ he1.ne', mul_div_assoc] at this
  -- Step 1: `e^1 < e^{1,B}`
  have step1 : e1 < e1B := by
    by_contra hc
    replace hc := not_lt.1 hc
    -- `p^B = ψ(e^{1,A})/e^{1,B} < ψ(e^{1,B})/e^{1,B} ≤ ψ(e^1)/e^1 = p_S`
    have k1 : pB < e1A / e1B := by
      have : pB * e1B = e0B := hA.e0B_eq.symm
      rw [lt_div_iff₀ hA.e1B_pos, this]; exact hA.e0B_lt_e1A hr
    have k2 : e1A / e1B ≤ pS := by
      rw [div_le_iff₀ hA.e1B_pos]
      rcases hc.lt_or_eq with hlt | heq
      · have := psi_mul_lt hr hA.e1B_pos hlt hS1'
        rw [hA.psi_e1B, hSf.2.2.1, hSf.1] at this
        nlinarith [he1]
      · rw [← hA.psi_e1B, heq, hSf.2.2.1, hSf.1]
    have k3 : e1B / (1 - e1B) ≤ e1 / (1 - e1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have k4 : 0 < e1B / (1 - e1B) := div_pos hA.e1B_pos (by linarith)
    nlinarith [mul_lt_mul_of_pos_right (k1.trans_le k2) k4, mul_le_mul_of_nonneg_left k3 hpS.le]
  -- Step 2: `e^{0,B} < e^0`
  have step2 : e0B < e0 := by
    by_contra hc
    replace hc := not_lt.1 hc
    have he1 := he1
    have hb0 := hA.e1B_pos
    have hm1 : 0 < 1 - e1 := by linarith
    have hm2 : 0 < 1 - e1B := by linarith
    -- `θ(e⁰, e^{1,B}) > θ(e⁰, e¹) = 1`
    have hθ : (e0 / e1B) ^ 2 + e0 / (1 - e1B) - ((e0 / e1) ^ 2 + e0 / (1 - e1))
        = e0 * (e1B - e1) * (e1 ^ 2 * e1B ^ 2 - e0 * (e1 + e1B) * (1 - e1B) * (1 - e1))
          / (e1 ^ 2 * e1B ^ 2 * (1 - e1B) * (1 - e1)) := by
      field_simp; ring
    have hK : e0 * (e1 + e1B) * (1 - e1B) * (1 - e1) < e1 ^ 2 * e1B ^ 2 := by
      have P := hSf.2.1
      have a1 : 2 * e0 * (1 - e1) < e1 ^ 2 := by nlinarith
      have a2 : (e1 + e1B) * (1 - e1B) < 2 * e1B ^ 2 := by nlinarith
      have a3 : 0 < (e1 + e1B) * (1 - e1B) := by positivity
      nlinarith [mul_lt_mul_of_pos_right a1 a3,
        mul_lt_mul_of_pos_left a2 (by positivity : (0:ℝ) < e1 ^ 2)]
    have hpos : 0 < (e0 / e1B) ^ 2 + e0 / (1 - e1B) - ((e0 / e1) ^ 2 + e0 / (1 - e1)) := by
      rw [hθ]
      have : 0 < e1B - e1 := by linarith
      have : 0 < e1 ^ 2 * e1B ^ 2 - e0 * (e1 + e1B) * (1 - e1B) * (1 - e1) := by linarith
      have := hSf.2.2.2.2
      positivity
    have hmono : (e0 / e1B) ^ 2 + e0 / (1 - e1B) ≤ (e0B / e1B) ^ 2 + e0B / (1 - e1B) := by
      have k1 : e0 / e1B ≤ e0B / e1B := div_le_div_of_nonneg_right hc hb0.le
      have k2 : e0 / (1 - e1B) ≤ e0B / (1 - e1B) := div_le_div_of_nonneg_right hc hm2.le
      have k3 : 0 ≤ e0 / e1B := div_nonneg hSf.2.2.2.2.le hb0.le
      nlinarith
    rw [hA.eq3] at hmono
    linarith [hSf.2.2.2.1]
  -- Step 3: `e^{1,A} < e^1`
  have step3 : e1A < e1 :=
    lt_of_psi_lt_psi he1.le hA.e1A_lt (by rw [hA.psi_e1A, hSf.2.2.1]; exact step2)
  -- Step 4: `p^B < p_S`
  have step4 : pB < pS := by
    by_contra hc
    replace hc := not_lt.1 hc
    have k1 : e1 / (1 - e1) < e1B / (1 - e1B) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    have k2 : 0 < e1 / (1 - e1) := div_pos he1 (by linarith)
    nlinarith [mul_lt_mul_of_pos_left k1 hpS, mul_le_mul_of_nonneg_right hc
      (div_pos hA.e1B_pos (by linarith : (0:ℝ) < 1 - e1B)).le]
  exact ⟨step3, step1, step2, step4⟩

/-! ### Proposition 6 `prop:e1Ae1B` along a trajectory

The paper's argument: the inequality holds at the critical point, hence for large `t`; at the
last time `τ` where it fails, the difference vanishes and has negative right derivative, which is
impossible (`pos_of_eventually_pos`). The trajectory (a solution of the ODEs converging to the
critical point) is an input here; `prop_e1Ae1B_sol` (`AsymmetricDynamics.lean`) supplies it for
every solution of Problem S1 `prob:ODE1pe`. -/

/-- **Proposition 6 `prop:e1Ae1B`, claims 1–2, along a trajectory.** Let
`(e^{1,A}_t, e^{1,B}_t, p^B_t)` solve `eq:ODE1pe-eq1`, `eq:ODE1pe-eq2` on `[0, ∞)` (derivatives
within `[0, ∞)`, i.e. right derivatives at `t = 0`), with `e^{1,A}_t ∈ (0,1)`, `e^{1,B}_t < 1`,
`p^B_t < 1`, and converge to the critical point. Then `e^{1,A}_t < e^{1,B}_t` and
`v^{1,A}_t = 1 − e^{1,A}_t > v^{1,B}_t = 1 − e^{1,B}_t` for all `t ≥ 0`. -/
theorem prop_e1Ae1B_efforts {r a b c q : ℝ} (hr : 0 < r) (hcrit : IsCrit r a b c q)
    {e1A e1B e0B p : ℝ → ℝ}
    (hA : ∀ t, 0 ≤ t → HasDerivWithinAt e1A (F1A r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hB : ∀ t, 0 ≤ t → HasDerivWithinAt e1B (F1B r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hbox : ∀ t, 0 ≤ t → 0 < e1A t ∧ e1A t < 1 ∧ e1B t < 1 ∧ p t < 1)
    (hlimA : Filter.Tendsto e1A Filter.atTop (nhds a))
    (hlimB : Filter.Tendsto e1B Filter.atTop (nhds b)) :
    ∀ t, 0 ≤ t → e1A t < e1B t ∧ 1 - e1B t < 1 - e1A t := by
  obtain ⟨hab, -⟩ := prop_e1Ae1B_crit hr hcrit
  have h1 : ∀ t, 0 ≤ t → 0 < e1B t - e1A t := by
    refine pos_of_eventually_pos (fun t ht => ((hB t ht).sub (hA t ht)).continuousWithinAt)
      (fun t ht => ((hB t ht).sub (hA t ht)).mono (Ici_subset_Ici.2 ht))
      ((hlimB.sub hlimA).eventually (lt_mem_nhds (sub_pos.2 hab))) (fun t ht h0 _ => ?_)
    obtain ⟨hA0, hA1, -, hp1⟩ := hbox t ht
    have he : e1B t = e1A t := by linarith
    simp only [F1B, F1A, he]
    have : 0 < (1 - e1A t) * (1 - p t) * e1A t := by
      have : 0 < 1 - p t := by linarith
      have : 0 < 1 - e1A t := by linarith
      positivity
    nlinarith
  exact fun t ht => ⟨by linarith [h1 t ht], by linarith [h1 t ht]⟩

/-- **Proposition 6 `prop:e1Ae1B`, along a trajectory.** Under the hypotheses of
`prop_e1Ae1B_efforts`, let `v^{1,A/B}_t` (firm `A`'s value from an informed party's perspective)
solve equation (35) `eq:vAB`,
`−v̇^{1,A/B} = χ(e^{1,A}) − (r + e^{1,A} + e^{1,B}) v^{1,A/B}` with `χ(z) = z − z²/2`, and converge
to its stationary value `χ(e^{1,A}_*)/(r + e^{1,A}_* + e^{1,B}_*)`. Then for all `t ≥ 0`:
`e^{1,A}_t < e^{1,B}_t`, `v^{1,A}_t > v^{1,B}_t`, and `v^{1,A/B}_t < v^{1,B}_t = 1 − e^{1,B}_t`
(from an informed perspective `B` is better off).

At a zero `τ` of `D = v^{1,B} − v^{1,A/B}`, `Ḋ(τ) = χ(e^{1,A}_τ) − χ(e^{1,B}_τ) < 0` (claim 1 and
`χ` increasing on `[0, 1]`), using `−v̇^{1,B} = χ(e^{1,B}) − (r + e^{1,A} + e^{1,B}) v^{1,B}`
(`eq:ODE1p-eq2` with `e^{1,B} = 1 − v^{1,B}`). Inputs (not proved here): the trajectory and its
convergence (Lemma SE.2 `lem:convSS1p`, see `prop_e1Ae1B_sol`; `Bridge.lean` gives the
trajectory, `prop_e1Ae1B_of_SM`), and the equation for `v^{1,A/B}`. -/
theorem prop_e1Ae1B {r a b c q : ℝ} (hr : 0 < r) (hcrit : IsCrit r a b c q)
    {e1A e1B e0B p vAB : ℝ → ℝ}
    (hA : ∀ t, 0 ≤ t → HasDerivWithinAt e1A (F1A r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hB : ∀ t, 0 ≤ t → HasDerivWithinAt e1B (F1B r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt vAB
      (-(e1A t - 1 / 2 * e1A t ^ 2 - (r + e1A t + e1B t) * vAB t)) (Ici 0) t)
    (hbox : ∀ t, 0 ≤ t → 0 < e1A t ∧ e1A t < 1 ∧ e1B t < 1 ∧ p t < 1)
    (hlimA : Filter.Tendsto e1A Filter.atTop (nhds a))
    (hlimB : Filter.Tendsto e1B Filter.atTop (nhds b))
    (hlimV : Filter.Tendsto vAB Filter.atTop (nhds ((a - 1 / 2 * a ^ 2) / (r + a + b)))) :
    ∀ t, 0 ≤ t → e1A t < e1B t ∧ 1 - e1B t < 1 - e1A t ∧ vAB t < 1 - e1B t := by
  obtain ⟨-, -, hvcrit, hv1B⟩ := prop_e1Ae1B_crit hr hcrit
  have h1 := prop_e1Ae1B_efforts hr hcrit hA hB hbox hlimA hlimB
  have h3 : ∀ t, 0 ≤ t → 0 < (1 - e1B t) - vAB t := by
    refine pos_of_eventually_pos
      (fun t ht => (((hB t ht).const_sub 1).sub (hV t ht)).continuousWithinAt)
      (fun t ht => (((hB t ht).const_sub 1).sub (hV t ht)).mono (Ici_subset_Ici.2 ht)) ?_
      (fun t ht h0 _ => ?_)
    · have hlim : Filter.Tendsto (fun t => (1 - e1B t) - vAB t) Filter.atTop
          (nhds ((1 - b) - (a - 1 / 2 * a ^ 2) / (r + a + b))) :=
        (tendsto_const_nhds.sub hlimB).sub hlimV
      have hpos : 0 < (1 - b) - (a - 1 / 2 * a ^ 2) / (r + a + b) := by rw [← hv1B]; linarith
      exact hlim.eventually (lt_mem_nhds hpos)
    · obtain ⟨hA0, hA1, hB1, -⟩ := hbox t ht
      have hlt := (h1 t ht).1
      have hv : vAB t = 1 - e1B t := by linarith
      simp only [F1B, hv]
      nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : (0:ℝ) < 2 - e1A t - e1B t)]
  intro t ht
  have := h1 t ht; have := h3 t ht
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Proposition 6 `prop:e1Ae1B`, along a trajectory, with `v^{1,A/B}` the bounded
solution** of its equation (the paper: "the continuation values are their bounded solutions, so
they converge to the stationary values"; the convergence is `tendsto_of_bounded_linODE`). -/
theorem prop_e1Ae1B_of_bounded {r a b c q : ℝ} (hr : 0 < r) (hcrit : IsCrit r a b c q)
    {e1A e1B e0B p vAB : ℝ → ℝ}
    (hA : ∀ t, 0 ≤ t → HasDerivWithinAt e1A (F1A r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hB : ∀ t, 0 ≤ t → HasDerivWithinAt e1B (F1B r (e1A t) (e1B t) (e0B t) (p t)) (Ici 0) t)
    (hV : ∀ t, 0 ≤ t → HasDerivWithinAt vAB
      (-(e1A t - 1 / 2 * e1A t ^ 2 - (r + e1A t + e1B t) * vAB t)) (Ici 0) t)
    (hbox : ∀ t, 0 ≤ t → 0 < e1A t ∧ e1A t < 1 ∧ e1B t < 1 ∧ p t < 1)
    (hlimA : Filter.Tendsto e1A Filter.atTop (nhds a))
    (hlimB : Filter.Tendsto e1B Filter.atTop (nhds b))
    (hVbdd : ∃ M, ∀ t, 0 ≤ t → |vAB t| ≤ M) :
    ∀ t, 0 ≤ t → e1A t < e1B t ∧ 1 - e1B t < 1 - e1A t ∧ vAB t < 1 - e1B t := by
  obtain ⟨M, hM⟩ := hVbdd
  refine prop_e1Ae1B hr hcrit hA hB hV hbox hlimA hlimB ?_
  have hk : Filter.Tendsto (fun t => r + e1A t + e1B t) Filter.atTop (nhds (r + a + b)) :=
    (tendsto_const_nhds.add hlimA).add hlimB
  have hf : Filter.Tendsto (fun t => e1A t - 1 / 2 * e1A t ^ 2) Filter.atTop
      (nhds (a - 1 / 2 * a ^ 2)) :=
    hlimA.sub ((hlimA.pow 2).const_mul _)
  exact tendsto_of_bounded_linODE (by linarith [hcrit.e1A_pos, hcrit.e1B_pos])
    (fun t ht => (hV t ht).continuousWithinAt) (fun t ht => (hV t ht).mono (Ici_subset_Ici.2 ht))
    (fun t _ => by ring) hk hf hM

/-- **Lemma SE.6 `lem:constraints1p`.** Let `(e^{1,A}, e^{1,B}, e^{0,B}, p^B)` solve
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq4` at `t = 0` (right derivatives there) and satisfy the constraints of
Problem `prob:ODE1pe` together with `ṗ^B > 0` (i.e. `e^{0,B} > p^B e^{1,B}`) for all `t > 0`, with
`p^B_0 ∈ (0,1)`. Then the constraints hold at `t = 0` and `ṗ^B_0 > 0`.

Inputs for the last claim (as in the paper): if `ṗ^B_0 = 0` then `ė^{0,B}_0 < 0` (the conclusion of
Lemma `lem:e0Bdec`, see `lem_e0Bdec_core`), and `ė^{1,B}_0 ≥ 0` (from Lemma `lem:e1ABinc`).
The bounds on `e^{1,A}_0`, `e^{1,B}_0` use only the boundary signs of the vector field; the
paper's appeal to the monotonicity of `e^{1,A}`, `e^{1,B}` (Lemma `lem:e1ABinc`) is not needed. -/
theorem lem_constraints1p {r : ℝ} (hr : 0 < r) {e1A e1B e0B p : ℝ → ℝ}
    (hA : HasDerivWithinAt e1A (F1A r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Ici 0) 0)
    (hB : HasDerivWithinAt e1B (F1B r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Ici 0) 0)
    (hC : HasDerivWithinAt e0B (F0B r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Ici 0) 0)
    (hp : HasDerivWithinAt p (Fp r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Ici 0) 0)
    (hcons : ∀ t, 0 < t → 0 < e1A t ∧ e1A t < 1 ∧ 0 < e1B t ∧ e1B t < 1 ∧ 0 < e0B t ∧
      e0B t < 1 - e1B t ∧ p t * e1B t < e0B t)
    (hp0 : 0 < p 0) (hp1 : p 0 < 1)
    (h06 : e0B 0 = p 0 * e1B 0 → F0B r (e1A 0) (e1B 0) (e0B 0) (p 0) < 0)
    (h05 : 0 ≤ F1B r (e1A 0) (e1B 0) (e0B 0) (p 0)) :
    (0 < e1A 0 ∧ e1A 0 < 1) ∧ (0 < e1B 0 ∧ e1B 0 < 1) ∧ (0 < e0B 0 ∧ e0B 0 < 1 - e1B 0) ∧
      0 < Fp r (e1A 0) (e1B 0) (e0B 0) (p 0) := by
  -- `e^{1,B}_0 > 0`
  obtain ⟨b0, b0'⟩ := nonneg_at_zero (fun t ht => (hcons t ht).2.2.1) hB
  have hB0 : 0 < e1B 0 := by
    rcases b0.lt_or_eq with h | h
    · exact h
    · have := b0' h.symm
      have hA0 := (nonneg_at_zero (fun t ht => (hcons t ht).1) hA).1
      simp only [F1B, ← h] at this; nlinarith
  -- `e^{1,A}_0 > 0`
  obtain ⟨a0, a0'⟩ := nonneg_at_zero (fun t ht => (hcons t ht).1) hA
  have hA0 : 0 < e1A 0 := by
    rcases a0.lt_or_eq with h | h
    · exact h
    · have := a0' h.symm
      simp only [F1A, ← h] at this; nlinarith [mul_pos hp0 hB0]
  -- upper bounds `e^{1,A}_0 < 1`, `e^{1,B}_0 < 1`
  obtain ⟨a1, a1'⟩ := nonneg_at_zero (D := fun t => 1 - e1A t)
    (fun t ht => sub_pos.2 (hcons t ht).2.1) (hA.const_sub 1)
  have hA1 : e1A 0 < 1 := by
    rcases a1.lt_or_eq with h | h
    · linarith
    · have := a1' h.symm
      have he : e1A 0 = 1 := by linarith
      simp only [F1A, he] at this; nlinarith
  obtain ⟨b1, b1'⟩ := nonneg_at_zero (D := fun t => 1 - e1B t)
    (fun t ht => sub_pos.2 (hcons t ht).2.2.2.1) (hB.const_sub 1)
  have hB1 : e1B 0 < 1 := by
    rcases b1.lt_or_eq with h | h
    · linarith
    · have := b1' h.symm
      have he : e1B 0 = 1 := by linarith
      simp only [F1B, he] at this; nlinarith
  -- `e^{0,B}_0 > 0`
  obtain ⟨c0, c0'⟩ := nonneg_at_zero (fun t ht => (hcons t ht).2.2.2.2.1) hC
  have hC0 : 0 < e0B 0 := by
    rcases c0.lt_or_eq with h | h
    · exact h
    · have := c0' h.symm
      simp only [F0B, ← h] at this; nlinarith
  -- `e^{0,B}_0 < 1 − e^{1,B}_0`
  obtain ⟨s0, s0'⟩ := nonneg_at_zero (D := fun t => 1 - e1B t - e0B t)
    (fun t ht => by have := (hcons t ht).2.2.2.2.2.1; linarith)
    ((hB.const_sub 1).sub hC)
  have hS : e0B 0 < 1 - e1B 0 := by
    rcases s0.lt_or_eq with h | h
    · linarith
    · have := s0' h.symm
      have he : e0B 0 = 1 - e1B 0 := by linarith
      simp only [F0B, F1B, he] at this
      have h1 : 0 < 1 - e1B 0 := by linarith
      have := pow_pos h1 2
      nlinarith
  -- `ṗ_0 > 0`
  obtain ⟨d0, d0'⟩ := nonneg_at_zero (D := fun t => e0B t - p t * e1B t)
    (fun t ht => sub_pos.2 (hcons t ht).2.2.2.2.2.2) (hC.sub (hp.mul hB))
  have hD : 0 < e0B 0 - p 0 * e1B 0 := by
    rcases d0.lt_or_eq with h | h
    · exact h
    · have hd := d0' h.symm
      have h0 : e0B 0 = p 0 * e1B 0 := by linarith
      have hneg := h06 h0
      have hFp : Fp r (e1A 0) (e1B 0) (e0B 0) (p 0) = 0 := by simp only [Fp, h0, sub_self, mul_zero]
      rw [hFp] at hd
      nlinarith [mul_nonneg hp0.le h05]
  refine ⟨⟨hA0, hA1⟩, ⟨hB0, hB1⟩, ⟨hC0, hS⟩, ?_⟩
  simp only [Fp]
  exact mul_pos (by linarith) hD

end

end RevealingRR.Asymmetric
