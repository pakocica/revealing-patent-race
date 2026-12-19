import RevealingRR.ModelScaling
import RevealingRR.ModelMainPoly

/-!
# Proposition 8 `nprop:alleq` for the whole game, all parameters, `(1,1)` subgame included

`Model.gameProp12_poly` (`ModelMainPoly.lean`) states Proposition 8 (`nprop:alleq`) at
`a = v = 1` with the `(1,1)` continuation value `v11C ρ` plugged in. Here:

* `gameProp12Full_poly : … → GameProp12FullStatement`: the same at `a = v = 1`, for the
  whole game including the `(1,1)` subgame (`IsFullGameMPBE`, `ModelV11.lean`): no continuation
  value is an input, and the `(1,1)` effort is unique as well.
* `GameProp12GeneralStatement`, `gameProp12General_poly`: Proposition 8 `nprop:alleq` for **every**
  `a, v, r > 0`, as the paper states it, with the regimes decided by the research difficulty
  `ρ = a r / v` at the same thresholds `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)`. The
  proof is the change of units of `ModelScaling.lean` (Lemma A.3 `lem:norm` at the game level):
  `Scale.toNormalized` (`α = v`, `c = a/v`) and `Scale.fromNormalized` (`α = 1/v`, `c = v/a`).

## Premises

Exactly those of `gameProp12_poly` (= `Unconditional.prop_alleq_poly`): the box certificates
`hex`, `hth`, `hf234`, the four N7(b) data certificates and the root‑box data certificate; plus the
definitions D‑PAY … D‑POST and `IsMPE11` (D‑PAY/D‑DEV in state `(1,1)`).
-/

namespace RevealingRR.Model

open Set

noncomputable section

/-- **Proposition 8 (`nprop:alleq`) for all parameters**, whole game with the `(1,1)` subgame:
there are `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)` such that for **all**
`a, v, r > 0` the optional‑revelation game has a symmetric MPBE; any two coincide in the `(1,1)`
effort, on the pre‑revelation path and in the subgame values; and with the research difficulty
`ρ = a r / v` the equilibrium is no revelation for `ρ ≤ ρ_N`, mixed for `ρ_N < ρ < ρ_I`, instant
revelation for `ρ ≥ ρ_I` (Section `sec:model`, footnote `foot:normalization`). -/
def GameProp12GeneralStatement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ a v r : ℝ, 0 < a → 0 < v → 0 < r →
      (∃ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy)
        (p v0 v1 : ℝ → ℝ), IsFullGameMPBE a v r e11 τ post σ p v0 v1) ∧
      (∀ (e11 e11' : ℝ) (τ τ' : PostRevStrategy) (post post' : ℝ → PostPath)
        (σ σ' : RevStrategy) (p v0 v1 p' v0' v1' : ℝ → ℝ),
        IsFullGameMPBE a v r e11 τ post σ p v0 v1 →
        IsFullGameMPBE a v r e11' τ' post' σ' p' v0' v1' →
          e11 = e11' ∧
          (∀ t, 0 ≤ t → p t = p' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy)
        (p v0 v1 : ℝ → ℝ), IsFullGameMPBE a v r e11 τ post σ p v0 v1 →
          (a * r / v ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < a * r / v → a * r / v < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ a * r / v → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

namespace Scale

/-- **Lemma A.3 (`lem:norm`) at the game level, forward.** In the units `α = v` (value) and
`c = a / v` (time), an MPBE of the whole game at `(a, v, r)` is an MPBE at `(1, 1, a r / v)`. -/
theorem toNormalized {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBE a v r e11 τ post σ p v0 v1) :
    IsFullGameMPBE 1 1 (a * r / v) (a / v * e11) (postRev (a / v) τ)
      (fun ph => postPath v (a / v) (post ph)) (rev (a / v) σ) (tc (a / v) p)
      (sv v (a / v) v0) (sv v (a / v) v1) := by
  have H' := isFullGameMPBE_scale hv (div_pos ha hv) H
  have e1 : a / (v * (a / v)) = 1 := by field_simp
  have e2 : v / v = 1 := div_self hv.ne'
  have e3 : a / v * r = a * r / v := by ring
  rwa [e1, e2, e3] at H'

/-- **Lemma A.3 (`lem:norm`) at the game level, backward.** In the units `α = 1 / v`,
`c = v / a`, an MPBE of the whole game at `(1, 1, a r / v)` is an MPBE at `(a, v, r)`. -/
theorem fromNormalized {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBE 1 1 (a * r / v) e11 τ post σ p v0 v1) :
    IsFullGameMPBE a v r (v / a * e11) (postRev (v / a) τ)
      (fun ph => postPath (1 / v) (v / a) (post ph)) (rev (v / a) σ) (tc (v / a) p)
      (sv (1 / v) (v / a) v0) (sv (1 / v) (v / a) v1) := by
  have H' := isFullGameMPBE_scale (one_div_pos.2 hv) (div_pos hv ha) H
  have e1 : 1 / (1 / v * (v / a)) = a := by field_simp
  have e2 : 1 / (1 / v) = v := one_div_one_div v
  have e3 : v / a * (a * r / v) = r := by field_simp
  rwa [e1, e2, e3] at H'

end Scale

open Scale

/-- **Proposition 8 `nprop:alleq` for all parameters from its case `a = v = 1`.** Every equilibrium at
`(a, v, r)` is, after the change of units (`Scale.toNormalized`), one at `(1, 1, a r / v)`, and
back (`Scale.fromNormalized`); existence, uniqueness and the regime transfer, the regime being
decided by `ρ = a r / v`. Premises: `GameProp12FullStatement`. -/
theorem gameProp12General (h : GameProp12FullStatement) : GameProp12GeneralStatement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun a v r ha hv hr => ?_⟩
  have hρ : 0 < a * r / v := by positivity
  obtain ⟨hex, huniq, hcls⟩ := hmain (a * r / v) hρ
  have hc : 0 < a / v := div_pos ha hv
  have hback : ∀ t, a / v * (t / (a / v)) = t := fun t => mul_div_cancel₀ t hc.ne'
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e11, τ, post, σ, p, v0, v1, H⟩ := hex
    exact ⟨_, _, _, _, _, _, _, fromNormalized ha hv H⟩
  · intro e11 e11' τ τ' post post' σ σ' p v0 v1 p' v0' v1' H H'
    obtain ⟨he, hpath, hsub⟩ := huniq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (toNormalized ha hv H)
      (toNormalized ha hv H')
    refine ⟨mul_left_cancel₀ hc.ne' he, fun t ht => ?_, fun ph h0 h1 => ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hpath (t / (a / v)) (div_nonneg ht hc.le)
      simp only [tc, sv, rev, sk, hback] at h1 h2 h3 h4
      exact ⟨h1, mul_left_cancel₀ hc.ne' h2, (div_left_inj' hv.ne').1 h3,
        (div_left_inj' hv.ne').1 h4⟩
    · obtain ⟨k1, k2, k3⟩ := hsub ph h0 h1
      simp only [postPath, sv, mul_zero] at k1 k2 k3
      exact ⟨(div_left_inj' hv.ne').1 k1, (div_left_inj' hv.ne').1 k2,
        (div_left_inj' hv.ne').1 k3⟩
  · intro e11 τ post σ p v0 v1 H
    obtain ⟨c1, c2, c3⟩ := hcls _ _ _ _ _ _ _ (toNormalized ha hv H)
    refine ⟨fun h t ht => ?_, fun h1 h2 => ?_, fun h => ?_⟩
    · have := c1 h (t / (a / v)) (div_nonneg ht hc.le)
      simp only [tc, rev, sk, hback] at this
      exact (mul_eq_zero.1 this).resolve_left hc.ne'
    · obtain ⟨t, ht, hpos⟩ := c2 h1 h2
      simp only [tc, rev, sk] at hpos
      exact ⟨a / v * t, mul_nonneg hc.le ht, (mul_pos_iff_of_pos_left hc).1 hpos⟩
    · obtain ⟨hp, hG⟩ := c3 h
      refine ⟨fun t ht => ?_, ?_⟩
      · have := hp (t / (a / v)) (div_nonneg ht hc.le)
        simpa only [tc, hback] using this
      · simp only [rev, sk] at hG
        exact mul_left_cancel₀ hc.ne' hG

/-- **Proposition 8 (`nprop:alleq`) for the whole game with the `(1,1)` subgame derived
at the payoff level, from the certificates** (`a = v = 1`, `r = ρ`). Hypotheses: the certificates
of `Unconditional.prop_alleq_poly` (as `gameProp12_poly`). -/
theorem gameProp12Full_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12FullStatement :=
  gameProp12Full (gameProp12_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

/-- **Proposition 8 (`nprop:alleq`) for all `a, v, r > 0`, regimes in
`ρ = a r / v`, whole game with the `(1,1)` subgame, from the certificates.** Hypotheses: the
certificates of `Unconditional.prop_alleq_poly` (as `gameProp12_poly`). -/
theorem gameProp12General_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12GeneralStatement :=
  gameProp12General (gameProp12Full_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

end

end RevealingRR.Model
