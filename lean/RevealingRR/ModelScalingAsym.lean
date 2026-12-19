import RevealingRR.ModelScaling
import RevealingRR.ModelMain
import RevealingRR.Unconditional

/-!
# Normalization of the Section 6 game (`lem:norm`, `IsAsymMPBE`); Propositions 4 to 6 at all `a, v, r`

The change of units of `ModelScaling.lean` (unit of value `α > 0`, time scale `c > 0`; parameters
`a ↦ a/(α c)`, `v ↦ v/α`, `r ↦ c r`; beliefs `p ↦ p(c ·)`, values `w ↦ w(c ·)/α`, Markov
strategies `E ↦ c E`) applied to the game in which firm `A` is known to have a breakthrough
(Section `sec:ass`, `IsAsymMPBE`):

* `Scale.isAsymMPBE_scale`: the predicate is invariant (same shape as `isSymMPBE_scale`);
* `asymNormalization_iff`: Lemma A.3 (`lem:norm`) for this game, both directions: a profile is an
  MPBE at `(a, v, r)` iff the same profile in units of time `a / v` and of value `v` is an MPBE at
  `(1, 1, a r / v)`;
* `prop_uniqeq1p_general` (Proposition 4 `prop:uniqeq1p`): for all `a, v, r > 0` and every prior in
  `[0, 1)`, an MPBE exists, and in every MPBE the belief, the efforts along the path and the values
  are those of `solA (a r / v) p̂` rescaled (so any two MPBEs agree along the path);
* `prop_1peff_general` (Proposition 5 `prop:1peff`): `e^{1,A}`, `e^{1,B}` and the belief strictly
  increase, and the path converges to the rescaled critical point;
* `prop_e1Ae1B_general` (Proposition 6 `prop:e1Ae1B`): `e^{1,A} < e^{1,B}`, `v^{1,B} < v^{1,A}` and the
  informed-perspective value is below `v^{1,B}`.

Premises: none beyond the definitions; inputs `Main.asymNec`, `Main.asymSuf`, `Main.informedODE`,
`AsymCrit.solA_spec_all`, `AsymCrit.solA_unique_all`, `Unconditional.prop_1peff`,
`Asymmetric.lem_convSS1p`, `Asymmetric.prop_e1Ae1B_sol`, all hypothesis-free theorems.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

noncomputable section

namespace Scale

/-- The strategy of Section 6 in the new time unit: `c E` for each of the three efforts. -/
def asym (c : ℝ) (τ : AsymStrategy) : AsymStrategy := ⟨sk c τ.E1A, sk c τ.E1B, sk c τ.E0B⟩

/-- Closes the pointwise identities between scaled and unscaled hazards and flow values. -/
local macro "scale_pt'" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [asym, sk, tc, sv, sr, sf, Function.comp_apply]; ring)
    | simp
    | (field_simp; ring))

variable {a v r α c : ℝ}

/-- **The MPBE of the game with one firm known to have a breakthrough (Section 6, `sec:ass`) is
invariant** under the change of units (Lemma A.3 `lem:norm`). -/
theorem isAsymMPBE_scale (hα : 0 < α) (hc : 0 < c) {ph : ℝ} {τ : AsymStrategy}
    {p v1A v1B v0B : ℝ → ℝ} (H : IsAsymMPBE a v r ph τ p v1A v1B v0B) :
    IsAsymMPBE (a / (α * c)) (v / α) (c * r) ph (asym c τ) (tc c p) (sv α c v1A)
      (sv α c v1B) (sv α c v0B) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  refine ⟨admissible_scale hc.le hc H.admA (fun _ => rfl),
    admissible_scale hc.le hc H.admB1 (fun _ => rfl),
    admissible_scale hc.le hc H.admB0 (fun _ => rfl),
    bayesPath_scale hc H.bayes (fun _ => rfl) (fun _ => rfl) (fun _ => by simp),
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht e he => ?_, fun t ht e he => ?_,
    fun t ht e W he hW hWle => ?_⟩
  · refine Eq.trans ?_ (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0)
      (h := fun s => p s * τ.E1B (p s)) (e := τ.E1A ∘ p) hα.ne' hc (fun _ => by scale_pt')
      (fun _ => by scale_pt') (fun _ => by scale_pt') (fun _ => by scale_pt') t).symm
    simp only [sv, H.valA (c * t) (hct t ht)]
  · refine Eq.trans ?_ (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := τ.E1B ∘ p) hα.ne' hc (fun _ => by scale_pt') (fun _ => by scale_pt')
      (fun _ => by scale_pt') (fun _ => by scale_pt') t).symm
    simp only [sv, H.valB1 (c * t) (hct t ht)]
  · refine Eq.trans ?_ (payoff_scale_gen (U := v1B) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := τ.E0B ∘ p) hα.ne' hc (fun _ => by scale_pt') (fun _ => by scale_pt')
      (fun _ => by scale_pt') (fun _ => by scale_pt') t).symm
    simp only [sv, H.valB0 (c * t) (hct t ht)]
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0)
      (h := fun s => p s * τ.E1B (p s)) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc
      (fun _ => by scale_pt') (fun _ => by scale_pt') (fun _ => by scale_pt')
      (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.optA _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt')
      (fun _ => by scale_pt') (fun _ => by scale_pt') (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.optB1 _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · refine Eq.trans_le (payoff_scale_gen (U := fun u => α * W (c⁻¹ * u)) (J := fun _ => 0)
      (h := τ.E1A ∘ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (unscale_value hα hc W)
      (fun _ => by scale_pt') (fun _ => by scale_pt') (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.optB0 _ (hct t ht) _ _ (admissible_unscale hc he)
      (bounded_unscale hc hW) (le_unscale hα hc hWle)) hα.le

/-- The informed-perspective value (D‑INF, Proposition 6 `prop:e1Ae1B`) transforms like every value. -/
theorem informedValue_scale (hα : 0 < α) (hc : 0 < c) (τ : AsymStrategy) (p : ℝ → ℝ) (t : ℝ) :
    informedValue (a / (α * c)) (v / α) (c * r) (asym c τ) (tc c p) t =
      informedValue a v r τ p (c * t) / α := by
  unfold informedValue
  exact payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1B ∘ p) (e := τ.E1A ∘ p)
    hα.ne' hc (fun _ => by scale_pt') (fun _ => by scale_pt') (fun _ => by scale_pt')
    (fun _ => by scale_pt') t

theorem asym_asym {c c' : ℝ} (h : c * c' = 1) (τ : AsymStrategy) : asym c (asym c' τ) = τ := by
  rcases τ with ⟨E1, E2, E3⟩
  have hk : ∀ E : ℝ → ℝ, sk c (sk c' E) = E := fun E => by
    funext x; simp only [sk, ← mul_assoc, h, one_mul]
  simp only [asym, hk]

theorem tc_tc {c c' : ℝ} (h : c' * c = 1) (p : ℝ → ℝ) : tc c (tc c' p) = p := by
  funext s; simp only [tc, ← mul_assoc, h, one_mul]

theorem sv_sv {α α' c c' : ℝ} (hα : α' * α = 1) (hc : c' * c = 1) (f : ℝ → ℝ) :
    sv α c (sv α' c' f) = f := by
  funext s; simp only [sv, ← mul_assoc, hc, one_mul, div_div, hα, div_one]

end Scale

open Scale

/-- **Lemma A.3 (`lem:norm`) for the game of Section 6 (`sec:ass`).** For `a, v > 0` (any `r`),
a profile is an MPBE of the game with one firm known to have a breakthrough at `(a, v, r)` iff
the same profile in units of time `a / v` (beliefs `p(t a / v)`, efforts `× a / v`) and of value
`v` (values `/ v`) is an MPBE at `(1, 1, a r / v)`. -/
theorem asymNormalization_iff {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (τ : AsymStrategy)
    (p v1A v1B v0B : ℝ → ℝ) :
    IsAsymMPBE a v r ph τ p v1A v1B v0B ↔
      IsAsymMPBE 1 1 (a * r / v) ph (asym (a / v) τ) (tc (a / v) p) (sv v (a / v) v1A)
        (sv v (a / v) v1B) (sv v (a / v) v0B) := by
  constructor
  · intro H
    have H' := isAsymMPBE_scale hv (div_pos ha hv) H
    have e1 : a / (v * (a / v)) = 1 := by field_simp
    have e2 : v / v = 1 := div_self hv.ne'
    have e3 : a / v * r = a * r / v := by ring
    rwa [e1, e2, e3] at H'
  · intro H
    have H' := isAsymMPBE_scale (inv_pos.2 hv) (div_pos hv ha) H
    have e1 : 1 / (v⁻¹ * (v / a)) = a := by field_simp
    have e2 : 1 / v⁻¹ = v := by simp
    have e3 : v / a * (a * r / v) = r := by field_simp
    have hc : v / a * (a / v) = 1 := by field_simp
    have hc' : a / v * (v / a) = 1 := by field_simp
    have hα : v * v⁻¹ = 1 := mul_inv_cancel₀ hv.ne'
    rwa [e1, e2, e3, asym_asym hc, tc_tc hc', sv_sv hα hc', sv_sv hα hc', sv_sv hα hc'] at H'

/-- From an MPBE at `(a, v, r)`: the normalized path solves Problem S1 `prob:ODE1pe` at
`ρ = a r / v`, and the equilibrium objects at date `t` are those of that solution at `t v / a`,
rescaled. -/
theorem asymMPBE_rescaled {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hph0 : 0 ≤ ph) (hph1 : ph < 1) {τ : AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (H : IsAsymMPBE a v r ph τ p v1A v1B v0B) :
    Asymmetric.IsProblemSol (a * r / v) ph (asymState (asym (a / v) τ) (tc (a / v) p)) ∧
    ∀ t, 0 ≤ t →
      p t = asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 3 ∧
      τ.E1A (p t) = v / a * asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 0 ∧
      τ.E1B (p t) = v / a * asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 1 ∧
      τ.E0B (p t) = v / a * asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 2 ∧
      v1A t = v * (1 - asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 0) ∧
      v1B t = v * (1 - asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 1) ∧
      v0B t = v * (1 - asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 1 -
        asymState (asym (a / v) τ) (tc (a / v) p) (v / a * t) 2) := by
  have hρ : 0 < a * r / v := by positivity
  have H' := (asymNormalization_iff ha hv τ p v1A v1B v0B).1 H
  obtain ⟨hsol, hval⟩ := Main.asymNec _ _ _ _ _ _ _ hρ hph0 hph1 H'
  refine ⟨hsol, fun t ht => ?_⟩
  have hs : 0 ≤ v / a * t := by positivity
  have ht' : a / v * (v / a * t) = t := by field_simp
  have hk : v / a * (a / v) = 1 := by field_simp
  obtain ⟨h1, h2, h3⟩ := hval _ hs
  simp only [asymState, asym, sk, tc, sv, ht', Matrix.cons_val] at h1 h2 h3 ⊢
  refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, hk, one_mul]
  · rw [← mul_assoc, hk, one_mul]
  · rw [← mul_assoc, hk, one_mul]
  · rw [div_eq_iff hv.ne'] at h1; rw [h1]; ring
  · rw [div_eq_iff hv.ne'] at h2; rw [h2]; ring
  · rw [div_eq_iff hv.ne'] at h3; rw [h3]; ring

/-- **Proposition 4 (`prop:uniqeq1p`) for all `a, v, r > 0`.** For every prior `p̂ ∈ [0, 1)` the
game with one firm known to have a breakthrough has an MPBE, and in every MPBE the belief path,
the efforts along it and the values are, at each date `t ≥ 0`, those of the solution `solA ρ p̂`
of Problem S1 `prob:ODE1pe` at `ρ = a r / v` and date `t v / a`, efforts multiplied by `v / a`
and values by `v`. In particular any two MPBEs agree along the path. -/
theorem prop_uniqeq1p_general {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hph0 : 0 ≤ ph) (hph1 : ph < 1) :
    (∃ (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ), IsAsymMPBE a v r ph τ p v1A v1B v0B) ∧
    ∀ (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ), IsAsymMPBE a v r ph τ p v1A v1B v0B →
      ∀ t, 0 ≤ t →
        p t = MainTheorem.solA (a * r / v) ph (v / a * t) 3 ∧
        τ.E1A (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 0 ∧
        τ.E1B (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 1 ∧
        τ.E0B (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 2 ∧
        v1A t = v * (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 0) ∧
        v1B t = v * (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 1) ∧
        v0B t = v * (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 1 -
          MainTheorem.solA (a * r / v) ph (v / a * t) 2) := by
  have hρ : 0 < a * r / v := by positivity
  refine ⟨?_, fun τ p v1A v1B v0B H t ht => ?_⟩
  · obtain ⟨τ, w1A, w1B, w0B, H, -⟩ :=
      Main.asymSuf _ _ _ hρ (AsymCrit.solA_spec_all hρ hph0 hph1)
    have H' := isAsymMPBE_scale (inv_pos.2 hv) (div_pos hv ha) H
    have e1 : 1 / (v⁻¹ * (v / a)) = a := by field_simp
    have e2 : 1 / v⁻¹ = v := by simp
    have e3 : v / a * (a * r / v) = r := by field_simp
    rw [e1, e2, e3] at H'
    exact ⟨_, _, _, _, _, H'⟩
  · obtain ⟨hsol, hval⟩ := asymMPBE_rescaled ha hv hr hph0 hph1 H
    have hs : 0 ≤ v / a * t := by positivity
    have hx := AsymCrit.solA_unique_all hρ hph0 hph1 hsol (mem_Ici.2 hs)
    rw [← hx]
    exact hval t ht

/-- `t ↦ k f(c t)` is strictly increasing on `[0, ∞)` if `f` is (`k, c > 0`). -/
theorem strictMonoOn_rescale {f g : ℝ → ℝ} {k c : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hf : StrictMonoOn f (Ici 0)) (hg : ∀ t, 0 ≤ t → g t = k * f (c * t)) :
    StrictMonoOn g (Ici 0) := by
  intro s hs t ht hst
  rw [hg s hs, hg t ht]
  exact mul_lt_mul_of_pos_left (hf (mem_Ici.2 (mul_nonneg hc.le hs))
    (mem_Ici.2 (mul_nonneg hc.le ht)) (mul_lt_mul_of_pos_left hst hc)) hk

/-- `t ↦ k f(c t)` tends to `k l` if `f` tends to `l` (`c > 0`). -/
theorem tendsto_rescale {f g : ℝ → ℝ} {k c l : ℝ} (hc : 0 < c)
    (hf : Tendsto f atTop (𝓝 l)) (hg : ∀ t, 0 ≤ t → g t = k * f (c * t)) :
    Tendsto g atTop (𝓝 (k * l)) := by
  have h1 : Tendsto (fun t => k * f (c * t)) atTop (𝓝 (k * l)) :=
    (hf.comp (tendsto_id.const_mul_atTop hc)).const_mul k
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (hg t ht).symm

/-- **Proposition 5 (`prop:1peff`) for all `a, v, r > 0`.** In every MPBE of the game with one firm
known to have a breakthrough, with prior `p̂ ∈ [0, p*_{BA})` (`p*_{BA}` at `ρ = a r / v`), the
efforts `e^{1,A}_t`, `e^{1,B}_t` and the belief `p_t` are strictly increasing on `t ≥ 0`, the
belief tends to `p*_{BA}`, and the efforts tend to `v / a` times the critical efforts of
Lemma E.1 `lem:uniqueSS1p` at `ρ`. -/
theorem prop_1peff_general {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hph0 : 0 ≤ ph) (hph : ph < MainTheorem.pStarA (a * r / v)) {τ : AsymStrategy}
    {p v1A v1B v0B : ℝ → ℝ} (H : IsAsymMPBE a v r ph τ p v1A v1B v0B) :
    StrictMonoOn (fun t => τ.E1A (p t)) (Ici 0) ∧ StrictMonoOn (fun t => τ.E1B (p t)) (Ici 0) ∧
    StrictMonoOn p (Ici 0) ∧
    Tendsto p atTop (𝓝 (MainTheorem.pStarA (a * r / v))) ∧
    Tendsto (fun t => τ.E1A (p t)) atTop (𝓝 (v / a * (MainTheorem.critA (a * r / v)).1)) ∧
    Tendsto (fun t => τ.E1B (p t)) atTop (𝓝 (v / a * (MainTheorem.critA (a * r / v)).2.1)) ∧
    Tendsto (fun t => τ.E0B (p t)) atTop
      (𝓝 (v / a * (MainTheorem.critA (a * r / v)).2.2.1)) := by
  have hρ : 0 < a * r / v := by positivity
  have hph1 : ph < 1 := hph.trans (MainTheorem.pStarA_lt_one hρ)
  obtain ⟨hsol, hval⟩ := asymMPBE_rescaled ha hv hr hph0 hph1 H
  set x := asymState (asym (a / v) τ) (tc (a / v) p)
  have hcrit := MainTheorem.critA_spec hρ
  obtain ⟨-, hm0, hm1⟩ := Unconditional.prop_1peff hρ hcrit hph0 hph hsol
  obtain ⟨hlim, hmp, -⟩ := Asymmetric.lem_convSS1p hρ hcrit hsol
  have hl : ∀ i : Fin 4, Tendsto (fun t => x t i) atTop
      (𝓝 (![(MainTheorem.critA (a * r / v)).1, (MainTheorem.critA (a * r / v)).2.1,
        (MainTheorem.critA (a * r / v)).2.2.1, (MainTheorem.critA (a * r / v)).2.2.2] i)) :=
    fun i => tendsto_pi_nhds.1 hlim i
  have hk : 0 < v / a := div_pos hv ha
  refine ⟨strictMonoOn_rescale hk hk hm0 (fun t ht => (hval t ht).2.1),
    strictMonoOn_rescale hk hk hm1 (fun t ht => (hval t ht).2.2.1),
    strictMonoOn_rescale one_pos hk (hmp hph) (fun t ht => (hval t ht).1.trans (one_mul _).symm),
    ?_, tendsto_rescale hk (hl 0) (fun t ht => (hval t ht).2.1),
    tendsto_rescale hk (hl 1) (fun t ht => (hval t ht).2.2.1),
    tendsto_rescale hk (hl 2) (fun t ht => (hval t ht).2.2.2.1)⟩
  have := tendsto_rescale (g := p) (k := 1) hk (hl 3)
    (fun t ht => (hval t ht).1.trans (one_mul _).symm)
  simpa [MainTheorem.pStarA] using this

/-- **Proposition 6 (`prop:e1Ae1B`) for all `a, v, r > 0`.** In every MPBE of the game with one firm
known to have a breakthrough, with any prior `p̂ ∈ [0, 1)`, at every date `t ≥ 0`:
`e^{1,A}_t < e^{1,B}_t`, `v^{1,B}_t < v^{1,A}_t`, and the informed-perspective value
`v^{1,A/B}_t` (D‑INF) is below `v^{1,B}_t` (from an informed perspective `B` is better off). -/
theorem prop_e1Ae1B_general {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hph0 : 0 ≤ ph) (hph1 : ph < 1) {τ : AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (H : IsAsymMPBE a v r ph τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → τ.E1A (p t) < τ.E1B (p t) ∧ v1B t < v1A t ∧
      informedValue a v r τ p t < v1B t := by
  have hρ : 0 < a * r / v := by positivity
  obtain ⟨hsol, hval⟩ := asymMPBE_rescaled ha hv hr hph0 hph1 H
  have H' := (asymNormalization_iff ha hv τ p v1A v1B v0B).1 H
  obtain ⟨⟨M, hM⟩, hode⟩ := Main.informedODE _ _ _ _ _ _ _ hρ H'
  obtain ⟨hlt, hinf⟩ := Asymmetric.prop_e1Ae1B_sol hρ hsol
  set I := informedValue 1 1 (a * r / v) (asym (a / v) τ) (tc (a / v) p) with hIdef
  set x := asymState (asym (a / v) τ) (tc (a / v) p) with hxdef
  have hcont : ContinuousOn I (Ici 0) := by
    have := (payoff_deriv 1 (a * r / v) _ _ _ _ hρ (Bounds.boundedPath_const 1)
      (Bounds.boundedPath_const 0) H'.admB1 H'.admA).1
    rw [hIdef]; exact this
  have h0 := hsol.sol.coord_cont 0
  have h1 := hsol.sol.coord_cont 1
  have hg : ContinuousOn
      (fun s => -(x s 0 - 1 / 2 * x s 0 ^ 2 - (a * r / v + x s 0 + x s 1) * I s)) (Ici 0) :=
    ((h0.sub (continuousOn_const.mul (h0.pow 2))).sub
      (((continuousOn_const.add h0).add h1).mul hcont)).neg
  have hd' : ∀ s, 0 ≤ s → HasDerivWithinAt I
      (-(x s 0 - 1 / 2 * x s 0 ^ 2 - (a * r / v + x s 0 + x s 1) * I s)) (Ici s) s :=
    fun s hs => (hode s hs).congr_deriv (by rw [hxdef]; simp only [asymState]; simp)
  have hI := hinf I (fun t ht => by
      rcases ht.lt_or_eq with h | h
      · exact (Asymmetric.hasDerivAt_of_rderiv h hcont hg hd').hasDerivWithinAt
      · subst h; exact hd' 0 le_rfl)
    ⟨M, hM⟩
  intro t ht
  have hs : 0 ≤ v / a * t := by positivity
  obtain ⟨-, h0, h1, -, h4, h5, -⟩ := hval t ht
  have hk : 0 < v / a := div_pos hv ha
  have hx := hlt _ hs
  have hIt := hI _ hs
  have e1 : a / v * (v / a * t) = t := by field_simp
  have e2 := informedValue_scale (a := a) (v := v) (r := r) hv (div_pos ha hv) τ p (v / a * t)
  have ea : a / (v * (a / v)) = 1 := by field_simp
  have eb : v / v = 1 := div_self hv.ne'
  have ec : a / v * r = a * r / v := by ring
  rw [ea, eb, ec, e1, ← hIdef] at e2
  rw [e2, div_lt_iff₀ hv] at hIt
  refine ⟨?_, ?_, ?_⟩
  · rw [h0, h1]; exact mul_lt_mul_of_pos_left hx.1 hk
  · rw [h4, h5]; exact mul_lt_mul_of_pos_left hx.2 hv
  · rw [h5]; linarith

end

end RevealingRR.Model
