import RevealingRR.ModelV11

/-!
# Normalization of the game (Lemma A.3 `lem:norm`, footnote `foot:normalization`)

The paper states its results for general `(a, v, r)` in terms of the research difficulty
`ρ = a r / v` (Section `sec:model`, footnote `foot:normalization`; Proposition 8 `nprop:alleq`), and
proves them under `a = v = 1` (Lemma A.3 `lem:norm`). Here the change of units is proved **at
the game level**: a unit of value `α > 0` and a time scale `c > 0` (`t ↦ c t`) map

* paths: beliefs `p ↦ p(c ·)` (`tc`), values `w ↦ w(c ·)/α` (`sv`), rates (efforts, hazards)
  `e ↦ c e(c ·)` (`sr`), flow values `J ↦ c J(c ·)/α` (`sf`);
* Markov strategies (functions of the belief): `E ↦ c E` (`sk`);
* parameters: `a ↦ a/(α c)`, `v ↦ v/α`, `r ↦ c r`, `v11 ↦ v11/α`;

and the payoff functional (D‑PAY) transforms covariantly (`payoff_scale`, `payoffUpTo_scale`);
deviations (D‑DEV), Bayes consistency (D‑BAYES), regularity (`PiecewiseCont`, D‑LIP) and every
equilibrium predicate are preserved (`Scale.isSymMPBE_scale`, `isPostRevMPBE_scale`,
`isRevMPBE_scale`, `isRevGameMPBE_scale`, `isMPE11_scale`, `isFullGameMPBE_scale`; beliefs:
`bayesPath_scale`, `markovBeliefPath_scale`). With `α = v`, `c = a/v` the game at
`(a, v, r)` becomes the game at `(1, 1, a r / v)`; the inverse change `α = 1/v`, `c = v/a` goes
back. `symNormalization : SymNormalizationStatement` is the interface's statement. The headline
for all `a, v, r > 0` is in `ModelMainPoly2.lean`.

## Premises

None beyond the definitions (D‑PAY, D‑DEV, D‑BAYES, D‑MARKOV, D‑REV, D‑LIP, D‑POST) and, for the
`(1,1)` subgame, those of `ModelV11.lean`. Change of variables in the integrals:
`integral_comp_mul_left_Ioi`, `intervalIntegral.integral_comp_mul_left` (Mathlib).
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (MarkovBeliefPath drift)
open RevealingRR.MainTheorem (PiecewiseCont)

noncomputable section

namespace Scale

/-! ## The change of units -/

/-- Belief path in the new time unit: `p(c t)`. -/
def tc (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun s => f (c * s)

/-- Value path in the new units: `w(c t)/α`. -/
def sv (α c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun s => f (c * s) / α

/-- Rate path (effort, hazard) in the new time unit: `c e(c t)`. -/
def sr (c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun s => c * f (c * s)

/-- Flow value (hazard × value) in the new units: `c J(c t)/α`. -/
def sf (α c : ℝ) (f : ℝ → ℝ) : ℝ → ℝ := fun s => c * f (c * s) / α

/-- A Markov strategy (rate as a function of the belief) in the new time unit: `c E(x)`. -/
def sk (c : ℝ) (E : ℝ → ℝ) : ℝ → ℝ := fun x => c * E x

/-- Symmetric strategy of Section 5 in the new time unit. -/
def sym (c : ℝ) (σ : SymStrategy) : SymStrategy := ⟨sk c σ.E1, sk c σ.E0⟩

/-- Pre‑revelation mixed strategy (D‑REV) in the new time unit. -/
def rev (c : ℝ) (σ : RevStrategy) : RevStrategy := ⟨sk c σ.E1, sk c σ.E0, sk c σ.G⟩

/-- Post‑revelation strategy (D‑POST) in the new time unit. -/
def postRev (c : ℝ) (τ : PostRevStrategy) : PostRevStrategy :=
  ⟨sk c τ.E1A, sk c τ.E1B, sk c τ.E0B, sk c τ.GB⟩

/-- Post‑revelation equilibrium data in the new units. -/
def postPath (α c : ℝ) (q : PostPath) : PostPath :=
  ⟨tc c q.p, sv α c q.v1A, sv α c q.v1B, sv α c q.v0B⟩

/-- Closes the pointwise identities between scaled and unscaled hazards and flow values. -/
local macro "scale_pt" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [symHazard, revHaz, revJ1, revJ0, sym, rev, postRev, sk, tc, sv, sr, sf,
        Function.comp_apply]; ring)
    | simp
    | (field_simp; ring))

/-! ## Measurability, admissibility, boundedness -/

/-- Measurability on `[0, ∞)` is preserved by the time change `s ↦ c s`, `c > 0`. -/
theorem aesm_comp_mul {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (fun s => f (c * s)) (volume.restrict (Ici 0)) := by
  rw [← aestronglyMeasurable_indicator_iff measurableSet_Ici] at hf ⊢
  have hq : QuasiMeasurePreserving (fun s : ℝ => c * s) volume volume :=
    ⟨measurable_const_mul c, by
      rw [Real.map_volume_mul_left hc.ne']; exact Measure.smul_absolutelyContinuous⟩
  convert hf.comp_quasiMeasurePreserving hq using 1
  funext s
  simp only [Function.comp, indicator, mem_Ici, mul_nonneg_iff_of_pos_left hc]

/-- Right‑continuity is preserved by the time change. -/
theorem rcont_comp_mul {f : ℝ → ℝ} {c s : ℝ} (hc : 0 < c)
    (hf : ContinuousWithinAt f (Ici (c * s)) (c * s)) :
    ContinuousWithinAt (fun u => f (c * u)) (Ici s) s :=
  hf.comp (continuous_const.mul continuous_id).continuousWithinAt
    (fun _ hu => mul_le_mul_of_nonneg_left (mem_Ici.1 hu) hc.le)

/-- **D‑DEV is invariant:** `k f(c ·)` is admissible if `f` is (`k ≥ 0`, `c > 0`). -/
theorem admissible_scale {f g : ℝ → ℝ} {k c : ℝ} (hk : 0 ≤ k) (hc : 0 < c)
    (hf : AdmissiblePath f) (hg : ∀ s, g s = k * f (c * s)) : AdmissiblePath g := by
  obtain rfl : g = fun s => k * f (c * s) := funext hg
  obtain ⟨M, hM⟩ := hf.bdd
  have hcs : ∀ s, 0 ≤ s → 0 ≤ c * s := fun s hs => mul_nonneg hc.le hs
  exact ⟨(aesm_comp_mul hc hf.meas).const_mul k,
    fun s hs => mul_nonneg hk (hf.nonneg _ (hcs s hs)),
    ⟨k * M, fun s hs => mul_le_mul_of_nonneg_left (hM _ (hcs s hs)) hk⟩,
    fun s hs => continuousWithinAt_const.mul (rcont_comp_mul hc (hf.rcont _ (hcs s hs)))⟩

/-- `k f(c ·)` is a bounded path if `f` is (`c > 0`). -/
theorem bounded_scale {f g : ℝ → ℝ} {k c : ℝ} (hc : 0 < c) (hf : BoundedPath f)
    (hg : ∀ s, g s = k * f (c * s)) : BoundedPath g := by
  obtain rfl : g = fun s => k * f (c * s) := funext hg
  obtain ⟨M, hM⟩ := hf.bdd
  have hcs : ∀ s, 0 ≤ s → 0 ≤ c * s := fun s hs => mul_nonneg hc.le hs
  exact ⟨(aesm_comp_mul hc hf.meas).const_mul k,
    ⟨|k| * M, fun s hs => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM _ (hcs s hs)) (abs_nonneg k)⟩,
    fun s hs => continuousWithinAt_const.mul (rcont_comp_mul hc (hf.rcont _ (hcs s hs)))⟩

/-- A deviation in the new units comes from a deviation in the old ones:
`e s = c ê(c s)` with `ê u = c⁻¹ e(c⁻¹ u)`. -/
theorem unscale_rate {c : ℝ} (hc : 0 < c) (e : ℝ → ℝ) (s : ℝ) :
    e s = c * (fun u => c⁻¹ * e (c⁻¹ * u)) (c * s) := by
  simp only [← mul_assoc, mul_inv_cancel₀ hc.ne', inv_mul_cancel₀ hc.ne', one_mul]

/-- A continuation value in the new units comes from one in the old units:
`W s = Ŵ(c s)/α` with `Ŵ u = α W(c⁻¹ u)`. -/
theorem unscale_value {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (W : ℝ → ℝ) (s : ℝ) :
    W s = (fun u => α * W (c⁻¹ * u)) (c * s) / α := by
  simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  field_simp

theorem admissible_unscale {c : ℝ} (hc : 0 < c) {e : ℝ → ℝ} (he : AdmissiblePath e) :
    AdmissiblePath (fun u => c⁻¹ * e (c⁻¹ * u)) :=
  admissible_scale (inv_pos.2 hc).le (inv_pos.2 hc) he (fun _ => rfl)

theorem bounded_unscale {α c : ℝ} (hc : 0 < c) {W : ℝ → ℝ} (hW : BoundedPath W) :
    BoundedPath (fun u => α * W (c⁻¹ * u)) :=
  bounded_scale (inv_pos.2 hc) hW (fun _ => rfl)

/-- The bound `W ≤ v¹` of a state‑0 deviation transfers to the old units. -/
theorem le_unscale {α c : ℝ} (hα : 0 < α) (hc : 0 < c) {W w : ℝ → ℝ}
    (h : ∀ s, 0 ≤ s → W s ≤ w (c * s) / α) : ∀ s, 0 ≤ s → α * W (c⁻¹ * s) ≤ w s := by
  intro s hs
  have h1 := h (c⁻¹ * s) (mul_nonneg (inv_pos.2 hc).le hs)
  rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul, le_div_iff₀ hα] at h1
  linarith

/-! ## D‑PAY is covariant -/

theorem exitRate_scale {r c : ℝ} (h e : ℝ → ℝ) (u : ℝ) :
    exitRate (c * r) (sr c h) (sr c e) u = c * exitRate r h e (c * u) := by
  simp only [exitRate, sr]; ring

theorem disc_scale {r c : ℝ} (hc : 0 < c) (h e : ℝ → ℝ) (t s : ℝ) :
    disc (exitRate (c * r) (sr c h) (sr c e)) t s = disc (exitRate r h e) (c * t) (c * s) := by
  unfold disc
  congr 2
  simp_rw [exitRate_scale]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u => exitRate r h e u) hc.ne', smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

theorem flow_scale {a α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (U J e : ℝ → ℝ) (s : ℝ) :
    flow (a / (α * c)) (sv α c U) (sf α c J) (sr c e) s = c / α * flow a U J e (c * s) := by
  simp only [flow, sv, sf, sr]
  field_simp

/-- **The payoff functional (D‑PAY) is covariant under the change of units.** -/
theorem payoff_scale {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (U J h e : ℝ → ℝ) (t : ℝ) :
    payoff (a / (α * c)) (c * r) (sv α c U) (sf α c J) (sr c h) (sr c e) t =
      payoff a r U J h e (c * t) / α := by
  unfold payoff
  have key := integral_comp_mul_left_Ioi
    (fun x => disc (exitRate r h e) (c * t) x * flow a U J e x) t hc
  simp only [smul_eq_mul] at key
  calc ∫ s in Ioi t, disc (exitRate (c * r) (sr c h) (sr c e)) t s *
          flow (a / (α * c)) (sv α c U) (sf α c J) (sr c e) s
      = ∫ s in Ioi t, c / α * (disc (exitRate r h e) (c * t) (c * s) * flow a U J e (c * s)) := by
        congr 1; funext s; rw [disc_scale hc, flow_scale hα hc]; ring
    _ = c / α * ∫ s in Ioi t, disc (exitRate r h e) (c * t) (c * s) * flow a U J e (c * s) :=
        integral_const_mul _ _
    _ = c / α * (c⁻¹ * ∫ s in Ioi (c * t), disc (exitRate r h e) (c * t) s * flow a U J e s) := by
        rw [key]
    _ = _ := by field_simp

/-- `payoffUpTo` (a deviation that reveals at `T`, D‑REV) is covariant as well. -/
theorem payoffUpTo_scale {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (U J h e : ℝ → ℝ)
    (t T V : ℝ) :
    payoffUpTo (a / (α * c)) (c * r) (sv α c U) (sf α c J) (sr c h) (sr c e) t T (V / α) =
      payoffUpTo a r U J h e (c * t) (c * T) V / α := by
  unfold payoffUpTo
  have key := intervalIntegral.integral_comp_mul_left
    (fun x => disc (exitRate r h e) (c * t) x * flow a U J e x) (a := t) (b := T) hc.ne'
  simp only [smul_eq_mul] at key
  have hI : ∫ s in t..T, disc (exitRate (c * r) (sr c h) (sr c e)) t s *
        flow (a / (α * c)) (sv α c U) (sf α c J) (sr c e) s
      = c / α * ∫ s in t..T, disc (exitRate r h e) (c * t) (c * s) * flow a U J e (c * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [disc_scale hc, flow_scale hα hc]; ring
  rw [hI, key, disc_scale hc]
  field_simp

/-- `payoff_scale` with the scaled paths given pointwise. -/
theorem payoff_scale_gen {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) {U J h e U' J' h' e' : ℝ → ℝ}
    (hU : ∀ s, U' s = U (c * s) / α) (hJ : ∀ s, J' s = c * J (c * s) / α)
    (hh : ∀ s, h' s = c * h (c * s)) (he : ∀ s, e' s = c * e (c * s)) (t : ℝ) :
    payoff (a / (α * c)) (c * r) U' J' h' e' t = payoff a r U J h e (c * t) / α := by
  obtain rfl : U' = sv α c U := funext hU
  obtain rfl : J' = sf α c J := funext hJ
  obtain rfl : h' = sr c h := funext hh
  obtain rfl : e' = sr c e := funext he
  exact payoff_scale hα hc U J h e t

/-- `payoffUpTo_scale` with the scaled paths given pointwise. -/
theorem payoffUpTo_scale_gen {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c)
    {U J h e U' J' h' e' : ℝ → ℝ}
    (hU : ∀ s, U' s = U (c * s) / α) (hJ : ∀ s, J' s = c * J (c * s) / α)
    (hh : ∀ s, h' s = c * h (c * s)) (he : ∀ s, e' s = c * e (c * s)) (t T V : ℝ) :
    payoffUpTo (a / (α * c)) (c * r) U' J' h' e' t T (V / α) =
      payoffUpTo a r U J h e (c * t) (c * T) V / α := by
  obtain rfl : U' = sv α c U := funext hU
  obtain rfl : J' = sf α c J := funext hJ
  obtain rfl : h' = sr c h := funext hh
  obtain rfl : e' = sr c e := funext he
  exact payoffUpTo_scale hα hc U J h e t T V

/-! ## D‑BAYES and regularity are invariant -/

theorem hasDerivWithinAt_comp_mul {f : ℝ → ℝ} {d c t : ℝ} (hc : 0 < c)
    (h : HasDerivWithinAt f d (Ici (c * t)) (c * t)) :
    HasDerivWithinAt (fun s => f (c * s)) (d * c) (Ici t) t := by
  have hl : HasDerivWithinAt (fun s : ℝ => c * s) c (Ici t) t := by
    simpa using (hasDerivWithinAt_id t (Ici t)).const_mul c
  exact h.comp t hl (fun _ hu => mul_le_mul_of_nonneg_left (mem_Ici.1 hu) hc.le)

theorem drift_scale {c : ℝ} {E0 E1 G E0' E1' G' : ℝ → ℝ} (h0 : ∀ x, E0' x = c * E0 x)
    (h1 : ∀ x, E1' x = c * E1 x) (hG : ∀ x, G' x = c * G x) (y : ℝ) :
    drift E0' E1' G' y = c * drift E0 E1 G y := by
  simp only [drift, h0, h1, hG]; ring

theorem continuousOn_comp_mul {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hf : ContinuousOn f (Ici 0)) :
    ContinuousOn (fun s => f (c * s)) (Ici 0) :=
  hf.comp (continuous_const.mul continuous_id).continuousOn
    (fun _ hs => mem_Ici.2 (mul_nonneg hc.le (mem_Ici.1 hs)))

/-- **D‑BAYES is invariant:** a Bayes‑consistent belief path for the hazards `E0, E1, G` is, in
the new time unit, Bayes‑consistent for `c E0, c E1, c G` (the law of motion of beliefs,
equations (3) `eq:dotpt` and (15) `eq:dotpt:mixed`; `eq:belief`). -/
theorem bayesPath_scale {c ph : ℝ} (hc : 0 < c) {E0 E1 G E0' E1' G' p : ℝ → ℝ}
    (H : BayesPath ph E0 E1 G p) (h0 : ∀ x, E0' x = c * E0 x) (h1 : ∀ x, E1' x = c * E1 x)
    (hG : ∀ x, G' x = c * G x) : BayesPath ph E0' E1' G' (tc c p) where
  cont := continuousOn_comp_mul hc H.cont
  deriv t ht := by
    refine (hasDerivWithinAt_comp_mul hc (H.deriv (c * t) (mul_nonneg hc.le ht))).congr_deriv ?_
    simp only [tc, drift_scale h0 h1 hG]; ring
  init := by simp only [tc, mul_zero, H.init]
  nonneg t ht := H.nonneg _ (mul_nonneg hc.le ht)
  lt_one t ht := H.lt_one _ (mul_nonneg hc.le ht)

/-- The belief path from prior `0` under the law of motion (15) `eq:dotpt:mixed`
(`MarkovBeliefPath`) is invariant. -/
theorem markovBeliefPath_scale {c : ℝ} (hc : 0 < c) {E0 E1 G E0' E1' G' p : ℝ → ℝ}
    (H : MarkovBeliefPath p E0 E1 G) (h0 : ∀ x, E0' x = c * E0 x) (h1 : ∀ x, E1' x = c * E1 x)
    (hG : ∀ x, G' x = c * G x) : MarkovBeliefPath (tc c p) E0' E1' G' where
  cont := continuousOn_comp_mul hc H.cont
  deriv t ht := by
    refine (hasDerivWithinAt_comp_mul hc
      (H.deriv (c * t) (mem_Ici.2 (mul_nonneg hc.le (mem_Ici.1 ht))))).congr_deriv ?_
    simp only [tc, drift_scale h0 h1 hG]; ring
  init := by simp only [tc, mul_zero, H.init]
  nonneg t ht := H.nonneg _ (mem_Ici.2 (mul_nonneg hc.le (mem_Ici.1 ht)))
  lt_one t ht := H.lt_one _ (mem_Ici.2 (mul_nonneg hc.le (mem_Ici.1 ht)))

/-- The paper's regularity of the revelation hazard (piecewise continuity) is invariant. -/
theorem piecewiseCont_scale {G : ℝ → ℝ} (c : ℝ) (h : PiecewiseCont G) :
    PiecewiseCont (sk c G) := by
  obtain ⟨⟨S, hS, hcont⟩, hl, hr⟩ := h
  refine ⟨⟨S, hS, fun x hx hxS => continuousWithinAt_const.mul (hcont x hx hxS)⟩,
    fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨l, hl⟩ := hl x hx; exact ⟨c * l, hl.const_mul c⟩
  · obtain ⟨l, hl⟩ := hr x hx; exact ⟨c * l, hl.const_mul c⟩

/-! ## The equilibrium predicates are invariant -/

section Equilibria

variable {a v r α c : ℝ}

/-- **Section 5's symmetric MPBE is invariant** under the change of units. -/
theorem isSymMPBE_scale (hα : 0 < α) (hc : 0 < c) {ph : ℝ} {σ : SymStrategy}
    {p v1 v0 : ℝ → ℝ} (H : IsSymMPBE a v r ph σ p v1 v0) :
    IsSymMPBE (a / (α * c)) (v / α) (c * r) ph (sym c σ) (tc c p) (sv α c v1) (sv α c v0) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  refine ⟨admissible_scale hc.le hc H.adm1 (fun _ => rfl),
    admissible_scale hc.le hc H.adm0 (fun _ => rfl),
    bayesPath_scale hc H.bayes (fun _ => rfl) (fun _ => rfl) (fun _ => by simp), fun t ht => ?_,
    fun t ht => ?_, fun t ht e he => ?_, fun t ht e W he hW hWle => ?_⟩
  · refine Eq.trans ?_ (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := symHazard σ p)
      (e := σ.E1 ∘ p) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (fun _ => by scale_pt) t).symm
    simp only [sv, H.val1 (c * t) (hct t ht)]
  · refine Eq.trans ?_ (payoff_scale_gen (U := v1) (J := fun _ => 0) (h := symHazard σ p)
      (e := σ.E0 ∘ p) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (fun _ => by scale_pt) t).symm
    simp only [sv, H.val0 (c * t) (hct t ht)]
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0)
      (h := symHazard σ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt)
      (fun _ => by scale_pt) (fun _ => by scale_pt) (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.opt1 _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · refine Eq.trans_le (payoff_scale_gen (U := fun u => α * W (c⁻¹ * u)) (J := fun _ => 0)
      (h := symHazard σ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (unscale_value hα hc W)
      (fun _ => by scale_pt) (fun _ => by scale_pt) (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.opt0 _ (hct t ht) _ _ (admissible_unscale hc he)
      (bounded_unscale hc hW) (le_unscale hα hc hWle)) hα.le

/-- **The post‑revelation MPBE (Section 7, step 2; D‑POST) is invariant**, with `v11 ↦ v11/α`. -/
theorem isPostRevMPBE_scale (hα : 0 < α) (hc : 0 < c) {ph v11 : ℝ} {τ : PostRevStrategy}
    {p v1A v1B v0B : ℝ → ℝ} (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    IsPostRevMPBE (a / (α * c)) (v / α) (c * r) ph (v11 / α) (postRev c τ) (tc c p)
      (sv α c v1A) (sv α c v1B) (sv α c v0B) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  refine ⟨admissible_scale hc.le hc H.admA (fun _ => rfl),
    admissible_scale hc.le hc H.admB1 (fun _ => rfl),
    admissible_scale hc.le hc H.admB0 (fun _ => rfl),
    admissible_scale hc.le hc H.admG (fun _ => rfl),
    bayesPath_scale hc H.bayes (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), fun t ht => ?_,
    fun t ht e he => ?_, fun t ht e he => ?_, fun t ht e s he hts => ?_, fun t ht hG => ?_,
    fun t ht hW => ?_, fun t ht => ?_, fun t ht e W he hW hWle => ?_⟩
  · refine Eq.trans ?_ (payoff_scale_gen (U := fun _ => v) (J := fun s => τ.GB (p s) * v11)
      (h := fun s => p s * τ.E1B (p s) + τ.GB (p s)) (e := τ.E1A ∘ p) hα.ne' hc
      (fun _ => by scale_pt) (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) t).symm
    simp only [sv, H.valA (c * t) (hct t ht)]
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := fun s => τ.GB (p s) * v11)
      (h := fun s => p s * τ.E1B (p s) + τ.GB (p s)) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc
      (fun _ => by scale_pt) (fun _ => by scale_pt) (fun _ => by scale_pt) (unscale_rate hc e)
      t) ?_
    exact div_le_div_of_nonneg_right (H.optA _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.optB1 _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · refine Eq.trans_le (payoffUpTo_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (unscale_rate hc e) t s v11) ?_
    exact div_le_div_of_nonneg_right (H.optB1_reveal _ (hct t ht) _ _ (admissible_unscale hc he)
      (mul_le_mul_of_nonneg_left hts hc.le)) hα.le
  · have hG' : 0 < τ.GB (p (c * t)) := (mul_pos_iff_of_pos_left hc).1 hG
    simp only [sv, H.suppB_reveal (c * t) (hct t ht) hG']
  · have hW' : τ.GB (p (c * t)) < τ.E0B (p (c * t)) ∨ 0 < p (c * t) := by
      rcases hW with h | h
      · exact Or.inl (lt_of_mul_lt_mul_left h hc.le)
      · exact Or.inr h
    refine (payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := τ.E1B ∘ p) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (fun _ => by scale_pt) t).trans ?_
    have := H.suppB_withhold (c * t) (hct t ht) hW'
    simp only [postWithholdB] at this
    simp only [sv, this]
  · refine Eq.trans ?_ (payoff_scale_gen (U := v1B) (J := fun _ => 0) (h := τ.E1A ∘ p)
      (e := τ.E0B ∘ p) hα.ne' hc (fun _ => by scale_pt) (fun _ => by scale_pt)
      (fun _ => by scale_pt) (fun _ => by scale_pt) t).symm
    simp only [sv, H.valB0 (c * t) (hct t ht)]
  · refine Eq.trans_le (payoff_scale_gen (U := fun u => α * W (c⁻¹ * u)) (J := fun _ => 0)
      (h := τ.E1A ∘ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (unscale_value hα hc W)
      (fun _ => by scale_pt) (fun _ => by scale_pt) (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.optB0 _ (hct t ht) _ _ (admissible_unscale hc he)
      (bounded_unscale hc hW) (le_unscale hα hc hWle)) hα.le

/-- **The pre‑revelation MPBE (Section 7, steps 3–4; D‑REV, D‑LIP) is invariant**, the subgame
value functions being divided by `α`. -/
theorem isRevMPBE_scale (hα : 0 < α) (hc : 0 < c) {V1A V1B V0B V1A' V1B' V0B' : ℝ → ℝ}
    {σ : RevStrategy} {p v0 v1 : ℝ → ℝ} (H : IsRevMPBE a v r V1A V1B V0B σ p v0 v1)
    (hA : ∀ x, V1A' x = V1A x / α) (hB1 : ∀ x, V1B' x = V1B x / α)
    (hB0 : ∀ x, V0B' x = V0B x / α) :
    IsRevMPBE (a / (α * c)) (v / α) (c * r) V1A' V1B' V0B' (rev c σ) (tc c p) (sv α c v0)
      (sv α c v1) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  have hJ1 : ∀ s, revJ1 V1B' (rev c σ) (tc c p) s = c * revJ1 V1B σ p (c * s) / α := fun s => by
    simp only [revJ1, rev, sk, tc, hB1]; ring
  have hJ0 : ∀ s, revJ0 V0B' (rev c σ) (tc c p) s = c * revJ0 V0B σ p (c * s) / α := fun s => by
    simp only [revJ0, rev, sk, tc, hB0]; ring
  have hH : ∀ s, revHaz (rev c σ) (tc c p) s = c * revHaz σ p (c * s) := fun s => by scale_pt
  obtain ⟨L, δ, hδ, hL⟩ := H.lipAtZero
  refine ⟨admissible_scale hc.le hc H.adm1 (fun _ => rfl),
    admissible_scale hc.le hc H.adm0 (fun _ => rfl),
    admissible_scale hc.le hc H.admG (fun _ => rfl), piecewiseCont_scale c H.G_pw,
    ⟨c * L, δ, hδ, fun x hx => ?_⟩,
    markovBeliefPath_scale hc H.bayes (fun _ => rfl) (fun _ => rfl) (fun _ => rfl),
    fun t ht e he => ?_, fun t ht e s he hts => ?_, fun t ht hG => ?_, fun t ht hW => ?_,
    fun t ht => ?_,
    fun t ht e W he hW hWle => ?_⟩
  · have h1 := hL x hx
    have e1 : (rev c σ).E0 x - (rev c σ).G x - ((rev c σ).E0 0 - (rev c σ).G 0) =
        c * (σ.E0 x - σ.G x - (σ.E0 0 - σ.G 0)) := by simp only [rev, sk]; ring
    rw [e1, abs_mul, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  · refine Eq.trans_le (payoff_scale_gen (U := fun _ => v) (J := revJ1 V1B σ p) (h := revHaz σ p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt) hJ1 hH
      (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.opt1 _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · have hV : V1A' (tc c p s) = V1A (p (c * s)) / α := hA _
    rw [hV]
    refine Eq.trans_le (payoffUpTo_scale_gen (U := fun _ => v) (J := revJ1 V1B σ p)
      (h := revHaz σ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => by scale_pt) hJ1
      hH (unscale_rate hc e) t s _) ?_
    exact div_le_div_of_nonneg_right (H.opt1_reveal _ (hct t ht) _ _ (admissible_unscale hc he)
      (mul_le_mul_of_nonneg_left hts hc.le)) hα.le
  · have hG' : 0 < σ.G (p (c * t)) := (mul_pos_iff_of_pos_left hc).1 hG
    rw [hA]
    simp only [tc, sv, H.supp_reveal (c * t) (hct t ht) hG']
  · have hW' : σ.G (p (c * t)) < σ.E0 (p (c * t)) ∨ 0 < p (c * t) := by
      rcases hW with h | h
      · exact Or.inl (lt_of_mul_lt_mul_left h hc.le)
      · exact Or.inr h
    refine (payoff_scale_gen (U := fun _ => v) (J := revJ1 V1B σ p) (h := revHaz σ p)
      (e := σ.E1 ∘ p) hα.ne' hc (fun _ => by scale_pt) hJ1 hH (fun _ => by scale_pt) t).trans ?_
    have := H.supp_withhold (c * t) (hct t ht) hW'
    simp only [revWithhold] at this
    simp only [sv, this]
  · refine Eq.trans ?_ (payoff_scale_gen (U := v1) (J := revJ0 V0B σ p) (h := revHaz σ p)
      (e := σ.E0 ∘ p) hα.ne' hc (fun _ => by scale_pt) hJ0 hH (fun _ => by scale_pt) t).symm
    simp only [sv, H.val0 (c * t) (hct t ht)]
  · refine Eq.trans_le (payoff_scale_gen (U := fun u => α * W (c⁻¹ * u)) (J := revJ0 V0B σ p)
      (h := revHaz σ p) (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (unscale_value hα hc W) hJ0 hH
      (unscale_rate hc e) t) ?_
    exact div_le_div_of_nonneg_right (H.opt0 _ (hct t ht) _ _ (admissible_unscale hc he)
      (bounded_unscale hc hW) (le_unscale hα hc hWle)) hα.le

/-- **The whole optional‑revelation game's MPBE (D‑POST) is invariant**, `v11 ↦ v11/α`. -/
theorem isRevGameMPBE_scale (hα : 0 < α) (hc : 0 < c) {v11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (H : IsRevGameMPBE a v r v11 τ post σ p v0 v1) :
    IsRevGameMPBE (a / (α * c)) (v / α) (c * r) (v11 / α) (postRev c τ)
      (fun ph => postPath α c (post ph)) (rev c σ) (tc c p) (sv α c v0) (sv α c v1) where
  post_eq ph h0 h1 := isPostRevMPBE_scale hα hc (H.post_eq ph h0 h1)
  pre_eq := isRevMPBE_scale hα hc H.pre_eq (fun _ => by simp [postPath, sv])
    (fun _ => by simp [postPath, sv]) (fun _ => by simp [postPath, sv])

/-- **The `(1,1)` subgame equilibrium (P11) is invariant**, efforts `e ↦ c e`. -/
theorem isMPE11_scale (hα : 0 < α) (hc : 0 < c) {eA eB : ℝ} (H : IsMPE11 a v r eA eB) :
    IsMPE11 (a / (α * c)) (v / α) (c * r) (c * eA) (c * eB) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  have key : ∀ (x y : ℝ), (∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
      pay11 a v r y e t ≤ pay11 a v r y (fun _ => x) t) →
      ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → pay11 (a / (α * c)) (v / α) (c * r) (c * y) e t ≤
        pay11 (a / (α * c)) (v / α) (c * r) (c * y) (fun _ => c * x) t := by
    intro x y hopt t ht e he
    unfold pay11
    rw [payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := fun _ => y)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) hα.ne' hc (fun _ => rfl) (fun _ => by simp)
      (fun _ => rfl) (unscale_rate hc e) t,
      payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := fun _ => y) (e := fun _ => x)
      hα.ne' hc (fun _ => rfl) (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) t]
    exact div_le_div_of_nonneg_right (hopt _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  exact ⟨mul_nonneg hc.le H.nonnegA, mul_nonneg hc.le H.nonnegB, key eA eB H.optA,
    key eB eA H.optB⟩

/-- The `(1,1)` value scales like every value: `val11 ↦ val11/α`. -/
theorem val11_scale (hα : 0 < α) (hc : 0 < c) (e eR : ℝ) :
    val11 (a / (α * c)) (v / α) (c * r) (c * e) (c * eR) = val11 a v r e eR / α := by
  unfold val11 pay11
  rw [payoff_scale_gen (U := fun _ => v) (J := fun _ => 0) (h := fun _ => eR) (e := fun _ => e)
    hα.ne' hc (fun _ => rfl) (fun _ => by simp) (fun _ => rfl) (fun _ => rfl) 0, mul_zero]

/-- **The whole game with the `(1,1)` subgame inside (P11) is invariant.** -/
theorem isFullGameMPBE_scale (hα : 0 < α) (hc : 0 < c) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBE a v r e11 τ post σ p v0 v1) :
    IsFullGameMPBE (a / (α * c)) (v / α) (c * r) (c * e11) (postRev c τ)
      (fun ph => postPath α c (post ph)) (rev c σ) (tc c p) (sv α c v0) (sv α c v1) :=
  ⟨isMPE11_scale hα hc H.eq11, by rw [val11_scale hα hc]; exact isRevGameMPBE_scale hα hc H.game⟩

end Equilibria

end Scale

open Scale

/-- **`SymNormalizationStatement` (P13 of the interface; Lemma A.3 `lem:norm` for equilibria).**
A symmetric MPBE of Section 5 at `(a, v, r)` is, after the change of units `t ↦ t a / v`,
values `/ v`, efforts `× a / v`, a symmetric MPBE at `(1, 1, a r / v)`. -/
theorem symNormalization : SymNormalizationStatement := by
  intro a v r ph σ p v1 v0 ha hv hr H
  have H' := isSymMPBE_scale hv (div_pos ha hv) H
  have e1 : a / (v * (a / v)) = 1 := by field_simp
  have e2 : v / v = 1 := div_self hv.ne'
  have e3 : a / v * r = a * r / v := by ring
  have ep : tc (a / v) p = fun t => p (t * a / v) := funext fun t => by
    simp only [tc]; congr 1; ring
  have e4 : sv v (a / v) v1 = fun t => v1 (t * a / v) / v := funext fun t => by
    simp only [sv]; congr 2; ring
  have e5 : sv v (a / v) v0 = fun t => v0 (t * a / v) / v := funext fun t => by
    simp only [sv]; congr 2; ring
  rw [e1, e2, e3, ep, e4, e5] at H'
  exact H'

end

end RevealingRR.Model
