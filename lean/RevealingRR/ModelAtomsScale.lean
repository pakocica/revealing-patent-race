import RevealingRR.ModelAtoms

/-!
# Change of units for the class with atoms (`lem:norm`, D‑ATOM); Lemma 1 `lem:instantORnever` at all `a, v, r`

The change of units of `ModelScaling.lean` (value unit `α > 0`, time scale `c > 0`) extended to
the game with atoms of revelation (`ModelAtoms.lean`): the atom function `A` (a probability) is
unchanged, beliefs before and after each date are time-changed, the rival's atom probabilities
`π = pm A(pm)` are time-changed, values are divided by `α`. The payoff with atoms (`payoffAt`,
`payoffUpToAt`) is covariant (`payoffAt_scale_gen`, `payoffUpToAt_scale_gen`; the survival through
atoms `survAt` and the sum over atom dates are reindexed by `u ↦ c u`), and the equilibrium
predicates `IsRevMPBEAtom`, `IsRevGameMPBEAtom` are invariant (`isRevMPBEAtom_scale`,
`isRevGameMPBEAtom_scale`, `isFullGameMPBEAtom_scale`; with `α = v`, `c = a / v`:
`toNormalizedAtom`, `fromNormalizedAtom`).

**Lemma 1 (`lem:instantORnever`) for all `a, v, r > 0`, class with atoms** (`lemma3_game_general`):
every MPBE with atoms is an atomless MPBE with `pm = p` (`IsFullGameMPBEAtom.toFull`, all
`a, v, r > 0`); the atomless MPBE goes to `(1, 1, a r / v)` by `Scale.toNormalized`, where
`lemma3_game` applies (to its embedding with `A ≡ 0`); the conclusions are brought back. Parts
(a)–(c) hold directly at `(a, v, r)`; part (d) is stated for the normalized path (`IsEqPath` and
`IsIREq` are defined at `a = v = 1` only).

Premises: none beyond the definitions.
-/

namespace RevealingRR.Model.Atoms

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (MarkovBeliefPath drift postAtom)
open RevealingRR.MainTheorem (IsEqPath IsIREq)
open RevealingRR.Model.Scale

noncomputable section

namespace ScaleAtom

/-- A strategy with atoms in the new time unit: rates `× c`, the atom function unchanged. -/
def revAtom (c : ℝ) (σ : RevStrategyAtom) : RevStrategyAtom :=
  { toRevStrategy := rev c σ.toRevStrategy, A := σ.A }

theorem atomProb_scale (c : ℝ) (σ : RevStrategyAtom) (pm : ℝ → ℝ) (s : ℝ) :
    atomProb (revAtom c σ) (tc c pm) s = atomProb σ pm (c * s) := rfl

/-- The survival through atoms is invariant under the time change. -/
theorem survAt_scale {c : ℝ} (hc : 0 < c) (pa : ℝ → ℝ) (t s : ℝ) :
    survAt (tc c pa) t s = survAt pa (c * t) (c * s) := by
  unfold survAt
  let e : {u : ℝ // t < u ∧ u < s ∧ tc c pa u ≠ 0} ≃
      {u : ℝ // c * t < u ∧ u < c * s ∧ pa u ≠ 0} :=
    Equiv.subtypeEquiv (OrderIso.mulLeft₀ c hc).toEquiv fun u => by
      simp [tc, mul_lt_mul_iff_of_pos_left hc]
  exact e.tprod_eq (fun w => 1 - pa w.1)

/-- Reindexing a sum over the atom dates after `t`. -/
theorem tsum_atoms_scale {c : ℝ} (hc : 0 < c) (pa f : ℝ → ℝ) (t : ℝ) :
    ∑' u : {u : ℝ // t < u ∧ tc c pa u ≠ 0}, f (c * u.1) =
      ∑' u : {u : ℝ // c * t < u ∧ pa u ≠ 0}, f u.1 := by
  let e : {u : ℝ // t < u ∧ tc c pa u ≠ 0} ≃ {u : ℝ // c * t < u ∧ pa u ≠ 0} :=
    Equiv.subtypeEquiv (OrderIso.mulLeft₀ c hc).toEquiv fun u => by
      simp [tc, mul_lt_mul_iff_of_pos_left hc]
  exact e.tsum_eq (fun w => f w.1)

/-- Reindexing a sum over the atom dates in `(t, T)`. -/
theorem tsum_atoms_scale' {c : ℝ} (hc : 0 < c) (pa f : ℝ → ℝ) (t T : ℝ) :
    ∑' u : {u : ℝ // t < u ∧ u < T ∧ tc c pa u ≠ 0}, f (c * u.1) =
      ∑' u : {u : ℝ // c * t < u ∧ u < c * T ∧ pa u ≠ 0}, f u.1 := by
  let e : {u : ℝ // t < u ∧ u < T ∧ tc c pa u ≠ 0} ≃
      {u : ℝ // c * t < u ∧ u < c * T ∧ pa u ≠ 0} :=
    Equiv.subtypeEquiv (OrderIso.mulLeft₀ c hc).toEquiv fun u => by
      simp [tc, mul_lt_mul_iff_of_pos_left hc]
  exact e.tsum_eq (fun w => f w.1)

/-- **The payoff with atoms (D‑PAY with atoms) is covariant under the change of units.** -/
theorem payoffAt_scale {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (U J h e pa Jat : ℝ → ℝ)
    (t : ℝ) :
    payoffAt (a / (α * c)) (c * r) (sv α c U) (sf α c J) (sr c h) (sr c e) (tc c pa)
        (sv α c Jat) t =
      payoffAt a r U J h e pa Jat (c * t) / α := by
  unfold payoffAt
  have key := integral_comp_mul_left_Ioi
    (fun x => disc (exitRate r h e) (c * t) x * survAt pa (c * t) x * flow a U J e x) t hc
  simp only [smul_eq_mul] at key
  have hI : ∫ s in Ioi t, disc (exitRate (c * r) (sr c h) (sr c e)) t s * survAt (tc c pa) t s *
        flow (a / (α * c)) (sv α c U) (sf α c J) (sr c e) s
      = c / α * ∫ s in Ioi t, disc (exitRate r h e) (c * t) (c * s) *
          survAt pa (c * t) (c * s) * flow a U J e (c * s) := by
    rw [← integral_const_mul]
    congr 1; funext s; rw [disc_scale hc, flow_scale hα hc, survAt_scale hc]; ring
  have hS : ∑' u : {u : ℝ // t < u ∧ tc c pa u ≠ 0},
        disc (exitRate (c * r) (sr c h) (sr c e)) t u * survAt (tc c pa) t u * tc c pa u *
          sv α c Jat u
      = (∑' u : {u : ℝ // c * t < u ∧ pa u ≠ 0},
          disc (exitRate r h e) (c * t) u * survAt pa (c * t) u * pa u * Jat u) / α := by
    rw [← tsum_div_const, ← tsum_atoms_scale hc pa
      (fun x => disc (exitRate r h e) (c * t) x * survAt pa (c * t) x * pa x * Jat x / α) t]
    congr 1; funext u
    rw [disc_scale hc, survAt_scale hc]; simp only [tc, sv]; ring
  rw [hI, hS, key]
  field_simp

/-- `payoffUpToAt` is covariant as well. -/
theorem payoffUpToAt_scale {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c) (U J h e pa Jat : ℝ → ℝ)
    (t T V : ℝ) :
    payoffUpToAt (a / (α * c)) (c * r) (sv α c U) (sf α c J) (sr c h) (sr c e) (tc c pa)
        (sv α c Jat) t T (V / α) =
      payoffUpToAt a r U J h e pa Jat (c * t) (c * T) V / α := by
  unfold payoffUpToAt
  have key := intervalIntegral.integral_comp_mul_left
    (fun x => disc (exitRate r h e) (c * t) x * survAt pa (c * t) x * flow a U J e x)
    (a := t) (b := T) hc.ne'
  simp only [smul_eq_mul] at key
  have hI : ∫ s in t..T, disc (exitRate (c * r) (sr c h) (sr c e)) t s * survAt (tc c pa) t s *
        flow (a / (α * c)) (sv α c U) (sf α c J) (sr c e) s
      = c / α * ∫ s in t..T, disc (exitRate r h e) (c * t) (c * s) *
          survAt pa (c * t) (c * s) * flow a U J e (c * s) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; funext s; rw [disc_scale hc, flow_scale hα hc, survAt_scale hc]; ring
  have hS : ∑' u : {u : ℝ // t < u ∧ u < T ∧ tc c pa u ≠ 0},
        disc (exitRate (c * r) (sr c h) (sr c e)) t u * survAt (tc c pa) t u * tc c pa u *
          sv α c Jat u
      = (∑' u : {u : ℝ // c * t < u ∧ u < c * T ∧ pa u ≠ 0},
          disc (exitRate r h e) (c * t) u * survAt pa (c * t) u * pa u * Jat u) / α := by
    rw [← tsum_div_const, ← tsum_atoms_scale' hc pa
      (fun x => disc (exitRate r h e) (c * t) x * survAt pa (c * t) x * pa x * Jat x / α) t T]
    congr 1; funext u
    rw [disc_scale hc, survAt_scale hc]; simp only [tc, sv]; ring
  rw [hI, hS, key, disc_scale hc, survAt_scale hc]
  field_simp

/-- `payoffAt_scale` with the scaled paths given pointwise. -/
theorem payoffAt_scale_gen {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c)
    {U J h e pa Jat U' J' h' e' pa' Jat' : ℝ → ℝ}
    (hU : ∀ s, U' s = U (c * s) / α) (hJ : ∀ s, J' s = c * J (c * s) / α)
    (hh : ∀ s, h' s = c * h (c * s)) (he : ∀ s, e' s = c * e (c * s))
    (hpa : ∀ s, pa' s = pa (c * s)) (hJat : ∀ s, Jat' s = Jat (c * s) / α) (t : ℝ) :
    payoffAt (a / (α * c)) (c * r) U' J' h' e' pa' Jat' t =
      payoffAt a r U J h e pa Jat (c * t) / α := by
  obtain rfl : U' = sv α c U := funext hU
  obtain rfl : J' = sf α c J := funext hJ
  obtain rfl : h' = sr c h := funext hh
  obtain rfl : e' = sr c e := funext he
  obtain rfl : pa' = tc c pa := funext hpa
  obtain rfl : Jat' = sv α c Jat := funext hJat
  exact payoffAt_scale hα hc U J h e pa Jat t

/-- `payoffUpToAt_scale` with the scaled paths given pointwise. -/
theorem payoffUpToAt_scale_gen {a r α c : ℝ} (hα : α ≠ 0) (hc : 0 < c)
    {U J h e pa Jat U' J' h' e' pa' Jat' : ℝ → ℝ}
    (hU : ∀ s, U' s = U (c * s) / α) (hJ : ∀ s, J' s = c * J (c * s) / α)
    (hh : ∀ s, h' s = c * h (c * s)) (he : ∀ s, e' s = c * e (c * s))
    (hpa : ∀ s, pa' s = pa (c * s)) (hJat : ∀ s, Jat' s = Jat (c * s) / α) (t T V : ℝ) :
    payoffUpToAt (a / (α * c)) (c * r) U' J' h' e' pa' Jat' t T (V / α) =
      payoffUpToAt a r U J h e pa Jat (c * t) (c * T) V / α := by
  obtain rfl : U' = sv α c U := funext hU
  obtain rfl : J' = sf α c J := funext hJ
  obtain rfl : h' = sr c h := funext hh
  obtain rfl : e' = sr c e := funext he
  obtain rfl : pa' = tc c pa := funext hpa
  obtain rfl : Jat' = sv α c Jat := funext hJat
  exact payoffUpToAt_scale hα hc U J h e pa Jat t T V

/-- **D‑BAYES with atoms is invariant** under the time change. -/
theorem bayesPathAtom_scale {c : ℝ} (hc : 0 < c) {σ : RevStrategyAtom} {p pm : ℝ → ℝ}
    (H : BayesPathAtom σ p pm) : BayesPathAtom (revAtom c σ) (tc c p) (tc c pm) where
  deriv t ht := by
    refine (hasDerivWithinAt_comp_mul hc (H.deriv (c * t) (mul_nonneg hc.le ht))).congr_deriv ?_
    simp only [tc, revAtom, rev]
    rw [drift_scale (c := c) (E0 := σ.E0) (E1 := σ.E1) (G := σ.G) (E0' := sk c σ.E0)
      (E1' := sk c σ.E1) (G' := sk c σ.G) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    ring
  left_lim t ht := by
    have hl := H.left_lim (c * t) (mul_pos hc ht)
    have hm : Tendsto (fun s : ℝ => c * s) (𝓝[<] t) (𝓝[<] (c * t)) :=
      tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.mul continuous_id).tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs =>
          mem_Iio.2 (mul_lt_mul_of_pos_left (mem_Iio.1 hs) hc)⟩
    exact hl.comp hm
  init := by simp only [tc, mul_zero, H.init]
  jump t ht := H.jump (c * t) (mul_nonneg hc.le ht)
  nonneg t ht := H.nonneg _ (mul_nonneg hc.le ht)
  lt_one t ht := H.lt_one _ (mul_nonneg hc.le ht)
  pm_nonneg t ht := H.pm_nonneg _ (mul_nonneg hc.le ht)
  pm_lt_one t ht := H.pm_lt_one _ (mul_nonneg hc.le ht)

/-! ## The equilibrium predicates with atoms are invariant -/

section Equilibria

variable {a v r α c : ℝ}

/-- Closes the pointwise identities between scaled and unscaled hazards and flow values. -/
local macro "scale_pt" : tactic =>
  `(tactic| first
    | rfl
    | (simp only [revHaz, revJ1, revJ0, revAtom, rev, sk, tc, sv, sr, sf,
        Function.comp_apply]; ring)
    | simp
    | (field_simp; ring))

/-- **The pre‑revelation MPBE with atoms (D‑ATOM, `lem:instantORnever`) is invariant** under the
change of units (Lemma A.3 `lem:norm`), the subgame values and the tie value `v11` being divided
by `α`, the atom function unchanged. -/
theorem isRevMPBEAtom_scale (hα : 0 < α) (hc : 0 < c) {v11 : ℝ}
    {VA VB1 VB0 VA' VB1' VB0' : ℝ → ℝ} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsRevMPBEAtom a v r v11 VA VB1 VB0 σ p pm v0 v1)
    (hA : ∀ x, VA' x = VA x / α) (hB1 : ∀ x, VB1' x = VB1 x / α)
    (hB0 : ∀ x, VB0' x = VB0 x / α) :
    IsRevMPBEAtom (a / (α * c)) (v / α) (c * r) (v11 / α) VA' VB1' VB0' (revAtom c σ)
      (tc c p) (tc c pm) (sv α c v0) (sv α c v1) := by
  have hct : ∀ t, 0 ≤ t → 0 ≤ c * t := fun t ht => mul_nonneg hc.le ht
  have hJ1 : ∀ s, revJ1 VB1' (revAtom c σ).toRevStrategy (tc c p) s =
      c * revJ1 VB1 σ.toRevStrategy p (c * s) / α := fun s => by
    simp only [revJ1, revAtom, rev, sk, tc, hB1]; ring
  have hJ0 : ∀ s, revJ0 VB0' (revAtom c σ).toRevStrategy (tc c p) s =
      c * revJ0 VB0 σ.toRevStrategy p (c * s) / α := fun s => by
    simp only [revJ0, revAtom, rev, sk, tc, hB0]; ring
  have hH : ∀ s, revHaz (revAtom c σ).toRevStrategy (tc c p) s =
      c * revHaz σ.toRevStrategy p (c * s) := fun s => by scale_pt
  have hJat1 : ∀ s, (fun u => VB1' (tc c p u)) s = (fun u => VB1 (p u)) (c * s) / α :=
    fun s => hB1 _
  have hJat0 : ∀ s, (fun u => VB0' (tc c p u)) s = (fun u => VB0 (p u)) (c * s) / α :=
    fun s => hB0 _
  have hpa : ∀ s, atomProb (revAtom c σ) (tc c pm) s = atomProb σ pm (c * s) := fun _ => rfl
  have hRA : ∀ s, revealAt (v11 / α) VA' (revAtom c σ) (tc c p) (tc c pm) s =
      revealAt v11 VA σ p pm (c * s) / α := fun s => by
    simp only [revealAt, hpa, hA, tc]; ring
  have hRF : ∀ s, revealAfter VA' VB1' (revAtom c σ) (tc c p) (tc c pm) s =
      revealAfter VA VB1 σ p pm (c * s) / α := fun s => by
    simp only [revealAfter, hpa, hA, hB1, tc]; ring
  have hWA : ∀ s, withholdAt VB1' (revAtom c σ) (tc c p) (tc c pm) (sv α c v1) s =
      withholdAt VB1 σ p pm v1 (c * s) / α := fun s => by
    simp only [withholdAt, hpa, hB1, tc, sv]; ring
  obtain ⟨L, δ, hδ, hL⟩ := H.lipAtZero
  refine ⟨admissible_scale hc.le hc H.adm1 (fun _ => rfl),
    admissible_scale hc.le hc H.adm0 (fun _ => rfl),
    admissible_scale hc.le hc H.admG (fun _ => rfl), piecewiseCont_scale c H.G_pw,
    ⟨c * L, δ, hδ, fun x hx => ?_⟩, H.A_mem, bayesPathAtom_scale hc H.bayes,
    fun t ht e he => ?_, fun t ht => ?_, fun t ht e s he hts => ?_, fun t ht e s he hts => ?_,
    fun t ht hpm hApos => ?_, fun t ht hpm hA1 => ?_, fun t ht hG => ?_,
    fun t ht hW hU => ?_, fun t ht => ?_, fun t ht e W he hW hWle => ?_⟩
  · have h1 := hL x hx
    have e1 : (revAtom c σ).E0 x - (revAtom c σ).G x - ((revAtom c σ).E0 0 - (revAtom c σ).G 0) =
        c * (σ.E0 x - σ.G x - (σ.E0 0 - σ.G 0)) := by simp only [revAtom, rev, sk]; ring
    rw [e1, abs_mul, abs_of_pos hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  · unfold pay1
    refine Eq.trans_le (payoffAt_scale_gen (U := fun _ => v) (J := revJ1 VB1 σ.toRevStrategy p)
      (h := revHaz σ.toRevStrategy p) (e := fun u => c⁻¹ * e (c⁻¹ * u))
      (pa := atomProb σ pm) (Jat := fun u => VB1 (p u)) hα.ne' hc (fun _ => by scale_pt) hJ1 hH
      (unscale_rate hc e) hpa hJat1 t) ?_
    exact div_le_div_of_nonneg_right (H.opt1 _ (hct t ht) _ (admissible_unscale hc he)) hα.le
  · rw [hA]
    exact div_le_div_of_nonneg_right (H.option _ (hct t ht)) hα.le
  · unfold pay1UpTo
    rw [hRA]
    refine Eq.trans_le (payoffUpToAt_scale_gen (U := fun _ => v)
      (J := revJ1 VB1 σ.toRevStrategy p) (h := revHaz σ.toRevStrategy p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) (pa := atomProb σ pm) (Jat := fun u => VB1 (p u))
      hα.ne' hc (fun _ => by scale_pt) hJ1 hH (unscale_rate hc e) hpa hJat1 t s _) ?_
    exact div_le_div_of_nonneg_right (H.opt1_reveal _ (hct t ht) _ _ (admissible_unscale hc he)
      (mul_lt_mul_of_pos_left hts hc)) hα.le
  · unfold pay1UpTo
    rw [hRF]
    refine Eq.trans_le (payoffUpToAt_scale_gen (U := fun _ => v)
      (J := revJ1 VB1 σ.toRevStrategy p) (h := revHaz σ.toRevStrategy p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) (pa := atomProb σ pm) (Jat := fun u => VB1 (p u))
      hα.ne' hc (fun _ => by scale_pt) hJ1 hH (unscale_rate hc e) hpa hJat1 t s _) ?_
    exact div_le_div_of_nonneg_right (H.opt1_revealAfter _ (hct t ht) _ _
      (admissible_unscale hc he) (mul_lt_mul_of_pos_left hts hc)) hα.le
  · rw [hWA, hRA]
    exact div_le_div_of_nonneg_right (H.atom_reveal _ (hct t ht) hpm hApos) hα.le
  · rw [hWA, hRA]
    exact div_le_div_of_nonneg_right (H.atom_withhold _ (hct t ht) hpm hA1) hα.le
  · have hG' : 0 < σ.G (p (c * t)) := (mul_pos_iff_of_pos_left hc).1 hG
    rw [hA]
    simp only [tc, sv, H.supp_reveal (c * t) (hct t ht) hG']
  · have hW' : σ.G (p (c * t)) < σ.E0 (p (c * t)) ∨ 0 < p (c * t) := by
      rcases hW with h | h
      · exact Or.inl (lt_of_mul_lt_mul_left h hc.le)
      · exact Or.inr h
    have hU' : ∀ u, c * t < u → 0 < pm u → σ.A (pm u) < 1 := by
      intro u hu hpu
      have hu' : t < c⁻¹ * u := by rwa [lt_inv_mul_iff₀ hc]
      have e1 : tc c pm (c⁻¹ * u) = pm u := by
        simp only [tc, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      have := hU (c⁻¹ * u) hu' (by rw [e1]; exact hpu)
      rw [e1] at this
      exact this
    unfold pay1
    refine (payoffAt_scale_gen (U := fun _ => v) (J := revJ1 VB1 σ.toRevStrategy p)
      (h := revHaz σ.toRevStrategy p) (e := σ.E1 ∘ p) (pa := atomProb σ pm)
      (Jat := fun u => VB1 (p u)) hα.ne' hc (fun _ => by scale_pt) hJ1 hH
      (fun _ => by scale_pt) hpa hJat1 t).trans ?_
    have := H.supp_withhold (c * t) (hct t ht) hW' hU'
    unfold pay1 at this
    simp only [sv, this]
  · unfold pay0
    refine Eq.trans ?_ (payoffAt_scale_gen (U := v1) (J := revJ0 VB0 σ.toRevStrategy p)
      (h := revHaz σ.toRevStrategy p) (e := σ.E0 ∘ p) (pa := atomProb σ pm)
      (Jat := fun u => VB0 (p u)) hα.ne' hc (fun _ => by scale_pt) hJ0 hH
      (fun _ => by scale_pt) hpa hJat0 t).symm
    have := H.val0 (c * t) (hct t ht)
    unfold pay0 at this
    simp only [sv, this]
  · unfold pay0
    refine Eq.trans_le (payoffAt_scale_gen (U := fun u => α * W (c⁻¹ * u))
      (J := revJ0 VB0 σ.toRevStrategy p) (h := revHaz σ.toRevStrategy p)
      (e := fun u => c⁻¹ * e (c⁻¹ * u)) (pa := atomProb σ pm) (Jat := fun u => VB0 (p u))
      hα.ne' hc (unscale_value hα hc W) hJ0 hH (unscale_rate hc e) hpa hJat0 t) ?_
    have := H.opt0 _ (hct t ht) _ _ (admissible_unscale hc he) (bounded_unscale hc hW)
      (le_unscale hα hc hWle)
    unfold pay0 at this
    exact div_le_div_of_nonneg_right this hα.le

/-- **The whole optional‑revelation game with atoms before the first revelation is invariant**
(`lem:norm`), `v11 ↦ v11/α`. -/
theorem isRevGameMPBEAtom_scale (hα : 0 < α) (hc : 0 < c) {v11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsRevGameMPBEAtom a v r v11 τ post σ p pm v0 v1) :
    IsRevGameMPBEAtom (a / (α * c)) (v / α) (c * r) (v11 / α) (postRev c τ)
      (fun ph => postPath α c (post ph)) (revAtom c σ) (tc c p) (tc c pm) (sv α c v0)
      (sv α c v1) where
  post_eq ph h0 h1 := isPostRevMPBE_scale hα hc (H.post_eq ph h0 h1)
  pre_eq := isRevMPBEAtom_scale hα hc H.pre_eq (fun _ => by simp [postPath, sv])
    (fun _ => by simp [postPath, sv]) (fun _ => by simp [postPath, sv])

/-- **The whole game with the `(1,1)` subgame and atoms is invariant** (`lem:norm`). -/
theorem isFullGameMPBEAtom_scale (hα : 0 < α) (hc : 0 < c) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    IsFullGameMPBEAtom (a / (α * c)) (v / α) (c * r) (c * e11) (postRev c τ)
      (fun ph => postPath α c (post ph)) (revAtom c σ) (tc c p) (tc c pm) (sv α c v0)
      (sv α c v1) :=
  ⟨isMPE11_scale hα hc H.eq11, by
    rw [val11_scale hα hc]; exact isRevGameMPBEAtom_scale hα hc H.game⟩

end Equilibria

/-- **Lemma A.3 (`lem:norm`) for the game with atoms, forward**: with `α = v`, `c = a / v`, an
MPBE with atoms of the whole game at `(a, v, r)` is one at `(1, 1, a r / v)`. -/
theorem toNormalizedAtom {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    IsFullGameMPBEAtom 1 1 (a * r / v) (a / v * e11) (postRev (a / v) τ)
      (fun ph => postPath v (a / v) (post ph)) (revAtom (a / v) σ) (tc (a / v) p)
      (tc (a / v) pm) (sv v (a / v) v0) (sv v (a / v) v1) := by
  have H' := isFullGameMPBEAtom_scale hv (div_pos ha hv) H
  have e1 : a / (v * (a / v)) = 1 := by field_simp
  have e2 : v / v = 1 := div_self hv.ne'
  have e3 : a / v * r = a * r / v := by ring
  rwa [e1, e2, e3] at H'

/-- **Lemma A.3 (`lem:norm`) for the game with atoms, backward**: with `α = 1 / v`, `c = v / a`,
an MPBE with atoms of the whole game at `(1, 1, a r / v)` is one at `(a, v, r)`. -/
theorem fromNormalizedAtom {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) {e11 : ℝ} {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBEAtom 1 1 (a * r / v) e11 τ post σ p pm v0 v1) :
    IsFullGameMPBEAtom a v r (v / a * e11) (postRev (v / a) τ)
      (fun ph => postPath (1 / v) (v / a) (post ph)) (revAtom (v / a) σ) (tc (v / a) p)
      (tc (v / a) pm) (sv (1 / v) (v / a) v0) (sv (1 / v) (v / a) v1) := by
  have H' := isFullGameMPBEAtom_scale (one_div_pos.2 hv) (div_pos hv ha) H
  have e1 : 1 / (1 / v * (v / a)) = a := by field_simp
  have e2 : 1 / (1 / v) = v := one_div_one_div v
  have e3 : v / a * (a * r / v) = r := by field_simp
  rwa [e1, e2, e3] at H'

end ScaleAtom

/-! ## Lemma 1 `lem:instantORnever` for all `a, v, r > 0`, class with atoms -/

/-- **Lemma `lem:instantORnever` at the game level, strategies with atoms, all `a, v, r > 0`.**
In every MPBE of the whole game with atoms of revelation (`IsFullGameMPBEAtom`, the `(1,1)`
subgame inside) at `(a, v, r)`, with `ρ = a r / v` and the time unit `a / v`:
(a) no atom carries mass and the belief does not jump (`pm = p`): the hazard is finite;
(b) the belief is non‑decreasing;
(c) the hazard is bounded, `G(p_t) ≤ E⁰(p_t) − p_t E¹(p_t)`;
(d) either the path, in the units of Lemma A.3 (`lem:norm`: time `× v / a`, efforts and hazard
`× a / v`, values `/ v`), is an equilibrium path other than instant revelation at `ρ`
(`IsEqPath`) and a firm reveals with probability `< 1` at every date (`G(p_t) < E⁰(p_t)`), or it is
the instant‑revelation equilibrium (`p ≡ 0`, `G(0) = E⁰(0)`, `IsIREq` at `ρ` with the normalized
effort and value). -/
theorem lemma3_game_general {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) {e11 : ℝ}
    {τ : PostRevStrategy} {post : ℝ → PostPath} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    (∀ t, 0 ≤ t → pm t = p t ∧ (pm t = 0 ∨ σ.A (pm t) = 0)) ∧ MonotoneOn p (Ici 0) ∧
      (∀ t, 0 ≤ t → σ.G (p t) ≤ σ.E0 (p t) - p t * σ.E1 (p t)) ∧
      ((IsEqPath (a * r / v) (tc (a / v) p) (sk (a / v) σ.E0) (sk (a / v) σ.E1)
          (sk (a / v) σ.G) (sv v (a / v) v0) (sv v (a / v) v1) ∧
          ∀ t, 0 ≤ t → σ.G (p t) < σ.E0 (p t)) ∨
        ((∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0 ∧
          IsIREq (a * r / v) (a / v * σ.E0 0) (v0 0 / v))) := by
  have hρ : 0 < a * r / v := by positivity
  have hc : 0 < a / v := div_pos ha hv
  obtain ⟨hF, hpm⟩ := H.toFull ha hv hr
  have hMB : MarkovBeliefPath p σ.E0 σ.E1 σ.G := hF.game.pre_eq.bayes
  refine ⟨fun t ht => ⟨(hpm t ht).2, mul_eq_zero.1 (hpm t ht).1⟩, hMB.monotoneOn,
    fun t ht => hMB.G_le ht, ?_⟩
  have hN := (isFullGameMPBE_one_iff hρ).1 (Scale.toNormalized ha hv hF)
  obtain ⟨-, -, -, hd⟩ := lemma3_game hρ (isRevGameMPBE_toAtom hN.2)
  have hback : ∀ t, 0 ≤ t → 0 ≤ v / a * t ∧ a / v * (v / a * t) = t := fun t ht =>
    ⟨by positivity, by field_simp⟩
  rcases hd with ⟨hP, hlt⟩ | ⟨hp0, hG0, hIR⟩
  · refine Or.inl ⟨hP, fun t ht => ?_⟩
    obtain ⟨hs, he⟩ := hback t ht
    have h := hlt _ hs
    simp only [ofRev, rev, sk, tc, he] at h
    exact lt_of_mul_lt_mul_left h hc.le
  · refine Or.inr ⟨fun t ht => ?_, ?_, ?_⟩
    · obtain ⟨hs, he⟩ := hback t ht
      have h := hp0 _ hs
      simp only [tc, he] at h
      exact h
    · simp only [ofRev, rev, sk] at hG0
      exact mul_left_cancel₀ hc.ne' hG0
    · simpa [ofRev, rev, sk, sv] using hIR

end

end RevealingRR.Model.Atoms
