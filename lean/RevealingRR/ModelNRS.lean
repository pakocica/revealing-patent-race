import RevealingRR.ModelNecessity
import RevealingRR.ModelVerification

/-!
# Proposition 9 `prop:NRS` at the game level: never reveal second

Definitions: D‑PAY, D‑DEV, D‑BAYES, D‑REV, D‑POST.
This file proves the two P7 statements of `ModelInterface.lean`:

* `nrs_necessity : … → NRSNecessityStatement` (**P7.1**, Proposition `prop:NRS` for the game):
  in every MPBE of the post‑revelation subgame (`IsPostRevMPBE`; firm `A` has revealed, `B` may
  still reveal and then both get the complete‑information value `v11`), `B`'s revelation hazard
  vanishes along the path, `B` strictly prefers withholding (`v11 < v1B`), and the profile is an
  MPBE of the asymmetric game of Section `sec:ass` (`IsAsymMPBE`);
* `nrs_sufficiency : … → NRSSufficiencyStatement` (**P7.2**): conversely, an `IsAsymMPBE` whose
  withholding value exceeds `v11` is, with `GB = 0`, an MPBE of the post‑revelation subgame.

## Proof of P7.1

Write `P := postWithholdB` (`B`'s payoff from withholding forever with its equilibrium effort),
`q := p E^{1,B}(p)` (`A`'s hazard of `B` patenting) and `g := GB(p)`.

1. **`B` never values below `v11`** (`w11_le`): revealing at once is a deviation
   (`optB1_reveal` at `s = t`).
2. **`q < e11`** (`hazB_lt`). Where `p_t = 0` this is `0 < e11`. Where `p_t > 0`, withholding is in
   the support (`suppB_withhold`), so `P t = v1B t ≥ v11` and `P` is optimal at `t` (`optB1`); the
   one‑shot argument at the single date `t` (`necessity_at`, the pointwise form of P3.1) gives the
   HJB equation of `P` at `t` with maximizer `e^{1,B}`, so `a e^{1,B} = max(v − P, 0) ≤ a e11`.
3. **`A`'s value exceeds `v11`, so `e^{1,A} < e11`** (`effA_lt`): `A`'s value is optimal (`valA`,
   `optA`, P3.1); its HJB inequality tested at `e = e11` gives
   `u̇ ≤ (r + e11 + q + g) u − (e11 − q) v11` for `u = v1A − v11`, and `Common.pos_of_linODE` gives
   `u > 0`; the first‑order condition (`foc_max`) gives `a e^{1,A} = max(v − v1A, 0) < a e11`.
4. **Withholding beats `v11`** (`gb_zero`): the payoff `W*` of never revealing with the constant
   effort `e11` solves (P1.5) `u̇ = (r + e11 + e^{1,A}) u − (e11 − e^{1,A}) v11` for
   `u = W* − v11`, so `W* > v11`; hence `v1B ≥ W* > v11` (`optB1`), and `g > 0` would give
   `v1B = v11` (`suppB_reveal`): `g = 0`.
5. **The withholding trigger holds at every date** (`trigger`): `g < E^{0,B}(p) ∨ p > 0`. Otherwise
   `p_{t₀} = 0` and `E^{0,B}(0) = 0` for some `t₀`. `B`'s state‑0 value is the optimal value with
   up‑value `P` (`v1B · e^{0,B} = P · e^{0,B}` at every date, `optB0` with `W = P`), so P3.1 gives
   its HJB equation. (a) If `p ≡ 0` after `t₀`, `B` in state 0 never works: `v0B t₀ = 0`, but the
   deviation "work, and reveal on a breakthrough" (`W ≡ v11`) gives the HJB inequality
   `v11 c − a c²/2 ≤ 0` for all `c ≥ 0`: false. (b) Otherwise, at the last zero `t₁` of `p`
   before a date `s₀` with `p > 0` (`Common.last_upcrossing`), `P` is optimal on `[t₁, s₀]` (by
   continuity at `t₁`), and `D := P − v0B` satisfies `D t₁ ≤ 0` (first‑order condition with
   `e^{0,B} = 0`) and `Ḋ ≤ (r + e^{0,B} + e^{1,A}) D` (the HJB of `P` tested at `e^{0,B}`,
   `P ≤ v`); so `D ≤ 0` on `[t₁, s₀]` (`nonpos_of_rderiv_le_mul`), `e^{0,B} = 0` there, the belief
   cannot rise (`ṗ = −(1 − p) p e^{1,B} ≤ 0`), and `p s₀ ≤ p t₁ = 0`: a contradiction.
6. With `g = 0` the fields of `IsAsymMPBE` are those of `IsPostRevMPBE` (`payoff_congr`), and
   `valB1` is `suppB_withhold` (step 5).

Step 5 is needed because D‑REV leaves `B`'s state‑1 value free at a date where `B` in state 1 has
probability zero (`p = 0` and no breakthrough arrives: `E^{0,B} ≤ GB`); the statement's
`valB1` (`v1B = P` at every date) holds because such dates do not occur in equilibrium.

## Proof of P7.2

With `GB = 0`, `A`'s fields coincide (`payoff_congr`); `suppB_reveal` is vacuous;
`suppB_withhold` is `valB1`; `optB1_reveal` is P2.2 (`verificationUpTo`) for `w = v1B`, whose HJB
inequality comes from P3.1 (`valB1`, `optB1`), with terminal value `v11 < v1B s` (hypothesis,
Proposition 9 `prop:NRS`, part 1). `CompleteInfo11` and `0 < v` are not used.

## Premises

Assumed P1 statements (`ModelPayoff.lean`, not imported), each an explicit hypothesis:
P7.1 uses `PayoffIntegrableStatement` (P1.1, through P2.1 for `P ≤ v`), `PayoffBoundStatement`
(P1.2, `P` bounded), `PayoffBellmanStatement`, `PayoffLocalStatement`, `PayoffDerivStatement`,
`OneShotAdmissibleStatement` (P1.3–P1.5, P1.7, through P3.1); P7.2 uses P1.1 (P2.2) and P1.3–P1.5,
P1.7 (P3.1). Imported and used: P2 `verification`, `verificationUpTo`; P3 `hjbEq_of_opt`,
`payoff_oneShot_eq`, `admissible_const`, `hasDerivWithinAt_shift`, `hasDerivWithinAt_disc_shift`;
`Revelation.HJBRel_iff`, `HJBRel.eq_zero_of_le`; `Common.pos_of_linODE`, `last_upcrossing`,
`le_of_rderiv_le`, `rderiv_zero_nonpos`. Not used: `Revelation.prop_NRS_part2` (its hypotheses
`hfocB`, `hWhjb` at every date are not available at the level of the game: `B`'s state‑1 value is
pinned only where withholding is in the support), `prop_NRS_part1`, Lemma SE.3 `lem:EAB`.

Fields of `IsPostRevMPBE` used by P7.1: all thirteen (`admA`, `admB1`, `admB0`, `admG`, `bayes`,
`valA`, `optA`, `optB1`, `optB1_reveal` only at `s = t`, `suppB_reveal`, `suppB_withhold`, `valB0`,
`optB0` with `W = P` and `W ≡ v11`). Fields of `CompleteInfo11`: `pos`, `foc`, `stat`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (HJBRel hjbObj HJBRel_iff drift)

namespace NRS

/-! ## Generic helpers: paths, payoff congruence, HJB first‑order condition -/

/-- A constant path is a `BoundedPath`. -/
theorem boundedPath_const (c : ℝ) : BoundedPath (fun _ => c) where
  meas := aestronglyMeasurable_const
  bdd := ⟨|c|, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- A path continuous and bounded on `[0, ∞)` is a `BoundedPath`. -/
theorem boundedPath_of_continuousOn {f : ℝ → ℝ} (hc : ContinuousOn f (Ici 0))
    (hb : ∃ M, ∀ s, 0 ≤ s → |f s| ≤ M) : BoundedPath f where
  meas := hc.aestronglyMeasurable measurableSet_Ici
  bdd := hb
  rcont := fun s hs => (hc s hs).mono (Ici_subset_Ici.2 hs)

/-- **Congruence of the payoff (D‑PAY):** the payoff from `t` depends only on the exit rate on
`[t, ∞)` and on the flow on `(t, ∞)`. -/
theorem payoff_congr {a r : ℝ} {U U' J J' h h' e e' : ℝ → ℝ} {t : ℝ}
    (hK : ∀ s, t ≤ s → exitRate r h e s = exitRate r h' e' s)
    (hF : ∀ s, t < s → flow a U J e s = flow a U' J' e' s) :
    payoff a r U J h e t = payoff a r U' J' h' e' t := by
  unfold payoff
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hts : t < s := hs
  have hI : (∫ u in t..s, exitRate r h e u) = ∫ u in t..s, exitRate r h' e' u :=
    intervalIntegral.integral_congr (fun u hu => by
      rw [uIcc_of_le hts.le] at hu
      exact hK u hu.1)
  simp only [disc, hI, hF s hts]

/-- A payoff with non‑negative flow on `(t, ∞)` is non‑negative. -/
theorem payoff_nonneg {a r : ℝ} {U J h e : ℝ → ℝ} {t : ℝ}
    (hF : ∀ s, t < s → 0 ≤ flow a U J e s) : 0 ≤ payoff a r U J h e t :=
  setIntegral_nonneg measurableSet_Ioi fun s hs => mul_nonneg (Real.exp_pos _).le (hF s hs)

/-- A payoff with zero flow on `(t, ∞)` is zero. -/
theorem payoff_eq_zero {a r : ℝ} {U J h e : ℝ → ℝ} {t : ℝ}
    (hF : ∀ s, t < s → flow a U J e s = 0) : payoff a r U J h e t = 0 := by
  unfold payoff
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => (0 : ℝ)) (fun s hs => by
    simp only [hF s hs, mul_zero])]
  simp

/-- `HJBEq` (summed exogenous terms) as a `Revelation.HJBRel` with `J₁ = J`, `h₁ = 1`, `J₂ = 0`,
`h₂ = h − 1`. -/
theorem hjbRel_of_hjbEq {a r U J h w wd e₀ : ℝ} (H : HJBEq a r U J h w wd e₀) :
    HJBRel a r U J 1 0 (h - 1) w wd e₀ := by
  obtain ⟨h0, heq, hmax⟩ := H
  have hobj : ∀ e, hjbObj a r U J 1 0 (h - 1) w e = obj a r U J h w e := fun e => by
    unfold hjbObj obj; ring
  exact ⟨h0, by rw [hobj, heq], fun e he => by rw [hobj]; exact hmax e he⟩

/-- **First‑order condition** of the HJB equation (`eq:priv:foc`): the maximizer is
`e₀ = max(U − w, 0)/a`. -/
theorem foc_max {a r U J h w wd e₀ : ℝ} (ha : 0 < a) (H : HJBEq a r U J h w wd e₀) :
    a * e₀ = max (U - w) 0 := by
  have H' := hjbRel_of_hjbEq H
  rcases lt_or_ge w U with hlt | hle
  · rw [max_eq_left (by linarith)]
    exact ((HJBRel_iff ha hlt).1 H').1
  · rw [H'.eq_zero_of_le ha hle, max_eq_right (by linarith)]
    ring

/-- **P3.1 at a single date**: if no one‑shot deviation at the date `t` is
profitable, the HJB equation holds at `t` (the proof of `necessity`, which uses its hypothesis
only at `t`). Needed where a value is optimal only at some dates (`B`'s withholding value is
optimal where withholding is in the support, D‑REV). Premises: P1.3, P1.4, P1.5, P1.7. -/
theorem necessity_at (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) {a r : ℝ}
    {U J h e : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t : ℝ} (ht : 0 ≤ t)
    (hdev : ∀ c Δ, 0 ≤ c → 0 < Δ →
      payoff a r U J h (oneShot e t Δ c) t ≤ payoff a r U J h e t) :
    HJBEq a r (U t) (J t) (h t) (payoff a r U J h e t)
      (exitRate r h e t * payoff a r U J h e t - flow a U J e t) (e t) := by
  refine ⟨he.nonneg t ht, by simp only [obj, exitRate, flow]; ring, ?_⟩
  intro c hc
  have hcadm := admissible_const hc
  have hwd := (hDeriv a r U J h e hr hU hJ hh he).2 t ht
  have hPd := (hDeriv a r U J h (fun _ => c) hr hU hJ hh hcadm).2 t ht
  have hKeq : exitRate r h (fun _ => c) = fun s => (r + c) + h s := by
    funext s; simp [exitRate]
  have hKd : HasDerivWithinAt (fun Δ => disc (exitRate r h (fun _ => c)) t (t + Δ))
      (-exitRate r h (fun _ => c) t) (Ici 0) 0 := by
    refine hasDerivWithinAt_disc_shift ht ?_ ?_ <;> rw [hKeq]
    · exact aestronglyMeasurable_const.add hh.meas
    · exact continuousWithinAt_const.add (hh.rcont t ht)
  have hφd : HasDerivWithinAt (fun Δ => payoff a r U J h (fun _ => c) t +
        disc (exitRate r h (fun _ => c)) t (t + Δ) *
          (payoff a r U J h e (t + Δ) - payoff a r U J h (fun _ => c) (t + Δ)))
      (-exitRate r h (fun _ => c) t * (payoff a r U J h e t - payoff a r U J h (fun _ => c) t) +
        ((exitRate r h e t * payoff a r U J h e t - flow a U J e t) -
          (exitRate r h (fun _ => c) t * payoff a r U J h (fun _ => c) t -
            flow a U J (fun _ => c) t))) (Ici 0) 0 := by
    convert (hKd.mul ((hasDerivWithinAt_shift hwd).sub (hasDerivWithinAt_shift hPd))).const_add
      (payoff a r U J h (fun _ => c) t) using 1
    simp [disc]
  have hle := rderiv_zero_nonpos hφd (fun Δ hΔ => by
    rw [← payoff_oneShot_eq hBell hLoc hOne hr hU hJ hh he ht hc hΔ]
    simpa [disc] using hdev c Δ hc hΔ)
  simp only [obj, exitRate, flow] at hle ⊢
  linear_combination hle

/-- **Linear barrier:** if `Ḋ ≤ k D` on `[a, b)` with `k ≤ K` and `D a ≤ 0`, then `D ≤ 0` on
`[a, b]` (compare `D` with `ε e^{M(x − a)}`, `M > K`, and let `ε → 0`). -/
theorem nonpos_of_rderiv_le_mul {D D' k : ℝ → ℝ} {a b K : ℝ}
    (hc : ContinuousOn D (Icc a b)) (hd : ∀ x ∈ Ico a b, HasDerivWithinAt D (D' x) (Ici x) x)
    (hk : ∀ x ∈ Ico a b, k x ≤ K) (hle : ∀ x ∈ Ico a b, D' x ≤ k x * D x) (ha : D a ≤ 0) :
    ∀ x ∈ Icc a b, D x ≤ 0 := by
  set M := |K| + 1
  have hKM : K < M := by have := le_abs_self K; linarith
  have key : ∀ ε, 0 < ε → ∀ x ∈ Icc a b, D x ≤ ε * Real.exp (M * (x - a)) := by
    intro ε hε
    have hB : ∀ x, HasDerivWithinAt (fun x => ε * Real.exp (M * (x - a)))
        (ε * (Real.exp (M * (x - a)) * M)) (Ici x) x := by
      intro x
      have h1 : HasDerivAt (fun x => M * (x - a)) M x := by
        simpa using ((hasDerivAt_id x).sub_const a).const_mul M
      exact (h1.exp.const_mul ε).hasDerivWithinAt
    refine image_le_of_deriv_right_lt_deriv_boundary' hc hd ?_ (by fun_prop) (fun x _ => hB x)
      (fun x hx hDx => ?_)
    · rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith
    · have hpos : 0 < ε * Real.exp (M * (x - a)) := by positivity
      calc D' x ≤ k x * D x := hle x hx
        _ = k x * (ε * Real.exp (M * (x - a))) := by rw [hDx]
        _ ≤ K * (ε * Real.exp (M * (x - a))) := mul_le_mul_of_nonneg_right (hk x hx) hpos.le
        _ < M * (ε * Real.exp (M * (x - a))) := mul_lt_mul_of_pos_right hKM hpos
        _ = ε * (Real.exp (M * (x - a)) * M) := by ring
  intro x hx
  by_contra hpos
  push Not at hpos
  have hE := Real.exp_pos (M * (x - a))
  have h1 := key (D x / (2 * Real.exp (M * (x - a)))) (by positivity) x hx
  have h2 : D x / (2 * Real.exp (M * (x - a))) * Real.exp (M * (x - a)) = D x / 2 := by
    field_simp
  linarith

/-- With `w ≡ v` as a supersolution (P2.1): a payoff with up‑value `v ≥ 0`, no exogenous flow
value and non‑negative exogenous hazard is at most `v`. -/
theorem payoff_le_const (hInt : PayoffIntegrableStatement) {a r v : ℝ} {h e : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hv : 0 ≤ v) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {t : ℝ} (ht : 0 ≤ t) : payoff a r (fun _ => v) (fun _ => 0) h e t ≤ v :=
  verification hInt a r (fun _ => v) (fun _ => 0) h (fun _ => v) (fun _ => 0) ha hr
    (boundedPath_const v) (boundedPath_const 0) hh continuousOn_const ⟨|v|, fun _ _ => le_rfl⟩
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun s hs c hc => by
      have := hh.nonneg s hs
      simp only [obj]
      nlinarith [sq_nonneg c, mul_nonneg this hv, mul_nonneg hr.le hv, mul_nonneg hc hv])
    e he t ht

/-! ## The post‑revelation subgame -/

section Game

variable {a v r ph e11 v11 : ℝ} {τ : PostRevStrategy} {p v1A v1B v0B : ℝ → ℝ}

/-- The belief path is measurable on `[0, ∞)` (`BayesPath.cont`). -/
theorem p_meas (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    AEStronglyMeasurable p (volume.restrict (Ici 0)) :=
  H.bayes.cont.aestronglyMeasurable measurableSet_Ici

/-- `A`'s exogenous hazard `p E^{1,B}(p) + GB(p)` (rival patents or reveals) is admissible. -/
theorem hazA_adm (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    AdmissiblePath (fun s => p s * τ.E1B (p s) + τ.GB (p s)) where
  meas := ((p_meas H).mul H.admB1.meas).add H.admG.meas
  nonneg := fun s hs =>
    add_nonneg (mul_nonneg (H.bayes.nonneg s hs) (H.admB1.nonneg s hs)) (H.admG.nonneg s hs)
  bdd := by
    obtain ⟨M1, hM1⟩ := H.admB1.bdd
    obtain ⟨MG, hMG⟩ := H.admG.bdd
    refine ⟨M1 + MG, fun s hs => ?_⟩
    have h1 := H.bayes.nonneg s hs
    have h2 := H.bayes.lt_one s hs
    have h3 : 0 ≤ τ.E1B (p s) := H.admB1.nonneg s hs
    have h4 : τ.E1B (p s) ≤ M1 := hM1 s hs
    have h5 : τ.GB (p s) ≤ MG := hMG s hs
    nlinarith
  rcont := fun s hs =>
    (((H.bayes.cont s hs).mono (Ici_subset_Ici.2 hs)).mul (H.admB1.rcont s hs)).add
      (H.admG.rcont s hs)

/-- `A`'s exogenous flow value `GB(p) · v11` is a `BoundedPath`. -/
theorem flowA_bdd (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    BoundedPath (fun s => τ.GB (p s) * v11) where
  meas := H.admG.meas.mul_const v11
  bdd := by
    obtain ⟨MG, hMG⟩ := H.admG.bdd
    refine ⟨MG * |v11|, fun s hs => ?_⟩
    have h0 : 0 ≤ τ.GB (p s) := H.admG.nonneg s hs
    have h1 : τ.GB (p s) ≤ MG := hMG s hs
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  rcont := fun s hs => (H.admG.rcont s hs).mul continuousWithinAt_const

/-- **`B` never values below `v11`**: revealing at once is a deviation (`optB1_reveal`, `s = t`). -/
theorem w11_le (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → v11 ≤ v1B t := fun t ht => by
  have := H.optB1_reveal t ht (τ.E1B ∘ p) t H.admB1 le_rfl
  simpa [payoffUpTo, disc] using this

/-- Where `p_t > 0`, withholding is in the support (D‑REV), so `B`'s withholding value is optimal
at `t`. -/
theorem withhold_opt (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) {t : ℝ} (ht : 0 ≤ t)
    (hpt : 0 < p t) (e : ℝ → ℝ) (he : AdmissiblePath e) :
    payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t ≤ postWithholdB a v r τ p t := by
  rw [H.suppB_withhold t ht (Or.inr hpt)]
  exact H.optB1 t ht e he

/-- The complete‑information `(1,1)` values: `0 < v11 < v` and
`v e11 − a e11²/2 = (r + 2 e11) v11` (the stationary HJB at `(1,1)`). -/
theorem ci11_facts (ha : 0 < a) (hCI : CompleteInfo11 a v r e11 v11) (hr : 0 < r) :
    0 < v11 ∧ v11 < v ∧ v * e11 - a / 2 * e11 ^ 2 = (r + 2 * e11) * v11 := by
  obtain ⟨hpos, hfoc, hstat⟩ := hCI
  have hv11 : 0 < v11 := by
    have : 0 < (r + e11) * v11 := by rw [hstat]; positivity
    exact pos_of_mul_pos_right this (by linarith)
  refine ⟨hv11, by nlinarith, ?_⟩
  have hv : v = a * e11 + v11 := by linarith
  rw [hv]
  linear_combination -hstat

/-- **Step 2: `A`'s hazard of `B` patenting is below `e11`** (`q = p e^{1,B} < e11`). Where
`p_t > 0` the HJB of `B`'s withholding value at `t` (pointwise P3.1) gives
`a e^{1,B} = max(v − P, 0) ≤ v − v11 = a e11`. -/
theorem hazB_lt (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) (ha : 0 < a)
    (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → p t * τ.E1B (p t) < e11 := by
  intro t ht
  rcases (H.bayes.nonneg t ht).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hCI.pos
  have hP := necessity_at hBell hLoc hDeriv hOne hr (boundedPath_const v) (boundedPath_const 0)
    H.admA H.admB1 ht (fun c Δ hc hΔ => withhold_opt H ht hpos _ (hOne _ t Δ c H.admB1 hc))
  have hfoc := foc_max ha hP
  have hPw : postWithholdB a v r τ p t = v1B t := H.suppB_withhold t ht (Or.inr hpos)
  have hw := w11_le H t ht
  have hfoc11 := hCI.foc
  have he1 : τ.E1B (p t) ≤ e11 := by
    have : a * τ.E1B (p t) ≤ a * e11 := by
      have h1 : a * (τ.E1B ∘ p) t = max (v - postWithholdB a v r τ p t) 0 := hfoc
      have h2 : a * (τ.E1B ∘ p) t = a * τ.E1B (p t) := rfl
      rw [← h2, h1, hPw]
      exact max_le (by linarith) (by nlinarith [hCI.pos])
    exact le_of_mul_le_mul_left this ha
  have := H.bayes.lt_one t ht
  have h3 : 0 ≤ τ.E1B (p t) := H.admB1.nonneg t ht
  nlinarith [hCI.pos]

/-- **Step 3: `A`'s value exceeds `v11` and `A`'s effort is below `e11`** (at the
level of the game). -/
theorem effA_lt (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) (ha : 0 < a)
    (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → v11 < v1A t ∧ τ.E1A (p t) < e11 := by
  obtain ⟨hv11, -, hflow11⟩ := ci11_facts ha hCI hr
  have hq := hazB_lt hBell hLoc hDeriv hOne ha hr hCI H
  have hA := hjbEq_of_opt hBell hLoc hDeriv hOne ha hr (boundedPath_const v) (flowA_bdd H)
    (hazA_adm H) H.admA H.valA H.optA
  have hcont : ContinuousOn v1A (Ici 0) :=
    (hDeriv a r _ _ _ _ hr (boundedPath_const v) (flowA_bdd H) (hazA_adm H) H.admA).1.congr
      (fun t ht => H.valA t ht)
  -- `v1A ≥ 0`: the zero effort path earns a non‑negative payoff
  have hnn : ∀ t, 0 ≤ t → 0 ≤ v1A t := fun t ht =>
    (payoff_nonneg (fun s hs => by
      have := H.admG.nonneg s (ht.trans hs.le)
      have h' : 0 ≤ τ.GB (p s) * v11 := mul_nonneg this hv11.le
      simpa [flow] using h')).trans (H.optA t ht _ (admissible_const le_rfl))
  set u' : ℝ → ℝ := fun t => exitRate r (fun s => p s * τ.E1B (p s) + τ.GB (p s)) (τ.E1A ∘ p) t *
      v1A t - flow a (fun _ => v) (fun s => τ.GB (p s) * v11) (τ.E1A ∘ p) t
  set k : ℝ → ℝ := fun t => r + e11 + (p t * τ.E1B (p t) + τ.GB (p t))
  have hpos := pos_of_linODE (u := fun t => v1A t - v11) (u' := u') (k := k)
    (f := fun t => k t * (v1A t - v11) - u' t) (B := -v11) hr (hcont.sub continuousOn_const)
    (fun t ht => (hA t ht).1.sub_const v11) (fun t _ => by ring)
    (fun t ht => by
      have := H.admG.nonneg t ht
      have := mul_nonneg (H.bayes.nonneg t ht) (H.admB1.nonneg t ht)
      simp only [k, Function.comp_apply] at *
      linarith [hCI.pos])
    (fun t ht => by
      have hI := (hA t ht).2.2.2 e11 hCI.pos.le
      have hqt := hq t ht
      have hprod : 0 < (e11 - p t * τ.E1B (p t)) * v11 := mul_pos (by linarith) hv11
      simp only [obj, u', k, exitRate, flow, Function.comp_apply] at hI ⊢
      nlinarith)
    (fun t ht => by have := hnn t ht; linarith)
  intro t ht
  have hgt : v11 < v1A t := by have : 0 < v1A t - v11 := hpos t ht; linarith
  refine ⟨hgt, ?_⟩
  have hfoc := foc_max ha (hA t ht).2
  have h1 : a * τ.E1A (p t) = max (v - v1A t) 0 := hfoc
  have h2 : a * τ.E1A (p t) < a * e11 := by
    rw [h1, hCI.foc]
    exact max_lt (by linarith) (by nlinarith [hCI.pos])
  exact lt_of_mul_lt_mul_left h2 ha.le

/-- **Step 4: `B` never reveals and strictly prefers withholding** (`prop:NRS`, second part):
withholding with the constant effort `e11` against `A`'s effort `e^{1,A} < e11` earns more
than `v11`, so `v1B > v11` and `GB(p) = 0` by `suppB_reveal`. -/
theorem gb_zero (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) (ha : 0 < a)
    (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → τ.GB (p t) = 0 ∧ v11 < v1B t := by
  obtain ⟨hv11, -, hflow11⟩ := ci11_facts ha hCI hr
  have hA := effA_lt hBell hLoc hDeriv hOne ha hr hCI H
  have he11 := admissible_const hCI.pos.le
  have hW := hDeriv a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (fun _ => e11) hr
    (boundedPath_const v) (boundedPath_const 0) H.admA he11
  have hpos := pos_of_linODE
    (u := fun t => payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (fun _ => e11) t - v11)
    (k := fun t => r + e11 + τ.E1A (p t)) (f := fun t => (e11 - τ.E1A (p t)) * v11)
    (B := -v11) hr (hW.1.sub continuousOn_const) (fun t ht => (hW.2 t ht).sub_const v11)
    (fun t _ => by
      simp only [exitRate, flow, Function.comp_apply]
      linear_combination -hflow11)
    (fun t ht => by have : 0 ≤ τ.E1A (p t) := H.admA.nonneg t ht; linarith [hCI.pos])
    (fun t ht => mul_pos (by linarith [(hA t ht).2]) hv11)
    (fun t _ => by
      have : 0 ≤ payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (fun _ => e11) t :=
        payoff_nonneg (fun s _ => by
          have h' : 0 ≤ (r + 2 * e11) * v11 := mul_nonneg (by linarith [hCI.pos]) hv11.le
          simp only [flow]; linarith)
      linarith)
  intro t ht
  have hgt : v11 < v1B t := by
    have h1 : 0 < payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (fun _ => e11) t - v11 :=
      hpos t ht
    have h2 := H.optB1 t ht _ he11
    linarith
  refine ⟨le_antisymm ?_ (H.admG.nonneg t ht), hgt⟩
  by_contra hG
  push Not at hG
  exact absurd (H.suppB_reveal t ht hG) hgt.ne

/-- **Step 5: the withholding trigger holds at every date** (D‑REV): `GB(p_t) < E^{0,B}(p_t)` or
`p_t > 0`. See the module docstring for the argument (cases (a) and (b)). -/
theorem trigger (hInt : PayoffIntegrableStatement) (hBd : PayoffBoundStatement)
    (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) (ha : 0 < a)
    (hv : 0 < v) (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    ∀ t, 0 ≤ t → τ.GB (p t) < τ.E0B (p t) ∨ 0 < p t := by
  obtain ⟨hv11, -, -⟩ := ci11_facts ha hCI hr
  have hG := gb_zero hBell hLoc hDeriv hOne ha hr hCI H
  have hw11 := w11_le H
  -- `B`'s withholding value `P`: continuous, right derivative, `P ≤ v`, `P ≤ v1B`, bounded
  set P := postWithholdB a v r τ p with hPdef
  have hPD := hDeriv a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (τ.E1B ∘ p) hr
    (boundedPath_const v) (boundedPath_const 0) H.admA H.admB1
  have hPc : ContinuousOn P (Ici 0) := hPD.1
  have hPv : ∀ t, 0 ≤ t → P t ≤ v := fun t ht =>
    payoff_le_const hInt ha hr hv.le H.admA H.admB1 ht
  have hPw : ∀ t, 0 ≤ t → P t ≤ v1B t := fun t ht => H.optB1 t ht _ H.admB1
  have hPB : BoundedPath P := by
    refine boundedPath_of_continuousOn hPc ?_
    obtain ⟨M, hM⟩ := H.admB1.bdd
    refine ⟨(v * M + a / 2 * M ^ 2) / r, fun t ht => hBd a r _ _ _ _ _ hr (boundedPath_const v)
      (boundedPath_const 0) H.admA H.admB1 (fun s hs => ?_) t ht⟩
    have h0 : 0 ≤ τ.E1B (p s) := H.admB1.nonneg s hs
    have h1 : τ.E1B (p s) ≤ M := hM s hs
    have h2 : τ.E1B (p s) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 h1 2
    simp only [flow, Function.comp_apply]
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h1 hv.le, mul_nonneg hv.le h0]
  -- `B`'s state‑0 value is the optimal value with up‑value `P`
  have hU0 : ∀ s, 0 ≤ s → v1B s * τ.E0B (p s) = P s * τ.E0B (p s) := by
    intro s hs
    by_cases htr : τ.GB (p s) < τ.E0B (p s) ∨ 0 < p s
    · rw [← H.suppB_withhold s hs htr]
    · push Not at htr
      have : τ.E0B (p s) = 0 :=
        le_antisymm (htr.1.trans (hG s hs).1.le) (H.admB0.nonneg s hs)
      rw [this, mul_zero, mul_zero]
  have hval0 : ∀ t, 0 ≤ t →
      v0B t = payoff a r P (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t := fun t ht =>
    (H.valB0 t ht).trans (payoff_congr (fun _ _ => rfl) (fun s hs => by
      have := hU0 s (ht.trans hs.le)
      simp only [flow, Function.comp_apply]
      rw [this]))
  have hB0 := hjbEq_of_opt hBell hLoc hDeriv hOne ha hr hPB (boundedPath_const 0) H.admA H.admB0
    hval0 (fun t ht e he => H.optB0 t ht e P he hPB hPw)
  intro t₀ ht₀
  by_contra hcon
  push Not at hcon
  have hp0 : p t₀ = 0 := le_antisymm hcon.2 (H.bayes.nonneg t₀ ht₀)
  have hE0 : τ.E0B 0 = 0 := by
    have : τ.E0B (p t₀) = 0 :=
      le_antisymm (hcon.1.trans (hG t₀ ht₀).1.le) (H.admB0.nonneg t₀ ht₀)
    rwa [hp0] at this
  by_cases hS : ∃ s₀, t₀ ≤ s₀ ∧ 0 < p s₀
  · -- (b) the belief leaves `0`: last zero `t₁` before `s₀`
    obtain ⟨s₀, hts₀, hps₀⟩ := hS
    obtain ⟨t₁, ht₁, hpt₁, hpos⟩ := last_upcrossing hts₀
      (H.bayes.cont.mono fun x hx => ht₀.trans hx.1) hp0.le hps₀
    have ht₁0 : 0 ≤ t₁ := ht₀.trans ht₁.1
    have hs₀0 : 0 ≤ s₀ := ht₁0.trans ht₁.2.le
    -- `P` is optimal on `[t₁, s₀]`
    have hPopt : ∀ s ∈ Icc t₁ s₀, ∀ e, AdmissiblePath e →
        payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e s ≤ P s := by
      intro s hs e he
      rcases hs.1.eq_or_lt with heq | hlt
      · rw [← heq]
        have hfc := (hDeriv a r _ _ _ e hr (boundedPath_const v) (boundedPath_const 0) H.admA
          he).1
        have hcw : ContinuousWithinAt
            (fun x => P x - payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e x) (Ioi t₁) t₁ :=
          ((hPc.sub hfc) t₁ ht₁0).mono fun x hx => ht₁0.trans (le_of_lt hx)
        have : 0 ≤ P t₁ - payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t₁ :=
          ge_of_tendsto hcw (by
            filter_upwards [Ioc_mem_nhdsGT ht₁.2] with x hx
            have := withhold_opt H (ht₁0.trans hx.1.le) (hpos x hx) e he
            linarith)
        linarith
      · exact withhold_opt H (ht₁0.trans hs.1) (hpos s ⟨hlt, hs.2⟩) e he
    have hPhjb : ∀ s ∈ Icc t₁ s₀, HJBEq a r v 0 (τ.E1A (p s)) (P s)
        (exitRate r (τ.E1A ∘ p) (τ.E1B ∘ p) s * P s -
          flow a (fun _ => v) (fun _ => 0) (τ.E1B ∘ p) s) (τ.E1B (p s)) := fun s hs =>
      necessity_at hBell hLoc hDeriv hOne hr (boundedPath_const v) (boundedPath_const 0) H.admA
        H.admB1 (ht₁0.trans hs.1) (fun c Δ hc hΔ => hPopt s hs _ (hOne _ s Δ c H.admB1 hc))
    -- `D = P − v0B ≤ 0` at `t₁` (`e^{0,B}(0) = 0` is optimal)
    have hfoc0 : ∀ s, 0 ≤ s → a * τ.E0B (p s) = max (P s - v0B s) 0 := fun s hs =>
      foc_max ha (hB0 s hs).2
    have hD0 : P t₁ - v0B t₁ ≤ 0 := by
      have := hfoc0 t₁ ht₁0
      rw [hpt₁, hE0, mul_zero] at this
      linarith [le_max_left (P t₁ - v0B t₁) 0]
    obtain ⟨M0, hM0⟩ := H.admB0.bdd
    obtain ⟨MA, hMA⟩ := H.admA.bdd
    have hv0c : ContinuousOn v0B (Ici 0) :=
      (hDeriv a r _ _ _ _ hr hPB (boundedPath_const 0) H.admA H.admB0).1.congr
        (fun t ht => hval0 t ht)
    -- `Ḋ ≤ (r + e^{0,B} + e^{1,A}) D` on `[t₁, s₀)`: the HJB of `P` tested at `e^{0,B}`
    have hDle := nonpos_of_rderiv_le_mul (D := fun s => P s - v0B s)
      (D' := fun s => (exitRate r (τ.E1A ∘ p) (τ.E1B ∘ p) s * P s -
          flow a (fun _ => v) (fun _ => 0) (τ.E1B ∘ p) s) -
        (exitRate r (τ.E1A ∘ p) (τ.E0B ∘ p) s * v0B s - flow a P (fun _ => 0) (τ.E0B ∘ p) s))
      (k := fun s => r + τ.E0B (p s) + τ.E1A (p s)) (K := r + M0 + MA)
      ((hPc.sub hv0c).mono fun x hx => ht₁0.trans hx.1)
      (fun x hx => (hPD.2 x (ht₁0.trans hx.1)).sub (hB0 x (ht₁0.trans hx.1)).1)
      (fun x hx => by
        have h1 : τ.E0B (p x) ≤ M0 := hM0 x (ht₁0.trans hx.1)
        have h2 : τ.E1A (p x) ≤ MA := hMA x (ht₁0.trans hx.1)
        linarith)
      (fun x hx => by
        have hx0 : 0 ≤ x := ht₁0.trans hx.1
        have hE : 0 ≤ τ.E0B (p x) := H.admB0.nonneg x hx0
        have hI := (hPhjb x (Ico_subset_Icc_self hx)).2.2 (τ.E0B (p x)) hE
        have hprod : 0 ≤ (v - P x) * τ.E0B (p x) := mul_nonneg (by linarith [hPv x hx0]) hE
        simp only [obj, exitRate, flow, Function.comp_apply] at hI ⊢
        nlinarith)
      hD0
    -- hence `e^{0,B} = 0` on `[t₁, s₀)` and the belief cannot rise: `p s₀ ≤ p t₁ = 0`
    have hp_le := le_of_rderiv_le (f := p) (f' := fun x => drift τ.E0B τ.E1B τ.GB (p x)) (c := 0)
      ht₁.2.le (H.bayes.cont.mono fun x hx => ht₁0.trans hx.1)
      (fun x hx => H.bayes.deriv x (ht₁0.trans hx.1)) (fun x hx => by
        have hx0 : 0 ≤ x := ht₁0.trans hx.1
        have hD : P x - v0B x ≤ 0 := hDle x (Ico_subset_Icc_self hx)
        have hE : τ.E0B (p x) = 0 := by
          have : a * τ.E0B (p x) = 0 := by rw [hfoc0 x hx0]; exact max_eq_right hD
          exact (mul_eq_zero.1 this).resolve_left ha.ne'
        have h1 := H.bayes.nonneg x hx0
        have h2 := H.bayes.lt_one x hx0
        have h3 : 0 ≤ τ.E1B (p x) := H.admB1.nonneg x hx0
        have h4 := mul_nonneg (sub_nonneg.2 h2.le) (mul_nonneg h1 h3)
        simp only [drift, hE, (hG x hx0).1]
        nlinarith)
    have := hpos s₀ ⟨ht₁.2, le_rfl⟩
    rw [hpt₁] at hp_le
    linarith
  · -- (a) the belief stays at `0`: `B` in state 0 never works, contradicting the deviation
    -- "work and reveal on a breakthrough"
    push Not at hS
    have hEz : ∀ s, t₀ ≤ s → τ.E0B (p s) = 0 := fun s hs => by
      rw [le_antisymm (hS s hs) (H.bayes.nonneg s (ht₀.trans hs)), hE0]
    have hz : ∀ (U : ℝ → ℝ), payoff a r U (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t₀ = 0 :=
      fun U => payoff_eq_zero fun s hs => by
        simp [flow, Function.comp_apply, hEz s hs.le]
    have hW := necessity_at hBell hLoc hDeriv hOne hr (boundedPath_const v11)
      (boundedPath_const 0) H.admA H.admB0 ht₀ (fun c Δ hc hΔ => by
        rw [hz]
        have := H.optB0 t₀ ht₀ _ _ (hOne _ t₀ Δ c H.admB0 hc) (boundedPath_const v11) hw11
        rwa [H.valB0 t₀ ht₀, hz] at this)
    have hfoc : a * τ.E0B (p t₀) =
        max (v11 - payoff a r (fun _ => v11) (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t₀) 0 :=
      foc_max ha hW
    rw [hz, hp0, hE0, mul_zero, sub_zero] at hfoc
    linarith [le_max_left v11 0]

end Game

end NRS

open NRS

/-! ## The two P7 statements -/

/-- **P7.1 Proposition 9 `prop:NRS` at the level of the game** (`NRSNecessityStatement`;
D‑POST, D‑REV). In every MPBE of the post‑revelation subgame, firm `B` never
reveals along the path (`GB(p_t) = 0`), strictly prefers withholding (`v11 < v1B t`: Proposition 9,
first part, for every equilibrium), and the profile is an MPBE of the asymmetric game of Section
`sec:ass` (`IsAsymMPBE`). This is the game‑level form of
`Revelation.prop_NRS_part2`; it needs neither Lemma SE.3 `lem:EAB` nor `p ≤ p*_{BA}`.

Premises: the P1 statements `PayoffIntegrableStatement` (P1.1), `PayoffBoundStatement` (P1.2),
`PayoffBellmanStatement` (P1.3), `PayoffLocalStatement` (P1.4), `PayoffDerivStatement` (P1.5),
`OneShotAdmissibleStatement` (P1.7), as hypotheses. The statement's `0 ≤ ph < 1` is not used
(`BayesPath` already gives `p ∈ [0, 1)`). Steps: `gb_zero` (with `hazB_lt`, `effA_lt`) and
`trigger`; see the module docstring. -/
theorem nrs_necessity (hInt : PayoffIntegrableStatement) (hBd : PayoffBoundStatement)
    (hBell : PayoffBellmanStatement) (hLoc : PayoffLocalStatement)
    (hDeriv : PayoffDerivStatement) (hOne : OneShotAdmissibleStatement) :
    NRSNecessityStatement := by
  intro a v r ph e11 v11 τ p v1A v1B v0B ha hv hr _hph0 _hph1 hCI H
  have hG := gb_zero hBell hLoc hDeriv hOne ha hr hCI H
  have hT := trigger hInt hBd hBell hLoc hDeriv hOne ha hv hr hCI H
  refine ⟨hG, ?_⟩
  -- with `GB = 0`, `A`'s exit rate and flow are those of the asymmetric game
  have hK : ∀ t s (e : ℝ → ℝ), 0 ≤ t → t ≤ s →
      exitRate r (fun s => p s * τ.E1B (p s) + τ.GB (p s)) e s =
        exitRate r (fun s => p s * τ.toAsym.E1B (p s)) e s :=
    fun t s e ht hs => by
      change r + e s + (p s * τ.E1B (p s) + τ.GB (p s)) = r + e s + p s * τ.E1B (p s)
      rw [(hG s (ht.trans hs)).1, add_zero]
  have hF : ∀ t s (e : ℝ → ℝ), 0 ≤ t → t < s →
      flow a (fun _ => v) (fun s => τ.GB (p s) * v11) e s = flow a (fun _ => v) (fun _ => 0) e s :=
    fun t s e ht hs => by simp only [flow, (hG s (ht.trans hs.le)).1, zero_mul]
  exact {
    admA := H.admA
    admB1 := H.admB1
    admB0 := H.admB0
    bayes := {
      cont := H.bayes.cont
      deriv := fun t ht => by
        have h := H.bayes.deriv t ht
        have hd : drift τ.E0B τ.E1B τ.GB (p t) = drift τ.E0B τ.E1B (fun _ => 0) (p t) := by
          simp only [drift, (hG t ht).1]
        rw [hd] at h
        exact h
      init := H.bayes.init
      nonneg := H.bayes.nonneg
      lt_one := H.bayes.lt_one }
    valA := fun t ht =>
      (H.valA t ht).trans (payoff_congr (fun s hs => hK t s _ ht hs) (fun s hs => hF t s _ ht hs))
    valB1 := fun t ht => (H.suppB_withhold t ht (hT t ht)).symm
    valB0 := H.valB0
    optA := fun t ht e he =>
      (payoff_congr (fun s hs => (hK t s _ ht hs).symm)
        (fun s hs => (hF t s _ ht hs).symm)).trans_le (H.optA t ht e he)
    optB1 := H.optB1
    optB0 := H.optB0 }

/-- **P7.2 Converse** (`NRSSufficiencyStatement`; D‑POST, D‑REV). An MPBE of the
asymmetric game in which `B`'s value exceeds `v11` at every date (Proposition 9 `prop:NRS`, part 1:
`Revelation.prop_NRS_part1` for the paper's values) is, with `GB = 0`, an MPBE of the
post‑revelation subgame. The only new field is `optB1_reveal`: by P3.1 (`valB1`, `optB1`) the
value `v1B` satisfies the HJB inequality, and P2.2 (`verificationUpTo`) with the terminal value
`v11 < v1B s` bounds every "work, then reveal at `s`" deviation by `v1B t`.

Premises: `PayoffIntegrableStatement` (P1.1, for P2.2), `PayoffBellmanStatement`,
`PayoffLocalStatement`, `PayoffDerivStatement`, `OneShotAdmissibleStatement` (P1.3–P1.5, P1.7,
for P3.1). Not used: `0 < v`, `CompleteInfo11`. -/
theorem nrs_sufficiency (hInt : PayoffIntegrableStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) : NRSSufficiencyStatement := by
  intro a v r ph e11 v11 τ p v1A v1B v0B ha _hv hr _hCI H hgt
  have hB1 := hjbEq_of_opt hBell hLoc hDeriv hOne ha hr (boundedPath_const v)
    (boundedPath_const 0) H.admA H.admB1 H.valB1 H.optB1
  have hB1c : ContinuousOn v1B (Ici 0) :=
    (hDeriv a r _ _ _ _ hr (boundedPath_const v) (boundedPath_const 0) H.admA H.admB1).1.congr
      (fun t ht => H.valB1 t ht)
  have hK : ∀ s (e : ℝ → ℝ), exitRate r (fun s => p s * τ.E1B (p s)) e s =
      exitRate r (fun s => p s * τ.E1B (p s) + (fun _ => (0 : ℝ)) (p s)) e s :=
    fun s e => by simp only [add_zero]
  have hF : ∀ s (e : ℝ → ℝ), flow a (fun _ => v) (fun _ => 0) e s =
      flow a (fun _ => v) (fun s => (fun _ => (0 : ℝ)) (p s) * v11) e s :=
    fun s e => by simp only [zero_mul]
  exact {
    admA := H.admA
    admB1 := H.admB1
    admB0 := H.admB0
    admG := admissible_const le_rfl
    bayes := H.bayes
    valA := fun t ht => (H.valA t ht).trans (payoff_congr (fun s _ => hK s _) (fun s _ => hF s _))
    optA := fun t ht e he =>
      (payoff_congr (fun s _ => (hK s _).symm) (fun s _ => (hF s _).symm)).trans_le
        (H.optA t ht e he)
    optB1 := H.optB1
    optB1_reveal := fun t ht e s he hts =>
      verificationUpTo hInt a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) v1B _ ha hr
        (boundedPath_const v) (boundedPath_const 0) H.admA hB1c (fun t ht => (hB1 t ht).1)
        (fun t ht => (hB1 t ht).2.2.2) e he t s v11 ht hts (hgt s (ht.trans hts)).le
    suppB_reveal := fun _ _ h => absurd h (lt_irrefl 0)
    suppB_withhold := fun t ht _ => (H.valB1 t ht).symm
    valB0 := H.valB0
    optB0 := H.optB0 }

end RevealingRR.Model
