import RevealingRR.ModelMain

/-!
# The complete‑information `(1,1)` subgame at the payoff level

The whole‑game equilibrium `IsRevGameMPBE` takes the `(1,1)` continuation value `v11` as a
parameter, set to `v11C ρ` (the Bellman‑level symmetric MPE of Proposition 1 `prop:pub`,
`CompleteInfo.IsSymMPE`).
Here the `(1,1)` subgame (both firms known to hold a breakthrough, Section `sec:bench`) is a game
with the **same payoff functional (D‑PAY) and the same deviation class (D‑DEV)** as the rest:

* `IsMPE11 a v r eA eB`: the two firms use stationary Markov efforts `eA`, `eB` (in state
  `(1,1)` the payoff‑relevant state is fixed, so a Markov strategy is a constant); each firm's own
  breakthrough is worth `v`, the rival patents at hazard `e^{rival}`; no admissible effort path
  (D‑DEV) earns more than the equilibrium effort, from any date. Values are `val11 a v r e eR`,
  the D‑PAY payoff.
* `IsFullGameMPBE a v r e11 …`: the whole optional‑revelation game **including** the `(1,1)`
  subgame: `IsMPE11 a v r e11 e11` and `IsRevGameMPBE` with `v11 := val11 a v r e11 e11`.

## Results

* `V11.payoff_const`: D‑PAY of constant paths is `(u c − a c²/2 + j)/(r + c + k)`.
* `completeInfoPayoff : CompleteInfoPayoffStatement` (the interface's P11) and
  `V11.completeInfoPayoff_all`: Section 3's first‑step CTMC payoff `CompleteInfo.payoff` (all four
  states) is D‑PAY with constant paths.
* `isMPE11_iff`: for `a, v, r > 0`, `IsMPE11 a v r eA eB ↔ eA = eB ∧ CompleteInfo11 a v r eA
  (v − a eA)` (payoff‑level equilibrium ⇔ the `(1,1)` equations of `eq:pubvyzi`); in particular
  every Markov equilibrium of the `(1,1)` subgame is symmetric (`IsMPE11.eq`, the paper's footnote
  to Section `sec:bench` for this state).
* `existsUnique_isMPE11`: existence and uniqueness (Proposition 1 `prop:pub` in state `(1,1)`, for all
  `a, v, r > 0`); `val11_eq`: the value is `v − a e`.
* `isMPE11_one_iff`, `val11_one`: at `a = v = 1`, `r = ρ`, the unique equilibrium effort is
  `1 − v11C ρ` and its D‑PAY value is `v11C ρ` (the Bellman‑level value of Proposition 1 `prop:pub`).
* `GameProp12FullStatement` and `gameProp12Full : GameProp12Statement → GameProp12FullStatement`:
  Proposition 8 (`nprop:alleq`) for the whole game with the `(1,1)` subgame inside; no `v11C` in the
  statement, uniqueness also of `e^{11}`. The certificate corollary is in `ModelMainPoly2.lean`.

## Premises

D‑PAY, D‑DEV (definitions); P1.1 `payoff_integrable`, P2.1 (through `RevNec.payoff_le_const`),
P2.3 `verificationEq` (all proved); `Main.completeInfo11` (Proposition 1 `prop:pub`, `CompleteInfo.isSymMPE_iff`).
`gameProp12Full` adds exactly `GameProp12Statement`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

noncomputable section

/-! ## The `(1,1)` subgame -/

/-- **D‑PAY in state `(1,1)`.** Payoff from date `t` of a firm using the effort path `e` when both
firms are known to hold a breakthrough: its own breakthrough is worth the patent value `v`, the
rival (stationary Markov effort `eR`) patents at hazard `eR`, after which the firm gets `0`
(Section `sec:bench`, state `(1,1)` of `eq:bench:maxe`). -/
def pay11 (a v r eR : ℝ) (e : ℝ → ℝ) (t : ℝ) : ℝ :=
  payoff a r (fun _ => v) (fun _ => 0) (fun _ => eR) e t

/-- Value (D‑PAY payoff at date `0`) of the constant effort `e` against the rival's constant `eR`
in state `(1,1)`. -/
def val11 (a v r e eR : ℝ) : ℝ := pay11 a v r eR (fun _ => e) 0

/-- **Markov equilibrium of the `(1,1)` subgame** (Section `sec:bench`, state `(1,1)`), at
parameters `(a, v, r)`. In state `(1,1)` the payoff‑relevant state is fixed, so a Markov strategy
is a constant effort: `eA` for `A`, `eB` for `B`. Each firm's equilibrium effort is a best
response, from every date `t ≥ 0`, among **all** admissible effort paths (D‑DEV), against the
rival's Markov effort, with payoffs given by D‑PAY. -/
structure IsMPE11 (a v r eA eB : ℝ) : Prop where
  nonnegA : 0 ≤ eA
  nonnegB : 0 ≤ eB
  optA : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → pay11 a v r eB e t ≤ pay11 a v r eB (fun _ => eA) t
  optB : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → pay11 a v r eA e t ≤ pay11 a v r eA (fun _ => eB) t

/-- **D‑POST with the `(1,1)` subgame derived (P11).** Symmetric MPBE of the whole
optional‑revelation game (Section `sec:optional`) at `(a, v, r)`: the `(1,1)` subgame is played in
the Markov equilibrium `e11` (`IsMPE11`, D‑PAY/D‑DEV), and the rest of the game is an
`IsRevGameMPBE` whose `(1,1)` continuation value is the D‑PAY value `val11 a v r e11 e11` of that
equilibrium (no longer a parameter). -/
structure IsFullGameMPBE (a v r e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath)
    (σ : RevStrategy) (p v0 v1 : ℝ → ℝ) : Prop where
  eq11 : IsMPE11 a v r e11 e11
  game : IsRevGameMPBE a v r (val11 a v r e11 e11) τ post σ p v0 v1

/-- **Proposition 8 (`nprop:alleq`) for the whole game, `(1,1)` subgame included** (P11 twin of
`GameProp12Statement`; `a = v = 1`, `r = ρ`): for every `ρ > 0` an MPBE exists; any two coincide in
the `(1,1)` effort, on the pre‑revelation path and in the subgame values; the classification at
`ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)`. No continuation value is an input. -/
def GameProp12FullStatement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ ρ, 0 < ρ →
      (∃ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy)
        (p v0 v1 : ℝ → ℝ), IsFullGameMPBE 1 1 ρ e11 τ post σ p v0 v1) ∧
      (∀ (e11 e11' : ℝ) (τ τ' : PostRevStrategy) (post post' : ℝ → PostPath)
        (σ σ' : RevStrategy) (p v0 v1 p' v0' v1' : ℝ → ℝ),
        IsFullGameMPBE 1 1 ρ e11 τ post σ p v0 v1 →
        IsFullGameMPBE 1 1 ρ e11' τ' post' σ' p' v0' v1' →
          e11 = e11' ∧
          (∀ t, 0 ≤ t → p t = p' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy)
        (p v0 v1 : ℝ → ℝ), IsFullGameMPBE 1 1 ρ e11 τ post σ p v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < ρ → ρ < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ ρ → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

namespace V11

/-! ## Constant paths -/

/-- **D‑PAY of constant paths** (stationary environment): constant up‑value `u`, flow value `j`,
exogenous hazard `k ≥ 0`, effort `c ≥ 0` give `(u c − a c²/2 + j)/(r + c + k)` (P2.3,
`verificationEq`, with a constant `w`). -/
theorem payoff_const {a r u j k c : ℝ} (ha : 0 < a) (hr : 0 < r) (hk : 0 ≤ k) (hc : 0 ≤ c)
    {t : ℝ} (ht : 0 ≤ t) :
    payoff a r (fun _ => u) (fun _ => j) (fun _ => k) (fun _ => c) t =
      (u * c - a / 2 * c ^ 2 + j) / (r + c + k) := by
  have hK : r + c + k ≠ 0 := by positivity
  refine (verificationEq payoff_integrable a r (fun _ => u) (fun _ => j) (fun _ => k)
    (fun _ => (u * c - a / 2 * c ^ 2 + j) / (r + c + k)) (fun _ => 0) (fun _ => c) ha hr
    (RevNec.boundedPath_const u) (RevNec.boundedPath_const j) (admissible_const hk)
    (admissible_const hc) continuousOn_const ⟨_, fun _ _ => le_refl _⟩
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun _ _ => ?_) t ht).symm
  simp only [obj]
  field_simp
  ring

/-- `pay11` of a constant effort. -/
theorem pay11_const {a v r eR e : ℝ} (ha : 0 < a) (hr : 0 < r) (heR : 0 ≤ eR) (he : 0 ≤ e)
    {t : ℝ} (ht : 0 ≤ t) :
    pay11 a v r eR (fun _ => e) t = (v * e - a / 2 * e ^ 2) / (r + e + eR) := by
  rw [pay11, payoff_const ha hr heR he ht, add_zero]

/-! ## Section 3's CTMC payoff is D‑PAY (the interface's P11 statement) -/

/-- **`CompleteInfoPayoffStatement` (P11 of the interface).** The first‑step payoff of Section 3
in state `(1,1)` (`CompleteInfo.W11`) is D‑PAY with constant paths. -/
theorem completeInfoPayoff : CompleteInfoPayoffStatement := by
  intro r σ τ hr hσ hτ
  rw [payoff_const one_pos hr (hτ 1 1) (hσ 1 1) le_rfl]
  simp only [CompleteInfo.W11]
  ring

/-- **All four states** (`a = v = 1`, Section `sec:bench`): each first‑step payoff
`CompleteInfo.W10`, `W01`, `W00` is D‑PAY with constant paths, the up‑value and the flow value of
the rival's breakthrough being the next state's first‑step payoff. -/
theorem completeInfoPayoff_all {r : ℝ} {σ τ : CompleteInfo.Strategy} (hr : 0 < r)
    (hσ : ∀ k l, 0 ≤ σ k l) (hτ : ∀ k l, 0 ≤ τ k l) :
    CompleteInfo.W11 r σ τ =
        payoff 1 r (fun _ => 1) (fun _ => 0) (fun _ => τ 1 1) (fun _ => σ 1 1) 0 ∧
      CompleteInfo.W10 r σ τ = payoff 1 r (fun _ => 1) (fun _ => τ 0 1 * CompleteInfo.W11 r σ τ)
        (fun _ => τ 0 1) (fun _ => σ 1 0) 0 ∧
      CompleteInfo.W01 r σ τ = payoff 1 r (fun _ => CompleteInfo.W11 r σ τ) (fun _ => 0)
        (fun _ => τ 1 0) (fun _ => σ 0 1) 0 ∧
      CompleteInfo.W00 r σ τ = payoff 1 r (fun _ => CompleteInfo.W10 r σ τ)
        (fun _ => τ 0 0 * CompleteInfo.W01 r σ τ) (fun _ => τ 0 0) (fun _ => σ 0 0) 0 := by
  refine ⟨completeInfoPayoff r σ τ hr hσ hτ, ?_, ?_, ?_⟩
  · rw [payoff_const one_pos hr (hτ 0 1) (hσ 1 0) le_rfl]
    simp only [CompleteInfo.W10]
    ring
  · rw [payoff_const one_pos hr (hτ 1 0) (hσ 0 1) le_rfl]
    simp only [CompleteInfo.W01]
    ring
  · rw [payoff_const one_pos hr (hτ 0 0) (hσ 0 0) le_rfl]
    simp only [CompleteInfo.W00]
    ring

/-! ## Algebra of the `(1,1)` equilibrium -/

/-- **First‑order condition from optimality among constant deviations.** If the constant `eA` is
optimal against `eB` with value `w` (`(r + eA + eB) w = v eA − a eA²/2`) and no constant effort
`e ≥ 0` beats `w`, then `eA > 0`, `a eA = v − w` and `a eA²/2 = (r + eB) w`. -/
theorem foc11 {a v r eA eB w : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hA : 0 ≤ eA)
    (hB : 0 ≤ eB) (hw : (r + eA + eB) * w = v * eA - a / 2 * eA ^ 2)
    (hle : ∀ e, 0 ≤ e → v * e - a / 2 * e ^ 2 ≤ (r + e + eB) * w) :
    0 < eA ∧ a * eA = v - w ∧ a / 2 * eA ^ 2 = (r + eB) * w := by
  have hw0 : 0 ≤ w := by
    have h0 := hle 0 le_rfl
    have hrb : 0 < r + 0 + eB := by linarith
    nlinarith
  have hApos : 0 < eA := by
    rcases hA.lt_or_eq with h | h
    · exact h
    · exfalso
      subst h
      have hw' : w = 0 := by
        have hrb : 0 < r + 0 + eB := by linarith
        have : (r + 0 + eB) * w = 0 := by rw [hw]; ring
        rcases mul_eq_zero.1 this with h1 | h1
        · linarith
        · exact h1
      have h1 := hle (v / a) (by positivity)
      rw [hw', mul_zero] at h1
      have : v * (v / a) - a / 2 * (v / a) ^ 2 = v ^ 2 / (2 * a) := by field_simp; ring
      rw [this] at h1
      have : 0 < v ^ 2 / (2 * a) := by positivity
      linarith
  have hwv : w ≤ v := by
    by_contra hcon
    rw [not_le] at hcon
    have : (v - w) * eA < 0 := mul_neg_of_neg_of_pos (by linarith) hApos
    nlinarith [sq_nonneg eA, mul_nonneg (by linarith : (0 : ℝ) ≤ r + eB) hw0]
  have hfoc : a * eA = v - w := by
    have h1 := hle ((v - w) / a) (div_nonneg (by linarith) ha.le)
    have hsq : a / 2 * (eA - (v - w) / a) ^ 2 ≤ 0 := by
      have e1 : a / 2 * (eA - (v - w) / a) ^ 2 =
          (v * ((v - w) / a) - a / 2 * ((v - w) / a) ^ 2 - (r + (v - w) / a + eB) * w) -
            (v * eA - a / 2 * eA ^ 2 - (r + eA + eB) * w) := by
        field_simp; ring
      rw [e1, hw]; linarith
    have hsq0 : (eA - (v - w) / a) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (eA - (v - w) / a)]) (sq_nonneg _)
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq0
    field_simp at this
    linarith
  refine ⟨hApos, hfoc, ?_⟩
  have hv' : v = a * eA + w := by linarith
  rw [hv'] at hw
  linear_combination -hw

/-- The two firms' `(1,1)` conditions force equal efforts:
`(eA − eB)(a (eA + eB)/2 + a r + v) = 0`. -/
theorem eq_of_foc11 {a v r eA eB : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hA : 0 ≤ eA)
    (hB : 0 ≤ eB) (h1 : a / 2 * eA ^ 2 = (r + eB) * (v - a * eA))
    (h2 : a / 2 * eB ^ 2 = (r + eA) * (v - a * eB)) : eA = eB := by
  have hk : (eA - eB) * (a / 2 * (eA + eB) + a * r + v) = 0 := by linear_combination h1 - h2
  have hpos : 0 < a / 2 * (eA + eB) + a * r + v := by positivity
  rcases mul_eq_zero.1 hk with h | h
  · linarith
  · linarith

/-- The quadratic of the `(1,1)` effort: `CompleteInfo11 a v r e (v − a e)` iff `e > 0` and
`(3a/2) e² + (a r − v) e − r v = 0`. -/
theorem completeInfo11_iff {a v r e : ℝ} :
    CompleteInfo11 a v r e (v - a * e) ↔
      0 < e ∧ 3 * a / 2 * e ^ 2 + (a * r - v) * e + -(r * v) = 0 := by
  constructor
  · rintro ⟨hpos, -, hstat⟩
    exact ⟨hpos, by linear_combination -hstat⟩
  · rintro ⟨hpos, hq⟩
    exact ⟨hpos, by ring, by linear_combination -hq⟩

end V11

open V11

/-! ## Payoff‑level equilibrium ⇔ the `(1,1)` equations of Proposition 1 `prop:pub` -/

/-- **The `(1,1)` subgame at the payoff level ⇔ the `(1,1)` equations of `eq:pubvyzi`.** For
`a, v, r > 0`, `(eA, eB)` is a Markov equilibrium of the `(1,1)` subgame (D‑PAY, D‑DEV) iff the
efforts are equal and `e = eA` solves `e > 0`, `a e = v − v^{11}`, `(r + e) v^{11} = a e²/2` with
`v^{11} = v − a e` (Proposition 1 `prop:pub`, state `(1,1)`; equation (1) `eq:effort`). Necessity
uses only constant deviations; sufficiency is the verification theorem P2.1. -/
theorem isMPE11_iff {a v r eA eB : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    IsMPE11 a v r eA eB ↔ eA = eB ∧ CompleteInfo11 a v r eA (v - a * eA) := by
  constructor
  · intro H
    -- the value of each firm and optimality among constant deviations at date `0`
    have key : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y →
        (∀ e, AdmissiblePath e → pay11 a v r y e 0 ≤ pay11 a v r y (fun _ => x) 0) →
          0 < x ∧ a * x = v - (v * x - a / 2 * x ^ 2) / (r + x + y) ∧
            a / 2 * x ^ 2 = (r + y) * ((v * x - a / 2 * x ^ 2) / (r + x + y)) := by
      intro x y hx hy hopt
      have hD : 0 < r + x + y := by positivity
      refine foc11 ha hv hr hx hy (by field_simp) (fun e he => ?_)
      have h1 := hopt (fun _ => e) (admissible_const he)
      rw [pay11_const ha hr hy he le_rfl, pay11_const ha hr hy hx le_rfl] at h1
      have hDe : 0 < r + e + y := by positivity
      rw [div_le_iff₀ hDe] at h1
      calc v * e - a / 2 * e ^ 2 ≤ (v * x - a / 2 * x ^ 2) / (r + x + y) * (r + e + y) := h1
        _ = (r + e + y) * ((v * x - a / 2 * x ^ 2) / (r + x + y)) := by ring
    obtain ⟨hA, hfA, hsA⟩ := key H.nonnegA H.nonnegB (H.optA 0 le_rfl)
    obtain ⟨hB, hfB, hsB⟩ := key H.nonnegB H.nonnegA (H.optB 0 le_rfl)
    have eA_eq : (v * eA - a / 2 * eA ^ 2) / (r + eA + eB) = v - a * eA := by linarith
    have eB_eq : (v * eB - a / 2 * eB ^ 2) / (r + eB + eA) = v - a * eB := by linarith
    rw [eA_eq] at hsA
    rw [eB_eq] at hsB
    have hAB := eq_of_foc11 ha hv hr hA.le hB.le hsA hsB
    refine ⟨hAB, hA, by ring, ?_⟩
    rw [← hAB] at hsA
    linear_combination -hsA
  · rintro ⟨rfl, hpos, -, hstat⟩
    have hD : 0 < r + eA + eA := by positivity
    have hval : ∀ t, 0 ≤ t → pay11 a v r eA (fun _ => eA) t = v - a * eA := fun t ht => by
      rw [pay11_const ha hr hpos.le hpos.le ht, div_eq_iff hD.ne']
      linear_combination (-1 : ℝ) * hstat
    have hopt : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
        pay11 a v r eA e t ≤ pay11 a v r eA (fun _ => eA) t := fun t ht e he => by
      rw [hval t ht]
      refine RevNec.payoff_le_const payoff_integrable ha hr (RevNec.boundedPath_const v)
        (RevNec.boundedPath_const 0) (admissible_const hpos.le) (fun s _ x _ => ?_) e he ht
      simp only [obj]
      nlinarith [sq_nonneg (x - eA)]
    exact ⟨hpos.le, hpos.le, hopt, hopt⟩

/-- Every Markov equilibrium of the `(1,1)` subgame is symmetric (Section `sec:bench`, the
paper's footnote "the game admits only a symmetric equilibrium", for state `(1,1)`). -/
theorem IsMPE11.eq {a v r eA eB : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (H : IsMPE11 a v r eA eB) : eA = eB :=
  ((isMPE11_iff ha hv hr).1 H).1

/-- **Proposition 1 (`prop:pub`) in state `(1,1)` at the payoff level, for all `a, v, r > 0`:** the
`(1,1)` subgame has a unique Markov equilibrium (it is symmetric by `IsMPE11.eq`). -/
theorem existsUnique_isMPE11 {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    ∃! e : ℝ, IsMPE11 a v r e e := by
  have hA : 0 < 3 * a / 2 := by positivity
  have hC : -(r * v) < 0 := by have := mul_pos hr hv; linarith
  obtain ⟨hpos, hq⟩ := CompleteInfo.posRoot_spec (b := a * r - v) hA hC
  refine ⟨CompleteInfo.posRoot (3 * a / 2) (a * r - v) (-(r * v)),
    (isMPE11_iff ha hv hr).2 ⟨rfl, completeInfo11_iff.2 ⟨hpos, hq⟩⟩, fun e he => ?_⟩
  obtain ⟨-, he'⟩ := (isMPE11_iff ha hv hr).1 he
  obtain ⟨hepos, heq⟩ := completeInfo11_iff.1 he'
  exact CompleteInfo.quad_pos_root_unique hA hC hpos hq hepos heq

/-- The D‑PAY value of the `(1,1)` equilibrium: `val11 = v − a e` (`eq:effort`). -/
theorem val11_eq {a v r e : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (H : IsMPE11 a v r e e) :
    val11 a v r e e = v - a * e := by
  obtain ⟨-, hpos, -, hstat⟩ := (isMPE11_iff ha hv hr).1 H
  have hD : 0 < r + e + e := by positivity
  rw [val11, pay11_const ha hr hpos.le hpos.le le_rfl, div_eq_iff hD.ne']
  linear_combination (-1 : ℝ) * hstat

/-- **At `a = v = 1`, `r = ρ`:** the `(1,1)` Markov equilibrium is the effort `1 − v11C ρ` of the
Bellman‑level symmetric MPE of Proposition 1 `prop:pub` (`CompleteInfo.IsSymMPE`, `Main.completeInfo11`). -/
theorem isMPE11_one_iff {ρ e : ℝ} (hρ : 0 < ρ) : IsMPE11 1 1 ρ e e ↔ e = 1 - v11C ρ := by
  have h0 : IsMPE11 1 1 ρ (1 - v11C ρ) (1 - v11C ρ) := by
    refine (isMPE11_iff one_pos one_pos hρ).2 ⟨rfl, ?_⟩
    have := Main.completeInfo11 hρ
    rwa [show (1 : ℝ) - 1 * (1 - v11C ρ) = v11C ρ by ring]
  obtain ⟨e0, -, hu⟩ := existsUnique_isMPE11 (a := 1) (v := 1) one_pos one_pos hρ
  constructor
  · intro h; rw [hu e h, hu _ h0]
  · rintro rfl; exact h0

/-- **The `(1,1)` value at the payoff level is `v11C ρ`** (`a = v = 1`): the D‑PAY value of the
`(1,1)` Markov equilibrium equals the value `(pubProfile ρ).V 1 1` of Proposition 1 `prop:pub`. -/
theorem val11_one {ρ e : ℝ} (hρ : 0 < ρ) (H : IsMPE11 1 1 ρ e e) : val11 1 1 ρ e e = v11C ρ := by
  rw [val11_eq one_pos one_pos hρ H, (isMPE11_one_iff hρ).1 H]
  ring

/-- `IsFullGameMPBE` at `a = v = 1` is `IsRevGameMPBE` with `v11 = v11C ρ` and
`e11 = 1 − v11C ρ`. -/
theorem isFullGameMPBE_one_iff {ρ e11 : ℝ} (hρ : 0 < ρ) {τ : PostRevStrategy}
    {post : ℝ → PostPath} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ} :
    IsFullGameMPBE 1 1 ρ e11 τ post σ p v0 v1 ↔
      e11 = 1 - v11C ρ ∧ IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 := by
  constructor
  · rintro ⟨h11, hG⟩
    rw [val11_one hρ h11] at hG
    exact ⟨(isMPE11_one_iff hρ).1 h11, hG⟩
  · rintro ⟨rfl, hG⟩
    have h11 := (isMPE11_one_iff hρ).2 rfl
    exact ⟨h11, by rw [val11_one hρ h11]; exact hG⟩

/-- **P11 headline (assembly with the `(1,1)` subgame).** Proposition 8 `nprop:alleq` for the game with `v11` plugged
in (`GameProp12Statement`) gives Proposition 8 `nprop:alleq` for the whole game with the `(1,1)` subgame derived at the
payoff level (`GameProp12FullStatement`): by `isFullGameMPBE_one_iff`, the full‑game equilibria are
exactly the `IsRevGameMPBE` at `v11C ρ` together with the unique `(1,1)` effort `1 − v11C ρ`.
Premises: `GameProp12Statement` (proved from the certificates: `gameProp12_poly`). -/
theorem gameProp12Full (h : GameProp12Statement) : GameProp12FullStatement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun ρ hρ => ?_⟩
  obtain ⟨hex, huniq, hcls⟩ := hmain ρ hρ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨τ, post, σ, p, v0, v1, hG⟩ := hex
    exact ⟨1 - v11C ρ, τ, post, σ, p, v0, v1, (isFullGameMPBE_one_iff hρ).2 ⟨rfl, hG⟩⟩
  · intro e11 e11' τ τ' post post' σ σ' p v0 v1 p' v0' v1' hG hG'
    obtain ⟨he, hG⟩ := (isFullGameMPBE_one_iff hρ).1 hG
    obtain ⟨he', hG'⟩ := (isFullGameMPBE_one_iff hρ).1 hG'
    exact ⟨he.trans he'.symm, huniq τ τ' post post' σ σ' p v0 v1 p' v0' v1' hG hG'⟩
  · intro e11 τ post σ p v0 v1 hG
    exact hcls τ post σ p v0 v1 ((isFullGameMPBE_one_iff hρ).1 hG).2

end

end RevealingRR.Model
