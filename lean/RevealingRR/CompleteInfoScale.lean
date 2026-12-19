import RevealingRR.CompleteInfoOnlySymmetric

/-!
# The complete-information game at general parameters (Section `sec:bench`, `prop:pub`, `lem:norm`)

`CompleteInfo.lean` and `CompleteInfoOnlySymmetric.lean` define the complete-information race at
`a = v = 1` only (`BellmanAt`, `IsSymMPE`, `IsMPE`, `payoff`, `IsSymMarkovEq`, `IsMarkovEq`). Here:

* **General-parameter definitions**, the obvious ones (prize `v` as the boundary value `v^{2,l}`,
  cost `a e²/2`), each equal by `rfl` to the existing one at `a = v = 1` (`isSymMPEG_one`,
  `isMPEG_one`, `payoffG_one`, `isMarkovEqG_one`, `isSymMarkovEqG_one`):
  `vUpG`, `BellmanAtG`, `IsSymMPEG`, `IsMPEG` (HJB level, equation `eq:bench:maxe` with general
  `a, v`) and `W11G`…`W00G`, `payoffG`, `IsSymMarkovEqG`, `IsMarkovEqG` (strategy level, first-step
  formula with general `a, v`).
* **Lemma A.3 (`lem:norm`) for this game**: a profile is an equilibrium at `(a, v, r)` iff the
  profile with efforts `× a / v` and values `/ v` is one at `(1, 1, a r / v)` (`isSymMPEG_iff`,
  `isMPEG_iff`, `isMarkovEqG_iff`, `isSymMarkovEqG_iff`). The game is stationary, so the time
  change acts on rates only.
* **Proposition 1 (`prop:pub`) and the footnote "only a symmetric equilibrium" for all
  `a, v, r > 0`**: `prop_pub_general`, `only_symmetric_mpe_general`,
  `only_symmetric_markov_general`.
-/

namespace RevealingRR.CompleteInfo

noncomputable section

/-! ## General-parameter definitions -/

/-- `v^{k+1,l}` with the boundary value `v^{2,l} = v` (the prize). At `v = 1` this is `vUp`. -/
def vUpG (v : ℝ) (V : Vals) (k l : Fin 2) : ℝ := if k = 0 then V 1 l else v

/-- The Bellman equation `eq:bench:maxe` in one state at cost parameter `a`:
`e₀ ≥ 0` attains `max_{e ≥ 0} {U e − a e²/2 + D eR − (e + eR + r) W}` and that maximum is `0`.
At `a = 1` this is `BellmanAt`. -/
def BellmanAtG (a r U D W eR e₀ : ℝ) : Prop :=
  0 ≤ e₀ ∧ U * e₀ - a / 2 * e₀ ^ 2 + D * eR - (e₀ + eR + r) * W = 0 ∧
    ∀ e, 0 ≤ e → U * e - a / 2 * e ^ 2 + D * eR - (e + eR + r) * W ≤ 0

/-- **Symmetric MPE (HJB level) at `(a, v, r)`**: `IsSymMPE` with prize `v` and cost `a`. -/
def IsSymMPEG (a v r : ℝ) (p : Profile) : Prop :=
  ∀ k l : Fin 2, BellmanAtG a r (vUpG v p.V k l) (vDown p.V k l) (p.V k l) (p.e l k) (p.e k l)

/-- **MPE of two firms, possibly asymmetric (HJB level) at `(a, v, r)`**: `IsMPE` with prize `v`
and cost `a`. -/
def IsMPEG (a v r : ℝ) (pA pB : Profile) : Prop :=
  ∀ k l : Fin 2,
    BellmanAtG a r (vUpG v pA.V k l) (vDown pA.V k l) (pA.V k l) (pB.e l k) (pA.e k l) ∧
      BellmanAtG a r (vUpG v pB.V k l) (vDown pB.V k l) (pB.V k l) (pA.e l k) (pB.e k l)

theorem isSymMPEG_one {r : ℝ} {p : Profile} : IsSymMPEG 1 1 r p ↔ IsSymMPE r p := Iff.rfl

theorem isMPEG_one {r : ℝ} {pA pB : Profile} : IsMPEG 1 1 r pA pB ↔ IsMPE r pA pB := Iff.rfl

/-! ## The change of units -/

/-- Normalized profile: efforts `× a / v`, values `/ v`. -/
def normP (a v : ℝ) (p : Profile) : Profile := ⟨fun k l => a / v * p.e k l, fun k l => p.V k l / v⟩

/-- Inverse of `normP`: efforts `× v / a`, values `× v`. -/
def unnormP (a v : ℝ) (p : Profile) : Profile :=
  ⟨fun k l => v / a * p.e k l, fun k l => v * p.V k l⟩

theorem normP_unnormP {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (p : Profile) :
    normP a v (unnormP a v p) = p := by
  ext k l <;> simp only [normP, unnormP] <;> field_simp

theorem unnormP_normP {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (p : Profile) :
    unnormP a v (normP a v p) = p := by
  ext k l <;> simp only [normP, unnormP] <;> field_simp

theorem normP_injective {a v : ℝ} (ha : 0 < a) (hv : 0 < v) {p q : Profile}
    (h : normP a v p = normP a v q) : p = q := by
  rw [← unnormP_normP ha hv p, h, unnormP_normP ha hv q]

/-- The Bellman objective in normalized units is `a / v²` times the objective at `(a, v)`. -/
theorem obj_scale {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (r U D W eR e : ℝ) :
    U / v * (a / v * e) - 1 / 2 * (a / v * e) ^ 2 + D / v * (a / v * eR) -
        (a / v * e + a / v * eR + a * r / v) * (W / v) =
      a / v ^ 2 * (U * e - a / 2 * e ^ 2 + D * eR - (e + eR + r) * W) := by
  field_simp

/-- **Lemma A.3 (`lem:norm`) for one Bellman equation.** -/
theorem bellmanAtG_iff {a v r U D W eR e₀ : ℝ} (ha : 0 < a) (hv : 0 < v) :
    BellmanAtG a r U D W eR e₀ ↔
      BellmanAt (a * r / v) (U / v) (D / v) (W / v) (a / v * eR) (a / v * e₀) := by
  have hk : 0 < a / v ^ 2 := by positivity
  have hc : 0 < a / v := div_pos ha hv
  unfold BellmanAtG BellmanAt
  rw [obj_scale ha hv]
  constructor
  · rintro ⟨h0, h1, h2⟩
    refine ⟨mul_nonneg hc.le h0, by rw [h1, mul_zero], fun e he => ?_⟩
    have hee : e = a / v * (v / a * e) := by field_simp
    rw [hee, obj_scale ha hv]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le (h2 _ (by positivity))
  · rintro ⟨h0, h1, h2⟩
    refine ⟨nonneg_of_mul_nonneg_right (by linarith) hc, ?_, fun e he => ?_⟩
    · rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h hk.ne'
      · exact h
    · have := h2 (a / v * e) (mul_nonneg hc.le he)
      rw [obj_scale ha hv] at this
      exact nonpos_of_mul_nonpos_right this hk

theorem vUp_normP {a v : ℝ} (hv : 0 < v) (p : Profile) (k l : Fin 2) :
    vUp (normP a v p).V k l = vUpG v p.V k l / v := by
  fin_cases k <;> simp [vUp, vUpG, normP, hv.ne']

theorem vDown_normP {a v : ℝ} (p : Profile) (k l : Fin 2) :
    vDown (normP a v p).V k l = vDown p.V k l / v := by
  fin_cases l <;> simp [vDown, normP]

/-- **Lemma A.3 (`lem:norm`) for the complete-information game, symmetric MPE (HJB level).** For
`a, v > 0`, a profile is a symmetric MPE at `(a, v, r)` iff the profile with efforts `× a / v` and
values `/ v` is one at `(1, 1, a r / v)`. -/
theorem isSymMPEG_iff {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (p : Profile) :
    IsSymMPEG a v r p ↔ IsSymMPE (a * r / v) (normP a v p) := by
  unfold IsSymMPEG IsSymMPE
  refine forall_congr' fun k => forall_congr' fun l => ?_
  rw [bellmanAtG_iff ha hv, vUp_normP hv, vDown_normP]
  rfl

/-- **Lemma A.3 (`lem:norm`) for the complete-information game, MPE of two firms (HJB level).** -/
theorem isMPEG_iff {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (pA pB : Profile) :
    IsMPEG a v r pA pB ↔ IsMPE (a * r / v) (normP a v pA) (normP a v pB) := by
  unfold IsMPEG IsMPE
  refine forall_congr' fun k => forall_congr' fun l => ?_
  rw [bellmanAtG_iff ha hv, bellmanAtG_iff ha hv, vUp_normP hv, vDown_normP, vUp_normP hv,
    vDown_normP]
  rfl

/-! ## Proposition 1 `prop:pub` for all `a, v, r > 0` -/

/-- **Proposition `prop:pub` for all `a, v, r > 0`.** The complete-information patent race with
prize `v`, effort cost `a e²/2` and discount rate `r` has a unique symmetric MPE (HJB level,
`IsSymMPEG`), and in it (i) `e^C_{01} < e^C_{00}` and (ii) `e^C_{10} < e^C_{11}`. -/
theorem prop_pub_general {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    (∃! p : Profile, IsSymMPEG a v r p) ∧
      ∀ p : Profile, IsSymMPEG a v r p → p.e 0 1 < p.e 0 0 ∧ p.e 1 0 < p.e 1 1 := by
  have hρ : 0 < a * r / v := by positivity
  have hc : 0 < a / v := div_pos ha hv
  obtain ⟨⟨q, hq, hu⟩, hord⟩ := prop_pub hρ
  refine ⟨⟨unnormP a v q, ?_, fun p hp => ?_⟩, fun p hp => ?_⟩
  · change IsSymMPEG a v r (unnormP a v q)
    rw [isSymMPEG_iff ha hv, normP_unnormP ha hv]; exact hq
  · change IsSymMPEG a v r p at hp
    rw [isSymMPEG_iff ha hv] at hp
    rw [← hu _ hp, unnormP_normP ha hv]
  · rw [isSymMPEG_iff ha hv] at hp
    obtain ⟨h1, h2⟩ := hord _ hp
    exact ⟨lt_of_mul_lt_mul_left h1 hc.le, lt_of_mul_lt_mul_left h2 hc.le⟩

/-- **Footnote to Section `sec:bench` ("only a symmetric equilibrium") with Proposition `prop:pub`,
for all `a, v, r > 0`.** The complete-information race has exactly one MPE `(pA, pB)` in the HJB
sense (`IsMPEG`, each firm's Bellman equation imposed separately, no symmetry assumed), and every
MPE is symmetric, `pA = pB`, the symmetric MPE of Proposition 1 `prop:pub`. -/
theorem only_symmetric_mpe_general {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    (∃! q : Profile × Profile, IsMPEG a v r q.1 q.2) ∧
      ∀ pA pB : Profile, IsMPEG a v r pA pB → pA = pB ∧ IsSymMPEG a v r pA := by
  have hρ : 0 < a * r / v := by positivity
  obtain ⟨⟨q, hq, hu⟩, hall⟩ := only_symmetric_mpe hρ
  have key : ∀ pA pB : Profile, IsMPEG a v r pA pB → pA = pB ∧ IsSymMPEG a v r pA := by
    intro pA pB h
    rw [isMPEG_iff ha hv] at h
    obtain ⟨he, hs⟩ := hall _ _ h
    exact ⟨normP_injective ha hv he, (isSymMPEG_iff ha hv pA).2 hs⟩
  refine ⟨⟨(unnormP a v q.1, unnormP a v q.2), ?_, ?_⟩, key⟩
  · change IsMPEG a v r (unnormP a v q.1) (unnormP a v q.2)
    rw [isMPEG_iff ha hv, normP_unnormP ha hv, normP_unnormP ha hv]; exact hq
  · rintro ⟨pA, pB⟩ h
    have h' : IsMPE (a * r / v) (normP a v pA) (normP a v pB) := (isMPEG_iff ha hv _ _).1 h
    have := hu (normP a v pA, normP a v pB) h'
    rw [← this, unnormP_normP ha hv, unnormP_normP ha hv]

/-! ## Strategy level: stationary Markov strategies at `(a, v, r)` -/

/-- Payoff in state `(1,1)` at `(a, v, r)` (first-step formula; `W11` at `a = v = 1`). -/
def W11G (a v r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 1 1 * v - a / 2 * σ 1 1 ^ 2 + τ 1 1 * 0) / (r + σ 1 1 + τ 1 1)

/-- Payoff in state `(1,0)` at `(a, v, r)`. -/
def W10G (a v r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 1 0 * v - a / 2 * σ 1 0 ^ 2 + τ 0 1 * W11G a v r σ τ) / (r + σ 1 0 + τ 0 1)

/-- Payoff in state `(0,1)` at `(a, v, r)`. -/
def W01G (a v r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 0 1 * W11G a v r σ τ - a / 2 * σ 0 1 ^ 2 + τ 1 0 * 0) / (r + σ 0 1 + τ 1 0)

/-- Payoff in state `(0,0)` at `(a, v, r)`. -/
def W00G (a v r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 0 0 * W10G a v r σ τ - a / 2 * σ 0 0 ^ 2 + τ 0 0 * W01G a v r σ τ) / (r + σ 0 0 + τ 0 0)

/-- **Payoff of a stationary Markov profile at `(a, v, r)`** (modelling input, as `payoff`): the
first-step formula with prize `v` and cost `a e²/2`. At `a = v = 1` this is `payoff`. -/
def payoffG (a v r : ℝ) (σ τ : Strategy) : Vals :=
  ![![W00G a v r σ τ, W01G a v r σ τ], ![W10G a v r σ τ, W11G a v r σ τ]]

/-- `IsSymMarkovEq` at `(a, v, r)`. -/
def IsSymMarkovEqG (a v r : ℝ) (σ : Strategy) : Prop :=
  (∀ k l, 0 ≤ σ k l) ∧
    ∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoffG a v r σ' σ k l ≤ payoffG a v r σ σ k l

/-- `IsMarkovEq` (two firms, no symmetry assumed) at `(a, v, r)`. -/
def IsMarkovEqG (a v r : ℝ) (σA σB : Strategy) : Prop :=
  (∀ k l, 0 ≤ σA k l) ∧ (∀ k l, 0 ≤ σB k l) ∧
    (∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l,
      payoffG a v r σ' σB k l ≤ payoffG a v r σA σB k l) ∧
    ∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l,
      payoffG a v r σ' σA k l ≤ payoffG a v r σB σA k l

theorem payoffG_one {r : ℝ} {σ τ : Strategy} : payoffG 1 1 r σ τ = payoff r σ τ := rfl

theorem isSymMarkovEqG_one {r : ℝ} {σ : Strategy} :
    IsSymMarkovEqG 1 1 r σ ↔ IsSymMarkovEq r σ := Iff.rfl

theorem isMarkovEqG_one {r : ℝ} {σA σB : Strategy} :
    IsMarkovEqG 1 1 r σA σB ↔ IsMarkovEq r σA σB := Iff.rfl

/-- A stationary Markov strategy with every effort multiplied by `c`. -/
def sS (c : ℝ) (σ : Strategy) : Strategy := fun k l => c * σ k l

theorem sS_sS {c c' : ℝ} (h : c * c' = 1) (σ : Strategy) : sS c (sS c' σ) = σ := by
  funext k l; simp only [sS, ← mul_assoc, h, one_mul]

theorem sS_nonneg_iff {c : ℝ} (hc : 0 < c) {σ : Strategy} :
    (∀ k l, 0 ≤ sS c σ k l) ↔ ∀ k l, 0 ≤ σ k l :=
  ⟨fun h k l => nonneg_of_mul_nonneg_right (h k l) hc, fun h k l => mul_nonneg hc.le (h k l)⟩

theorem frac_scale {a v Nh Dh N D : ℝ} (ha : 0 < a) (hv : 0 < v) (hN : Nh = a / v ^ 2 * N)
    (hD : Dh = a / v * D) : Nh / Dh = N / D / v := by
  rw [hN, hD, mul_div_mul_comm, show a / v ^ 2 / (a / v) = 1 / v by field_simp]
  ring

/-- **The first-step payoff transforms under the change of units**: at `(1, 1, a r / v)` with
efforts `× a / v` it is the payoff at `(a, v, r)` divided by `v`. -/
theorem payoff_sS {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (σ τ : Strategy) (k l : Fin 2) :
    payoff (a * r / v) (sS (a / v) σ) (sS (a / v) τ) k l = payoffG a v r σ τ k l / v := by
  have h11 : W11 (a * r / v) (sS (a / v) σ) (sS (a / v) τ) = W11G a v r σ τ / v := by
    unfold W11 W11G sS; exact frac_scale ha hv (by (field_simp; ring))
      (by ring)
  have h10 : W10 (a * r / v) (sS (a / v) σ) (sS (a / v) τ) = W10G a v r σ τ / v := by
    unfold W10 W10G; rw [h11]; unfold sS; exact frac_scale ha hv (by field_simp)
      (by ring)
  have h01 : W01 (a * r / v) (sS (a / v) σ) (sS (a / v) τ) = W01G a v r σ τ / v := by
    unfold W01 W01G; rw [h11]; unfold sS; exact frac_scale ha hv (by (field_simp; ring))
      (by ring)
  have h00 : W00 (a * r / v) (sS (a / v) σ) (sS (a / v) τ) = W00G a v r σ τ / v := by
    unfold W00 W00G; rw [h10, h01]; unfold sS; exact frac_scale ha hv (by field_simp)
      (by ring)
  fin_cases k <;> fin_cases l <;> simp [payoff, payoffG, h11, h10, h01, h00]

/-- Deviations at the two scales correspond: no profitable stationary Markov deviation against
`τ` at `(a, v, r)` iff none against `sS (a / v) τ` at `(1, 1, a r / v)`. -/
theorem dev_iff {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (σ τ : Strategy) :
    (∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoffG a v r σ' τ k l ≤ payoffG a v r σ τ k l) ↔
      ∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l,
        payoff (a * r / v) σ' (sS (a / v) τ) k l ≤
          payoff (a * r / v) (sS (a / v) σ) (sS (a / v) τ) k l := by
  have hc : 0 < a / v := div_pos ha hv
  have hc' : 0 < v / a := div_pos hv ha
  have hk : a / v * (v / a) = 1 := by field_simp
  constructor
  · intro h σ' h' k l
    have h0 := h (sS (v / a) σ') ((sS_nonneg_iff hc').2 h') k l
    rw [← sS_sS hk σ', payoff_sS ha hv, payoff_sS ha hv]
    exact div_le_div_of_nonneg_right h0 hv.le
  · intro h σ' h' k l
    have h0 := h (sS (a / v) σ') ((sS_nonneg_iff hc).2 h') k l
    rw [payoff_sS ha hv, payoff_sS ha hv] at h0
    exact (div_le_div_iff_of_pos_right hv).1 h0

/-- **Lemma A.3 (`lem:norm`) for the complete-information game, symmetric stationary Markov
equilibrium.** -/
theorem isSymMarkovEqG_iff {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (σ : Strategy) :
    IsSymMarkovEqG a v r σ ↔ IsSymMarkovEq (a * r / v) (sS (a / v) σ) := by
  unfold IsSymMarkovEqG IsSymMarkovEq
  rw [sS_nonneg_iff (div_pos ha hv), dev_iff ha hv]

/-- **Lemma A.3 (`lem:norm`) for the complete-information game, stationary Markov equilibrium of
two firms.** -/
theorem isMarkovEqG_iff {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (σA σB : Strategy) :
    IsMarkovEqG a v r σA σB ↔ IsMarkovEq (a * r / v) (sS (a / v) σA) (sS (a / v) σB) := by
  unfold IsMarkovEqG IsMarkovEq
  rw [sS_nonneg_iff (div_pos ha hv), sS_nonneg_iff (div_pos ha hv), dev_iff ha hv,
    dev_iff ha hv]

theorem sS_injective {c : ℝ} (hc : 0 < c) {σ τ : Strategy} (h : sS c σ = sS c τ) : σ = τ := by
  have hk : c⁻¹ * c = 1 := inv_mul_cancel₀ hc.ne'
  rw [← sS_sS hk σ, h, sS_sS hk τ]

/-- **Proposition `prop:pub`, stationary-Markov version, for all `a, v, r > 0`.** Exactly one
symmetric equilibrium in stationary Markov strategies (`IsSymMarkovEqG`), and in it
(i) `e^C_{01} < e^C_{00}` and (ii) `e^C_{10} < e^C_{11}`. -/
theorem prop_pub_markov_general {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    (∃! σ : Strategy, IsSymMarkovEqG a v r σ) ∧
      ∀ σ : Strategy, IsSymMarkovEqG a v r σ → σ 0 1 < σ 0 0 ∧ σ 1 0 < σ 1 1 := by
  have hρ : 0 < a * r / v := by positivity
  have hc : 0 < a / v := div_pos ha hv
  have hk : a / v * (v / a) = 1 := by field_simp
  obtain ⟨⟨q, hq, hu⟩, hord⟩ := prop_pub_markov hρ
  refine ⟨⟨sS (v / a) q, ?_, fun σ hσ => ?_⟩, fun σ hσ => ?_⟩
  · change IsSymMarkovEqG a v r (sS (v / a) q)
    rw [isSymMarkovEqG_iff ha hv, sS_sS hk]; exact hq
  · change IsSymMarkovEqG a v r σ at hσ
    rw [isSymMarkovEqG_iff ha hv] at hσ
    rw [← hu _ hσ, sS_sS (by field_simp) σ]
  · rw [isSymMarkovEqG_iff ha hv] at hσ
    obtain ⟨h1, h2⟩ := hord _ hσ
    exact ⟨lt_of_mul_lt_mul_left h1 hc.le, lt_of_mul_lt_mul_left h2 hc.le⟩

/-- **Footnote to Section `sec:bench` ("only a symmetric equilibrium"), stationary-Markov
version, for all `a, v, r > 0`.** Exactly one equilibrium `(σA, σB)` in stationary Markov
strategies (`IsMarkovEqG`, no symmetry assumed), and every such equilibrium is symmetric,
`σA = σB`, the symmetric equilibrium of Proposition 1 `prop:pub`. -/
theorem only_symmetric_markov_general {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    (∃! q : Strategy × Strategy, IsMarkovEqG a v r q.1 q.2) ∧
      ∀ σA σB : Strategy, IsMarkovEqG a v r σA σB → σA = σB ∧ IsSymMarkovEqG a v r σA := by
  have hρ : 0 < a * r / v := by positivity
  have hc : 0 < a / v := div_pos ha hv
  have hk : a / v * (v / a) = 1 := by field_simp
  obtain ⟨⟨q, hq, hu⟩, hall⟩ := only_symmetric_markov hρ
  have key : ∀ σA σB : Strategy, IsMarkovEqG a v r σA σB → σA = σB ∧ IsSymMarkovEqG a v r σA := by
    intro σA σB h
    rw [isMarkovEqG_iff ha hv] at h
    obtain ⟨he, hs⟩ := hall _ _ h
    exact ⟨sS_injective hc he, (isSymMarkovEqG_iff ha hv σA).2 hs⟩
  refine ⟨⟨(sS (v / a) q.1, sS (v / a) q.2), ?_, ?_⟩, key⟩
  · change IsMarkovEqG a v r (sS (v / a) q.1) (sS (v / a) q.2)
    rw [isMarkovEqG_iff ha hv, sS_sS hk, sS_sS hk]; exact hq
  · rintro ⟨σA, σB⟩ h
    have h' := (isMarkovEqG_iff ha hv _ _).1 h
    have := hu (sS (a / v) σA, sS (a / v) σB) h'
    rw [← this]
    have hk' : v / a * (a / v) = 1 := by field_simp
    simp only [sS_sS hk']

end

end RevealingRR.CompleteInfo
