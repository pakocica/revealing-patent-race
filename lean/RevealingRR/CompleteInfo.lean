import Mathlib

/-!
# Complete-information benchmark (Section 3 `sec:bench`, Appendices B `apdx:bench`, SB `SA:E`)

Proposition `prop:pub`: with observable progress there is a unique symmetric Markov perfect
equilibrium (MPE), and its efforts satisfy `e^C_{01} < e^C_{00}` and `e^C_{10} < e^C_{11}`.
The supporting results are Lemma SB.1 `lem:pubineq` and Lemma B.1 `lem:pub` (existence and
uniqueness), with bounds on the efforts.

## What is modelled, and what is taken as given

We use the normalization `v = 1`, `a = 1` of footnote `foot:normalization`; `r > 0` is the discount
rate.

A *symmetric stationary Markov profile* (`Profile`) assigns to each state `(k, l) ∈ {0,1}²`
(own state `k`, rival state `l`) an effort `e k l ≥ 0` and a continuation value `V k l`;
boundary values are `v^{2,l} = 1` and `v^{k,2} = 0` (`vUp`, `vDown`).

Two equilibrium notions are formalized, and shown equivalent:

1. `IsSymMPE r p` (HJB level): in every state the Bellman / HJB equation `eq:bench:maxe`

     `0 = max_{e ≥ 0} { v^{k+1,l} e − e²/2 + v^{k,l+1} e^{l,k} − (e + e^{l,k} + r) v^{k,l} }`

   holds and the maximum is attained at `e = e^{k,l}`.
2. `IsSymMarkovEq r σ` (strategy level): `σ ≥ 0` and no stationary Markov deviation `σ' ≥ 0`
   raises the deviator's payoff in any state, where the payoff of a stationary Markov profile is
   given by the first-step formula `payoff` (expected discounted payoff of the continuous-time
   Markov chain on `{0,1,2}²`). `isSymMarkovEq_iff` proves 2 ⇔ 1 (one-shot deviation
   principle on the acyclic state graph).

**Taken as given (not formalized):** (a) that `payoff` is the expected value of the payoff `Π^j`
of Section `sec:model` under a stationary Markov profile (standard first-step analysis of a
CTMC with discounting); (b) that against a stationary Markov rival it suffices to consider
stationary Markov deviations (standard MDP fact). The paper's own route, `eq:max` with
`Δt → 0`, is likewise not formalized. Everything downstream is:

* `isSymMarkovEq_iff`, `IsSymMPE.V_eq_payoff`: strategy level ⇔ HJB level;
* `isSymMPE_iff`: `eq:bench:maxe` ⇔ first-order condition `eq:effort` with *strictly positive*
  efforts (positivity is proved, not assumed) and the value system `eq:pubvyzi`;
* `pubSystem_iff`: `eq:pubvyzi` ⇔ the effort equations `ζ^{kl}(e^{kl}) = 0` of the proof of
  Lemma B.1 `lem:epubest` (Supplementary Appendix SB);
* `lem_pubineq` (Lemma SB.1 `lem:pubineq`), `lem_pubunique` (Lemma B.1 `lem:pub`: existence
  *and* uniqueness), the effort bounds `lem_epubest`, `lem_epubest_iv`, `lem_epubest_iv_small_r`,
  and `prop_pub` (Proposition 1 `prop:pub`, HJB level) / `prop_pub_markov` (Proposition 1,
  strategy level).

We prove `e^C_{01} < e^C_{00}` directly for all `r > 0` (`EffortSystem.e01_lt_e00`), so
Proposition 1 does not depend on the effort bounds. The uniqueness proof is an explicit chord
argument (`block_unique_aux`).
-/

namespace RevealingRR.CompleteInfo

/-! ### Quadratics with a positive leading coefficient and a negative constant term -/

/-- The larger root `(-b + √(b² - 4ac)) / (2a)` of `a z² + b z + c`. -/
noncomputable def posRoot (a b c : ℝ) : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)

theorem posRoot_spec {a b c : ℝ} (ha : 0 < a) (hc : c < 0) :
    0 < posRoot a b c ∧ a * posRoot a b c ^ 2 + b * posRoot a b c + c = 0 := by
  have hD : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith [sq_nonneg b, mul_pos ha (neg_pos.2 hc)]
  set s := Real.sqrt (b ^ 2 - 4 * a * c) with hs_def
  have hs : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hD
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsb : b < s := by nlinarith [mul_pos ha (neg_pos.2 hc)]
  refine ⟨div_pos (by linarith) (by linarith), ?_⟩
  unfold posRoot
  rw [← hs_def]
  field_simp
  linear_combination hs

/-- Factorization through a root: `a z² + b z + c = (z − e)(a z + a e + b)`. -/
theorem quad_factor {a b c e z : ℝ} (hq : a * e ^ 2 + b * e + c = 0) :
    a * z ^ 2 + b * z + c = (z - e) * (a * z + a * e + b) := by
  linear_combination hq

theorem quad_slope_pos {a b c e : ℝ} (hc : c < 0) (he : 0 < e) (hq : a * e ^ 2 + b * e + c = 0) :
    0 < a * e + b := by
  have : e * (a * e + b) = -c := by linear_combination hq
  exact pos_of_mul_pos_right (by rw [this]; linarith) he.le

/-- For `z ≥ 0`, the quadratic is negative exactly to the left of its positive root `e`. -/
theorem quad_neg_iff {a b c e z : ℝ} (ha : 0 < a) (hc : c < 0) (he : 0 < e)
    (hq : a * e ^ 2 + b * e + c = 0) (hz : 0 ≤ z) :
    a * z ^ 2 + b * z + c < 0 ↔ z < e := by
  have hk : 0 < a * z + a * e + b := by nlinarith [quad_slope_pos hc he hq, mul_nonneg ha.le hz]
  rw [quad_factor hq]
  constructor
  · intro h; by_contra h'; nlinarith
  · intro h; nlinarith

/-- For `z ≥ 0`, the quadratic is positive exactly to the right of its positive root `e`. -/
theorem quad_pos_iff {a b c e z : ℝ} (ha : 0 < a) (hc : c < 0) (he : 0 < e)
    (hq : a * e ^ 2 + b * e + c = 0) (hz : 0 ≤ z) :
    0 < a * z ^ 2 + b * z + c ↔ e < z := by
  have hk : 0 < a * z + a * e + b := by nlinarith [quad_slope_pos hc he hq, mul_nonneg ha.le hz]
  rw [quad_factor hq]
  constructor
  · intro h; by_contra h'; nlinarith
  · intro h; nlinarith

/-- The positive root is unique. -/
theorem quad_pos_root_unique {a b c e z : ℝ} (ha : 0 < a) (hc : c < 0) (he : 0 < e)
    (hq : a * e ^ 2 + b * e + c = 0) (hz : 0 < z) (hqz : a * z ^ 2 + b * z + c = 0) : z = e := by
  rcases lt_trichotomy z e with h | h | h
  · linarith [(quad_neg_iff ha hc he hq hz.le).2 h]
  · exact h
  · linarith [(quad_pos_iff ha hc he hq hz.le).2 h]

/-! ### Profiles and the equilibrium conditions -/

/-- Continuation values `V k l = v^{k,l}_C`, `k, l ∈ {0,1}`. -/
abbrev Vals := Fin 2 → Fin 2 → ℝ

/-- `v^{k+1,l}`, with the boundary value `v^{2,l} = v = 1` (the firm patents). -/
def vUp (V : Vals) (k l : Fin 2) : ℝ := if k = 0 then V 1 l else 1

/-- `v^{k,l+1}`, with the boundary value `v^{k,2} = 0` (the rival patents). -/
def vDown (V : Vals) (k l : Fin 2) : ℝ := if l = 0 then V k 1 else 0

/-- Effort given by the first-order condition `eq:effort` (with `a = 1`):
`e^{k,l} = v^{k+1,l} − v^{k,l}`. -/
def effort (V : Vals) (k l : Fin 2) : ℝ := vUp V k l - V k l

/-- A symmetric stationary Markov profile: `e k l` is the effort of a firm in own state `k`
whose rival is in state `l`, and `V k l` its continuation value. -/
@[ext] structure Profile where
  e : Fin 2 → Fin 2 → ℝ
  V : Vals

/-- The Bellman equation `eq:bench:maxe` in one state: `e₀ ≥ 0` attains
`max_{e ≥ 0} {vUp·e − e²/2 + vDown·eR − (e + eR + r)·v}`, and that maximum is `0`.
Here `vUp = v^{k+1,l}`, `vDown = v^{k,l+1}`, `v = v^{k,l}`, `eR = e^{l,k}` (rival's effort). -/
def BellmanAt (r vUp vDown v eR e₀ : ℝ) : Prop :=
  0 ≤ e₀ ∧ vUp * e₀ - 1 / 2 * e₀ ^ 2 + vDown * eR - (e₀ + eR + r) * v = 0 ∧
    ∀ e, 0 ≤ e → vUp * e - 1 / 2 * e ^ 2 + vDown * eR - (e + eR + r) * v ≤ 0

/-- **Equilibrium notion (modelling input).** The profile `p` is a symmetric stationary MPE of
the complete-information race: in every state `(k,l)` the HJB equation `eq:bench:maxe` holds
with the maximum attained at `p.e k l`, the rival playing `p.e l k`. See `isSymMarkovEq_iff`
for the equivalence with "no profitable stationary Markov deviation"; the paper's derivation
of `eq:bench:maxe` from `eq:max` (`Δt → 0`) is not formalized. -/
def IsSymMPE (r : ℝ) (p : Profile) : Prop :=
  ∀ k l : Fin 2, BellmanAt r (vUp p.V k l) (vDown p.V k l) (p.V k l) (p.e l k) (p.e k l)

/-- The system `eq:pubvyzi` (with `a = v = 1`), together with the paper's standing requirement
that the efforts `e^{k,l} = v^{k+1,l} − v^{k,l}` are positive. -/
def PubSystem (r : ℝ) (V : Vals) : Prop :=
  ∀ k l : Fin 2, 0 < effort V k l ∧
    1 / 2 * effort V k l ^ 2 + effort V l k * (vDown V k l - V k l) - r * V k l = 0

/-- The system `eq:pubvyzi` written in terms of efforts, `ζ^{k,l}(e^{k,l}) = 0` for the
quadratics `ζ^{k,l}` of the SA proof of `lem:epubest`, with positive efforts. -/
structure EffortSystem (r e00 e01 e10 e11 : ℝ) : Prop where
  pos00 : 0 < e00
  pos01 : 0 < e01
  pos10 : 0 < e10
  pos11 : 0 < e11
  z11 : 3 / 2 * e11 ^ 2 + (r - 1) * e11 - r = 0
  z10 : 1 / 2 * e10 ^ 2 + (r + e01) * e10 - e01 * e11 - r = 0
  z01 : 1 / 2 * e01 ^ 2 + (r + e10) * e01 - (r + e10) * (1 - e11) = 0
  z00 : 3 / 2 * e00 ^ 2 + (r - e11 + e10 - e01) * e00 - r * (1 - e10) = 0

/-- Values recovered from efforts (SA proof of `lem:epubest`): `v^{11} = 1 − e^{11}`,
`v^{10} = 1 − e^{10}`, `v^{01} = 1 − e^{11} − e^{01}`, `v^{00} = 1 − e^{10} − e^{00}`. -/
def valsOf (e00 e01 e10 e11 : ℝ) : Vals :=
  ![![1 - e10 - e00, 1 - e11 - e01], ![1 - e10, 1 - e11]]

/-! ### Unfolding lemmas -/

@[simp] theorem vUp_zero (V : Vals) (l : Fin 2) : vUp V 0 l = V 1 l := by simp [vUp]
@[simp] theorem vUp_one (V : Vals) (l : Fin 2) : vUp V 1 l = 1 := by simp [vUp]
@[simp] theorem vDown_zero (V : Vals) (k : Fin 2) : vDown V k 0 = V k 1 := by simp [vDown]
@[simp] theorem vDown_one (V : Vals) (k : Fin 2) : vDown V k 1 = 0 := by simp [vDown]

theorem vals_eq_valsOf (V : Vals) :
    V = valsOf (effort V 0 0) (effort V 0 1) (effort V 1 0) (effort V 1 1) := by
  funext k l
  fin_cases k <;> fin_cases l <;> simp [valsOf, effort]

theorem effort_valsOf (e00 e01 e10 e11 : ℝ) :
    effort (valsOf e00 e01 e10 e11) 0 0 = e00 ∧ effort (valsOf e00 e01 e10 e11) 0 1 = e01 ∧
    effort (valsOf e00 e01 e10 e11) 1 0 = e10 ∧ effort (valsOf e00 e01 e10 e11) 1 1 = e11 := by
  simp [effort, valsOf]

/-! ### From the HJB equation to the first-order condition -/

/-- The maximizer of the concave quadratic objective in `eq:bench:maxe` over `e ≥ 0`
is `max 0 (vUp − v)`; we record both cases. -/
theorem BellmanAt.foc {r vUp vDown v eR e₀ : ℝ} (h : BellmanAt r vUp vDown v eR e₀) :
    (0 < vUp - v → e₀ = vUp - v) ∧ (vUp - v ≤ 0 → e₀ = 0) := by
  obtain ⟨h0, heq, hmax⟩ := h
  constructor
  · intro hd
    have := hmax (vUp - v) hd.le
    nlinarith [sq_nonneg (e₀ - (vUp - v))]
  · intro hd
    have := hmax 0 le_rfl
    nlinarith

/-- Conversely, a positive effort given by the first-order condition that solves the value
equation `eq:pubvyzi` satisfies the HJB equation `eq:bench:maxe`. -/
theorem bellmanAt_of_foc {r vUp vDown v eR e₀ : ℝ} (hpos : 0 < e₀) (hfoc : e₀ = vUp - v)
    (heq : 1 / 2 * e₀ ^ 2 + eR * (vDown - v) - r * v = 0) : BellmanAt r vUp vDown v eR e₀ := by
  subst hfoc
  refine ⟨hpos.le, by linear_combination heq, fun e _ => ?_⟩
  nlinarith [sq_nonneg (e - (vUp - v))]

/-- The four states of `IsSymMPE`, written out. -/
theorem isSymMPE_iff_explicit {r : ℝ} {p : Profile} :
    IsSymMPE r p ↔
      BellmanAt r 1 0 (p.V 1 1) (p.e 1 1) (p.e 1 1) ∧
      BellmanAt r 1 (p.V 1 1) (p.V 1 0) (p.e 0 1) (p.e 1 0) ∧
      BellmanAt r (p.V 1 1) 0 (p.V 0 1) (p.e 1 0) (p.e 0 1) ∧
      BellmanAt r (p.V 1 0) (p.V 0 1) (p.V 0 0) (p.e 0 0) (p.e 0 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 1 1
    · simpa using h 1 0
    · simpa using h 0 1
    · simpa using h 0 0
  · rintro ⟨h11, h10, h01, h00⟩ k l
    fin_cases k <;> fin_cases l <;> simpa

/-- The four states of `PubSystem`, written out in terms of efforts. -/
theorem pubSystem_iff {r : ℝ} {V : Vals} :
    PubSystem r V ↔ EffortSystem r (effort V 0 0) (effort V 0 1) (effort V 1 0) (effort V 1 1) := by
  have h11 : effort V 1 1 = 1 - V 1 1 := by simp [effort]
  have h10 : effort V 1 0 = 1 - V 1 0 := by simp [effort]
  have h01 : effort V 0 1 = V 1 1 - V 0 1 := by simp [effort]
  have h00 : effort V 0 0 = V 1 0 - V 0 0 := by simp [effort]
  constructor
  · intro h
    obtain ⟨p00, q00⟩ := h 0 0
    obtain ⟨p01, q01⟩ := h 0 1
    obtain ⟨p10, q10⟩ := h 1 0
    obtain ⟨p11, q11⟩ := h 1 1
    simp only [vDown_zero, vDown_one] at q00 q01 q10 q11
    rw [h11, h10, h01, h00] at *
    exact ⟨p00, p01, p10, p11, by linear_combination q11, by linear_combination q10,
      by linear_combination q01, by linear_combination q00⟩
  · intro h
    obtain ⟨p00, p01, p10, p11, z11, z10, z01, z00⟩ := h
    simp only [h11, h10, h01, h00] at p00 p01 p10 p11 z11 z10 z01 z00
    have q00 : 0 < effort V 0 0 ∧
        1 / 2 * effort V 0 0 ^ 2 + effort V 0 0 * (vDown V 0 0 - V 0 0) - r * V 0 0 = 0 := by
      rw [h00, vDown_zero]; exact ⟨p00, by linear_combination z00⟩
    have q01 : 0 < effort V 0 1 ∧
        1 / 2 * effort V 0 1 ^ 2 + effort V 1 0 * (vDown V 0 1 - V 0 1) - r * V 0 1 = 0 := by
      rw [h01, h10, vDown_one]; exact ⟨p01, by linear_combination z01⟩
    have q10 : 0 < effort V 1 0 ∧
        1 / 2 * effort V 1 0 ^ 2 + effort V 0 1 * (vDown V 1 0 - V 1 0) - r * V 1 0 = 0 := by
      rw [h10, h01, vDown_zero]; exact ⟨p10, by linear_combination z10⟩
    have q11 : 0 < effort V 1 1 ∧
        1 / 2 * effort V 1 1 ^ 2 + effort V 1 1 * (vDown V 1 1 - V 1 1) - r * V 1 1 = 0 := by
      rw [h11, vDown_one]; exact ⟨p11, by linear_combination z11⟩
    intro k l
    fin_cases k <;> fin_cases l
    · exact q00
    · exact q01
    · exact q10
    · exact q11

/-- **HJB ⇔ FOC + value system.** For `r > 0`, a profile is a symmetric MPE (`eq:bench:maxe`)
iff its efforts are given by the first-order condition `eq:effort` and its values solve
`eq:pubvyzi` with positive efforts. In particular all equilibrium efforts are strictly
positive (this is proved, not assumed). -/
theorem isSymMPE_iff {r : ℝ} (hr : 0 < r) {p : Profile} :
    IsSymMPE r p ↔ PubSystem r p.V ∧ p.e = effort p.V := by
  rw [isSymMPE_iff_explicit]
  constructor
  · rintro ⟨B11, B10, B01, B00⟩
    -- state (1,1)
    have e11eq : p.e 1 1 = 1 - p.V 1 1 := by
      rcases lt_or_ge 0 (1 - p.V 1 1) with hd | hd
      · exact B11.foc.1 hd
      · have h0 := B11.foc.2 hd
        have := B11.2.1
        rw [h0] at this
        nlinarith
    have e11pos : 0 < p.e 1 1 := by
      by_contra hneg
      have : p.e 1 1 = 0 := le_antisymm (not_lt.mp hneg) B11.1
      have h2 := B11.2.1
      rw [this] at h2
      nlinarith
    have V11pos : 0 < p.V 1 1 := by
      have h2 := B11.2.1
      rw [e11eq] at h2 e11pos
      nlinarith
    -- state (1,0)
    have e10eq : p.e 1 0 = 1 - p.V 1 0 := by
      rcases lt_or_ge 0 (1 - p.V 1 0) with hd | hd
      · exact B10.foc.1 hd
      · have h0 := B10.foc.2 hd
        have h2 := B10.2.1
        rw [h0] at h2
        nlinarith [B01.1]
    have e10pos : 0 < 1 - p.V 1 0 := by
      by_contra hneg
      have hd := not_lt.mp hneg
      have h0 := B10.foc.2 hd
      have h2 := B10.2.1
      rw [h0] at h2
      nlinarith [B01.1]
    -- state (0,1)
    have e01eq : p.e 0 1 = p.V 1 1 - p.V 0 1 := by
      rcases lt_or_ge 0 (p.V 1 1 - p.V 0 1) with hd | hd
      · exact B01.foc.1 hd
      · have h0 := B01.foc.2 hd
        have h2 := B01.2.1
        rw [h0] at h2
        have : p.V 0 1 = 0 := by nlinarith [B10.1]
        linarith
    have e01pos : 0 < p.V 1 1 - p.V 0 1 := by
      by_contra hneg
      have hd := not_lt.mp hneg
      have h0 := B01.foc.2 hd
      have h2 := B01.2.1
      rw [h0] at h2
      have : p.V 0 1 = 0 := by nlinarith [B10.1]
      linarith
    -- the value `V 1 0` is positive
    have V10pos : 0 < p.V 1 0 := by
      have h2 := B10.2.1
      rw [e10eq, e01eq] at h2
      by_contra hneg
      nlinarith
    -- state (0,0)
    have e00eq : p.e 0 0 = p.V 1 0 - p.V 0 0 := by
      rcases lt_or_ge 0 (p.V 1 0 - p.V 0 0) with hd | hd
      · exact B00.foc.1 hd
      · have h0 := B00.foc.2 hd
        have h2 := B00.2.1
        rw [h0] at h2
        have : p.V 0 0 = 0 := by nlinarith
        linarith
    have e00pos : 0 < p.V 1 0 - p.V 0 0 := by
      by_contra hneg
      have hd := not_lt.mp hneg
      have h0 := B00.foc.2 hd
      have h2 := B00.2.1
      rw [h0] at h2
      have : p.V 0 0 = 0 := by nlinarith
      linarith
    have hE : p.e = effort p.V := by
      funext k l
      fin_cases k <;> fin_cases l <;> simp [effort, e00eq, e01eq, e10eq, e11eq]
    refine ⟨pubSystem_iff.2 ?_, hE⟩
    have f11 : effort p.V 1 1 = 1 - p.V 1 1 := by simp [effort]
    have f10 : effort p.V 1 0 = 1 - p.V 1 0 := by simp [effort]
    have f01 : effort p.V 0 1 = p.V 1 1 - p.V 0 1 := by simp [effort]
    have f00 : effort p.V 0 0 = p.V 1 0 - p.V 0 0 := by simp [effort]
    have q11 := B11.2.1
    have q10 := B10.2.1
    have q01 := B01.2.1
    have q00 := B00.2.1
    rw [f11, f10, f01, f00]
    rw [e11eq] at q11
    rw [e10eq, e01eq] at q10 q01
    rw [e00eq] at q00
    exact ⟨e00pos, e01pos, e10pos, by linarith, by linear_combination q11,
      by linear_combination q10, by linear_combination q01, by linear_combination q00⟩
  · rintro ⟨hP, hE⟩
    have g : ∀ k l, p.e k l = effort p.V k l := fun k l => by rw [hE]
    obtain ⟨p00, q00⟩ := hP 0 0
    obtain ⟨p01, q01⟩ := hP 0 1
    obtain ⟨p10, q10⟩ := hP 1 0
    obtain ⟨p11, q11⟩ := hP 1 1
    simp only [effort, vUp_zero, vUp_one, vDown_zero, vDown_one] at p00 p01 p10 p11 q00 q01 q10 q11
    have g00 : p.e 0 0 = p.V 1 0 - p.V 0 0 := by rw [g]; simp [effort]
    have g01 : p.e 0 1 = p.V 1 1 - p.V 0 1 := by rw [g]; simp [effort]
    have g10 : p.e 1 0 = 1 - p.V 1 0 := by rw [g]; simp [effort]
    have g11 : p.e 1 1 = 1 - p.V 1 1 := by rw [g]; simp [effort]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact bellmanAt_of_foc (by rw [g11]; exact p11) g11 (by rw [g11]; linear_combination q11)
    · exact bellmanAt_of_foc (by rw [g10]; exact p10) g10
        (by rw [g10, g01]; linear_combination q10)
    · exact bellmanAt_of_foc (by rw [g01]; exact p01) g01
        (by rw [g01, g10]; linear_combination q01)
    · exact bellmanAt_of_foc (by rw [g00]; exact p00) g00 (by rw [g00]; linear_combination q00)

/-! ### Properties of solutions of the effort system -/

/-- Core inequality behind `prop:pub` (i), with `t = e^{11}`, `x = e^{10}`, `y = e^{01}`. -/
theorem key_ineq_i {r t x y : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 < x)
    (hy : 0 < y) (hxt : x < t) (hyc : y < 1 - t)
    (h11 : 3 / 2 * t ^ 2 + (r - 1) * t - r = 0)
    (h10 : 1 / 2 * x ^ 2 + (r + y) * x - y * t - r = 0)
    (h01 : 1 / 2 * y ^ 2 + (r + x) * y - (r + x) * (1 - t) = 0) :
    x * (r + (1 - t)) < t * (r + y) := by
  nlinarith [mul_pos hr hx, mul_pos hx hy, mul_pos hr hy, mul_pos ht0 hx, sub_pos.2 hxt,
    sub_pos.2 hyc, mul_pos (sub_pos.2 hxt) (sub_pos.2 hyc), mul_pos hy (sub_pos.2 hyc)]

/-- Core inequality behind `v^{01} < v^{00}` (`lem:pubineq`), in effort variables. -/
theorem key_ineq_v {r t x y z : ℝ} (hr : 0 < r) (ht0 : 0 < t) (ht1 : t < 1) (hx : 0 < x)
    (hy : 0 < y) (hz : 0 < z) (hxt : x < t) (hyc : y < 1 - t)
    (h01 : 1 / 2 * y ^ 2 + (r + x) * y - (r + x) * (1 - t) = 0)
    (h00 : 3 / 2 * z ^ 2 + (r - t + x - y) * z - r * (1 - x) = 0) :
    x + z < t + y := by
  nlinarith [sq_nonneg (y - z), mul_pos hx (sub_pos.2 hyc), mul_nonneg hy.le (sub_pos.2 hxt).le]

namespace EffortSystem

variable {r e00 e01 e10 e11 : ℝ}

theorem e11_lt_one (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) : e11 < 1 := by
  have := (quad_pos_iff (a := 3 / 2) (b := r - 1) (c := -r) (z := 1) (by norm_num) (by linarith)
    h.pos11 (by linear_combination h.z11) zero_le_one).1 (by norm_num; linarith)
  exact this

/-- `v^{01} = 1 − e^{11} − e^{01} > 0`. -/
theorem e01_lt (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) : e01 < 1 - e11 := by
  have hz := h.z01
  nlinarith [h.pos01, h.pos10, sq_pos_of_pos h.pos01]

/-- Proposition `prop:pub` (ii) in effort form, `e^{10} < e^{11}`
(equivalently `v^{11} < v^{10}`, part of `lem:pubineq`). -/
theorem e10_lt_e11 (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) : e10 < e11 := by
  have ht1 := h.e11_lt_one hr
  by_contra hc
  have hc := not_lt.mp hc
  nlinarith [h.z11, h.z10, mul_nonneg h.pos01.le (sub_nonneg.2 hc), mul_pos h.pos11 (sub_pos.2 ht1),
    mul_nonneg (add_nonneg h.pos10.le h.pos11.le) (sub_nonneg.2 hc)]

theorem e10_lt_one (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) : e10 < 1 :=
  (h.e10_lt_e11 hr).trans (h.e11_lt_one hr)

/-- Proposition `prop:pub` (i) in effort form, `e^{01} < e^{00}`, for every `r > 0`.
Proved directly (not via the bound `1/(3+2r) < e^{00}`): `ζ^{00}(e^{01}) < 0` reduces, using the
equations for `e^{01}` and `e^{10}`, to `e^{10} (r + v^{11}) < e^{11} (r + e^{01})`. -/
theorem e01_lt_e00 (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) : e01 < e00 := by
  have ht1 := h.e11_lt_one hr
  have hxt := h.e10_lt_e11 hr
  have hyc := h.e01_lt hr
  have key := key_ineq_i hr h.pos11 ht1 h.pos10 h.pos01 hxt hyc h.z11 h.z10 h.z01
  have hneg : 3 / 2 * e01 ^ 2 + (r - e11 + e10 - e01) * e01 + -(r * (1 - e10)) < 0 := by
    linear_combination (exp := 1) key + h.z01
  exact (quad_neg_iff (by norm_num) (by nlinarith [h.e10_lt_one hr]) h.pos00
    (by linear_combination h.z00) h.pos01.le).1 hneg

/-- `v^{01} < v^{00}` (part of `lem:pubineq`), i.e. `e^{10} + e^{00} < e^{11} + e^{01}`. -/
theorem v01_lt_v00 (hr : 0 < r) (h : EffortSystem r e00 e01 e10 e11) :
    e10 + e00 < e11 + e01 := by
  exact key_ineq_v hr h.pos11 (h.e11_lt_one hr) h.pos10 h.pos01 h.pos00 (h.e10_lt_e11 hr)
    (h.e01_lt hr) h.z01 h.z00

end EffortSystem

/-! ### Uniqueness (Lemma B.1 `lem:pub`) -/

/-- Chord argument for the coupled pair `(e^{10}, e^{01})`. Write `x = e^{10}`, `y = e^{01}`,
`t = e^{11}`. Along the curve `ζ^{01} = 0` (`x` as a function of `y`) the chord slope from
`(0, −r)` to `(y₁, x₁)` is smaller than the slope between two solutions; along `ζ^{10} = 0`
the chord slope from `(0, x₀)` is larger (here `x₀ > 0` solves `ζ^{10}` at `y = 0`). Two
solutions with `y₁ < y₂` would then force `x₀ < −r`. -/
theorem block_unique_aux {r t x0 x1 y1 x2 y2 : ℝ} (hr : 0 < r) (hx0 : 0 < x0)
    (hx1 : 0 < x1) (hy1 : 0 < y1) (hy12 : y1 < y2)
    (hx1t : x1 < t) (hx2t : x2 < t) (hy2c : y2 < 1 - t)
    (h0 : 1 / 2 * x0 ^ 2 + r * x0 - r = 0)
    (a1 : 1 / 2 * x1 ^ 2 + (r + y1) * x1 - y1 * t - r = 0)
    (b1 : 1 / 2 * y1 ^ 2 + (r + x1) * y1 - (r + x1) * (1 - t) = 0)
    (a2 : 1 / 2 * x2 ^ 2 + (r + y2) * x2 - y2 * t - r = 0)
    (b2 : 1 / 2 * y2 ^ 2 + (r + x2) * y2 - (r + x2) * (1 - t) = 0) : False := by
  set c := 1 - t with hc
  set A := y2 - y1 with hA
  set B := x2 - x1 with hB
  have hApos : 0 < A := sub_pos.2 hy12
  have F1 : B * (c - y2) = A * (1 / 2 * (y1 + y2) + r + x1) := by
    simp only [hA, hB]; linear_combination b1 - b2
  have F2 : B * (1 / 2 * (x1 + x2) + r + y2) = A * (t - x1) := by
    simp only [hA, hB]; linear_combination a2 - a1
  have F3 : (x1 - x0) * (1 / 2 * (x1 + x0) + r) = y1 * (t - x1) := by
    linear_combination a1 - h0
  have F4 : (r + x1) * (c - y1) = 1 / 2 * y1 ^ 2 := by linear_combination -b1
  have F5 : (x2 - x0) * (1 / 2 * (x2 + x0) + r) = y2 * (t - x2) := by
    linear_combination a2 - h0
  have hcy2 : 0 < c - y2 := by linarith
  have hBpos : 0 < B := by
    have : 0 < A * (1 / 2 * (y1 + y2) + r + x1) := mul_pos hApos (by linarith)
    nlinarith
  have hx02 : x0 < x2 := by
    have : 0 < y2 * (t - x2) := mul_pos (by linarith) (by linarith)
    nlinarith
  have C1 : (r + x1) * A < y1 * B := by
    have h1 : (r + x1) * (c - y2) < y1 * (1 / 2 * (y1 + y2) + r + x1) := by nlinarith
    have h2 : (r + x1) * A * (c - y2) < y1 * B * (c - y2) := by
      calc (r + x1) * A * (c - y2) = A * ((r + x1) * (c - y2)) := by ring
        _ < A * (y1 * (1 / 2 * (y1 + y2) + r + x1)) := by gcongr
        _ = y1 * (B * (c - y2)) := by rw [F1]; ring
        _ = y1 * B * (c - y2) := by ring
    exact lt_of_mul_lt_mul_right h2 hcy2.le
  have C2 : y1 * B < (x1 - x0) * A := by
    have hd1 : 0 < 1 / 2 * (x1 + x0) + r := by positivity
    have hd2 : 1 / 2 * (x1 + x0) + r < 1 / 2 * (x1 + x2) + r + y2 := by linarith
    have hk : 0 < A * y1 * (t - x1) := mul_pos (mul_pos hApos hy1) (by linarith)
    have e1 : y1 * B * (1 / 2 * (x1 + x2) + r + y2) = A * y1 * (t - x1) := by
      rw [mul_assoc, F2]; ring
    have e2 : (x1 - x0) * A * (1 / 2 * (x1 + x0) + r) = A * y1 * (t - x1) := by
      rw [mul_right_comm, F3]; ring
    have : y1 * B * (1 / 2 * (x1 + x0) + r) < (x1 - x0) * A * (1 / 2 * (x1 + x0) + r) := by
      calc y1 * B * (1 / 2 * (x1 + x0) + r) < y1 * B * (1 / 2 * (x1 + x2) + r + y2) := by gcongr
        _ = (x1 - x0) * A * (1 / 2 * (x1 + x0) + r) := by rw [e1, e2]
    exact lt_of_mul_lt_mul_right this hd1.le
  nlinarith

/-- Uniqueness of the solution of the effort system. -/
theorem EffortSystem.unique {r a b c d a' b' c' d' : ℝ} (hr : 0 < r)
    (h : EffortSystem r a b c d) (h' : EffortSystem r a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  -- `e^{11}`
  have hd : d = d' := quad_pos_root_unique (a := 3 / 2) (b := r - 1) (c := -r) (by norm_num)
    (by linarith) h'.pos11 (by linear_combination h'.z11) h.pos11 (by linear_combination h.z11)
  subst hd
  -- the pair `(e^{10}, e^{01})`
  obtain ⟨hx0, hq0⟩ := posRoot_spec (a := 1 / 2) (b := r) (c := -r) (by norm_num) (by linarith)
  have h0 : 1 / 2 * posRoot (1 / 2) r (-r) ^ 2 + r * posRoot (1 / 2) r (-r) - r = 0 := by
    linear_combination hq0
  have hbc : b = b' ∧ c = c' := by
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact (block_unique_aux hr hx0 h.pos10 h.pos01 hb (h.e10_lt_e11 hr) (h'.e10_lt_e11 hr)
        (h'.e01_lt hr) h0 h.z10 h.z01 h'.z10 h'.z01).elim
    · subst hb
      refine ⟨rfl, ?_⟩
      have := h.z01; have := h'.z01; have := h.e01_lt hr
      have hfac : (c - c') * (1 - d - b) = 0 := by linear_combination h'.z01 - h.z01
      exact sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_right (by linarith))
    · exact (block_unique_aux hr hx0 h'.pos10 h'.pos01 hb (h'.e10_lt_e11 hr) (h.e10_lt_e11 hr)
        (h.e01_lt hr) h0 h'.z10 h'.z01 h.z10 h.z01).elim
  obtain ⟨hb, hc⟩ := hbc
  subst hb hc
  -- `e^{00}`
  have ha : a = a' := quad_pos_root_unique (a := 3 / 2) (b := r - d + c - b) (c := -(r * (1 - c)))
    (by norm_num) (by nlinarith [h.e10_lt_one hr]) h'.pos00 (by linear_combination h'.z00)
    h.pos00 (by linear_combination h.z00)
  exact ⟨ha, rfl, rfl, rfl⟩

/-! ### Existence -/

/-- The effort system has a solution (existence half of Lemma B.1 `lem:pub`): `e^{11}` is the
positive root of `ζ^{11}`, the pair `(e^{10}, e^{01})` is obtained by the intermediate value
theorem, and `e^{00}` is the positive root of `ζ^{00}`. -/
theorem EffortSystem.exists (hr : 0 < r) : ∃ a b c d, EffortSystem r a b c d := by
  obtain ⟨t0, ht⟩ := posRoot_spec (a := 3 / 2) (b := r - 1) (c := -r) (by norm_num) (by linarith)
  set t := posRoot (3 / 2) (r - 1) (-r)
  have ht1 : t < 1 := (quad_pos_iff (a := 3 / 2) (b := r - 1) (c := -r) (z := 1) (by norm_num)
    (by linarith) t0 ht zero_le_one).1 (by norm_num; linarith)
  -- `Y x`: the positive root `e^{01}` of `ζ^{01}` given `e^{10} = x ≥ 0`
  let Y : ℝ → ℝ := fun x => posRoot (1 / 2) (r + x) (-((r + x) * (1 - t)))
  have hY : ∀ x, 0 ≤ x → 0 < Y x ∧
      1 / 2 * Y x ^ 2 + (r + x) * Y x - (r + x) * (1 - t) = 0 := by
    intro x hx
    obtain ⟨h1, h2⟩ := posRoot_spec (a := 1 / 2) (b := r + x) (c := -((r + x) * (1 - t)))
      (by norm_num) (by nlinarith)
    exact ⟨h1, by linear_combination h2⟩
  let g : ℝ → ℝ := fun x => 1 / 2 * x ^ 2 + (r + Y x) * x - Y x * t - r
  have hg : ContinuousOn g (Set.Icc 0 1) := by
    simp only [g, Y, posRoot]
    fun_prop
  have hg0 : g 0 < 0 := by
    have := (hY 0 le_rfl).1
    simp only [g]
    nlinarith
  have hg1 : 0 < g 1 := by
    have := (hY 1 zero_le_one).1
    simp only [g]
    nlinarith
  obtain ⟨x, ⟨hx0, hx1⟩, hgx⟩ := intermediate_value_Ioo zero_le_one hg ⟨hg0, hg1⟩
  obtain ⟨hy0, hyq⟩ := hY x hx0.le
  obtain ⟨hz0, hzq⟩ := posRoot_spec (a := 3 / 2) (b := r - t + x - Y x) (c := -(r * (1 - x)))
    (by norm_num) (by nlinarith)
  exact ⟨_, Y x, x, t, hz0, hy0, hx0, t0, by linear_combination ht, hgx, hyq,
    by linear_combination hzq⟩

/-! ### Lemmas SB.1, B.1, the effort bounds and Proposition 1 -/

/-- Lemma SB.1 `lem:pubineq`: in the (unique) symmetric MPE,
`v^{k,l+1} < v^{k,l} < v^{k+1,l}` for all `k, l ∈ {0,1}` (with `v^{2,l} = 1`, `v^{k,2} = 0`). -/
theorem lem_pubineq {r : ℝ} (hr : 0 < r) {p : Profile} (hp : IsSymMPE r p) (k l : Fin 2) :
    vDown p.V k l < p.V k l ∧ p.V k l < vUp p.V k l := by
  obtain ⟨hP, -⟩ := (isSymMPE_iff hr).1 hp
  have hE := pubSystem_iff.1 hP
  have hV := vals_eq_valsOf p.V
  set a := effort p.V 0 0
  set b := effort p.V 0 1
  set c := effort p.V 1 0
  set d := effort p.V 1 1
  have h1 := hE.e01_lt hr
  have h2 := hE.e10_lt_e11 hr
  have h3 := hE.v01_lt_v00 hr
  have h4 := hE.e11_lt_one hr
  have h5 := hE.e10_lt_one hr
  rw [hV]
  fin_cases k <;> fin_cases l <;>
    simp [valsOf] <;> constructor <;> linarith [hE.pos00, hE.pos01, hE.pos10, hE.pos11]

/-- Lemma B.1 `lem:pub`, existence and uniqueness: the system `eq:pubvyzi` (with positive efforts)
has a unique
solution. -/
theorem lem_pubunique {r : ℝ} (hr : 0 < r) : ∃! V : Vals, PubSystem r V := by
  obtain ⟨a, b, c, d, h⟩ := EffortSystem.exists hr
  obtain ⟨ea, eb, ec, ed⟩ := effort_valsOf a b c d
  refine ⟨valsOf a b c d, pubSystem_iff.2 (by rw [ea, eb, ec, ed]; exact h), ?_⟩
  intro W hW
  obtain ⟨u1, u2, u3, u4⟩ := EffortSystem.unique hr (pubSystem_iff.1 hW) h
  rw [vals_eq_valsOf W, u1, u2, u3, u4]

/-- Existence and uniqueness of the symmetric MPE (first sentence of `prop:pub`). -/
theorem exists_unique_isSymMPE {r : ℝ} (hr : 0 < r) : ∃! p : Profile, IsSymMPE r p := by
  obtain ⟨V, hV, hu⟩ := lem_pubunique hr
  refine ⟨⟨effort V, V⟩, (isSymMPE_iff hr).2 ⟨hV, rfl⟩, ?_⟩
  intro q hq
  obtain ⟨hqP, hqE⟩ := (isSymMPE_iff hr).1 hq
  have := hu q.V hqP
  ext1
  · rw [hqE, this]
  · exact this

/-- Bounds on the efforts, for every `r > 0`:
(i) `1 − 1/(3+2r) < e^{11} < 1 − 1/(4+2r)`; (ii) `e^{01} < 1 − e^{11} < 1/(3+2r)`;
(iii) `e^{10} < 1 − 1/(2+2r)`. -/
theorem lem_epubest {r : ℝ} (hr : 0 < r) {p : Profile} (hp : IsSymMPE r p) :
    (1 - 1 / (3 + 2 * r) < p.e 1 1 ∧ p.e 1 1 < 1 - 1 / (4 + 2 * r)) ∧
    (p.e 0 1 < 1 - p.e 1 1 ∧ 1 - p.e 1 1 < 1 / (3 + 2 * r)) ∧
    p.e 1 0 < 1 - 1 / (2 + 2 * r) := by
  obtain ⟨hP, hEq⟩ := (isSymMPE_iff hr).1 hp
  have hE := pubSystem_iff.1 hP
  rw [hEq]
  set x := effort p.V 1 0
  set y := effort p.V 0 1
  set t := effort p.V 1 1
  have hq : 3 / 2 * t ^ 2 + (r - 1) * t + -r = 0 := by linear_combination hE.z11
  -- (i)
  have i1 : 1 - 1 / (3 + 2 * r) < t := by
    refine (quad_neg_iff (by norm_num) (by linarith) hE.pos11 hq ?_).1 ?_
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 3 / 2 * (1 - 1 / (3 + 2 * r)) ^ 2 + (r - 1) * (1 - 1 / (3 + 2 * r)) + -r
          = -r / (2 * r + 3) ^ 2 := by field_simp; ring
      rw [this]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have i2 : t < 1 - 1 / (4 + 2 * r) := by
    refine (quad_pos_iff (by norm_num) (by linarith) hE.pos11 hq ?_).1 ?_
    · rw [sub_nonneg, div_le_one (by linarith)]; linarith
    · have : 3 / 2 * (1 - 1 / (4 + 2 * r)) ^ 2 + (r - 1) * (1 - 1 / (4 + 2 * r)) + -r
          = 3 / (8 * (r + 2) ^ 2) := by field_simp; ring
      rw [this]
      positivity
  -- (ii)
  have ii1 : y < 1 - t := hE.e01_lt hr
  have ii2 : 1 - t < 1 / (3 + 2 * r) := by linarith
  refine ⟨⟨i1, i2⟩, ⟨ii1, ii2⟩, ?_⟩
  -- (iii)
  have hy : y < 1 / (3 + 2 * r) := by linarith
  set E := 1 - 1 / (2 + 2 * r) with hEdef
  have hE0 : 0 < E := by
    have : 1 / (2 + 2 * r) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hgap : E - (1 - 1 / (4 + 2 * r)) < 0 := by
    rw [hEdef, sub_sub_sub_cancel_left, sub_neg]
    apply one_div_lt_one_div_of_lt <;> linarith
  have key : 0 < 1 / 2 * E ^ 2 + (r + y) * E - y * t - r := by
    have h1 : 1 / 2 * E ^ 2 + (r + y) * E - y * t - r >
        1 / 2 * E ^ 2 + r * E + y * (E - (1 - 1 / (4 + 2 * r))) - r := by
      nlinarith [hE.pos01]
    have h3 : 1 / 2 * E ^ 2 + r * E + y * (E - (1 - 1 / (4 + 2 * r))) - r >
        1 / 2 * E ^ 2 + r * E + 1 / (3 + 2 * r) * (E - (1 - 1 / (4 + 2 * r))) - r := by
      nlinarith
    have h4 : 1 / 2 * E ^ 2 + r * E + 1 / (3 + 2 * r) * (E - (1 - 1 / (4 + 2 * r))) - r =
        (2 + 3 * r + 2 * r ^ 2) / (2 * (2 + 2 * r) ^ 2 * (2 * r ^ 2 + 7 * r + 6)) := by
      rw [hEdef]; field_simp; ring
    have h5 : 0 < (2 + 3 * r + 2 * r ^ 2) / (2 * (2 + 2 * r) ^ 2 * (2 * r ^ 2 + 7 * r + 6)) := by
      positivity
    linarith
  by_contra hcon
  have hcon := not_lt.mp hcon
  nlinarith [mul_nonneg (sub_nonneg.2 hcon) (add_pos (add_pos hE.pos10 hE0) hr).le,
    mul_nonneg (sub_nonneg.2 hcon) hE.pos01.le, hE.z10]

/-- The bound `1/(3+2r) < e^{00}`, in the case `r ≥ 1`. The case `r ∈ (0,1)` is
`lem_epubest_iv_small_r`; Proposition 1 does not need either
(see `EffortSystem.e01_lt_e00`). -/
theorem lem_epubest_iv {r : ℝ} (hr : 1 ≤ r) {p : Profile} (hp : IsSymMPE r p) :
    1 / (3 + 2 * r) < p.e 0 0 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨⟨i1, -⟩, -, iii⟩ := lem_epubest hr0 hp
  obtain ⟨hP, hEq⟩ := (isSymMPE_iff hr0).1 hp
  have hE := pubSystem_iff.1 hP
  rw [hEq] at i1 iii ⊢
  set z := effort p.V 0 0
  set y := effort p.V 0 1
  set x := effort p.V 1 0
  set t := effort p.V 1 1
  set u := 1 / (3 + 2 * r) with hu
  have hu0 : 0 < u := by positivity
  have hq : 3 / 2 * z ^ 2 + (r - t + x - y) * z + -(r * (1 - x)) = 0 := by
    linear_combination hE.z00
  refine (quad_neg_iff (by norm_num) (by nlinarith [hE.e10_lt_one hr0]) hE.pos00 hq hu0.le).1 ?_
  have b1 : 3 / 2 * u ^ 2 + (r - t + x - y) * u + -(r * (1 - x)) <
      3 / 2 * u ^ 2 + (r - (1 - 1 / (3 + 2 * r)) + (1 - 1 / (2 + 2 * r))) * u
        + -(r * (1 - (1 - 1 / (2 + 2 * r)))) := by
    nlinarith [mul_pos hu0 hE.pos01]
  have b2 : 3 / 2 * u ^ 2 + (r - (1 - 1 / (3 + 2 * r)) + (1 - 1 / (2 + 2 * r))) * u
        + -(r * (1 - (1 - 1 / (2 + 2 * r)))) = (1 - r) / (3 + 2 * r) ^ 2 := by
    rw [hu]; field_simp; ring
  have b3 : (1 - r) / (3 + 2 * r) ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  linarith

/-- The bound `1/(3+2r) < e^{00}` for `r ∈ (0,1)`. The proof is purely algebraic and in fact
works for every `r > 0` (the hypothesis `r < 1` is not used). With `x = e^{10}`, `y = e^{01}`,
`t = e^{11}`, `c = 3 + 2r` and `s = x + y`:
* subtracting the equations for `e^{10}` and `e^{01}` gives `(x − y)(s + 1 + 2r) = 2t(s + r) − s`,
  so `c² ζ^{00}(1/c) · 2(s + 1 + 2r) = −2c² F(s)` for a quadratic `F` that is concave in `s`;
* `0 < s < 1` (from `x < t` and `y < 1 − t`), and by concavity
  `F(s) = (1 − s) F(0) + s F(1) + (r/2) s (1 − s)`;
* `2c² F(0) = 16r⁴ + 48r³ + 44r² + 6r − 3 + 2c(1 − 3r² − 2r³) t > 0`, using `t > 1 − 1/c` or
  `t < 1` according to the sign of `1 − 3r² − 2r³`;
* `2c² F(1) = r (N − D t)` with `N = 8r³ + 28r² + 34r + 13`, `D = 8r³ + 32r² + 42r + 18`, and
  `N − D t > 0` because `D² ζ^{11}(N/D) = 39/2 + 78r + 124r² + 88r³ + 24r⁴ > 0`.
Hence `ζ^{00}(1/c) < 0`, i.e. `e^{00} > 1/c`. -/
theorem lem_epubest_iv_small_r {r : ℝ} (hr : 0 < r) (_hr1 : r < 1) {p : Profile}
    (hp : IsSymMPE r p) : 1 / (3 + 2 * r) < p.e 0 0 := by
  obtain ⟨⟨i1, -⟩, -, -⟩ := lem_epubest hr hp
  obtain ⟨hP, hEq⟩ := (isSymMPE_iff hr).1 hp
  have hE := pubSystem_iff.1 hP
  rw [hEq] at i1 ⊢
  set z := effort p.V 0 0
  set y := effort p.V 0 1
  set x := effort p.V 1 0
  set t := effort p.V 1 1
  have ht1 := hE.e11_lt_one hr
  have hxt := hE.e10_lt_e11 hr
  have hyc := hE.e01_lt hr
  have hx0 := hE.pos10
  have hy0 := hE.pos01
  set c := 3 + 2 * r with hc
  have hc0 : 0 < c := by linarith
  -- `c t > 2 + 2r`, from (i)
  have htL : 2 + 2 * r < c * t := by
    have h1 : 1 / c * c = 1 := by field_simp
    nlinarith
  set s := x + y with hs
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  -- the difference of the equations for `e^{10}` and `e^{01}`
  have hd : (x - y) * (s + 1 + 2 * r) = 2 * t * (s + r) - s := by
    simp only [hs]; linear_combination 2 * hE.z10 - 2 * hE.z01
  -- the two end values `G0 = 2c² F(0)`, `G1 = 2c² F(1)`
  set G0 := 16 * r ^ 4 + 48 * r ^ 3 + 44 * r ^ 2 + 6 * r - 3 +
    2 * c * (1 - 3 * r ^ 2 - 2 * r ^ 3) * t
  set N := 8 * r ^ 3 + 28 * r ^ 2 + 34 * r + 13
  set D := 8 * r ^ 3 + 32 * r ^ 2 + 42 * r + 18
  set G1 := r * (N - D * t)
  have hG0 : 0 < G0 := by
    rcases le_or_gt 0 (1 - 3 * r ^ 2 - 2 * r ^ 3) with hB | hB
    · have : 0 ≤ (1 - 3 * r ^ 2 - 2 * r ^ 3) * (c * t - (2 + 2 * r)) :=
        mul_nonneg hB (by linarith)
      have hpos : 0 < 8 * r ^ 4 + 28 * r ^ 3 + 32 * r ^ 2 + 10 * r + 1 := by positivity
      simp only [G0]; nlinarith
    · have : 0 ≤ -(1 - 3 * r ^ 2 - 2 * r ^ 3) * (c * (1 - t)) :=
        mul_nonneg (by linarith) (mul_nonneg hc0.le (by linarith))
      have hpos : 0 < 8 * r ^ 4 + 24 * r ^ 3 + 26 * r ^ 2 + 10 * r + 3 := by positivity
      simp only [G0, hc] at this ⊢; nlinarith
  have hG1 : 0 < G1 := by
    have hfac : (N - D * t) * (3 / 2 * (N + D * t) + (r - 1) * D) =
        39 / 2 + 78 * r + 124 * r ^ 2 + 88 * r ^ 3 + 24 * r ^ 4 := by
      simp only [N, D]; linear_combination (-(8 * r ^ 3 + 32 * r ^ 2 + 42 * r + 18) ^ 2) * hE.z11
    have hD0 : 0 < D := by positivity
    have hN0 : 0 < N := by positivity
    have ht23 : 1 < 3 / 2 * t := by
      have : 2 * c < 3 * (c * t) := by nlinarith
      nlinarith
    have hsec : 0 < 3 / 2 * (N + D * t) + (r - 1) * D := by nlinarith [mul_pos hD0 hr]
    have hP : 0 < 39 / 2 + 78 * r + 124 * r ^ 2 + 88 * r ^ 3 + 24 * r ^ 4 := by positivity
    have : 0 < N - D * t := by
      by_contra hneg
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) hsec.le
      linarith
    exact mul_pos hr this
  -- `c² ζ⁰⁰(1/c) · 2(s + 1 + 2r) = −((1 − s) G0 + s G1 + r c² s (1 − s))`
  have key : (3 / 2 + (r - t + x - y) * c - r * (1 - x) * c ^ 2) * (2 * (s + 1 + 2 * r)) =
      -((1 - s) * G0 + s * G1 + r * c ^ 2 * s * (1 - s)) := by
    simp only [G0, G1, N, D, hc, hs]
    linear_combination (2 * (3 + 2 * r) + r * (3 + 2 * r) ^ 2) * hd
  have hneg : 3 / 2 + (r - t + x - y) * c - r * (1 - x) * c ^ 2 < 0 := by
    have h1 : 0 < (1 - s) * G0 + s * G1 + r * c ^ 2 * s * (1 - s) := by
      have := mul_pos (sub_pos.2 hs1) hG0
      have := mul_pos hs0 hG1
      have := mul_pos (mul_pos (mul_pos hr (pow_pos hc0 2)) hs0) (sub_pos.2 hs1)
      linarith
    have h2 : 0 < 2 * (s + 1 + 2 * r) := by linarith
    nlinarith
  have hq : 3 / 2 * z ^ 2 + (r - t + x - y) * z + -(r * (1 - x)) = 0 := by
    linear_combination hE.z00
  have hu0 : (0 : ℝ) < 1 / c := by positivity
  refine (quad_neg_iff (by norm_num) (by nlinarith [hE.e10_lt_one hr]) hE.pos00 hq hu0.le).1 ?_
  have : 3 / 2 * (1 / c) ^ 2 + (r - t + x - y) * (1 / c) + -(r * (1 - x)) =
      (3 / 2 + (r - t + x - y) * c - r * (1 - x) * c ^ 2) / c ^ 2 := by
    field_simp; ring
  rw [this]
  exact div_neg_of_neg_of_pos hneg (by positivity)

/-- **Proposition `prop:pub`.** For every discount rate `r > 0` (normalization `v = a = 1`),
the complete-information patent race has a unique symmetric MPE (in the sense of `IsSymMPE`,
i.e. the HJB characterization `eq:bench:maxe`), and in it
(i) `e^C_{01} < e^C_{00}` and (ii) `e^C_{10} < e^C_{11}`. -/
theorem prop_pub {r : ℝ} (hr : 0 < r) :
    (∃! p : Profile, IsSymMPE r p) ∧
      ∀ p : Profile, IsSymMPE r p → p.e 0 1 < p.e 0 0 ∧ p.e 1 0 < p.e 1 1 := by
  refine ⟨exists_unique_isSymMPE hr, fun p hp => ?_⟩
  obtain ⟨hP, hEq⟩ := (isSymMPE_iff hr).1 hp
  have hE := pubSystem_iff.1 hP
  rw [hEq]
  exact ⟨hE.e01_lt_e00 hr, hE.e10_lt_e11 hr⟩

/-! ### Stationary Markov best responses (one-shot deviation principle) -/

/-- A stationary Markov strategy: effort as a function of (own state, rival state). -/
abbrev Strategy := Fin 2 → Fin 2 → ℝ

/-- Payoff in state `(1,1)` of a firm playing `σ` against a rival playing `τ`. -/
noncomputable def W11 (r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 1 1 * 1 - 1 / 2 * σ 1 1 ^ 2 + τ 1 1 * 0) / (r + σ 1 1 + τ 1 1)

/-- Payoff in state `(1,0)`. -/
noncomputable def W10 (r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 1 0 * 1 - 1 / 2 * σ 1 0 ^ 2 + τ 0 1 * W11 r σ τ) / (r + σ 1 0 + τ 0 1)

/-- Payoff in state `(0,1)`. -/
noncomputable def W01 (r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 0 1 * W11 r σ τ - 1 / 2 * σ 0 1 ^ 2 + τ 1 0 * 0) / (r + σ 0 1 + τ 1 0)

/-- Payoff in state `(0,0)`. -/
noncomputable def W00 (r : ℝ) (σ τ : Strategy) : ℝ :=
  (σ 0 0 * W10 r σ τ - 1 / 2 * σ 0 0 ^ 2 + τ 0 0 * W01 r σ τ) / (r + σ 0 0 + τ 0 0)

/-- **Payoff of a stationary Markov profile (modelling input).** Expected discounted payoff
(`v = a = 1`) of a firm playing `σ` against a rival playing `τ`, from each state `(k,l)`:
the first-step formula for a continuous-time Markov chain with discounting at rate `r`,

  `W^{k,l} = (σ^{k,l} W^{k+1,l} − ½ (σ^{k,l})² + τ^{l,k} W^{k,l+1}) / (r + σ^{k,l} + τ^{l,k})`,

solved backward from `W^{2,l} = 1`, `W^{k,2} = 0` (the state graph is acyclic). That this is
the expected value of the payoff `Π^j` of Section `sec:model` is standard and not formalized. -/
noncomputable def payoff (r : ℝ) (σ τ : Strategy) : Vals :=
  ![![W00 r σ τ, W01 r σ τ], ![W10 r σ τ, W11 r σ τ]]

/-- **Equilibrium in stationary Markov strategies.** `σ ≥ 0` is a symmetric equilibrium if no
stationary Markov deviation `σ' ≥ 0` raises the deviator's payoff in any state while the rival
keeps playing `σ`. (That stationary Markov deviations suffice against a stationary Markov rival
is the usual MDP fact, not formalized.) -/
def IsSymMarkovEq (r : ℝ) (σ : Strategy) : Prop :=
  (∀ k l, 0 ≤ σ k l) ∧
    ∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoff r σ' σ k l ≤ payoff r σ σ k l

theorem le_of_obj_nonpos {N D V : ℝ} (hD : 0 < D) (h : N - D * V ≤ 0) : N / D ≤ V := by
  rw [div_le_iff₀ hD]; linarith

theorem obj_nonpos_of_le {N D V : ℝ} (hD : 0 < D) (h : N / D ≤ V) : N - D * V ≤ 0 := by
  rw [div_le_iff₀ hD] at h; linarith

theorem obj_zero_of_eq {N D V : ℝ} (hD : 0 < D) (h : N / D = V) : N - D * V = 0 := by
  rw [div_eq_iff hD.ne'] at h; linarith

/-- One-shot deviation principle: `σ` is an equilibrium in stationary Markov strategies iff the
profile `(σ, payoff σ σ)` satisfies the HJB equation `eq:bench:maxe` in every state. -/
theorem isSymMarkovEq_iff {r : ℝ} (hr : 0 < r) {σ : Strategy} :
    IsSymMarkovEq r σ ↔ IsSymMPE r ⟨σ, payoff r σ σ⟩ := by
  rw [isSymMPE_iff_explicit]
  simp only [payoff, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨hσ, hbr⟩
    have s00 := hσ 0 0; have s01 := hσ 0 1; have s10 := hσ 1 0; have s11 := hσ 1 1
    refine ⟨⟨s11, ?_, fun e he => ?_⟩, ⟨s10, ?_, fun e he => ?_⟩, ⟨s01, ?_, fun e he => ?_⟩,
      ⟨s00, ?_, fun e he => ?_⟩⟩
    · have := obj_zero_of_eq (by positivity) (rfl : W11 r σ σ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, σ 0 1], ![σ 1 0, e]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 1 1
      change (e * 1 - 1 / 2 * e ^ 2 + σ 1 1 * 0) / (r + e + σ 1 1) ≤ W11 r σ σ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W10 r σ σ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, σ 0 1], ![e, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 1 0
      change (e * 1 - 1 / 2 * e ^ 2 + σ 0 1 * W11 r σ σ) / (r + e + σ 0 1) ≤ W10 r σ σ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W01 r σ σ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, e], ![σ 1 0, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 0 1
      change (e * W11 r σ σ - 1 / 2 * e ^ 2 + σ 1 0 * 0) / (r + e + σ 1 0) ≤ W01 r σ σ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W00 r σ σ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![e, σ 0 1], ![σ 1 0, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 0 0
      change (e * W10 r σ σ - 1 / 2 * e ^ 2 + σ 0 0 * W01 r σ σ) / (r + e + σ 0 0)
        ≤ W00 r σ σ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
  · rintro ⟨B11, B10, B01, B00⟩
    have s00 := B00.1; have s01 := B01.1; have s10 := B10.1; have s11 := B11.1
    refine ⟨by intro k l; fin_cases k <;> fin_cases l <;> assumption, fun σ' hσ' => ?_⟩
    have t00 := hσ' 0 0; have t01 := hσ' 0 1; have t10 := hσ' 1 0; have t11 := hσ' 1 1
    have h11 : W11 r σ' σ ≤ W11 r σ σ := by
      apply le_of_obj_nonpos (by positivity)
      have := B11.2.2 (σ' 1 1) t11
      linear_combination this
    have h10 : W10 r σ' σ ≤ W10 r σ σ := by
      apply le_of_obj_nonpos (by positivity)
      have := B10.2.2 (σ' 1 0) t10
      nlinarith [mul_le_mul_of_nonneg_left h11 s01]
    have h01 : W01 r σ' σ ≤ W01 r σ σ := by
      apply le_of_obj_nonpos (by positivity)
      have := B01.2.2 (σ' 0 1) t01
      nlinarith [mul_le_mul_of_nonneg_left h11 t01]
    have h00 : W00 r σ' σ ≤ W00 r σ σ := by
      apply le_of_obj_nonpos (by positivity)
      have := B00.2.2 (σ' 0 0) t00
      nlinarith [mul_le_mul_of_nonneg_left h10 t00, mul_le_mul_of_nonneg_left h01 s00]
    intro k l
    fin_cases k <;> fin_cases l <;> simpa [payoff]

/-- In a symmetric MPE (HJB sense) the values are the payoffs of the profile. -/
theorem IsSymMPE.V_eq_payoff {r : ℝ} (hr : 0 < r) {p : Profile} (hp : IsSymMPE r p) :
    p.V = payoff r p.e p.e := by
  obtain ⟨B11, B10, B01, B00⟩ := isSymMPE_iff_explicit.1 hp
  have s00 := B00.1; have s01 := B01.1; have s10 := B10.1; have s11 := B11.1
  have v11 : p.V 1 1 = W11 r p.e p.e := by
    rw [W11, eq_div_iff (by positivity)]; linear_combination -B11.2.1
  have v10 : p.V 1 0 = W10 r p.e p.e := by
    rw [W10, ← v11, eq_div_iff (by positivity)]; linear_combination -B10.2.1
  have v01 : p.V 0 1 = W01 r p.e p.e := by
    rw [W01, ← v11, eq_div_iff (by positivity)]; linear_combination -B01.2.1
  have v00 : p.V 0 0 = W00 r p.e p.e := by
    rw [W00, ← v10, ← v01, eq_div_iff (by positivity)]; linear_combination -B00.2.1
  funext k l
  fin_cases k <;> fin_cases l <;> simp [payoff, v00, v01, v10, v11]

/-- **Proposition `prop:pub`, stationary-Markov version.** For every `r > 0` there is exactly
one symmetric equilibrium in stationary Markov strategies (`IsSymMarkovEq`: no profitable
stationary Markov deviation in any state, payoffs given by the first-step formula `payoff`), and
it satisfies (i) `e^C_{01} < e^C_{00}` and (ii) `e^C_{10} < e^C_{11}`. -/
theorem prop_pub_markov {r : ℝ} (hr : 0 < r) :
    (∃! σ : Strategy, IsSymMarkovEq r σ) ∧
      ∀ σ : Strategy, IsSymMarkovEq r σ → σ 0 1 < σ 0 0 ∧ σ 1 0 < σ 1 1 := by
  obtain ⟨⟨p, hp, hu⟩, hineq⟩ := prop_pub hr
  have hpV := hp.V_eq_payoff hr
  have hp' : IsSymMPE r ⟨p.e, payoff r p.e p.e⟩ := by rw [← hpV]; exact hp
  refine ⟨⟨p.e, (isSymMarkovEq_iff hr).2 hp', fun σ hσ => ?_⟩, fun σ hσ => ?_⟩
  · have := hu _ ((isSymMarkovEq_iff hr).1 hσ)
    rw [← this]
  · exact hineq _ ((isSymMarkovEq_iff hr).1 hσ)

end RevealingRR.CompleteInfo
