import RevealingRR.CompleteInfo

/-!
# Every Markov perfect equilibrium of the complete-information race is symmetric

Proposition 1 `prop:pub`: the game has a unique Markov perfect equilibrium, and it is symmetric.
Here this is proved for every `r > 0` (normalization `v = a = 1`), at the same two levels
as Proposition `prop:pub` in `CompleteInfo.lean`:

* **HJB level.** `IsMPE r pA pB`: each firm, in every state, satisfies its own Bellman / HJB
  equation `eq:bench:maxe` (exactly the condition `BellmanAt` of `IsSymMPE`, imposed firm by firm,
  with the rival playing the other firm's effort). `only_symmetric_mpe`: every such equilibrium has
  `pA = pB` and is the symmetric MPE of Proposition 1 `prop:pub`; the game has exactly one MPE.
* **Strategy level.** `IsMarkovEq r σA σB`: efforts are nonnegative and neither firm gains, in any
  state, from a stationary Markov deviation (payoffs by the first-step formula `payoff`, as in
  `IsSymMarkovEq`). `isMarkovEq_iff` (one-shot deviation principle, two firms) reduces it to
  `IsMPE`; `only_symmetric_markov`: every such equilibrium has `σA = σB`, and it is the unique
  equilibrium of `prop_pub_markov`.

**Coordinates.** Each firm's profile is written, as in the paper, in (own state, rival state)
coordinates: `pA.V k l` is firm A's value when A is in state `k` and B in state `l`, and `pB.V k l`
is firm B's value when B is in state `k` and A in state `l`. So `pA = pB` says exactly: firm A's
value (effort) in the state `(k,l)` equals firm B's value (effort) in the mirrored state `(l,k)`.

**Hypotheses.** Only `r > 0`. Nonnegativity of efforts is part of the equilibrium definition (as in
`IsSymMPE`); strict positivity of all efforts and the bounds on values are *proved* (corner
solutions `e = 0` are ruled out state by state), so the paper's interior-effort convention is not
needed.

**Proof.** State `(1,1)`: subtracting the two firms' HJB equations gives
`(e_A − e_B)(1 + r + (e_A + e_B)/2) = 0` (`bellman11_pair`). States `(1,0)`/`(0,1)`: the pair
(leader's effort, laggard's effort) solves the two middle equations of `eq:pubvyzi` given the common
`e^{11}` (`bellman10_pair`), whichever firm leads; any such pair extends to a full solution of the
effort system (`EffortSystem.extend`, choosing `e^{00}` as the positive root of `ζ^{00}`), so by the
uniqueness of Lemma B.1 `lem:pub` (`EffortSystem.unique`) both pairs coincide. State `(0,0)`: with
common
`v^{10} > v^{01}`, subtracting gives `(e_A − e_B)(v^{10} − v^{01} + r + (e_A + e_B)/2) = 0`
(`bellman00_pair`).
-/

namespace RevealingRR.CompleteInfo

/-! ### The equilibrium notion for two (possibly different) firms -/

/-- **Equilibrium notion (modelling input), possibly asymmetric.** Firm A uses the stationary Markov
profile `pA` and firm B the profile `pB`, each in (own state, rival state) coordinates. In every
state `(k,l)` each firm satisfies the HJB equation `eq:bench:maxe` with the maximum attained at its
own effort, the rival playing its own effort in the mirrored state `(l,k)`. This is `IsSymMPE`
imposed firm by firm (`isMPE_self_iff`); nothing else is assumed. -/
def IsMPE (r : ℝ) (pA pB : Profile) : Prop :=
  ∀ k l : Fin 2,
    BellmanAt r (vUp pA.V k l) (vDown pA.V k l) (pA.V k l) (pB.e l k) (pA.e k l) ∧
      BellmanAt r (vUp pB.V k l) (vDown pB.V k l) (pB.V k l) (pA.e l k) (pB.e k l)

/-- A symmetric profile is an equilibrium in the sense of `IsMPE` iff it is one in the sense of
`IsSymMPE`. -/
theorem isMPE_self_iff {r : ℝ} {p : Profile} : IsMPE r p p ↔ IsSymMPE r p :=
  ⟨fun h k l => (h k l).1, fun h k l => ⟨h k l, h k l⟩⟩

/-- One firm's four HJB conditions, written out. -/
theorem forall_bellmanAt_iff {r : ℝ} {V : Vals} {e eR : Fin 2 → Fin 2 → ℝ} :
    (∀ k l : Fin 2, BellmanAt r (vUp V k l) (vDown V k l) (V k l) (eR l k) (e k l)) ↔
      BellmanAt r 1 0 (V 1 1) (eR 1 1) (e 1 1) ∧
      BellmanAt r 1 (V 1 1) (V 1 0) (eR 0 1) (e 1 0) ∧
      BellmanAt r (V 1 1) 0 (V 0 1) (eR 1 0) (e 0 1) ∧
      BellmanAt r (V 1 0) (V 0 1) (V 0 0) (eR 0 0) (e 0 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using h 1 1
    · simpa using h 1 0
    · simpa using h 0 1
    · simpa using h 0 0
  · rintro ⟨h11, h10, h01, h00⟩ k l
    fin_cases k <;> fin_cases l <;> simpa

/-- The eight conditions of `IsMPE`, written out state by state (firm A first). -/
theorem isMPE_iff_explicit {r : ℝ} {pA pB : Profile} :
    IsMPE r pA pB ↔
      (BellmanAt r 1 0 (pA.V 1 1) (pB.e 1 1) (pA.e 1 1) ∧
        BellmanAt r 1 0 (pB.V 1 1) (pA.e 1 1) (pB.e 1 1)) ∧
      (BellmanAt r 1 (pA.V 1 1) (pA.V 1 0) (pB.e 0 1) (pA.e 1 0) ∧
        BellmanAt r 1 (pB.V 1 1) (pB.V 1 0) (pA.e 0 1) (pB.e 1 0)) ∧
      (BellmanAt r (pA.V 1 1) 0 (pA.V 0 1) (pB.e 1 0) (pA.e 0 1) ∧
        BellmanAt r (pB.V 1 1) 0 (pB.V 0 1) (pA.e 1 0) (pB.e 0 1)) ∧
      (BellmanAt r (pA.V 1 0) (pA.V 0 1) (pA.V 0 0) (pB.e 0 0) (pA.e 0 0) ∧
        BellmanAt r (pB.V 1 0) (pB.V 0 1) (pB.V 0 0) (pA.e 0 0) (pB.e 0 0)) := by
  have hsplit : IsMPE r pA pB ↔
      (∀ k l : Fin 2,
        BellmanAt r (vUp pA.V k l) (vDown pA.V k l) (pA.V k l) (pB.e l k) (pA.e k l)) ∧
      (∀ k l : Fin 2,
        BellmanAt r (vUp pB.V k l) (vDown pB.V k l) (pB.V k l) (pA.e l k) (pB.e k l)) :=
    ⟨fun h => ⟨fun k l => (h k l).1, fun k l => (h k l).2⟩, fun h k l => ⟨h.1 k l, h.2 k l⟩⟩
  rw [hsplit, forall_bellmanAt_iff, forall_bellmanAt_iff]
  tauto

/-! ### Interior efforts -/

/-- If the corner `e = 0` of the HJB problem is inconsistent with the HJB equation, the maximizer
is interior: `e₀ = vUp − v > 0` (first-order condition `eq:effort`). -/
theorem BellmanAt.interior {r vUp vDown v eR e₀ : ℝ} (h : BellmanAt r vUp vDown v eR e₀)
    (hc : vUp - v ≤ 0 → vDown * eR - (eR + r) * v < 0) : e₀ = vUp - v ∧ 0 < vUp - v := by
  by_cases hd : 0 < vUp - v
  · exact ⟨h.foc.1 hd, hd⟩
  · have hd' := not_lt.1 hd
    have h2 := h.2.1
    rw [h.foc.2 hd'] at h2
    have h3 : vDown * eR - (eR + r) * v = 0 := by linear_combination h2
    exact absurd h3 (hc hd').ne

/-! ### The three steps -/

/-- **State `(1,1)`.** If both firms satisfy their HJB equations in state `(1,1)`, they have the
same value and effort, the effort is interior, `e = 1 − v`, and it solves `ζ^{11}(e) = 0`.
Subtracting the two equations gives `(v_B − v_A)(1 + r + (e_A + e_B)/2) = 0`. -/
theorem bellman11_pair {r VA VB eA eB : ℝ} (hr : 0 < r) (hA : BellmanAt r 1 0 VA eB eA)
    (hB : BellmanAt r 1 0 VB eA eB) :
    VA = VB ∧ eA = eB ∧ eA = 1 - VA ∧ 0 < eA ∧ 3 / 2 * eA ^ 2 + (r - 1) * eA - r = 0 := by
  obtain ⟨fA, pA⟩ := hA.interior (fun hd => by nlinarith [hB.1])
  obtain ⟨fB, pB⟩ := hB.interior (fun hd => by nlinarith [hA.1])
  have qA := hA.2.1
  have qB := hB.2.1
  subst fA fB
  have hfac : (VB - VA) * (1 + r + ((1 - VA) + (1 - VB)) / 2) = 0 := by
    linear_combination qA - qB
  have hV : VA = VB := by
    have := (mul_eq_zero.1 hfac).resolve_right (by linarith)
    linarith
  subst hV
  exact ⟨rfl, rfl, rfl, pA, by linear_combination qA⟩

/-- **States `(1,0)` and `(0,1)`.** Let the leader (value `VL`, effort `eL`) and the laggard (value
`VF`, effort `eF`) satisfy their HJB equations, with common continuation value `V11 ∈ (0,1)` in
state `(1,1)`. Then both efforts are interior, `eL = 1 − VL`, `eF = V11 − VF`, and with
`t = 1 − V11` the pair `(eL, eF)` solves the middle equations `ζ^{10} = ζ^{01} = 0` of the effort
system. -/
theorem bellman10_pair {r V11 VL VF eL eF : ℝ} (hr : 0 < r) (h0 : 0 < V11) (h1 : V11 < 1)
    (hL : BellmanAt r 1 V11 VL eF eL) (hF : BellmanAt r V11 0 VF eL eF) :
    eL = 1 - VL ∧ eF = V11 - VF ∧ 0 < eL ∧ 0 < eF ∧
      1 / 2 * eL ^ 2 + (r + eF) * eL - eF * (1 - V11) - r = 0 ∧
      1 / 2 * eF ^ 2 + (r + eL) * eF - (r + eL) * (1 - (1 - V11)) = 0 := by
  obtain ⟨fL, pL⟩ := hL.interior (fun hd => by nlinarith [hF.1])
  obtain ⟨fF, pF⟩ := hF.interior (fun hd => by nlinarith [hL.1])
  have qL := hL.2.1
  have qF := hF.2.1
  subst fL fF
  exact ⟨rfl, rfl, pL, pF, by linear_combination qL, by linear_combination qF⟩

/-- Any positive solution `(t, x, y)` of the equations `ζ^{11} = ζ^{10} = ζ^{01} = 0` extends to a
solution of the whole effort system: take `e^{00}` the positive root of `ζ^{00}`. (The
uniqueness of Lemma B.1 `lem:pub` is applied with such an `e^{00}`.) -/
theorem EffortSystem.extend {r t x y : ℝ} (hr : 0 < r) (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (z11 : 3 / 2 * t ^ 2 + (r - 1) * t - r = 0)
    (z10 : 1 / 2 * x ^ 2 + (r + y) * x - y * t - r = 0)
    (z01 : 1 / 2 * y ^ 2 + (r + x) * y - (r + x) * (1 - t) = 0) :
    ∃ z, EffortSystem r z y x t := by
  have ht1 : t < 1 := by nlinarith
  have hx1 : x < 1 := by nlinarith
  obtain ⟨hz0, hzq⟩ := posRoot_spec (a := 3 / 2) (b := r - t + x - y) (c := -(r * (1 - x)))
    (by norm_num) (by nlinarith)
  exact ⟨_, ⟨hz0, hy, hx, ht, z11, z10, z01, by linear_combination hzq⟩⟩

/-- **State `(0,0)`.** If both firms face the same continuation values `P = v^{10}` (after their own
breakthrough) and `Q = v^{01}` (after the rival's), with `0 < P` and `Q < P`, and satisfy their HJB
equations, they have the same value and effort. Subtracting the two equations gives
`(v_B − v_A)(P − Q + r + (e_A + e_B)/2) = 0`. -/
theorem bellman00_pair {r P Q VA VB eA eB : ℝ} (hr : 0 < r) (hP : 0 < P) (hQ : Q < P)
    (hA : BellmanAt r P Q VA eB eA) (hB : BellmanAt r P Q VB eA eB) : VA = VB ∧ eA = eB := by
  obtain ⟨fA, pA⟩ := hA.interior (fun hd => by nlinarith [hB.1])
  obtain ⟨fB, pB⟩ := hB.interior (fun hd => by nlinarith [hA.1])
  have qA := hA.2.1
  have qB := hB.2.1
  subst fA fB
  have hfac : (VB - VA) * (P - Q + r + ((P - VA) + (P - VB)) / 2) = 0 := by
    linear_combination qA - qB
  have hV : VA = VB := by
    have := (mul_eq_zero.1 hfac).resolve_right (by linarith)
    linarith
  subst hV
  exact ⟨rfl, rfl⟩

/-! ### Every MPE is symmetric (HJB level) -/

/-- **Footnote to Section `sec:bench`, core step.** For `r > 0`, in every (possibly asymmetric)
MPE of the complete-information race the two firms use the same profile: firm A's value and
effort in state `(k,l)` equal firm B's in the mirrored state `(l,k)`. -/
theorem IsMPE.eq {r : ℝ} (hr : 0 < r) {pA pB : Profile} (h : IsMPE r pA pB) : pA = pB := by
  obtain ⟨⟨A11, B11⟩, ⟨A10, B10⟩, ⟨A01, B01⟩, ⟨A00, B00⟩⟩ := isMPE_iff_explicit.1 h
  -- state (1,1)
  obtain ⟨hV11, he11, fe11, pe11, z11⟩ := bellman11_pair hr A11 B11
  have hV0 : 0 < pA.V 1 1 := by nlinarith
  have hV1 : pA.V 1 1 < 1 := by linarith
  rw [← hV11] at B10 B01
  -- states (1,0)/(0,1): pair 1 (A leads, B lags) and pair 2 (B leads, A lags)
  obtain ⟨fx1, fy1, px1, py1, a1, b1⟩ := bellman10_pair hr hV0 hV1 A10 B01
  obtain ⟨fx2, fy2, px2, py2, a2, b2⟩ := bellman10_pair hr hV0 hV1 B10 A01
  have ht : 0 < 1 - pA.V 1 1 := by linarith
  have z11' : 3 / 2 * (1 - pA.V 1 1) ^ 2 + (r - 1) * (1 - pA.V 1 1) - r = 0 := by
    rw [← fe11]; exact z11
  obtain ⟨z1, S1⟩ := EffortSystem.extend hr ht px1 py1 z11' a1 (by linear_combination b1)
  obtain ⟨z2, S2⟩ := EffortSystem.extend hr ht px2 py2 z11' a2 (by linear_combination b2)
  -- uniqueness (Lemma B.1 `lem:pub`): the two pairs coincide
  obtain ⟨-, hy, hx, -⟩ := EffortSystem.unique hr S1 S2
  have hxt := S1.e10_lt_e11 hr
  have hV10 : pB.V 1 0 = pA.V 1 0 := by linarith
  have hV01 : pB.V 0 1 = pA.V 0 1 := by linarith
  -- state (0,0)
  rw [hV10, hV01] at B00
  have hP : 0 < pA.V 1 0 := by linarith
  have hQ : pA.V 0 1 < pA.V 1 0 := by linarith
  obtain ⟨hV00, he00⟩ := bellman00_pair hr hP hQ A00 B00
  -- assemble
  have hE : pA.e = pB.e := by
    funext k l
    fin_cases k <;> fin_cases l
    · exact he00
    · exact hy.symm
    · exact hx
    · exact he11
  have hV : pA.V = pB.V := by
    funext k l
    fin_cases k <;> fin_cases l
    · exact hV00
    · exact hV01.symm
    · exact hV10.symm
    · exact hV11
  exact Profile.ext hE hV

/-- For `r > 0`: `(pA, pB)` is an MPE iff `pA = pB` and `pA` is a symmetric MPE (`IsSymMPE`). -/
theorem isMPE_iff {r : ℝ} (hr : 0 < r) {pA pB : Profile} :
    IsMPE r pA pB ↔ pA = pB ∧ IsSymMPE r pA := by
  constructor
  · intro h
    have e := h.eq hr
    subst e
    exact ⟨rfl, isMPE_self_iff.1 h⟩
  · rintro ⟨rfl, h⟩
    exact isMPE_self_iff.2 h

/-- **Footnote to Section `sec:bench` ("the game admits only a symmetric equilibrium"), with
Proposition `prop:pub`.** For every discount rate `r > 0` (normalization `v = a = 1`), the
complete-information patent race has exactly one Markov perfect equilibrium `(pA, pB)` in the
HJB sense (`IsMPE`, each firm's Bellman equation `eq:bench:maxe` imposed separately, no symmetry
assumed), and every MPE is symmetric: `pA = pB`, i.e. firm A's value and effort in state `(k,l)`
equal firm B's in state `(l,k)`, and `pA` is the symmetric MPE of Proposition 1 `prop:pub`.
Assumed: only `r > 0`. -/
theorem only_symmetric_mpe {r : ℝ} (hr : 0 < r) :
    (∃! q : Profile × Profile, IsMPE r q.1 q.2) ∧
      ∀ pA pB : Profile, IsMPE r pA pB → pA = pB ∧ IsSymMPE r pA := by
  refine ⟨?_, fun pA pB h => (isMPE_iff hr).1 h⟩
  obtain ⟨p, hp, hu⟩ := exists_unique_isSymMPE hr
  refine ⟨(p, p), (isMPE_iff hr).2 ⟨rfl, hp⟩, ?_⟩
  rintro ⟨qA, qB⟩ hq
  dsimp only at hq
  obtain ⟨rfl, hs⟩ := (isMPE_iff hr).1 hq
  rw [hu qA hs]

/-! ### Strategy level: no profitable stationary Markov deviation -/

/-- **Equilibrium in stationary Markov strategies, possibly asymmetric.** `σA, σB ≥ 0`, and no
stationary Markov deviation `σ' ≥ 0` of either firm raises that firm's payoff (first-step formula
`payoff`, own/rival coordinates) in any state while the rival keeps its strategy. With
`σA = σB` this is `IsSymMarkovEq`. -/
def IsMarkovEq (r : ℝ) (σA σB : Strategy) : Prop :=
  (∀ k l, 0 ≤ σA k l) ∧ (∀ k l, 0 ≤ σB k l) ∧
    (∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoff r σ' σB k l ≤ payoff r σA σB k l) ∧
    ∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoff r σ' σA k l ≤ payoff r σB σA k l

/-- One-shot deviation principle for one firm against a fixed stationary Markov rival `τ ≥ 0`:
`σ ≥ 0` is a best response among stationary Markov strategies in every state iff its payoffs
satisfy the HJB equation `eq:bench:maxe` in every state with the maximum attained at `σ`. -/
theorem bestResponse_iff {r : ℝ} (hr : 0 < r) {σ τ : Strategy} (hσ : ∀ k l, 0 ≤ σ k l)
    (hτ : ∀ k l, 0 ≤ τ k l) :
    (∀ σ' : Strategy, (∀ k l, 0 ≤ σ' k l) → ∀ k l, payoff r σ' τ k l ≤ payoff r σ τ k l) ↔
      ∀ k l : Fin 2, BellmanAt r (vUp (payoff r σ τ) k l) (vDown (payoff r σ τ) k l)
        (payoff r σ τ k l) (τ l k) (σ k l) := by
  rw [forall_bellmanAt_iff]
  simp only [payoff, Matrix.cons_val_one, Matrix.cons_val_zero]
  have s00 := hσ 0 0; have s01 := hσ 0 1; have s10 := hσ 1 0; have s11 := hσ 1 1
  have u00 := hτ 0 0; have u01 := hτ 0 1; have u10 := hτ 1 0; have u11 := hτ 1 1
  constructor
  · intro hbr
    refine ⟨⟨s11, ?_, fun e he => ?_⟩, ⟨s10, ?_, fun e he => ?_⟩, ⟨s01, ?_, fun e he => ?_⟩,
      ⟨s00, ?_, fun e he => ?_⟩⟩
    · have := obj_zero_of_eq (by positivity) (rfl : W11 r σ τ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, σ 0 1], ![σ 1 0, e]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 1 1
      change (e * 1 - 1 / 2 * e ^ 2 + τ 1 1 * 0) / (r + e + τ 1 1) ≤ W11 r σ τ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W10 r σ τ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, σ 0 1], ![e, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 1 0
      change (e * 1 - 1 / 2 * e ^ 2 + τ 0 1 * W11 r σ τ) / (r + e + τ 0 1) ≤ W10 r σ τ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W01 r σ τ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![σ 0 0, e], ![σ 1 0, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 0 1
      change (e * W11 r σ τ - 1 / 2 * e ^ 2 + τ 1 0 * 0) / (r + e + τ 1 0) ≤ W01 r σ τ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
    · have := obj_zero_of_eq (by positivity) (rfl : W00 r σ τ = _).symm
      linear_combination this
    · let σ' : Strategy := ![![e, σ 0 1], ![σ 1 0, σ 1 1]]
      have h := hbr σ' (by intro k l; fin_cases k <;> fin_cases l <;> simp [σ', *]) 0 0
      change (e * W10 r σ τ - 1 / 2 * e ^ 2 + τ 0 0 * W01 r σ τ) / (r + e + τ 0 0)
        ≤ W00 r σ τ at h
      have := obj_nonpos_of_le (by positivity) h
      linear_combination this
  · rintro ⟨B11, B10, B01, B00⟩ σ' hσ'
    have t00 := hσ' 0 0; have t01 := hσ' 0 1; have t10 := hσ' 1 0; have t11 := hσ' 1 1
    have h11 : W11 r σ' τ ≤ W11 r σ τ := by
      apply le_of_obj_nonpos (by positivity)
      have := B11.2.2 (σ' 1 1) t11
      linear_combination this
    have h10 : W10 r σ' τ ≤ W10 r σ τ := by
      apply le_of_obj_nonpos (by positivity)
      have := B10.2.2 (σ' 1 0) t10
      nlinarith [mul_le_mul_of_nonneg_left h11 u01]
    have h01 : W01 r σ' τ ≤ W01 r σ τ := by
      apply le_of_obj_nonpos (by positivity)
      have := B01.2.2 (σ' 0 1) t01
      nlinarith [mul_le_mul_of_nonneg_left h11 t01]
    have h00 : W00 r σ' τ ≤ W00 r σ τ := by
      apply le_of_obj_nonpos (by positivity)
      have := B00.2.2 (σ' 0 0) t00
      nlinarith [mul_le_mul_of_nonneg_left h10 t00, mul_le_mul_of_nonneg_left h01 u00]
    intro k l
    fin_cases k <;> fin_cases l <;> simpa [payoff]

/-- **One-shot deviation principle, two firms.** `(σA, σB)` is an equilibrium in stationary Markov
strategies iff the profiles `(σA, payoff σA σB)` and `(σB, payoff σB σA)` form an MPE in the HJB
sense (`IsMPE`). -/
theorem isMarkovEq_iff {r : ℝ} (hr : 0 < r) {σA σB : Strategy} :
    IsMarkovEq r σA σB ↔ IsMPE r ⟨σA, payoff r σA σB⟩ ⟨σB, payoff r σB σA⟩ := by
  constructor
  · rintro ⟨hA, hB, brA, brB⟩ k l
    exact ⟨(bestResponse_iff hr hA hB).1 brA k l, (bestResponse_iff hr hB hA).1 brB k l⟩
  · intro h
    have hA : ∀ k l, 0 ≤ σA k l := fun k l => (h k l).1.1
    have hB : ∀ k l, 0 ≤ σB k l := fun k l => (h k l).2.1
    exact ⟨hA, hB, (bestResponse_iff hr hA hB).2 fun k l => (h k l).1,
      (bestResponse_iff hr hB hA).2 fun k l => (h k l).2⟩

/-- **Footnote to Section `sec:bench`, stationary-Markov version, with `prop_pub_markov`.** For
every `r > 0` the complete-information race has exactly one equilibrium `(σA, σB)` in stationary
Markov strategies (`IsMarkovEq`: no profitable stationary Markov deviation by either firm in any
state, payoffs by the first-step formula `payoff`; no symmetry assumed), and every such equilibrium
is symmetric: `σA = σB` (firm A's effort in state `(k,l)` equals firm B's in state `(l,k)`), and
`σA` is the symmetric equilibrium of Proposition 1 `prop:pub`. Assumed: only `r > 0`. -/
theorem only_symmetric_markov {r : ℝ} (hr : 0 < r) :
    (∃! q : Strategy × Strategy, IsMarkovEq r q.1 q.2) ∧
      ∀ σA σB : Strategy, IsMarkovEq r σA σB → σA = σB ∧ IsSymMarkovEq r σA := by
  have key : ∀ σA σB : Strategy, IsMarkovEq r σA σB → σA = σB ∧ IsSymMarkovEq r σA := by
    intro σA σB h
    have hE := congrArg Profile.e (((isMarkovEq_iff hr).1 h).eq hr)
    dsimp only at hE
    subst hE
    exact ⟨rfl, h.1, h.2.2.1⟩
  refine ⟨?_, key⟩
  obtain ⟨⟨σ, hσ, hu⟩, -⟩ := prop_pub_markov hr
  refine ⟨(σ, σ), ⟨hσ.1, hσ.1, hσ.2, hσ.2⟩, ?_⟩
  rintro ⟨qA, qB⟩ hq
  dsimp only at hq
  obtain ⟨rfl, hs⟩ := key qA qB hq
  rw [hu qA hs]

end RevealingRR.CompleteInfo
