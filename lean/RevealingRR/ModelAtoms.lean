import RevealingRR.ModelMainPoly2

/-!
# Atoms of revelation in the strategy class (Lemma 1 `lem:instantORnever`)

In `RevStrategy` the revelation part of a strategy is a
finite hazard `G(p)`, so atoms of revelation (a firm holding an unrevealed
breakthrough reveals it with positive probability at one instant) are **excluded by the class**,
and the uniqueness clause of `GameProp12Statement` is uniqueness among atomless strategies. The
paper's proof of Lemma 1 (`lem:instantORnever`) shows that the hazard is finite in
any equilibrium. Here atoms are put into the class, and that argument is a
theorem.

## The extended class (definitions; each a modelling choice, flagged `D‑ATOM`)

* **Strategy** (`RevStrategyAtom`): a `RevStrategy` `(E¹, E⁰, G)` plus an atom function
  `A : [0, 1) → [0, 1]`: when the rival's belief just before date `t` is `x`, a firm holding an
  unrevealed breakthrough reveals it at the instant `t` with probability `A(x)`. `A ≡ 0` is the old
  class (`ofRev`).
* **Bayes** (`BayesPathAtom`, D‑BAYES extended): two belief paths, `pm t` (just before `t`, the
  left limit) and `p t` (at `t`, after the atom). Between atoms the law of motion (equation (15)
  `eq:dotpt:mixed`; right derivative `drift`); at an atom Bayes' rule `p t = postAtom (pm t) (A (pm t))`
  (`Revelation.postAtom`: `x(1 − α)/(1 − xα)`, the belief given that the atom did not
  materialize). Prior `pm 0 = 0`.
* **Payoffs** (`payoffAt`, `payoffUpToAt`, D‑PAY extended): from a date `t` (after the atom at `t`),
  the rival reveals at a later date `u` with probability `π(u) = pm u · A(pm u)` (`atomProb`), and
  the firm then gets the post‑revelation value at the belief `p u`. The survival factor is
  multiplied by `1 − π(u)` at each atom (`survAt`); the payoff is the D‑PAY integral with this
  survival factor plus the sum of the atom terms. With no atoms after `t` they are `payoff`,
  `payoffUpTo` exactly (`payoffAt_eq_payoff`, `payoffUpToAt_eq_payoffUpTo`). The exclusion theorem
  does not use these functionals at all (only the choice at the atom, the option to reveal at once
  and Proposition 9 `prop:NRS`), so it holds however deviations across later atoms are valued.
* **Revealing at an atom** (D‑TIE): if both firms reveal at the same instant, both breakthroughs
  are public and the game is the complete‑information race in state `(1,1)` (value `v11`). So
  revealing at `s`, simultaneously with the rival's possible atom, is worth
  `revealAt = π v11 + (1 − π) V^{1,A}_A(p_s)`; revealing right after the rival's move at `s` is
  worth `revealAfter = π V^{1,B}_A(p_s) + (1 − π) V^{1,A}_A(p_s)`; not revealing at `s` and then
  playing the equilibrium is worth `withholdAt = π V^{1,B}_A(p_s) + (1 − π) v¹_s`. Without an atom
  at `s` (`π = 0`) the first two are `V^{1,A}_A(p_s)`, the third `v¹_s`.
* **Equilibrium** (`IsRevMPBEAtom`, D‑DEV/D‑REV extended): the fields of `IsRevMPBE` with the
  extended payoffs (values `v¹_t`, `v⁰_t` are those at `t` after the atom; deviations: any effort
  path, reveal now, reveal at or right after any later date, or never), plus the **held type's
  choice at an atom** (`atom_reveal`, `atom_withhold`): if it reveals at `t` with positive
  probability, revealing is a best choice at `t⁻` (`withholdAt ≤ revealAt`); if it withholds with
  positive probability, withholding is (`revealAt ≤ withholdAt`). The withholding support condition
  is imposed only when the firm never reveals with certainty at a
  later atom (with such an atom "never reveal" is not in its support). Whole game:
  `IsRevGameMPBEAtom` (D‑POST, post‑revelation subgame unchanged), `IsFullGameMPBEAtom` (with the
  `(1,1)` subgame of P11).

## Results

* `isRevMPBEAtom_ofRev_iff`: **atomless strategies embed with the same payoffs and the same
  equilibrium conditions**: `IsRevMPBEAtom … (ofRev σ) p p v0 v1 ↔ IsRevMPBE … σ p v0 v1`
  (and `pay1_ofRev`, `pay0_ofRev`: the payoffs are D‑PAY's).
* **Lemma 1 `lem:instantORnever` at the payoff level** (`IsRevMPBEAtom.atomProb_eq_zero`): if `v11 < V^{1,B}_A(x)` on
  `[0, 1)`, every atom of an extended equilibrium carries zero mass on the path
  (`pm t · A(pm t) = 0`). Proof (the paper's "waiting gives an informational advantage"):
  at an atom with `pm t > 0`, `A(pm t) > 0` the support condition gives `withholdAt ≤ revealAt`,
  but `revealAt < withholdAt` by `Revelation.atom_wait_gt_reveal_tie`, using only
  `V^{1,A}_A(p_t) ≤ v¹_t` (the option to reveal at once) and `v11 < V^{1,B}_A(p_t)`.
* `IsRevGameMPBEAtom.noAtom` (**the atom‑exclusion theorem**, game level, all `a, v, r > 0`): in
  every MPBE of the extended class, `pm t = 0 ∨ A(pm t) = 0` for all `t ≥ 0`; the needed
  `v11 < V^{1,B}_A` is Proposition 9 `prop:NRS` at the game level (`Main.nrsNec`), not an
  assumption.
  Then `IsRevGameMPBEAtom.toRevGame`: the extended equilibrium **is** an atomless `IsRevGameMPBE`
  with `pm = p`.
* `lemma3_game` (`a = v = 1`): Lemma 1 `lem:instantORnever` in full for the extended class: no atom carries mass, the
  belief is continuous and non‑decreasing, `G(p_t) ≤ E⁰(p_t) − p_t E¹(p_t)`, and either the path is
  an equilibrium path other than instant revelation (`IsEqPath`) in which a firm reveals with
  probability `< 1` at every date (`G(p_t) < E⁰(p_t)`), or it is instant revelation (`p ≡ 0`,
  `G(0) = E⁰(0)`, `IsIREq`) — a finite hazard at belief `0`, where no breakthrough is held.
* `gameProp12Atom : GameProp12Statement → GameProp12AtomStatement` and
  `gameProp12GeneralAtom : GameProp12GeneralStatement → GameProp12GeneralAtomStatement`:
  **Proposition 8 (`nprop:alleq`) for the class with atoms** (at `a = v = 1` with `v11C`; and for all
  `a, v, r > 0` with the `(1,1)` subgame): existence, uniqueness (now also of `pm`), the
  classification, and the new clause "no atom carries mass, `pm = p`". Certificate corollaries:
  `gameProp12Atom_poly`, `gameProp12GeneralAtom_poly`.

## Scope

Atoms are added **before the first revelation** (Lemma 1 `lem:instantORnever`'s subject). The post‑revelation subgame
keeps D‑POST's hazard `GB` for the second revelation (the class of Proposition 9 `prop:NRS`); an
atom there would be excluded by its "B strictly prefers withholding at every history", but proving
it needs the P7 comparison argument with the extended payoff for `A` (`A`'s value jumps to `v11` at `B`'s atom);
`ModelAtomsPost.lean` gives it (`IsPostRevMPBEAtom.noAtom`, for isolated atoms).

## Premises

The definitions D‑PAY … D‑POST of `ModelInterface.lean` and D‑ATOM, D‑TIE above. The
atom‑exclusion theorem uses `Revelation.atom_wait_gt_reveal_tie` and `Main.nrsNec` (P7.1, proved);
`lemma3_game` adds `postValues`, `Main.subgameValues`, `Main.revNec` (proved); `gameProp12Atom`
and `gameProp12GeneralAtom` add exactly `GameProp12Statement`, resp. `GameProp12GeneralStatement`;
the `_poly` corollaries take the eight certificates of `Unconditional.prop_alleq_poly`.
-/

namespace RevealingRR.Model.Atoms

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (MarkovBeliefPath drift postAtom)
open RevealingRR.MainTheorem (PiecewiseCont IsEqPath IsIREq)

noncomputable section

/-! ## Strategies with atoms and Bayes updating at an atom -/

/-- **D‑ATOM.** A symmetric Markov strategy before any revelation, with atoms: the efforts and the
revelation hazard `G` of `RevStrategy` (D‑REV), and the atom function `A`: a firm holding an
unrevealed breakthrough reveals it at the instant `t` with probability `A(x)` when the rival's
belief just before `t` is `x` (`lem:instantORnever`, the case `g = +∞`). -/
structure RevStrategyAtom extends RevStrategy where
  /-- Atom: probability of revealing a held breakthrough at an instant, given the belief before. -/
  A : ℝ → ℝ

/-- An atomless strategy as a strategy with atoms (`A ≡ 0`). -/
def ofRev (σ : RevStrategy) : RevStrategyAtom := { toRevStrategy := σ, A := fun _ => 0 }

/-- Probability, from a firm's perspective just before date `s`, that the rival reveals at the
instant `s`: the rival holds an unrevealed breakthrough with probability `pm s` (the belief before
`s`) and reveals it with probability `A (pm s)`. Zero except at atoms. -/
def atomProb (σ : RevStrategyAtom) (pm : ℝ → ℝ) (s : ℝ) : ℝ := pm s * σ.A (pm s)

/-- **D‑BAYES with atoms.** Belief paths of the pre‑revelation phase from the prior `0`: `p t` is
the belief at `t` (after the atom at `t`, if any), `pm t` the belief just before `t` (the left
limit). Between atoms `p` follows `eq:dotpt:mixed` (right derivative `drift`, as in
`MarkovBeliefPath`); at an atom Bayes' rule given that the atom did not materialize, `p t = postAtom (pm t) (A (pm t))`
(`Revelation.postAtom`). The bounds `pm < 1` are harmless, as `p < 1`. -/
structure BayesPathAtom (σ : RevStrategyAtom) (p pm : ℝ → ℝ) : Prop where
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt p (drift σ.E0 σ.E1 σ.G (p t)) (Ici t) t
  left_lim : ∀ t, 0 < t → Tendsto p (𝓝[<] t) (𝓝 (pm t))
  init : pm 0 = 0
  jump : ∀ t, 0 ≤ t → p t = postAtom (pm t) (σ.A (pm t))
  nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  lt_one : ∀ t, 0 ≤ t → p t < 1
  pm_nonneg : ∀ t, 0 ≤ t → 0 ≤ pm t
  pm_lt_one : ∀ t, 0 ≤ t → pm t < 1

/-! ## The payoff functional with the rival's atoms -/

/-- Survival through the rival's atoms in the open interval `(t, s)`: the product of `1 − π(u)`
over the dates `u ∈ (t, s)` with `π(u) ≠ 0` (countably many on any path with left limits). -/
def survAt (pa : ℝ → ℝ) (t s : ℝ) : ℝ :=
  ∏' u : {u : ℝ // t < u ∧ u < s ∧ pa u ≠ 0}, (1 - pa u)

/-- **D‑PAY with atoms.** Expected discounted payoff from date `t` (after the atom at `t`) of a firm
using the effort path `e` (never revealing), when, besides the hazards of D‑PAY, the rival reveals
at the instant `u > t` with probability `pa u` (given no revelation before), after which the firm
gets `Jat u`: `∫_t^∞ exp(−∫_t^s (r + e + h)) S(t, s) [U e − a e²/2 + J] ds +
Σ_{u > t} exp(−∫_t^u (r + e + h)) S(t, u) pa(u) Jat(u)`, with `S = survAt pa`. -/
def payoffAt (a r : ℝ) (U J h e pa Jat : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Ioi t, disc (exitRate r h e) t s * survAt pa t s * flow a U J e s) +
    ∑' u : {u : ℝ // t < u ∧ pa u ≠ 0},
      disc (exitRate r h e) t u * survAt pa t u * pa u * Jat u

/-- `payoffAt` up to the date `T`, with the value `V` received just before `T` (before the atom at
`T`): rival atoms in `(t, T)` only. -/
def payoffUpToAt (a r : ℝ) (U J h e pa Jat : ℝ → ℝ) (t T V : ℝ) : ℝ :=
  (∫ s in t..T, disc (exitRate r h e) t s * survAt pa t s * flow a U J e s) +
    (∑' u : {u : ℝ // t < u ∧ u < T ∧ pa u ≠ 0},
      disc (exitRate r h e) t u * survAt pa t u * pa u * Jat u) +
    disc (exitRate r h e) t T * survAt pa t T * V

/-- Payoff of a firm in state 1 (never revealing, effort `e`) before any revelation, against the
strategy `σ` with atoms: as `revWithhold`'s functional (rival patents at `p E¹(p)`, reveals at
hazard `G(p)` for `V^{1,B}_A(p)`), plus the rival's atoms, after which it gets `V^{1,B}_A(p_u)`. -/
def pay1 (a v r : ℝ) (VB1 : ℝ → ℝ) (σ : RevStrategyAtom) (p pm e : ℝ → ℝ) (t : ℝ) : ℝ :=
  payoffAt a r (fun _ => v) (revJ1 VB1 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e
    (atomProb σ pm) (fun u => VB1 (p u)) t

/-- `pay1` up to `T`, with the value `V` just before `T` (a deviation that reveals at `T`). -/
def pay1UpTo (a v r : ℝ) (VB1 : ℝ → ℝ) (σ : RevStrategyAtom) (p pm e : ℝ → ℝ) (t T V : ℝ) : ℝ :=
  payoffUpToAt a r (fun _ => v) (revJ1 VB1 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e
    (atomProb σ pm) (fun u => VB1 (p u)) t T V

/-- Payoff of a firm in state 0 (effort `e`, up‑value `W`) before any revelation, against `σ`
with atoms; after the rival's revelation it gets `V^{0,B}_A`. -/
def pay0 (a r : ℝ) (VB0 W : ℝ → ℝ) (σ : RevStrategyAtom) (p pm e : ℝ → ℝ) (t : ℝ) : ℝ :=
  payoffAt a r W (revJ0 VB0 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e (atomProb σ pm)
    (fun u => VB0 (p u)) t

/-- **D‑TIE.** Value, just before `s`, of revealing at the instant `s`, simultaneously with the
rival's possible atom: if the rival reveals too (probability `π`), both breakthroughs are public,
the complete‑information race in state `(1,1)` (value `v11`); otherwise the post‑revelation subgame
at the rival's belief `p_s`: `π v11 + (1 − π) V^{1,A}_A(p_s)`. -/
def revealAt (v11 : ℝ) (VA : ℝ → ℝ) (σ : RevStrategyAtom) (p pm : ℝ → ℝ) (s : ℝ) : ℝ :=
  atomProb σ pm s * v11 + (1 - atomProb σ pm s) * VA (p s)

/-- Value, just before `s`, of revealing right after the rival's move at `s`:
`π V^{1,B}_A(p_s) + (1 − π) V^{1,A}_A(p_s)` (the limit of revealing at `s + Δ`, `Δ ↘ 0`). -/
def revealAfter (VA VB1 : ℝ → ℝ) (σ : RevStrategyAtom) (p pm : ℝ → ℝ) (s : ℝ) : ℝ :=
  atomProb σ pm s * VB1 (p s) + (1 - atomProb σ pm s) * VA (p s)

/-- Value, just before `s`, of not revealing at `s` and then playing the equilibrium (value `v¹_s`
after the atom): `π V^{1,B}_A(p_s) + (1 − π) v¹_s`. -/
def withholdAt (VB1 : ℝ → ℝ) (σ : RevStrategyAtom) (p pm v1 : ℝ → ℝ) (s : ℝ) : ℝ :=
  atomProb σ pm s * VB1 (p s) + (1 - atomProb σ pm s) * v1 s

/-! ## Equilibrium with atoms -/

/-- **Symmetric MPBE of the optional‑revelation game before any revelation, strategies with atoms**
(D‑ATOM; `lem:instantORnever`). Given the post‑revelation values
`VA VB1 VB0` (functions of the belief at revelation) and the `(1,1)` value `v11` (D‑TIE). `p`,
`pm`: belief after / just before each date; `v1`, `v0`: values at `t` after the atom at `t`.
* regularity and Bayes as in `IsRevMPBE` (`G` piecewise continuous, D‑LIP), `A ∈ [0, 1]`, and
  `BayesPathAtom`;
* state 1: no deviation beats `v1 t`: any effort path never revealing (`opt1`), revealing now
  (`option`), revealing at a later date `s`, at the instant (`opt1_reveal`) or right after the
  rival's move (`opt1_revealAfter`); support of the hazard (`supp_reveal`, as in `IsRevMPBE`) and of
  withholding (`supp_withhold`; required only if the firm never reveals
  with certainty at a later atom, since then "never reveal" is not in its support);
* the held type's choice at an atom (`t⁻`): revealing at `t` (with probability `A(pm t) > 0`) is a
  best choice (`atom_reveal`), as is withholding when `A(pm t) < 1` (`atom_withhold`); only when a
  breakthrough is held with positive probability (`pm t > 0`);
* state 0: value of the equilibrium effort (`val0`), no deviation with any continuation `W ≤ v1`
  (`opt0`).
With `A ≡ 0` this is `IsRevMPBE` (`isRevMPBEAtom_ofRev_iff`). -/
structure IsRevMPBEAtom (a v r v11 : ℝ) (VA VB1 VB0 : ℝ → ℝ) (σ : RevStrategyAtom)
    (p pm v0 v1 : ℝ → ℝ) : Prop where
  adm1 : AdmissiblePath (σ.E1 ∘ p)
  adm0 : AdmissiblePath (σ.E0 ∘ p)
  admG : AdmissiblePath (σ.G ∘ p)
  G_pw : PiecewiseCont σ.G
  lipAtZero : ∃ L δ : ℝ, 0 < δ ∧
    ∀ x ∈ Ico (0 : ℝ) δ, |(σ.E0 x - σ.G x) - (σ.E0 0 - σ.G 0)| ≤ L * x
  A_mem : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ σ.A x ∧ σ.A x ≤ 1
  bayes : BayesPathAtom σ p pm
  opt1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → pay1 a v r VB1 σ p pm e t ≤ v1 t
  option : ∀ t, 0 ≤ t → VA (p t) ≤ v1 t
  opt1_reveal : ∀ t, 0 ≤ t → ∀ e s, AdmissiblePath e → t < s →
    pay1UpTo a v r VB1 σ p pm e t s (revealAt v11 VA σ p pm s) ≤ v1 t
  opt1_revealAfter : ∀ t, 0 ≤ t → ∀ e s, AdmissiblePath e → t < s →
    pay1UpTo a v r VB1 σ p pm e t s (revealAfter VA VB1 σ p pm s) ≤ v1 t
  atom_reveal : ∀ t, 0 ≤ t → 0 < pm t → 0 < σ.A (pm t) →
    withholdAt VB1 σ p pm v1 t ≤ revealAt v11 VA σ p pm t
  atom_withhold : ∀ t, 0 ≤ t → 0 < pm t → σ.A (pm t) < 1 →
    revealAt v11 VA σ p pm t ≤ withholdAt VB1 σ p pm v1 t
  supp_reveal : ∀ t, 0 ≤ t → 0 < σ.G (p t) → VA (p t) = v1 t
  supp_withhold : ∀ t, 0 ≤ t → (σ.G (p t) < σ.E0 (p t) ∨ 0 < p t) →
    (∀ u, t < u → 0 < pm u → σ.A (pm u) < 1) → pay1 a v r VB1 σ p pm (σ.E1 ∘ p) t = v1 t
  val0 : ∀ t, 0 ≤ t → v0 t = pay0 a r VB0 v1 σ p pm (σ.E0 ∘ p) t
  opt0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1 s) →
    pay0 a r VB0 W σ p pm e t ≤ v0 t

/-- **D‑POST with atoms before the first revelation.** Symmetric MPBE of the optional‑revelation
game: the post‑revelation subgame as in `IsRevGameMPBE` (one strategy `τ`, an equilibrium path for
every prior), and the pre‑revelation equilibrium with atoms evaluated at the subgame values at their
date `0`, with the tie value `v11`. -/
structure IsRevGameMPBEAtom (a v r v11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath)
    (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ) : Prop where
  post_eq : ∀ ph, 0 ≤ ph → ph < 1 →
    IsPostRevMPBE a v r ph v11 τ (post ph).p (post ph).v1A (post ph).v1B (post ph).v0B
  pre_eq : IsRevMPBEAtom a v r v11 (fun ph => (post ph).v1A 0) (fun ph => (post ph).v1B 0)
    (fun ph => (post ph).v0B 0) σ p pm v0 v1

/-- **Whole game with the `(1,1)` subgame (P11) and atoms before the first revelation**: the
`(1,1)` Markov equilibrium `e11` (`IsMPE11`) and `IsRevGameMPBEAtom` with `v11` its D‑PAY value. -/
structure IsFullGameMPBEAtom (a v r e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath)
    (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ) : Prop where
  eq11 : IsMPE11 a v r e11 e11
  game : IsRevGameMPBEAtom a v r (val11 a v r e11 e11) τ post σ p pm v0 v1

/-! ## Statements: Proposition 8 `nprop:alleq` for the class with atoms -/

/-- **Proposition 8 (`nprop:alleq`) for the game with atoms of revelation** (`a = v = 1`, `r = ρ`,
`(1,1)` value `v11C ρ`; counterpart of `GameProp12Statement`): for every `ρ > 0` an MPBE exists; any
two coincide on the pre‑revelation path (`p_t`, `pm_t`, `G(p_t)`, `v⁰_t`, `v¹_t`) and in the
subgame values; in every MPBE **no atom carries mass** (`π_t = pm_t A(pm_t) = 0`, `pm = p`:
`lem:instantORnever`, "the hazard rate is finite"), and the type is no revelation for `ρ ≤ ρ_N`,
mixed for `ρ_N < ρ < ρ_I`, instant revelation for `ρ ≥ ρ_I`. -/
def GameProp12AtomStatement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ ρ, 0 < ρ →
      (∃ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ),
        IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ post σ p pm v0 v1) ∧
      (∀ (τ τ' : PostRevStrategy) (post post' : ℝ → PostPath) (σ σ' : RevStrategyAtom)
        (p pm v0 v1 p' pm' v0' v1' : ℝ → ℝ),
        IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ post σ p pm v0 v1 →
        IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ' post' σ' p' pm' v0' v1' →
          (∀ t, 0 ≤ t → p t = p' t ∧ pm t = pm' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧
            v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ),
        IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ post σ p pm v0 v1 →
          (∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t) ∧
          (ρ ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < ρ → ρ < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ ρ → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

/-- **Proposition 8 (`nprop:alleq`) for all parameters, whole game with the `(1,1)` subgame, strategies
with atoms** (counterpart of `GameProp12GeneralStatement`): as `GameProp12AtomStatement`, for every
`a, v, r > 0`, regimes decided by `ρ = a r / v`, with uniqueness of the `(1,1)` effort. -/
def GameProp12GeneralAtomStatement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ a v r : ℝ, 0 < a → 0 < v → 0 < r →
      (∃ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) ∧
      (∀ (e11 e11' : ℝ) (τ τ' : PostRevStrategy) (post post' : ℝ → PostPath)
        (σ σ' : RevStrategyAtom) (p pm v0 v1 p' pm' v0' v1' : ℝ → ℝ),
        IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1 →
        IsFullGameMPBEAtom a v r e11' τ' post' σ' p' pm' v0' v1' →
          e11 = e11' ∧
          (∀ t, 0 ≤ t → p t = p' t ∧ pm t = pm' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧
            v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (e11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1 →
          (∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t) ∧
          (a * r / v ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < a * r / v → a * r / v < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ a * r / v → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

/-! ## Without atoms the extended payoffs are D‑PAY -/

/-- No atom in `(t, ∞)`: no survival factor. -/
theorem survAt_eq_one {pa : ℝ → ℝ} {t : ℝ} (h : ∀ u, t < u → pa u = 0) (s : ℝ) :
    survAt pa t s = 1 := by
  have : IsEmpty {u : ℝ // t < u ∧ u < s ∧ pa u ≠ 0} := ⟨fun u => u.2.2.2 (h u u.2.1)⟩
  unfold survAt
  exact tprod_empty

/-- No atom in `(t, ∞)`: `payoffAt` is D‑PAY's `payoff`. -/
theorem payoffAt_eq_payoff {a r : ℝ} {U J h e pa Jat : ℝ → ℝ} {t : ℝ}
    (hpa : ∀ u, t < u → pa u = 0) : payoffAt a r U J h e pa Jat t = payoff a r U J h e t := by
  have : IsEmpty {u : ℝ // t < u ∧ pa u ≠ 0} := ⟨fun u => u.2.2 (hpa u u.2.1)⟩
  unfold payoffAt payoff
  rw [tsum_empty, add_zero]
  simp only [survAt_eq_one hpa, mul_one]

/-- No atom in `(t, ∞)`: `payoffUpToAt` is D‑PAY's `payoffUpTo`. -/
theorem payoffUpToAt_eq_payoffUpTo {a r : ℝ} {U J h e pa Jat : ℝ → ℝ} {t T V : ℝ}
    (hpa : ∀ u, t < u → pa u = 0) :
    payoffUpToAt a r U J h e pa Jat t T V = payoffUpTo a r U J h e t T V := by
  have : IsEmpty {u : ℝ // t < u ∧ u < T ∧ pa u ≠ 0} := ⟨fun u => u.2.2.2 (hpa u u.2.1)⟩
  unfold payoffUpToAt payoffUpTo
  rw [tsum_empty, add_zero]
  simp only [survAt_eq_one hpa, mul_one]

section Reductions

variable {a v r v11 : ℝ} {VA VB1 VB0 : ℝ → ℝ} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}

/-- No atom on the path after `t ≥ 0`: `pay1` is the D‑PAY payoff of `IsRevMPBE.opt1`. -/
theorem pay1_eq {t : ℝ} (ht : 0 ≤ t) (h0 : ∀ s, 0 ≤ s → atomProb σ pm s = 0) (e : ℝ → ℝ) :
    pay1 a v r VB1 σ p pm e t =
      payoff a r (fun _ => v) (revJ1 VB1 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e t :=
  payoffAt_eq_payoff fun u hu => h0 u (ht.trans hu.le)

/-- No atom on the path after `t ≥ 0`: `pay1UpTo` is D‑PAY's `payoffUpTo`. -/
theorem pay1UpTo_eq {t : ℝ} (ht : 0 ≤ t) (h0 : ∀ s, 0 ≤ s → atomProb σ pm s = 0)
    (e : ℝ → ℝ) (T V : ℝ) :
    pay1UpTo a v r VB1 σ p pm e t T V =
      payoffUpTo a r (fun _ => v) (revJ1 VB1 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e
        t T V :=
  payoffUpToAt_eq_payoffUpTo fun u hu => h0 u (ht.trans hu.le)

/-- No atom on the path after `t ≥ 0`: `pay0` is the D‑PAY payoff of `IsRevMPBE.val0`. -/
theorem pay0_eq {t : ℝ} (ht : 0 ≤ t) (h0 : ∀ s, 0 ≤ s → atomProb σ pm s = 0) (W e : ℝ → ℝ) :
    pay0 a r VB0 W σ p pm e t =
      payoff a r W (revJ0 VB0 σ.toRevStrategy p) (revHaz σ.toRevStrategy p) e t :=
  payoffAt_eq_payoff fun u hu => h0 u (ht.trans hu.le)

/-- Without an atom at `s`, revealing at `s` (or right after) is worth `V^{1,A}_A(p_s)`. -/
theorem revealAt_of_zero {s : ℝ} (h : atomProb σ pm s = 0) :
    revealAt v11 VA σ p pm s = VA (p s) := by
  simp [revealAt, h]

theorem revealAfter_of_zero {s : ℝ} (h : atomProb σ pm s = 0) :
    revealAfter VA VB1 σ p pm s = VA (p s) := by
  simp [revealAfter, h]

theorem withholdAt_of_zero {s : ℝ} (h : atomProb σ pm s = 0) :
    withholdAt VB1 σ p pm v1 s = v1 s := by
  simp [withholdAt, h]

/-- `π = pm · A(pm) = 0` means: no breakthrough is held (`pm = 0`) or no atom (`A(pm) = 0`); then
the belief does not jump. -/
theorem jump_of_zero (H : BayesPathAtom σ p pm) {t : ℝ} (ht : 0 ≤ t)
    (h : atomProb σ pm t = 0) : pm t = p t := by
  rw [H.jump t ht]
  rcases mul_eq_zero.1 h with h | h
  · rw [h]; simp [postAtom]
  · rw [h]; simp [postAtom]

/-- **Bayes without atoms.** If no atom carries mass, the extended belief path is a
`MarkovBeliefPath` (continuous: right‑continuous by the right derivative, and its left limits are
its values). -/
theorem BayesPathAtom.toMarkov (H : BayesPathAtom σ p pm)
    (h0 : ∀ s, 0 ≤ s → atomProb σ pm s = 0) : MarkovBeliefPath p σ.E0 σ.E1 σ.G := by
  have hpm : ∀ t, 0 ≤ t → pm t = p t := fun t ht => jump_of_zero H ht (h0 t ht)
  have hp0 : p 0 = 0 := by rw [← hpm 0 le_rfl, H.init]
  refine ⟨fun t ht => ?_, fun t ht => H.deriv t ht, hp0, fun t ht => H.nonneg t ht,
    fun t ht => H.lt_one t ht⟩
  have hr : ContinuousWithinAt p (Ici t) t := (H.deriv t ht).continuousWithinAt
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with h | h
  · subst h; exact hr
  · have hl : ContinuousWithinAt p (Iio t) t := by
      have := H.left_lim t h
      rwa [hpm t h.le] at this
    exact (continuousAt_iff_continuous_left_right.2
      ⟨continuousWithinAt_Iio_iff_Iic.1 hl, hr⟩).continuousWithinAt

/-- **Reduction.** An extended pre‑revelation equilibrium in which no atom carries mass on the path
is an `IsRevMPBE` of the atomless class (same paths, same values), and `pm = p`. -/
theorem IsRevMPBEAtom.toRev (H : IsRevMPBEAtom a v r v11 VA VB1 VB0 σ p pm v0 v1)
    (h0 : ∀ s, 0 ≤ s → atomProb σ pm s = 0) :
    IsRevMPBE a v r VA VB1 VB0 σ.toRevStrategy p v0 v1 ∧ ∀ t, 0 ≤ t → pm t = p t := by
  have hpm : ∀ t, 0 ≤ t → pm t = p t := fun t ht => jump_of_zero H.bayes ht (h0 t ht)
  refine ⟨⟨H.adm1, H.adm0, H.admG, H.G_pw, H.lipAtZero, H.bayes.toMarkov h0, ?_, ?_,
    H.supp_reveal, ?_, ?_, ?_⟩, hpm⟩
  · intro t ht e he
    rw [← pay1_eq ht h0]; exact H.opt1 t ht e he
  · intro t ht e s he hts
    rcases eq_or_lt_of_le hts with h | h
    · subst h; rw [Payoff.payoffUpTo_self]; exact H.option t ht
    · have := H.opt1_reveal t ht e s he h
      rwa [pay1UpTo_eq ht h0, revealAt_of_zero (h0 s (ht.trans h.le))] at this
  · intro t ht hc
    have hA : ∀ u, t < u → 0 < pm u → σ.A (pm u) < 1 := fun u hu hpos => by
      have h := h0 u (ht.trans hu.le)
      unfold atomProb at h
      rw [(mul_eq_zero.1 h).resolve_left hpos.ne']
      exact zero_lt_one
    have := H.supp_withhold t ht hc hA
    rwa [pay1_eq ht h0] at this
  · intro t ht
    rw [← pay0_eq ht h0]; exact H.val0 t ht
  · intro t ht e W he hW hWv
    rw [← pay0_eq ht h0]; exact H.opt0 t ht e W he hW hWv

end Reductions

/-! ## Atomless strategies embed (same payoffs, same equilibrium conditions) -/

section Embedding

variable {a v r v11 : ℝ} {VA VB1 VB0 : ℝ → ℝ} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}

theorem atomProb_ofRev (pm : ℝ → ℝ) (s : ℝ) : atomProb (ofRev σ) pm s = 0 := by
  simp [atomProb, ofRev]

/-- An atomless strategy has the D‑PAY payoffs in state 1. -/
theorem pay1_ofRev (e : ℝ → ℝ) (t : ℝ) :
    pay1 a v r VB1 (ofRev σ) p p e t =
      payoff a r (fun _ => v) (revJ1 VB1 σ p) (revHaz σ p) e t :=
  payoffAt_eq_payoff fun u _ => atomProb_ofRev p u

/-- An atomless strategy has the D‑PAY payoffs in state 0. -/
theorem pay0_ofRev (W e : ℝ → ℝ) (t : ℝ) :
    pay0 a r VB0 W (ofRev σ) p p e t = payoff a r W (revJ0 VB0 σ p) (revHaz σ p) e t :=
  payoffAt_eq_payoff fun u _ => atomProb_ofRev p u

theorem pay1UpTo_ofRev (e : ℝ → ℝ) (t T V : ℝ) :
    pay1UpTo a v r VB1 (ofRev σ) p p e t T V =
      payoffUpTo a r (fun _ => v) (revJ1 VB1 σ p) (revHaz σ p) e t T V :=
  payoffUpToAt_eq_payoffUpTo fun u _ => atomProb_ofRev p u

/-- An atomless belief path is an extended one with `pm = p` (`postAtom x 0 = x`). -/
theorem bayesPathAtom_ofRev (H : MarkovBeliefPath p σ.E0 σ.E1 σ.G) :
    BayesPathAtom (ofRev σ) p p where
  deriv t ht := H.deriv t ht
  left_lim t ht :=
    ((H.cont t (mem_Ici.2 ht.le)).continuousAt (Ici_mem_nhds ht)).tendsto.mono_left
      nhdsWithin_le_nhds
  init := H.init
  jump t _ := by simp [ofRev, postAtom]
  nonneg t ht := H.nonneg t ht
  lt_one t ht := H.lt_one t ht
  pm_nonneg t ht := H.nonneg t ht
  pm_lt_one t ht := H.lt_one t ht

/-- **Embedding.** Every pre‑revelation equilibrium of the atomless class is one of the extended
class (`A ≡ 0`, `pm = p`), for any tie value `v11`. -/
theorem isRevMPBE_toAtom (H : IsRevMPBE a v r VA VB1 VB0 σ p v0 v1) (v11 : ℝ) :
    IsRevMPBEAtom a v r v11 VA VB1 VB0 (ofRev σ) p p v0 v1 where
  adm1 := H.adm1
  adm0 := H.adm0
  admG := H.admG
  G_pw := H.G_pw
  lipAtZero := H.lipAtZero
  A_mem _ _ := ⟨le_rfl, zero_le_one⟩
  bayes := bayesPathAtom_ofRev H.bayes
  opt1 t ht e he := by rw [pay1_ofRev]; exact H.opt1 t ht e he
  option t ht := by
    have := H.opt1_reveal t ht (fun _ => 0) t (Model.admissible_const le_rfl) le_rfl
    rwa [Payoff.payoffUpTo_self] at this
  opt1_reveal t ht e s he hts := by
    rw [pay1UpTo_ofRev, revealAt_of_zero (atomProb_ofRev p s)]
    exact H.opt1_reveal t ht e s he hts.le
  opt1_revealAfter t ht e s he hts := by
    rw [pay1UpTo_ofRev, revealAfter_of_zero (atomProb_ofRev p s)]
    exact H.opt1_reveal t ht e s he hts.le
  atom_reveal _ _ _ h := by simp [ofRev] at h
  atom_withhold t ht _ _ := by
    rw [revealAt_of_zero (atomProb_ofRev p t), withholdAt_of_zero (atomProb_ofRev p t)]
    have := H.opt1_reveal t ht (fun _ => 0) t (Model.admissible_const le_rfl) le_rfl
    rwa [Payoff.payoffUpTo_self] at this
  supp_reveal := H.supp_reveal
  supp_withhold t ht hc _ := by rw [pay1_ofRev]; exact H.supp_withhold t ht hc
  val0 t ht := by rw [pay0_ofRev]; exact H.val0 t ht
  opt0 t ht e W he hW hWv := by rw [pay0_ofRev]; exact H.opt0 t ht e W he hW hWv

/-- **Atomless strategies embed with the same payoffs and the same equilibrium conditions**:
for `A ≡ 0` and `pm = p`, the extended equilibrium is exactly the
atomless one. -/
theorem isRevMPBEAtom_ofRev_iff :
    IsRevMPBEAtom a v r v11 VA VB1 VB0 (ofRev σ) p p v0 v1 ↔ IsRevMPBE a v r VA VB1 VB0 σ p v0 v1 :=
  ⟨fun H => (H.toRev fun s _ => atomProb_ofRev p s).1, fun H => isRevMPBE_toAtom H v11⟩

/-- Embedding of the whole game. -/
theorem isRevGameMPBE_toAtom {τ : PostRevStrategy} {post : ℝ → PostPath}
    (H : IsRevGameMPBE a v r v11 τ post σ p v0 v1) :
    IsRevGameMPBEAtom a v r v11 τ post (ofRev σ) p p v0 v1 :=
  ⟨H.post_eq, isRevMPBE_toAtom H.pre_eq v11⟩

/-- Embedding of the whole game with the `(1,1)` subgame. -/
theorem isFullGameMPBE_toAtom {e11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath}
    (H : IsFullGameMPBE a v r e11 τ post σ p v0 v1) :
    IsFullGameMPBEAtom a v r e11 τ post (ofRev σ) p p v0 v1 :=
  ⟨H.eq11, isRevGameMPBE_toAtom H.game⟩

end Embedding

/-! ## Lemma 1 `lem:instantORnever`: no atom carries mass in equilibrium -/

section Exclusion

variable {a v r v11 : ℝ} {VA VB1 VB0 : ℝ → ℝ} {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}

/-- **Lemma `lem:instantORnever`, the infinite‑hazard case, at the payoff level.** In an
extended pre‑revelation equilibrium, if the tie value is below the value of the unrevealed firm
after the rival's revelation (`v11 < V^{1,B}_A(x)` on `[0, 1)`; Proposition 9 `prop:NRS`), no
atom carries mass on the path: `pm t · A(pm t) = 0`. At an atom with `pm t > 0`, `A(pm t) > 0` the
held type must find revealing at `t` optimal (`atom_reveal`), but waiting for the rival's move is
strictly better (`Revelation.atom_wait_gt_reveal_tie`): if the rival reveals too, waiting yields
`V^{1,B}_A(p_t)` instead of `v11`; otherwise it keeps the option `V^{1,A}_A(p_t) ≤ v¹_t`. -/
theorem IsRevMPBEAtom.atomProb_eq_zero (H : IsRevMPBEAtom a v r v11 VA VB1 VB0 σ p pm v0 v1)
    (hB : ∀ x ∈ Ico (0 : ℝ) 1, v11 < VB1 x) {t : ℝ} (ht : 0 ≤ t) : atomProb σ pm t = 0 := by
  have hm0 := H.bayes.pm_nonneg t ht
  have hm1 := H.bayes.pm_lt_one t ht
  obtain ⟨hA0, hA1⟩ := H.A_mem (pm t) ⟨hm0, hm1⟩
  by_contra hne
  have hpos : 0 < pm t := lt_of_le_of_ne hm0 fun h => hne (by simp [atomProb, ← h])
  have hApos : 0 < σ.A (pm t) := lt_of_le_of_ne hA0 fun h => hne (by simp [atomProb, ← h])
  have hlt := Revelation.atom_wait_gt_reveal_tie hpos hm1.le hApos hA1
    (hB (p t) ⟨H.bayes.nonneg t ht, H.bayes.lt_one t ht⟩) (H.option t ht)
  have hle := H.atom_reveal t ht hpos hApos
  unfold withholdAt revealAt atomProb at hle
  linarith

/-- **The atom‑exclusion theorem** (`lem:instantORnever`: "the hazard rate is finite", at the game
level, all `a, v, r > 0`). In every MPBE of the game with atoms before the first revelation whose
tie value `v11` is the `(1,1)` complete‑information value (`CompleteInfo11`), no atom carries mass:
for every date, no breakthrough is held (`pm t = 0`) or the atom is empty (`A(pm t) = 0`). The
inequality `v11 < V^{1,B}_A` is Proposition 9 `prop:NRS` at the game level (`Main.nrsNec`), in
every post‑revelation subgame. -/
theorem IsRevGameMPBEAtom.noAtom {e11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath}
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (h11 : CompleteInfo11 a v r e11 v11)
    (H : IsRevGameMPBEAtom a v r v11 τ post σ p pm v0 v1) :
    ∀ t, 0 ≤ t → atomProb σ pm t = 0 := fun _ ht =>
  H.pre_eq.atomProb_eq_zero (fun x hx =>
    ((Main.nrsNec a v r x e11 v11 τ (post x).p (post x).v1A (post x).v1B (post x).v0B ha hv hr
      hx.1 hx.2 h11 (H.post_eq x hx.1 hx.2)).1 0 le_rfl).2) ht

/-- Same, in the form "no breakthrough held, or no atom". -/
theorem IsRevGameMPBEAtom.noAtom' {e11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath}
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (h11 : CompleteInfo11 a v r e11 v11)
    (H : IsRevGameMPBEAtom a v r v11 τ post σ p pm v0 v1) {t : ℝ} (ht : 0 ≤ t) :
    pm t = 0 ∨ σ.A (pm t) = 0 :=
  mul_eq_zero.1 (H.noAtom ha hv hr h11 t ht)

/-- **Reduction of the whole game.** Every MPBE of the game with atoms is an MPBE of the atomless
game (`IsRevGameMPBE`, strategy `σ.toRevStrategy`, same paths and values), with `pm = p` and no
atom carrying mass. -/
theorem IsRevGameMPBEAtom.toRevGame {e11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath}
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (h11 : CompleteInfo11 a v r e11 v11)
    (H : IsRevGameMPBEAtom a v r v11 τ post σ p pm v0 v1) :
    IsRevGameMPBE a v r v11 τ post σ.toRevStrategy p v0 v1 ∧
      ∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t := by
  have h0 := H.noAtom ha hv hr h11
  obtain ⟨hR, hpm⟩ := H.pre_eq.toRev h0
  exact ⟨⟨H.post_eq, hR⟩, fun t ht => ⟨h0 t ht, hpm t ht⟩⟩

/-- **Reduction with the `(1,1)` subgame**, all `a, v, r > 0`: the `(1,1)` value `val11` is the
complete‑information value (`isMPE11_iff`, `val11_eq`), so `noAtom` applies. -/
theorem IsFullGameMPBEAtom.toFull {e11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath}
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (H : IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    IsFullGameMPBE a v r e11 τ post σ.toRevStrategy p v0 v1 ∧
      ∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t := by
  have hc : CompleteInfo11 a v r e11 (val11 a v r e11 e11) := by
    rw [val11_eq ha hv hr H.eq11]; exact ((isMPE11_iff ha hv hr).1 H.eq11).2
  obtain ⟨hG, hpm⟩ := H.game.toRevGame ha hv hr hc
  exact ⟨⟨H.eq11, hG⟩, hpm⟩

end Exclusion

/-! ## Lemma 1 `lem:instantORnever` in full for the class with atoms -/

/-- **Lemma `lem:instantORnever` at the game level, strategies with atoms** (`a = v = 1`,
`r = ρ > 0`, `(1,1)` value `v11C ρ`). In every MPBE of the game with atoms:
(a) no atom carries mass and the belief does not jump (`pm = p`): the hazard is finite;
(b) the belief is non‑decreasing;
(c) the hazard is bounded, `G(p_t) ≤ E⁰(p_t) − p_t E¹(p_t)`;
(d) either the path is an equilibrium path other than instant revelation (`IsEqPath`), in which a
firm reveals with probability `< 1` at every date (`G(p_t) < E⁰(p_t)`), or it is the
instant‑revelation equilibrium (`p ≡ 0`, `G(0) = E⁰(0)`, `IsIREq`): revelation with certainty only
on arrival at belief `0`, where no breakthrough is held (a finite hazard, not an atom).
(b)–(d) via the reduction `toRevGame`, P10.1 (`postValues`) and P8.1
(`Main.revNec`). -/
theorem lemma3_game {ρ : ℝ} (hρ : 0 < ρ) {τ : PostRevStrategy} {post : ℝ → PostPath}
    {σ : RevStrategyAtom} {p pm v0 v1 : ℝ → ℝ}
    (H : IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ post σ p pm v0 v1) :
    (∀ t, 0 ≤ t → pm t = p t ∧ (pm t = 0 ∨ σ.A (pm t) = 0)) ∧ MonotoneOn p (Ici 0) ∧
      (∀ t, 0 ≤ t → σ.G (p t) ≤ σ.E0 (p t) - p t * σ.E1 (p t)) ∧
      ((IsEqPath ρ p σ.E0 σ.E1 σ.G v0 v1 ∧ ∀ t, 0 ≤ t → σ.G (p t) < σ.E0 (p t)) ∨
        ((∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0 ∧ IsIREq ρ (σ.E0 0) (v0 0))) := by
  obtain ⟨hG, hpm⟩ := H.toRevGame one_pos one_pos hρ (Main.completeInfo11 hρ)
  have hMB : MarkovBeliefPath p σ.E0 σ.E1 σ.G := hG.pre_eq.bayes
  have hval := postValues ρ τ post σ.toRevStrategy p v0 v1 hρ hG
  have hR := Main.IsRevMPBE.congrV hG.pre_eq (fun x hx => (hval x hx.1 hx.2).1)
    (fun x hx => (hval x hx.1 hx.2).2.1) (fun x hx => (hval x hx.1 hx.2).2.2)
  refine ⟨fun t ht => ⟨(hpm t ht).2, mul_eq_zero.1 (hpm t ht).1⟩, hMB.monotoneOn,
    fun t ht => hMB.G_le ht, ?_⟩
  rcases Main.revNec ρ σ.toRevStrategy p v0 v1 hρ (Main.subgameValues hρ) hR with hP | hI
  · refine Or.inl ⟨hP, fun t ht => ?_⟩
    rcases eq_or_lt_of_le ht with h | h
    · subst h; rw [hMB.init]; exact hP.notIR
    · have hp := hMB.pos_of_G_lt hP.notIR h
      have hE1 : 0 < σ.E1 (p t) := by
        have h1 := hP.path.foc1 t ht
        have h2 := (hP.cons t ht).2.2
        linarith
      have := hMB.G_le ht
      nlinarith [mul_pos hp hE1]
  · exact Or.inr hI

/-! ## Proposition 8 `nprop:alleq` for the class with atoms -/

/-- **Proposition 8 (`nprop:alleq`) for the game with atoms of revelation** (`a = v = 1`):
existence (an atomless equilibrium embeds, `isRevGameMPBE_toAtom`), uniqueness and the
classification (every equilibrium with atoms reduces to an atomless one with `pm = p`,
`IsRevGameMPBEAtom.toRevGame`, by the atom‑exclusion theorem), and no atom carries mass.
Premises: `GameProp12Statement` (proved from the certificates: `gameProp12_poly`). -/
theorem gameProp12Atom (h : GameProp12Statement) : GameProp12AtomStatement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun ρ hρ => ?_⟩
  obtain ⟨hex, huniq, hcls⟩ := hmain ρ hρ
  have red : ∀ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategyAtom)
      (p pm v0 v1 : ℝ → ℝ), IsRevGameMPBEAtom 1 1 ρ (v11C ρ) τ post σ p pm v0 v1 →
        IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ.toRevStrategy p v0 v1 ∧
          ∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t :=
    fun _ _ _ _ _ _ _ H => H.toRevGame one_pos one_pos hρ (Main.completeInfo11 hρ)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨τ, post, σ, p, v0, v1, hG⟩ := hex
    exact ⟨τ, post, ofRev σ, p, p, v0, v1, isRevGameMPBE_toAtom hG⟩
  · intro τ τ' post post' σ σ' p pm v0 v1 p' pm' v0' v1' H H'
    obtain ⟨hG, hpm⟩ := red _ _ _ _ _ _ _ H
    obtain ⟨hG', hpm'⟩ := red _ _ _ _ _ _ _ H'
    obtain ⟨hpath, hsub⟩ := huniq _ _ _ _ _ _ _ _ _ _ _ _ hG hG'
    refine ⟨fun t ht => ?_, hsub⟩
    obtain ⟨e1, e2, e3, e4⟩ := hpath t ht
    exact ⟨e1, by rw [(hpm t ht).2, (hpm' t ht).2, e1], e2, e3, e4⟩
  · intro τ post σ p pm v0 v1 H
    obtain ⟨hG, hpm⟩ := red _ _ _ _ _ _ _ H
    obtain ⟨c1, c2, c3⟩ := hcls _ _ _ _ _ _ hG
    exact ⟨hpm, c1, c2, c3⟩

/-- **Proposition 8 (`nprop:alleq`) for all parameters, whole game with the `(1,1)` subgame, strategies
with atoms**: from `GameProp12GeneralStatement` by the embedding
(`isFullGameMPBE_toAtom`) and the reduction (`IsFullGameMPBEAtom.toFull`, the atom‑exclusion
theorem at `(a, v, r)`). Premises: `GameProp12GeneralStatement` (proved from the certificates:
`gameProp12General_poly`). -/
theorem gameProp12GeneralAtom (h : GameProp12GeneralStatement) :
    GameProp12GeneralAtomStatement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun a v r ha hv hr => ?_⟩
  obtain ⟨hex, huniq, hcls⟩ := hmain a v r ha hv hr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e11, τ, post, σ, p, v0, v1, hG⟩ := hex
    exact ⟨e11, τ, post, ofRev σ, p, p, v0, v1, isFullGameMPBE_toAtom hG⟩
  · intro e11 e11' τ τ' post post' σ σ' p pm v0 v1 p' pm' v0' v1' H H'
    obtain ⟨hG, hpm⟩ := H.toFull ha hv hr
    obtain ⟨hG', hpm'⟩ := H'.toFull ha hv hr
    obtain ⟨he, hpath, hsub⟩ := huniq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hG hG'
    refine ⟨he, fun t ht => ?_, hsub⟩
    obtain ⟨e1, e2, e3, e4⟩ := hpath t ht
    exact ⟨e1, by rw [(hpm t ht).2, (hpm' t ht).2, e1], e2, e3, e4⟩
  · intro e11 τ post σ p pm v0 v1 H
    obtain ⟨hG, hpm⟩ := H.toFull ha hv hr
    obtain ⟨c1, c2, c3⟩ := hcls _ _ _ _ _ _ _ hG
    exact ⟨hpm, c1, c2, c3⟩

/-- **From the certificates** (`a = v = 1`): Proposition 8 `nprop:alleq` for the game with atoms of
revelation. Hypotheses: the certificates of `Unconditional.prop_alleq_poly` (as `gameProp12_poly`).
-/
theorem gameProp12Atom_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12AtomStatement :=
  gameProp12Atom (gameProp12_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

/-- **From the certificates, all parameters**: Proposition 8 `nprop:alleq` for all `a, v, r > 0`, whole game
with the `(1,1)` subgame, strategies with atoms of revelation. Hypotheses: the certificates of
`Unconditional.prop_alleq_poly` (as `gameProp12_poly`). -/
theorem gameProp12GeneralAtom_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12GeneralAtomStatement :=
  gameProp12GeneralAtom (gameProp12General_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

end

end RevealingRR.Model.Atoms
