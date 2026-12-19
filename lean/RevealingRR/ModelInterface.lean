import RevealingRR.CompleteInfo
import RevealingRR.MainTheorem
import RevealingRR.F234Interface

/-!
# The game and its Markov perfect Bayesian equilibria: interface (definitions and statements)

This file fixes the **definitions** of the game-theoretic objects
(the expected payoff of a strategy, admissible deviations, Bayes consistency, equilibrium) and the
**statements** of the theorems that link them to the ODE problems and HJB-level equilibrium tests
already in Lean (`Symmetric.Prob1Sol`, `Asymmetric.IsProblemSol`, `MainTheorem.IsEqPath`,
`MainTheorem.IsIREq`). It contains no theorems: every statement is a `def … : Prop`, proved in
other modules.

Normalization and parameters: the generic layer keeps the cost parameter `a`, the patent value
`v` and the discount rate `r` (Section `sec:model`); the bridges are stated at `a = v = 1`,
`r = ρ`, which is the normalization of all ODE problems in Lean (Lemma A.3 `lem:norm`, `lem_norm`).

## Modelling definitions (each flagged `D‑…`)

* **D‑PAY** (`payoff`, `payoffUpTo`): the expected discounted payoff of a firm using effort path
  `e` from date `t`, in a state where its own breakthrough is worth `U s`, exogenous events
  (rival patents, rival reveals) remove it at total hazard `h s` and yield the flow value `J s`,
  is the hazard‑rate integral `∫_t^∞ exp(−∫_t^s (r + e + h)) [U e − a e²/2 + J] ds`. This is the
  Feynman–Kac formula of a two‑state controlled jump process; it is what the paper's
  `Pr[k_{t+Δt} = k_t + 1] = e_t Δt + o(Δt)` and `eq:max` express. Mathlib has no jump processes,
  so the formula is the definition (as `Belief.prob0`/`prob1` are for the beliefs).
* **D‑DEV** (`AdmissiblePath`): a deviation is any effort path that is measurable, non‑negative,
  bounded and right‑continuous on `[0, ∞)` (the paper's footnote: realizations are
  right‑continuous). Optimality is tested against **all** such paths (the textbook MPE/MPBE:
  a Markov profile that is a best response among all strategies), at every date and in every
  own state; the paper's one‑shot `Δt` deviations are special cases.
* **D‑BAYES** (`BayesPath`): the belief path obeys the law of motion of beliefs (equations (3)
  `eq:dotpt` and (15) `eq:dotpt:mixed`) with right derivatives, the initial condition and
  `p ∈ [0, 1)`. The law of motion is itself proved from the hazard‑rate posterior
  (`Belief.lem_dotpt`, `Revelation.lem_mixed`; right‑continuous version in `ModelBelief.lean`).
* **D‑MARKOV**: strategies are functions of the belief (`SymStrategy`, `AsymStrategy`,
  `RevStrategy`); the induced time paths `E ∘ p` are admissible. In the symmetric games the common
  belief `p^A = p^B = p` is the state (the paper's Problem 1 `prob:ODEsyme` does the same).
* **D‑REV** (`RevStrategy.G`, `IsRevMPBE`): the revelation part of a mixed strategy is the
  rival‑perspective hazard `G(p)` (the paper's `g^j_M`); revealing is in the support at `t` iff
  `G(p_t) > 0`, withholding iff `G(p_t) < E⁰(p_t)` or `p_t > 0` (a held breakthrough is withheld
  for an instant since hazards are finite); a deviation reveals at a chosen date `s ∈ [t, ∞]`.
  The state‑1 value is a free path `v1` pinned by: no deviation beats it, and every action in the
  support attains it (`supp_reveal`, `supp_withhold`).
* **D‑LIP** (`lipAtZero`): `E⁰ − G` is Lipschitz at the initial belief `0`. The paper's "if the
  firm reveals with certainty at `t = 0` then `p` stays at `0`" (Lemma 1 `lem:instantORnever`) needs
  it; without it a non‑Lipschitz drift admits a second Bayes‑consistent path leaving `0`.
* **D‑POST** (`IsPostRevMPBE`, `IsRevGameMPBE`): after a revelation the subgame is the
  asymmetric game in which the second firm may still reveal (then complete information `(1,1)`,
  value `v11`); the whole‑game equilibrium consists of one post‑revelation Markov strategy with
  an equilibrium path for every prior, and the pre‑revelation equilibrium evaluated at those
  subgame values. Proposition 9 `prop:NRS` (never reveal second) is then a theorem.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (hjbObj HJBRel IsInstantRevEq MarkovBeliefPath drift posteriorR
  revHazard)
open RevealingRR.MainTheorem (IsEqPath IsIREq PiecewiseCont Randomizes V1A V1B V0B)

noncomputable section

/-! ## Layer 0: paths, the payoff functional, HJB objective -/

/-- **D‑DEV.** An admissible effort (or hazard) path on `[0, ∞)`: measurable, non‑negative,
bounded and right‑continuous. Values at `s < 0` are irrelevant. -/
structure AdmissiblePath (e : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable e (volume.restrict (Ici 0))
  nonneg : ∀ s, 0 ≤ s → 0 ≤ e s
  bdd : ∃ M, ∀ s, 0 ≤ s → e s ≤ M
  rcont : ∀ s, 0 ≤ s → ContinuousWithinAt e (Ici s) s

/-- A bounded, measurable, right‑continuous path (values of either sign): the value‑function
inputs `U`, `J` of the payoff functional. -/
structure BoundedPath (f : ℝ → ℝ) : Prop where
  meas : AEStronglyMeasurable f (volume.restrict (Ici 0))
  bdd : ∃ M, ∀ s, 0 ≤ s → |f s| ≤ M
  rcont : ∀ s, 0 ≤ s → ContinuousWithinAt f (Ici s) s

/-- Survival‑and‑discount factor `exp(−∫_t^s K)`. -/
def disc (K : ℝ → ℝ) (t s : ℝ) : ℝ := Real.exp (-∫ u in t..s, K u)

/-- Total exit rate of the firm's current state: discounting `r`, own transition `e`, exogenous
exits `h` (rival patents, rival reveals). -/
def exitRate (r : ℝ) (h e : ℝ → ℝ) (s : ℝ) : ℝ := r + e s + h s

/-- Flow payoff at `s`: own transition at rate `e s` to value `U s`, effort cost `a e²/2`, and the
flow value `J s` of exogenous jumps (`J = Σ hazard × continuation value`). -/
def flow (a : ℝ) (U J e : ℝ → ℝ) (s : ℝ) : ℝ := U s * e s - a / 2 * e s ^ 2 + J s

/-- **D‑PAY.** Expected discounted payoff from date `t` of a firm using effort path `e`:
`∫_t^∞ exp(−∫_t^s (r + e + h)) · (U e − a e²/2 + J) ds`. -/
def payoff (a r : ℝ) (U J h e : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, disc (exitRate r h e) t s * flow a U J e s

/-- Payoff from `t` of using `e` until the date `T ≥ t` and then receiving the terminal value
`Vterm` (used for a deviation that reveals at `T`, with `Vterm = V^{1,A}_A(p_T)`). -/
def payoffUpTo (a r : ℝ) (U J h e : ℝ → ℝ) (t T Vterm : ℝ) : ℝ :=
  (∫ s in t..T, disc (exitRate r h e) t s * flow a U J e s) + disc (exitRate r h e) t T * Vterm

/-- The one‑shot deviation from the path `e`: effort `c` on `[t, t + Δ)`, then `e`. -/
def oneShot (e : ℝ → ℝ) (t Δ c : ℝ) : ℝ → ℝ := fun s => if s < t + Δ then c else e s

/-- The HJB objective with the exogenous flow value already summed:
`U e − a e²/2 + J − (r + e + h) w`; equals `Revelation.hjbObj a r U J₁ h₁ J₂ h₂ w e` for
`J = J₁ h₁ + J₂ h₂`, `h = h₁ + h₂`. -/
def obj (a r U J h w e : ℝ) : ℝ := U * e - a / 2 * e ^ 2 + J - (r + e + h) * w

/-- HJB inequality at one date: `−wd ≥ obj(e)` for every effort `e ≥ 0`. -/
def HJBIneq (a r U J h w wd : ℝ) : Prop := ∀ e, 0 ≤ e → obj a r U J h w e ≤ -wd

/-- HJB equation at one date: the inequality, with equality at `e₀ ≥ 0`. Equivalent to
`Revelation.HJBRel a r U J₁ h₁ J₂ h₂ w wd e₀` when `J = J₁ h₁ + J₂ h₂`, `h = h₁ + h₂`
(`HJBEqIffHJBRelStatement`). -/
def HJBEq (a r U J h w wd e₀ : ℝ) : Prop :=
  0 ≤ e₀ ∧ -wd = obj a r U J h w e₀ ∧ HJBIneq a r U J h w wd

/-- `HJBEq` is `HJBRel` with the exogenous terms summed. -/
def HJBEqIffHJBRelStatement : Prop :=
  ∀ a r U J₁ h₁ J₂ h₂ w wd e₀ : ℝ,
    HJBEq a r U (J₁ * h₁ + J₂ * h₂) (h₁ + h₂) w wd e₀ ↔ HJBRel a r U J₁ h₁ J₂ h₂ w wd e₀

/-! ### Statements P1 (`ModelPayoff.lean`): analysis of the payoff functional -/

/-- **P1.1** Integrability: for admissible `e`, `h`, bounded `U`, `J` and `r > 0`, the integrand of
`payoff` is integrable on `Ioi t` for every `t ≥ 0` (it is dominated by `C e^{−r(s−t)}`). -/
def PayoffIntegrableStatement : Prop :=
  ∀ (a r : ℝ) (U J h e : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath J → AdmissiblePath h →
    AdmissiblePath e → ∀ t, 0 ≤ t →
      IntegrableOn (fun s => disc (exitRate r h e) t s * flow a U J e s) (Ioi t)

/-- **P1.2** Bound: if `|flow| ≤ M` on `[0, ∞)` then `|payoff t| ≤ M / r`. -/
def PayoffBoundStatement : Prop :=
  ∀ (a r M : ℝ) (U J h e : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath J → AdmissiblePath h →
    AdmissiblePath e → (∀ s, 0 ≤ s → |flow a U J e s| ≤ M) → ∀ t, 0 ≤ t →
      |payoff a r U J h e t| ≤ M / r

/-- **P1.3** Bellman identity: `payoff t = payoffUpTo t T (payoff T)` for `0 ≤ t ≤ T`. -/
def PayoffBellmanStatement : Prop :=
  ∀ (a r : ℝ) (U J h e : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath J → AdmissiblePath h →
    AdmissiblePath e → ∀ t T, 0 ≤ t → t ≤ T →
      payoff a r U J h e t = payoffUpTo a r U J h e t T (payoff a r U J h e T)

/-- **P1.4** Locality: the payoff from `t` depends only on the path on `[t, ∞)`. -/
def PayoffLocalStatement : Prop :=
  ∀ (a r : ℝ) (U J h e e' : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath J → AdmissiblePath h →
    AdmissiblePath e → AdmissiblePath e' → ∀ t, 0 ≤ t → (∀ s, t ≤ s → e s = e' s) →
      payoff a r U J h e t = payoff a r U J h e' t

/-- **P1.5** Continuity and the linear ODE: the payoff is continuous on `[0, ∞)` and has at every
`t ≥ 0` the right derivative `(r + e_t + h_t) payoff_t − flow_t`, i.e.
`−v̇ = U e − a e²/2 + J − (r + e + h) v` (the value equation (22) `eq:hjb` of Appendix A for a fixed
strategy). -/
def PayoffDerivStatement : Prop :=
  ∀ (a r : ℝ) (U J h e : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath J → AdmissiblePath h →
    AdmissiblePath e →
      ContinuousOn (payoff a r U J h e) (Ici 0) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt (payoff a r U J h e)
        (exitRate r h e t * payoff a r U J h e t - flow a U J e t) (Ici t) t

/-- **P1.6** Monotonicity in the continuation values: larger `U`, `J` give a larger payoff
(efforts are non‑negative). -/
def PayoffMonoStatement : Prop :=
  ∀ (a r : ℝ) (U U' J J' h e : ℝ → ℝ), 0 < r → BoundedPath U → BoundedPath U' → BoundedPath J →
    BoundedPath J' → AdmissiblePath h → AdmissiblePath e → (∀ s, 0 ≤ s → U s ≤ U' s) →
    (∀ s, 0 ≤ s → J s ≤ J' s) → ∀ t, 0 ≤ t → payoff a r U J h e t ≤ payoff a r U' J' h e t

/-- **P1.7** The one‑shot deviation is admissible and agrees with `e` from `t + Δ` on. -/
def OneShotAdmissibleStatement : Prop :=
  ∀ (e : ℝ → ℝ) (t Δ c : ℝ), AdmissiblePath e → 0 ≤ c → AdmissiblePath (oneShot e t Δ c)

/-! ### Statements P2 (`ModelVerification.lean`): the verification theorem -/

/-- **P2.1 Verification (sufficiency).** If `w` is continuous and bounded on `[0, ∞)` with right
derivatives `wd` satisfying the HJB inequality at every date, then no admissible effort path
earns more than `w`: `payoff e t ≤ w t`. -/
def VerificationStatement : Prop :=
  ∀ (a r : ℝ) (U J h w wd : ℝ → ℝ), 0 < a → 0 < r → BoundedPath U → BoundedPath J →
    AdmissiblePath h → ContinuousOn w (Ici 0) → (∃ M, ∀ t, 0 ≤ t → |w t| ≤ M) →
    (∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t) →
    (∀ t, 0 ≤ t → HJBIneq a r (U t) (J t) (h t) (w t) (wd t)) →
    ∀ e, AdmissiblePath e → ∀ t, 0 ≤ t → payoff a r U J h e t ≤ w t

/-- **P2.2 Verification with a terminal date.** Under the hypotheses of P2.1, a path used until
`T` with a terminal value `Vterm ≤ w T` earns at most `w t`. -/
def VerificationUpToStatement : Prop :=
  ∀ (a r : ℝ) (U J h w wd : ℝ → ℝ), 0 < a → 0 < r → BoundedPath U → BoundedPath J →
    AdmissiblePath h → ContinuousOn w (Ici 0) →
    (∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t) →
    (∀ t, 0 ≤ t → HJBIneq a r (U t) (J t) (h t) (w t) (wd t)) →
    ∀ e, AdmissiblePath e → ∀ t T Vterm, 0 ≤ t → t ≤ T → Vterm ≤ w T →
      payoffUpTo a r U J h e t T Vterm ≤ w t

/-- **P2.3 Attainment.** If moreover `−wd t = obj(e* t)` along an admissible path `e*`, then
`w = payoff e*` on `[0, ∞)`. -/
def VerificationEqStatement : Prop :=
  ∀ (a r : ℝ) (U J h w wd e : ℝ → ℝ), 0 < a → 0 < r → BoundedPath U → BoundedPath J →
    AdmissiblePath h → AdmissiblePath e → ContinuousOn w (Ici 0) →
    (∃ M, ∀ t, 0 ≤ t → |w t| ≤ M) → (∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t) →
    (∀ t, 0 ≤ t → -wd t = obj a r (U t) (J t) (h t) (w t) (e t)) →
    ∀ t, 0 ≤ t → w t = payoff a r U J h e t

/-! ### Statements P3 (`ModelNecessity.lean`): equilibrium ⇒ HJB -/

/-- **P3.1 Necessity.** If `w` is the payoff of an admissible path `e*` and no one‑shot deviation
(effort `c ≥ 0` on `[t, t + Δ)`, then `e*`) earns more, then at every date the HJB equation
holds with `e* t` as maximizer and the right derivative of `w` from P1.5. -/
def NecessityStatement : Prop :=
  ∀ (a r : ℝ) (U J h e : ℝ → ℝ), 0 < a → 0 < r → BoundedPath U → BoundedPath J →
    AdmissiblePath h → AdmissiblePath e →
    (∀ t, 0 ≤ t → ∀ c Δ, 0 ≤ c → 0 < Δ →
      payoff a r U J h (oneShot e t Δ c) t ≤ payoff a r U J h e t) →
    ∀ t, 0 ≤ t → HJBEq a r (U t) (J t) (h t) (payoff a r U J h e t)
      (exitRate r h e t * payoff a r U J h e t - flow a U J e t) (e t)

/-! ## Layer 1: Bayes consistency -/

/-- **D‑BAYES.** The belief path `p` is Bayes‑consistent with Markov hazards `E0`, `E1` (own
breakthrough, own patent) and revelation hazard `G` from the prior `ph`: continuous on `[0, ∞)`,
right derivative `(1 − p)(E0 p − p E1 p − G p)` (equation (3) `eq:dotpt` for `G = 0`, (15)
`eq:dotpt:mixed` in general), `p 0 = ph`, `p ∈ [0, 1)`. For `ph = 0` this is
`Revelation.MarkovBeliefPath p E0 E1 G`. -/
structure BayesPath (ph : ℝ) (E0 E1 G p : ℝ → ℝ) : Prop where
  cont : ContinuousOn p (Ici 0)
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt p (drift E0 E1 G (p t)) (Ici t) t
  init : p 0 = ph
  nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  lt_one : ∀ t, 0 ≤ t → p t < 1

/-- **P4.1** `BayesPath 0 E0 E1 G p ↔ MarkovBeliefPath p E0 E1 G`. -/
def BayesPathZeroStatement : Prop :=
  ∀ E0 E1 G p : ℝ → ℝ, BayesPath 0 E0 E1 G p ↔ MarkovBeliefPath p E0 E1 G

/-- **P4.2 Equation (15) `eq:dotpt:mixed` for right‑continuous hazards** (justifies D‑BAYES). With
admissible time paths `e0`, `e1`, `lam`, a measurable right‑continuous `ga ∈ [0, 1]` and a prior
`p₀ ∈ [0, 1)`, the hazard‑rate posterior `posteriorR` is continuous on `[0, ∞)`, has at every
`t ≥ 0` the right derivative `(1 − p)(e0 − p e1 − revHazard)`, starts at `p₀` and stays in
`[0, 1)`. -/
def PosteriorRDerivStatement : Prop :=
  ∀ (e0 e1 ga lam : ℝ → ℝ) (p₀ : ℝ), AdmissiblePath e0 → AdmissiblePath e1 → AdmissiblePath lam →
    AEStronglyMeasurable ga (volume.restrict (Ici 0)) → (∀ s, 0 ≤ s → ga s ∈ Icc (0 : ℝ) 1) →
    (∀ s, 0 ≤ s → ContinuousWithinAt ga (Ici s) s) → 0 ≤ p₀ → p₀ < 1 →
      ContinuousOn (posteriorR e0 e1 ga lam p₀) (Ici 0) ∧
      posteriorR e0 e1 ga lam p₀ 0 = p₀ ∧
      (∀ t, 0 ≤ t → 0 ≤ posteriorR e0 e1 ga lam p₀ t ∧ posteriorR e0 e1 ga lam p₀ t < 1) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt (posteriorR e0 e1 ga lam p₀)
        ((1 - posteriorR e0 e1 ga lam p₀ t) *
          (e0 t - posteriorR e0 e1 ga lam p₀ t * e1 t - revHazard e0 e1 ga lam p₀ t)) (Ici t) t

/-- **P4.3 Bayes ⇒ `BayesPath`.** If the hazards are Markov in the posterior itself,
`e0 = E0 ∘ p`, `e1 = E1 ∘ p`, `ga = ĝ ∘ p`, `lam = λ ∘ p` with `p = posteriorR …`, then `p` is a
`BayesPath` with `G x = (1 − x) E0 x ĝ x + x λ x` (`revHazard_eq`). -/
def PosteriorRIsBayesPathStatement : Prop :=
  ∀ (E0 E1 ga lam p : ℝ → ℝ) (p₀ : ℝ), AdmissiblePath (E0 ∘ p) → AdmissiblePath (E1 ∘ p) →
    AdmissiblePath (lam ∘ p) → AEStronglyMeasurable (ga ∘ p) (volume.restrict (Ici 0)) →
    (∀ s, 0 ≤ s → ga (p s) ∈ Icc (0 : ℝ) 1) →
    (∀ s, 0 ≤ s → ContinuousWithinAt (ga ∘ p) (Ici s) s) → 0 ≤ p₀ → p₀ < 1 →
    (∀ t, 0 ≤ t → p t = posteriorR (E0 ∘ p) (E1 ∘ p) (ga ∘ p) (lam ∘ p) p₀ t) →
    BayesPath p₀ E0 E1 (fun x => (1 - x) * E0 x * ga x + x * lam x) p

/-- **P4.4 `BayesPath` ⇒ Bayes (converse, for existence).** A `BayesPath` with admissible induced
hazards is the hazard‑rate posterior of those hazards, with `ĝ x = G x / ((1 − x) E0 x)` where
`E0 x > 0` and `λ = 0` (uniqueness of the belief ODE in time with frozen coefficient paths). -/
def BayesPathIsPosteriorRStatement : Prop :=
  ∀ (E0 E1 G p : ℝ → ℝ) (ph : ℝ), BayesPath ph E0 E1 G p → AdmissiblePath (E0 ∘ p) →
    AdmissiblePath (E1 ∘ p) → AdmissiblePath (G ∘ p) →
    (∀ t, 0 ≤ t → 0 < E0 (p t) ∧ G (p t) ≤ (1 - p t) * E0 (p t)) →
    ∀ t, 0 ≤ t → p t = posteriorR (E0 ∘ p) (E1 ∘ p)
      (fun s => G (p s) / ((1 - p s) * E0 (p s))) (fun _ => 0) ph t

/-! ## Layer 2a: the symmetric private‑information game (Sections 4–5) -/

/-- **D‑MARKOV.** A symmetric Markov strategy: efforts in states 1 and 0 as functions of the
common belief. -/
structure SymStrategy where
  E1 : ℝ → ℝ
  E0 : ℝ → ℝ

/-- The rival's patenting hazard along the symmetric path: `p_t E¹(p_t)`. -/
def symHazard (σ : SymStrategy) (p : ℝ → ℝ) : ℝ → ℝ := fun s => p s * σ.E1 (p s)

/-- **Symmetric MPBE of the private‑information game** (Section `sec:priv:unknown`), parameters
`(a, v, r)`, common prior `ph`. The strategy `σ` is Markov; `p` is the common belief path; `v1`,
`v0` are the value paths of a firm in state 1 / 0 before anyone patents.
* `adm1`, `adm0`: the induced effort paths are admissible (D‑DEV);
* `bayes`: equation (3) `eq:dotpt` with the strategy's hazards (D‑BAYES; no revelation, `G = 0`);
* `val1`, `val0`: the values are the payoffs (D‑PAY) of the equilibrium efforts: in state 1 the
  up‑value is `v`, in state 0 it is `v1`; the rival patents at hazard `p E¹(p)`;
* `opt1`, `opt0`: no admissible deviation does better, at any date. In state 0 a deviation is an
  effort path together with any continuation after the breakthrough; by `opt1` every continuation
  at date `s` is worth at most `v1 s`, so it is covered by a measurable bounded `W ≤ v1`. -/
structure IsSymMPBE (a v r ph : ℝ) (σ : SymStrategy) (p v1 v0 : ℝ → ℝ) : Prop where
  adm1 : AdmissiblePath (σ.E1 ∘ p)
  adm0 : AdmissiblePath (σ.E0 ∘ p)
  bayes : BayesPath ph σ.E0 σ.E1 (fun _ => 0) p
  val1 : ∀ t, 0 ≤ t → v1 t = payoff a r (fun _ => v) (fun _ => 0) (symHazard σ p) (σ.E1 ∘ p) t
  val0 : ∀ t, 0 ≤ t → v0 t = payoff a r v1 (fun _ => 0) (symHazard σ p) (σ.E0 ∘ p) t
  opt1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (fun _ => 0) (symHazard σ p) e t ≤ v1 t
  opt0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1 s) →
    payoff a r W (fun _ => 0) (symHazard σ p) e t ≤ v0 t

/-- **P5.1 Necessity (MPBE ⇒ Problem 1 `prob:ODEsyme`).** At `a = v = 1`, `r = ρ > 0`, every symmetric MPBE
with prior `ph ∈ [0, 1)` induces a solution of Problem 1 (`prob:ODEsyme`), with
`v¹ = 1 − e¹`, `v⁰ = 1 − e¹ − e⁰`. The constraints `0 < v⁰ < v¹ < 1` are proved, not assumed. -/
def SymNecessityStatement : Prop :=
  ∀ (ρ ph : ℝ) (σ : SymStrategy) (p v1 v0 : ℝ → ℝ), 0 < ρ → 0 ≤ ph → ph < 1 →
    IsSymMPBE 1 1 ρ ph σ p v1 v0 →
      Symmetric.Prob1Sol ρ ph (σ.E1 ∘ p) (σ.E0 ∘ p) p ∧
      ∀ t, 0 ≤ t → v1 t = 1 - σ.E1 (p t) ∧ v0 t = 1 - σ.E1 (p t) - σ.E0 (p t)

/-- **P5.2 Sufficiency (Problem 1 `prob:ODEsyme` ⇒ MPBE).** Every solution of Problem 1 `prob:ODEsyme` is the path of a
symmetric MPBE whose values are `1 − e¹`, `1 − e¹ − e⁰`. -/
def SymSufficiencyStatement : Prop :=
  ∀ (ρ ph : ℝ) (e1 e0 p : ℝ → ℝ), 0 < ρ → Symmetric.Prob1Sol ρ ph e1 e0 p →
    ∃ (σ : SymStrategy) (v1 v0 : ℝ → ℝ), IsSymMPBE 1 1 ρ ph σ p v1 v0 ∧
      ∀ t, 0 ≤ t → σ.E1 (p t) = e1 t ∧ σ.E0 (p t) = e0 t ∧
        v1 t = 1 - e1 t ∧ v0 t = 1 - e1 t - e0 t

/-! ## Layer 2b: the asymmetric game (Section 6; Problem S1 `prob:ODE1pe`) -/

/-- **D‑MARKOV.** Markov strategies when firm `A` is known to be in state 1: `A`'s effort and
`B`'s efforts in states 1 and 0, as functions of `A`'s belief `p` about `B`. -/
structure AsymStrategy where
  E1A : ℝ → ℝ
  E1B : ℝ → ℝ
  E0B : ℝ → ℝ

/-- The state vector `(e^{1,A}, e^{1,B}, e^{0,B}, p^B)` of Problem S1 `prob:ODE1pe` along the
path. -/
def asymState (τ : AsymStrategy) (p : ℝ → ℝ) : ℝ → Fin 4 → ℝ :=
  fun t => ![τ.E1A (p t), τ.E1B (p t), τ.E0B (p t), p t]

/-- **MPBE of the game with one firm known to have a breakthrough** (Section `sec:ass`), prior
`ph`. `A` faces the hazard `p E^{1,B}(p)` of `B` patenting; `B` (both states) faces `A`'s hazard
`E^{1,A}(p)`; `B`'s belief about `A` is `1`. Fields as in `IsSymMPBE`. -/
structure IsAsymMPBE (a v r ph : ℝ) (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ) : Prop where
  admA : AdmissiblePath (τ.E1A ∘ p)
  admB1 : AdmissiblePath (τ.E1B ∘ p)
  admB0 : AdmissiblePath (τ.E0B ∘ p)
  bayes : BayesPath ph τ.E0B τ.E1B (fun _ => 0) p
  valA : ∀ t, 0 ≤ t → v1A t =
    payoff a r (fun _ => v) (fun _ => 0) (fun s => p s * τ.E1B (p s)) (τ.E1A ∘ p) t
  valB1 : ∀ t, 0 ≤ t → v1B t = payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (τ.E1B ∘ p) t
  valB0 : ∀ t, 0 ≤ t → v0B t = payoff a r v1B (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t
  optA : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (fun _ => 0) (fun s => p s * τ.E1B (p s)) e t ≤ v1A t
  optB1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t ≤ v1B t
  optB0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1B s) →
    payoff a r W (fun _ => 0) (τ.E1A ∘ p) e t ≤ v0B t

/-- **D‑INF.** The informed‑perspective value `v^{1,A/B}` of Proposition 6 `prop:e1Ae1B`: `A`'s
equilibrium path valued against the hazard `E^{1,B}(p)` of a rival known (to a third party) to be in
state 1. -/
def informedValue (a v r : ℝ) (τ : AsymStrategy) (p : ℝ → ℝ) : ℝ → ℝ :=
  payoff a r (fun _ => v) (fun _ => 0) (τ.E1B ∘ p) (τ.E1A ∘ p)

/-- **P6.1 Necessity (MPBE ⇒ Problem S1 `prob:ODE1pe`)** at `a = v = 1`, `r = ρ`, with the values
`1 − e^{1,A}`, `1 − e^{1,B}`, `1 − e^{1,B} − e^{0,B}`. -/
def AsymNecessityStatement : Prop :=
  ∀ (ρ ph : ℝ) (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ), 0 < ρ → 0 ≤ ph → ph < 1 →
    IsAsymMPBE 1 1 ρ ph τ p v1A v1B v0B →
      Asymmetric.IsProblemSol ρ ph (asymState τ p) ∧
      ∀ t, 0 ≤ t → v1A t = 1 - τ.E1A (p t) ∧ v1B t = 1 - τ.E1B (p t) ∧
        v0B t = 1 - τ.E1B (p t) - τ.E0B (p t)

/-- **P6.2 Sufficiency (Problem S1 `prob:ODE1pe` ⇒ MPBE).** -/
def AsymSufficiencyStatement : Prop :=
  ∀ (ρ ph : ℝ) (x : ℝ → Fin 4 → ℝ), 0 < ρ → Asymmetric.IsProblemSol ρ ph x →
    ∃ (τ : AsymStrategy) (v1A v1B v0B : ℝ → ℝ),
      IsAsymMPBE 1 1 ρ ph τ (fun t => x t 3) v1A v1B v0B ∧
      ∀ t, 0 ≤ t → τ.E1A (x t 3) = x t 0 ∧ τ.E1B (x t 3) = x t 1 ∧ τ.E0B (x t 3) = x t 2 ∧
        v1A t = 1 - x t 0 ∧ v1B t = 1 - x t 1 ∧ v0B t = 1 - x t 1 - x t 2

/-- **P6.3** The informed‑perspective value solves the linear equation (35) `eq:vAB`
(an instance of P1.5): with `a = v = 1`,
`−v̇ = e^{1,A} − (e^{1,A})²/2 − (r + e^{1,A} + e^{1,B}) v`, and it is bounded. -/
def InformedValueODEStatement : Prop :=
  ∀ (ρ ph : ℝ) (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ), 0 < ρ →
    IsAsymMPBE 1 1 ρ ph τ p v1A v1B v0B →
      (∃ M, ∀ t, 0 ≤ t → |informedValue 1 1 ρ τ p t| ≤ M) ∧
      ∀ t, 0 ≤ t → HasDerivWithinAt (informedValue 1 1 ρ τ p)
        ((ρ + τ.E1A (p t) + τ.E1B (p t)) * informedValue 1 1 ρ τ p t -
          (τ.E1A (p t) - 1 / 2 * τ.E1A (p t) ^ 2)) (Ici t) t

/-! ## Layer 2c: the post‑revelation subgame (Section 7, step 2; Proposition 9 `prop:NRS`) -/

/-- **D‑POST.** Markov strategies after firm `A` has revealed: efforts as in `AsymStrategy`, and
`B`'s revelation hazard `GB(p)` from `A`'s perspective (D‑REV). -/
structure PostRevStrategy where
  E1A : ℝ → ℝ
  E1B : ℝ → ℝ
  E0B : ℝ → ℝ
  GB : ℝ → ℝ

/-- Forget `B`'s revelation rule. -/
def PostRevStrategy.toAsym (τ : PostRevStrategy) : AsymStrategy := ⟨τ.E1A, τ.E1B, τ.E0B⟩

/-- `B`'s withholding value in state 1 after `A`'s revelation: `B` never reveals, `A` patents at
hazard `E^{1,A}(p)`. -/
def postWithholdB (a v r : ℝ) (τ : PostRevStrategy) (p : ℝ → ℝ) : ℝ → ℝ :=
  payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (τ.E1B ∘ p)

/-- **MPBE of the post‑revelation subgame** (firm `A` has revealed; `B` may reveal, after which
both are known to be in state 1 and get the complete‑information value `v11`), prior `ph`.
* `A`: rival patents at hazard `p E^{1,B}(p)` and reveals at hazard `GB(p)` (then `A` gets `v11`);
* `B` in state 1: a free value `v1B`; no deviation (effort path, reveal at `s ≥ t` for `v11`, or
  never) beats it; revealing attains it when `GB(p_t) > 0`; withholding attains it when
  `GB(p_t) < E^{0,B}(p_t)` or `p_t > 0` (D‑REV);
* `B` in state 0: up‑value `v1B`, `A` patents at hazard `E^{1,A}(p)`. -/
structure IsPostRevMPBE (a v r ph v11 : ℝ) (τ : PostRevStrategy) (p v1A v1B v0B : ℝ → ℝ) :
    Prop where
  admA : AdmissiblePath (τ.E1A ∘ p)
  admB1 : AdmissiblePath (τ.E1B ∘ p)
  admB0 : AdmissiblePath (τ.E0B ∘ p)
  admG : AdmissiblePath (τ.GB ∘ p)
  bayes : BayesPath ph τ.E0B τ.E1B τ.GB p
  valA : ∀ t, 0 ≤ t → v1A t = payoff a r (fun _ => v) (fun s => τ.GB (p s) * v11)
    (fun s => p s * τ.E1B (p s) + τ.GB (p s)) (τ.E1A ∘ p) t
  optA : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → payoff a r (fun _ => v) (fun s => τ.GB (p s) * v11)
    (fun s => p s * τ.E1B (p s) + τ.GB (p s)) e t ≤ v1A t
  optB1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t ≤ v1B t
  optB1_reveal : ∀ t, 0 ≤ t → ∀ e s, AdmissiblePath e → t ≤ s →
    payoffUpTo a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t s v11 ≤ v1B t
  suppB_reveal : ∀ t, 0 ≤ t → 0 < τ.GB (p t) → v11 = v1B t
  suppB_withhold : ∀ t, 0 ≤ t → (τ.GB (p t) < τ.E0B (p t) ∨ 0 < p t) →
    postWithholdB a v r τ p t = v1B t
  valB0 : ∀ t, 0 ≤ t → v0B t = payoff a r v1B (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t
  optB0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1B s) →
    payoff a r W (fun _ => 0) (τ.E1A ∘ p) e t ≤ v0B t

/-- The complete‑information `(1,1)` values at `a = v = 1`: `a e11 = v − v11`,
`(r + e11) v11 = a e11²/2`, `e11 > 0` (the unique symmetric MPE of Proposition 1 `prop:pub` in state
`(1,1)`). -/
structure CompleteInfo11 (a v r e11 v11 : ℝ) : Prop where
  pos : 0 < e11
  foc : a * e11 = v - v11
  stat : (r + e11) * v11 = a / 2 * e11 ^ 2

/-- **P7.1 Proposition 9 `prop:NRS` at the game level (never reveal second).** In every MPBE of the
post‑revelation subgame, `B`'s revelation hazard vanishes along the path, `B` strictly prefers
withholding (`v11 < v1B`), and the profile is an MPBE of the asymmetric game without revelation. -/
def NRSNecessityStatement : Prop :=
  ∀ (a v r ph e11 v11 : ℝ) (τ : PostRevStrategy) (p v1A v1B v0B : ℝ → ℝ), 0 < a → 0 < v →
    0 < r → 0 ≤ ph → ph < 1 → CompleteInfo11 a v r e11 v11 →
    IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B →
      (∀ t, 0 ≤ t → τ.GB (p t) = 0 ∧ v11 < v1B t) ∧
      IsAsymMPBE a v r ph τ.toAsym p v1A v1B v0B

/-- **P7.2 Converse.** An MPBE of the asymmetric game in which `B`'s withholding value exceeds
`v11` (Proposition 9 `prop:NRS`, first part: `prop_NRS_part1`) is, with `GB = 0`, an MPBE of the
post‑revelation subgame. -/
def NRSSufficiencyStatement : Prop :=
  ∀ (a v r ph e11 v11 : ℝ) (τ : AsymStrategy) (p v1A v1B v0B : ℝ → ℝ), 0 < a → 0 < v → 0 < r →
    CompleteInfo11 a v r e11 v11 → IsAsymMPBE a v r ph τ p v1A v1B v0B →
    (∀ t, 0 ≤ t → v11 < v1B t) →
      IsPostRevMPBE a v r ph v11 ⟨τ.E1A, τ.E1B, τ.E0B, fun _ => 0⟩ p v1A v1B v0B

/-! ## Layer 2d: the pre‑revelation phase (Section 7, steps 3–4) -/

/-- **D‑REV.** A symmetric mixed Markov strategy before any revelation: efforts and the
revelation hazard `G(p)` from the rival's perspective (the paper's `(e¹_M, e⁰_M, g_M)` as
functions of `p_M`). -/
structure RevStrategy where
  E1 : ℝ → ℝ
  E0 : ℝ → ℝ
  G : ℝ → ℝ

/-- Total exogenous hazard faced before any revelation: rival patents `p E¹(p)`, rival reveals
`G(p)`. -/
def revHaz (σ : RevStrategy) (p : ℝ → ℝ) : ℝ → ℝ := fun s => p s * σ.E1 (p s) + σ.G (p s)

/-- Flow value from the rival's revelation to a firm in state 1: `G(p) V^{1,B}_A(p)`. -/
def revJ1 (V1B : ℝ → ℝ) (σ : RevStrategy) (p : ℝ → ℝ) : ℝ → ℝ := fun s => σ.G (p s) * V1B (p s)

/-- Flow value from the rival's revelation to a firm in state 0: `G(p) V^{0,B}_A(p)`. -/
def revJ0 (V0B : ℝ → ℝ) (σ : RevStrategy) (p : ℝ → ℝ) : ℝ → ℝ := fun s => σ.G (p s) * V0B (p s)

/-- The withholding value of a successful firm: it never reveals and uses the equilibrium effort
`E¹ ∘ p` (Appendix F, the value `v¹_M` "assuming the firm itself does not reveal"). -/
def revWithhold (a v r : ℝ) (V1B : ℝ → ℝ) (σ : RevStrategy) (p : ℝ → ℝ) : ℝ → ℝ :=
  payoff a r (fun _ => v) (revJ1 V1B σ p) (revHaz σ p) (σ.E1 ∘ p)

/-- **Symmetric MPBE of the optional‑revelation game before any revelation**, given the
post‑revelation subgame values `V1A V1B V0B : ℝ → ℝ` (functions of the belief at revelation;
Section `sec:ass` values by Proposition 9 `prop:NRS`). Prior `0`.
* regularity: induced paths admissible; `G` piecewise continuous on `[0, 1)` (the paper's
  requirement); `E⁰ − G` Lipschitz at `0` (D‑LIP);
* `bayes`: equation (15) `eq:dotpt:mixed` (D‑BAYES; `MarkovBeliefPath` for prior `0`);
* state 1: free value `v1`; `opt1`/`opt1_reveal`: no deviation (effort path; never reveal, or
  reveal at `s ≥ t` for `V1A(p_s)`) beats it; `supp_reveal`: revealing attains it when
  `G(p_t) > 0`; `supp_withhold`: withholding attains it when `G(p_t) < E⁰(p_t)` or `p_t > 0`;
* state 0: value of the equilibrium effort with up‑value `v1` and the rival's revelation worth
  `V0B(p)`; no deviation (effort path with any continuation `W ≤ v1`) beats it. -/
structure IsRevMPBE (a v r : ℝ) (V1A V1B V0B : ℝ → ℝ) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ) :
    Prop where
  adm1 : AdmissiblePath (σ.E1 ∘ p)
  adm0 : AdmissiblePath (σ.E0 ∘ p)
  admG : AdmissiblePath (σ.G ∘ p)
  G_pw : PiecewiseCont σ.G
  lipAtZero : ∃ L δ : ℝ, 0 < δ ∧
    ∀ x ∈ Ico (0 : ℝ) δ, |(σ.E0 x - σ.G x) - (σ.E0 0 - σ.G 0)| ≤ L * x
  bayes : MarkovBeliefPath p σ.E0 σ.E1 σ.G
  opt1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (revJ1 V1B σ p) (revHaz σ p) e t ≤ v1 t
  opt1_reveal : ∀ t, 0 ≤ t → ∀ e s, AdmissiblePath e → t ≤ s →
    payoffUpTo a r (fun _ => v) (revJ1 V1B σ p) (revHaz σ p) e t s (V1A (p s)) ≤ v1 t
  supp_reveal : ∀ t, 0 ≤ t → 0 < σ.G (p t) → V1A (p t) = v1 t
  supp_withhold : ∀ t, 0 ≤ t → (σ.G (p t) < σ.E0 (p t) ∨ 0 < p t) →
    revWithhold a v r V1B σ p t = v1 t
  val0 : ∀ t, 0 ≤ t → v0 t = payoff a r v1 (revJ0 V0B σ p) (revHaz σ p) (σ.E0 ∘ p) t
  opt0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1 s) →
    payoff a r W (revJ0 V0B σ p) (revHaz σ p) e t ≤ v0 t

/-- Regularity of the subgame value functions needed by the bridges: bounded by `[0, v]`,
`V1A` continuous on `[0, 1)` (true for the paper's values: `V^{1,A}_A` is continuous on
`[0, p*_S]` in `MainTheorem`, and all values lie in `(0, 1)`). -/
structure SubgameValues (v : ℝ) (V1A V1B V0B : ℝ → ℝ) : Prop where
  bddA : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ V1A x ∧ V1A x ≤ v
  bddB1 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ V1B x ∧ V1B x ≤ v
  bddB0 : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ V0B x ∧ V0B x ≤ v
  contA : ContinuousOn V1A (Ico 0 1)
  contB1 : ContinuousOn V1B (Ico 0 1)
  contB0 : ContinuousOn V0B (Ico 0 1)

/-- **P8.1 Necessity (pre‑revelation MPBE ⇒ `IsEqPath` or instant revelation).** At `a = v = 1`,
`r = ρ`, with the subgame values of `MainTheorem` (`V1A ρ`, …): either the path is an equilibrium
path in the sense of `IsEqPath` (with the strategy's own `E0`, `E1`, `G`), or the belief stays at
`0` and the constant pair `(E⁰(0), v⁰(0))` is an instant‑revelation equilibrium `IsIREq`. -/
def RevNecessityStatement : Prop :=
  ∀ (ρ : ℝ) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ), 0 < ρ →
    SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) →
    IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1 →
      IsEqPath ρ p σ.E0 σ.E1 σ.G v0 v1 ∨
      ((∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0 ∧ IsIREq ρ (σ.E0 0) (v0 0))

/-- **P9.1 Sufficiency, mixed/no revelation (`IsEqPath` ⇒ pre‑revelation MPBE).** -/
def RevSufficiencyStatement : Prop :=
  ∀ (ρ : ℝ) (p E0 E1 G v0 v1 : ℝ → ℝ), 0 < ρ → SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) →
    IsEqPath ρ p E0 E1 G v0 v1 →
    (∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Ico (0 : ℝ) δ, |(E0 x - G x) - (E0 0 - G 0)| ≤ L * x) →
    AdmissiblePath (G ∘ p) →
      IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) ⟨E1, E0, G⟩ p v0 v1

/-- **P9.2 Sufficiency, instant revelation (`IsIREq` ⇒ pre‑revelation MPBE).** The constant
strategy `E⁰ = e0`, `E¹ = (1 − V1A(0))`, `G = e0` with `p ≡ 0`, `v0 ≡ v0`, `v1 ≡ V1A(0)`. -/
def IRSufficiencyStatement : Prop :=
  ∀ (ρ e0 v0 : ℝ), 0 < ρ → SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) → IsIREq ρ e0 v0 →
    IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ)
      ⟨fun _ => 1 - V1A ρ 0, fun _ => e0, fun _ => e0⟩ (fun _ => 0) (fun _ => v0)
      (fun _ => V1A ρ 0)

/-! ## Layer 3: the whole optional‑revelation game -/

/-- The equilibrium data of one post‑revelation subgame: belief path and the three value paths. -/
structure PostPath where
  p : ℝ → ℝ
  v1A : ℝ → ℝ
  v1B : ℝ → ℝ
  v0B : ℝ → ℝ

/-- **D‑POST. Symmetric MPBE of the optional‑revelation game** (Section `sec:optional`), at
`(a, v, r)` with complete‑information `(1,1)` value `v11`: one post‑revelation Markov strategy `τ`
with, for every prior `ph ∈ [0, 1)`, an equilibrium path `post ph` of the subgame (Markov
perfection: the same `τ` in every subgame), and a pre‑revelation equilibrium `(σ, p, v0, v1)`
evaluated at the subgame values at their date `0`. (After both have revealed the game is the
complete‑information race in state `(1,1)`, Section `sec:bench`.) -/
structure IsRevGameMPBE (a v r v11 : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath)
    (σ : RevStrategy) (p v0 v1 : ℝ → ℝ) : Prop where
  post_eq : ∀ ph, 0 ≤ ph → ph < 1 →
    IsPostRevMPBE a v r ph v11 τ (post ph).p (post ph).v1A (post ph).v1B (post ph).v0B
  pre_eq : IsRevMPBE a v r (fun ph => (post ph).v1A 0) (fun ph => (post ph).v1B 0)
    (fun ph => (post ph).v0B 0) σ p v0 v1

instance : Nonempty CompleteInfo.Profile := ⟨⟨fun _ _ => 0, fun _ _ => 0⟩⟩

/-- The unique symmetric MPE of the complete‑information race (Proposition 1 `prop:pub`,
`a = v = 1`; `CompleteInfo.exists_unique_isSymMPE`). -/
def pubProfile (r : ℝ) : CompleteInfo.Profile := Classical.epsilon (CompleteInfo.IsSymMPE r)

/-- The complete‑information value `v^{11}_C` at `a = v = 1`. -/
def v11C (r : ℝ) : ℝ := (pubProfile r).V 1 1

/-- **P10.1 Subgame values are the paper's.** In every whole‑game MPBE at `a = v = 1`, `r = ρ`,
the post‑revelation values at date `0` coincide with `MainTheorem.V1A ρ`, `V1B ρ`, `V0B ρ` at
every prior (Proposition 4 `prop:uniqeq1p` for `ph < p*_{BA}`, H0 for `ph > p*_{BA}`, the critical
solution at `p*_{BA}`; via P6.1, P7.1 and `solA_unique`). -/
def PostValuesStatement : Prop :=
  ∀ (ρ : ℝ) (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
    0 < ρ → IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 →
      ∀ ph, 0 ≤ ph → ph < 1 →
        (post ph).v1A 0 = V1A ρ ph ∧ (post ph).v1B 0 = V1B ρ ph ∧ (post ph).v0B 0 = V0B ρ ph

/-- **P10.2 Existence of the post‑revelation equilibria.** At `a = v = 1`, `r = ρ > 0` there is a
post‑revelation strategy `τ` and paths `post` with `IsPostRevMPBE` for every prior, whose values
at `0` are `MainTheorem.V1A ρ`, … (from `solA_spec`, P6.2, P7.2 and part 1 of Proposition 9
`prop:NRS`). -/
def PostExistenceStatement : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ (τ : PostRevStrategy) (post : ℝ → PostPath),
    (∀ ph, 0 ≤ ph → ph < 1 →
      IsPostRevMPBE 1 1 ρ ph (v11C ρ) τ (post ph).p (post ph).v1A (post ph).v1B (post ph).v0B) ∧
    ∀ ph, 0 ≤ ph → ph < 1 →
      (post ph).v1A 0 = V1A ρ ph ∧ (post ph).v1B 0 = V1B ρ ph ∧ (post ph).v0B 0 = V0B ρ ph

/-- **P10.3 Uniqueness of the asymmetric solution at the critical prior** (proved in
`ModelAsymCrit.lean`; the analogue of `MainTheorem.prob1_at_crit`): every solution of Problem S1
`prob:ODE1pe` with `p̂ = p*_{BA}` is the constant critical solution. -/
def AsymCritUniqueStatement : Prop :=
  ∀ (ρ : ℝ) (x : ℝ → Fin 4 → ℝ), 0 < ρ →
    Asymmetric.IsProblemSol ρ (MainTheorem.pStarA ρ) x →
      ∀ t, 0 ≤ t → x t = MainTheorem.xA ρ (MainTheorem.pStarA ρ)

/-- **Proposition 8 at the game level** (`nprop:alleq`): for every `ρ > 0` the optional‑revelation
game has a symmetric MPBE; any two coincide on the pre‑revelation path (`p_t`, `G(p_t)`, `v⁰_t`,
`v¹_t`) and in the subgame values; and the type is no revelation for `ρ ≤ ρ_N`
(`G(p_t) = 0` for all `t`), mixed for `ρ_N < ρ < ρ_I` (`G(p_t) > 0` for some `t`), instant
revelation for `ρ ≥ ρ_I` (`p ≡ 0`, `G(0) = E⁰(0)`). -/
def GameProp12Statement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ ρ, 0 < ρ →
      (∃ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
        IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1) ∧
      (∀ (τ τ' : PostRevStrategy) (post post' : ℝ → PostPath) (σ σ' : RevStrategy)
        (p v0 v1 p' v0' v1' : ℝ → ℝ),
        IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 →
        IsRevGameMPBE 1 1 ρ (v11C ρ) τ' post' σ' p' v0' v1' →
          (∀ t, 0 ≤ t → p t = p' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
        IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < ρ → ρ < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ ρ → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

/-- **P10.4 Assembly.** Proposition 8 `nprop:alleq` in its Lean form (`F234.Prop12Conclusion`,
proved in `MainTheoremN7bTubeFull` from the certificates) together with the bridges gives
Proposition 8 at the game level. -/
def AssemblyStatement : Prop :=
  F234.Prop12Conclusion → RevNecessityStatement → RevSufficiencyStatement →
    IRSufficiencyStatement → PostValuesStatement → PostExistenceStatement →
    GameProp12Statement

/-! ## Optional pieces -/

/-- **P11 Complete information (Section 3).** The first‑step CTMC payoff `CompleteInfo.payoff`
(a stationary profile, constant hazards) is the payoff functional of D‑PAY with constant paths:
in state `(1,1)` against a rival effort `τ11`, `W11 r σ τ = payoff 1 r 1 0 τ11 σ11`. (Stated for
state `(1,1)`; the other states follow the same pattern with the up‑value `W^{k+1,l}`.) -/
def CompleteInfoPayoffStatement : Prop :=
  ∀ (r : ℝ) (σ τ : CompleteInfo.Strategy), 0 < r → (∀ k l, 0 ≤ σ k l) → (∀ k l, 0 ≤ τ k l) →
    CompleteInfo.W11 r σ τ =
      payoff 1 r (fun _ => 1) (fun _ => 0) (fun _ => τ 1 1) (fun _ => σ 1 1) 0

/-- **P13 Normalization at the game level** (Lemma A.3 `lem:norm` for equilibria, `lem_norm` is for
paths): an MPBE for `(a, v, r)` is, after the change of units `t ↦ t a / v`, values `/ v`, efforts
`× a / v`, an MPBE for `(1, 1, a r / v)`. -/
def SymNormalizationStatement : Prop :=
  ∀ (a v r ph : ℝ) (σ : SymStrategy) (p v1 v0 : ℝ → ℝ), 0 < a → 0 < v → 0 < r →
    IsSymMPBE a v r ph σ p v1 v0 →
      IsSymMPBE 1 1 (a * r / v) ph ⟨fun x => a / v * σ.E1 x, fun x => a / v * σ.E0 x⟩
        (fun t => p (t * a / v)) (fun t => v1 (t * a / v) / v) (fun t => v0 (t * a / v) / v)

end

end RevealingRR.Model
