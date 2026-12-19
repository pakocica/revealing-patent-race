import RevealingRR.Bridge
import RevealingRR.SymmetricDynamicsEq
import RevealingRR.RevelationNRS
import RevealingRR.NumericalReductions
import RevealingRR.AsymmetricInformed
import RevealingRR.MixedPhase

/-!
# Proposition 8 (`nprop:alleq`): the top-level theorem

`prop_alleq` states and proves Proposition 8 `nprop:alleq` in the form
`hSM → numerical facts (N1–N7) → analytic regularity → isolated steps → conclusion`.
Each hypothesis is proved in later modules; `Paper/INDEX.md` lists the theorems without hypotheses
behind each result of the paper.

## Objects

Normalization `a = v = 1`, `r = ρ`. Nothing about the value functions is assumed: they are
*defined* from the solutions of Problem 1 `prob:ODEsyme` (`solS`), Problem S1 `prob:ODE1pe` / H0 (`solA`) and the critical
points (`critS`, `critA`), chosen by `Classical.epsilon`. Given `hSM`, these are the unique objects
of Propositions 2 `prop:uniqeq` and 4 `prop:uniqeq1p` and H0 (`solS_spec`, `solS_unique`,
`solA_spec`, `solA_unique`). The thresholds are `Δ_N = D(0)` and `Δ_I` = the right side of
`eq:revinstant` at the root `e⁰_I` of `eq:e0bullet` (explicit formula `e0Iroot`). The numerical
hypotheses are statements about these functions, in the form of the certificates.

## Equilibrium notion

The paper: a symmetric Markov perfect Bayesian equilibrium, with piecewise continuous Markov
strategies `(E⁰_M, E¹_M, G_M)`; Appendix F (`apdx:optional`) turns it into HJB relations along the
pre-revelation path. In Lean an equilibrium at `ρ` is one of:
* `IsIREq ρ e0 v0` — the instant-revelation equilibrium (`IsInstantRevEq` of `prop:IR`);
* `IsEqPath ρ p E0 E1 G v0 v1` — any other symmetric equilibrium, along its pre-revelation path:
  `MixedEqPath` (HJB relations, option to reveal, indifference while mixing), the constraints
  `0 < v⁰ < v¹ < 1`, `v⁰` continuous, `G(0) < E⁰(0)` (Lemma 1 `lem:instantORnever`), `G` piecewise
  continuous. It is *no-revelation* if `G(p_t) = 0` for all `t` and *mixed* if it `Randomizes`.
`isNoRevEq_iff`: the no-revelation equilibrium `IsNoRevEq` of `prop:NR` (date-by-date test along
`p^S`) exists iff some `IsEqPath` never reveals. The passage from the MPBE to these HJB-level
definitions (`eq:max`, `Δt → 0`, one-shot deviations) is not part of this file; it is proved in
`ModelRevelationNec.lean` (`Model.Main.revNec`).

**"Unique equilibrium" in Lean.** For every `ρ > 0` exactly one kind exists (NR iff `ρ ≤ ρ_N`,
mixed iff `ρ_N < ρ < ρ_I`, IR iff `ρ ≥ ρ_I`), and within the kind:
* IR: the pair `(e⁰_I, v⁰_I)` is unique;
* NR: every equilibrium path coincides on `[0, ∞)` with the private-information path
  (`p = p^S`, `v¹ = 1 − e¹_S`, `v⁰ = 1 − e¹_S − e⁰_S`, `G(p_t) = 0`);
* mixed: any two equilibrium paths coincide on path (`p_t`, `G(p_t)`, `v⁰_t`, `v¹_t`).
Strategy functions are determined only at the beliefs the path visits, as in the paper.

## What this file proves beyond the earlier modules

* `IsEqPath.tail`, `IsEqPath.v1_eq`, `IsEqPath.conv`: the inputs `hNR`, `hconv` of
  `prop_charmix_core` (after revelation stops, the path is Problem 1 `prob:ODEsyme`, `v¹ = V¹_S(p)`, `p → p*_S`),
  from Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS` and `prob1_at_crit` (a solution of
  Problem 1 `prob:ODEsyme` from `p*_S` is critical).
* `charmix_main`, `charmix_formula`: Proposition 12 `prop:charmix` (i), (iii) and the hazard formula with `V^{1,A}_A`
  only continuous on `[0, p*_S]` and differentiable on `[0, p*_{BA})`.
* `single_sign_change`, `threshold_N`, `threshold_I`: `ρ_N`, `ρ_I` from the sign
  patterns. `D_shape` (zero counting; Lemma F.1 `nlem:crossingPoint`) from N2.
* The junction of N7: `G_M(p̄_M) > 0` from N2(ii) and N4 (`NumericalReductions.N7_J1_pos_iff`), and
  the slack at `p̄_M` from (J2) (`N7_J2_strict`).
* The mixing phase (formerly the isolated steps `hMixUnique`, `hMixExist`), from N7(a), N4 and the
  regularity `hRegA`, `hRegB` (`MixSol`): `IsEqPath.follows_mix` (Lemma F.2 (ii) `lem:postponeRcor`
  as used by Proposition 8 `nprop:alleq`: every equilibrium path follows the backward mixing
  solution `V⁰_M` on `[0, T]`, with `g = G_M > 0`; downward induction from `T` + Grönwall),
  `IsEqPath.mix_unique` (uniqueness on path: the belief solves `ṗ = H(p) > 0`, time change `τ`, then
  Problem 1 `prob:ODEsyme` after `T`), `exists_mix_path`
  (existence: `p = τ⁻¹` on `[0, τ(p̄_M)]`, then Problem 1 `prob:ODEsyme` from `p̄_M`). Generic tools in
  `MixedPhase.lean`.

## Steps of the paper's proof isolated as hypotheses (see `prop_alleq`)

* `hD4ii` — Lemma F.3 (i) `nlem:mixing`, no permanent mixing (`hstop` of `prop_charmix`): the
  paper's phase-plane argument (the path converges to a critical point of the planar mixing system;
  by Lemma N5.1 a critical point with `g > 0` is a zero of `Φ`; Lemma N5.3 excludes `g = 0` via
  N2(a)) is proved in `D4ii.lean` (`D4ii.D4ii_of_N5`). It takes N5 and N2(a) as inputs.
* `hN7b` — N7(b), with the step from it to non-existence; proved from certificates in
  `MainTheoremN7b.lean`.

## Remarks on the proof

1. **N5 is needed below `ρ_N`.** Uniqueness of the no-revelation equilibrium requires excluding
   mixed equilibria for `ρ ≤ ρ_N`, which uses Lemma F.3 (i) `nlem:mixing` there; N5 (`hN5`) covers
   `[0.1113, ρ_I)`; below `0.1113` it is `hN5_low`, proved in `F234LemmaC.lean` (`n5Split`).
2. **Piecewise continuity of `G`** (the paper's regularity assumption) is used by Lemma F.3 (i)
   `nlem:mixing` (convergence of `G(p_t)`), so it is part of `IsEqPath`.
3. **N4 is used only on `[0, p̄_M] ⊂ [0, p*_{BA})` and only for `ρ ∈ (ρ_N, ρ_I)`** (hazard formula,
   junction). The lower-branch certificate (`ρ ≤ 3`) covers it; N4 beyond `ρ_I` enters only
   through N7(b) (inside `hN7b`).
-/

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

noncomputable section

/-! ## The objects of the paper, for research difficulty `ρ` (normalization `a = v = 1`, `r = ρ`)

Everything is a definition, chosen with `Classical.epsilon`; with `hSM` the choices are the unique
objects of Lemma D.1 `lem:uniqueSSpp`, Lemma E.1 `lem:uniqueSS1p`, Propositions 2 `prop:uniqeq` and
4 `prop:uniqeq1p`, and H0. -/

/-- The symmetric critical point `(e¹_*, e⁰_*, p*_S)` (Lemma D.1 `lem:uniqueSSpp`). -/
def critS (ρ : ℝ) : ℝ × ℝ × ℝ :=
  Classical.epsilon fun c : ℝ × ℝ × ℝ => Symmetric.IsCritical ρ c.1 c.2.1 c.2.2 ∧ 0 < c.1 ∧
    c.1 < 1 ∧ 0 < c.2.1 ∧ c.2.1 < c.1 ∧ 0 < c.2.2 ∧ c.2.2 < 1

/-- `p*_S`, the critical belief of the symmetric private-information game. -/
def pStarS (ρ : ℝ) : ℝ := (critS ρ).2.2

/-- The asymmetric critical point `(e^{1,A}_*, e^{1,B}_*, e^{0,B}_*, p*_{BA})` (Lemma E.1
`lem:uniqueSS1p`). -/
def critA (ρ : ℝ) : ℝ × ℝ × ℝ × ℝ :=
  Classical.epsilon fun c : ℝ × ℝ × ℝ × ℝ => Asymmetric.IsCrit ρ c.1 c.2.1 c.2.2.1 c.2.2.2

/-- `p*_{BA}`, the critical belief of the game with one firm known to be successful. -/
def pStarA (ρ : ℝ) : ℝ := (critA ρ).2.2.2

/-- The solution of Problem 1 (`prob:ODEsyme`) with prior `p̂` (Proposition 2 `prop:uniqeq`):
`(e¹, e⁰, p)`. -/
def solS (ρ ph : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) :=
  Classical.epsilon fun s : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) => Symmetric.Prob1Sol ρ ph s.1 s.2.1 s.2.2

/-- The solution of Problem S1 (`prob:ODE1pe`) with prior `p̂` (Proposition 4 `prop:uniqeq1p` below
`p*_{BA}`, H0 above). -/
def solA (ρ ph : ℝ) : ℝ → Fin 4 → ℝ :=
  Classical.epsilon fun x : ℝ → Fin 4 → ℝ => Asymmetric.IsProblemSol ρ ph x

/-- The belief path of the private-information game (`p^S_t`, prior `0`). -/
def pS (ρ : ℝ) : ℝ → ℝ := (solS ρ 0).2.2

/-- Symmetric equilibrium efforts as functions of the belief: `E¹_S(p)`, `E⁰_S(p)` (initial efforts
of Problem 1 `prob:ODEsyme` with prior `p`; the critical efforts at `p = p*_S`). -/
def E1S (ρ p : ℝ) : ℝ := if p = pStarS ρ then (critS ρ).1 else (solS ρ p).1 0

def E0S (ρ p : ℝ) : ℝ := if p = pStarS ρ then (critS ρ).2.1 else (solS ρ p).2.1 0

/-- The asymmetric state at belief `p`: initial state of Problem S1 `prob:ODE1pe` with prior `p` (lower branch
for `p < p*_{BA}`, upper branch of H0 for `p > p*_{BA}`), the critical point at `p = p*_{BA}`. -/
def xA (ρ p : ℝ) : Fin 4 → ℝ :=
  if p = pStarA ρ then ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2]
  else solA ρ p 0

def E1A (ρ p : ℝ) : ℝ := xA ρ p 0
def E1B (ρ p : ℝ) : ℝ := xA ρ p 1
def E0B (ρ p : ℝ) : ℝ := xA ρ p 2

/-- Values (`a = v = 1`): `V¹_S = 1 − E¹_S`, `V⁰_S = 1 − E¹_S − E⁰_S` (Problem 1 `prob:ODEsyme`),
`V^{1,A}_A = 1 − E^{1,A}_A`, `V^{1,B}_A = 1 − E^{1,B}_A`, `V^{0,B}_A = 1 − E^{1,B}_A − E^{0,B}_A`
(`eq:ODE1p:efforts`). -/
def V1S (ρ p : ℝ) : ℝ := 1 - E1S ρ p
def V0S (ρ p : ℝ) : ℝ := 1 - E1S ρ p - E0S ρ p
def V1A (ρ p : ℝ) : ℝ := 1 - E1A ρ p
def V1B (ρ p : ℝ) : ℝ := 1 - E1B ρ p
def V0B (ρ p : ℝ) : ℝ := 1 - E1B ρ p - E0B ρ p

/-- Slope of `E¹_S` along the symmetric branch: `F¹_S / F^p_S` (`(E¹_S)'` where it exists). -/
def slopeS (ρ p : ℝ) : ℝ :=
  Symmetric.F1 ρ (E1S ρ p) (E0S ρ p) p / Symmetric.Fp ρ (E1S ρ p) (E0S ρ p) p

/-- Slope of `E^{1,A}_A` along the asymmetric branch: `F^{1,A} / F^p` (`(E^{1,A}_A)'`). -/
def slopeA (ρ p : ℝ) : ℝ :=
  Asymmetric.F1A ρ (E1A ρ p) (E1B ρ p) (E0B ρ p) p / Asymmetric.Fp ρ (E1A ρ p) (E1B ρ p) (E0B ρ p) p

/-- `D(p) = V^{1,A}_A(p) − V^1_S(p)`. -/
def D (ρ p : ℝ) : ℝ := V1A ρ p - V1S ρ p

/-- `Δ_N(ρ) = D(0; ρ)` (N1; `nlem:singleCrossing`). -/
def ΔN (ρ : ℝ) : ℝ := D ρ 0

/-- The positive root of `eq:e0bullet` (`qIR` with `a = 1`): `(3/2) e² + (V0B − V1A + r) e − r V1A
= 0`. -/
def e0Iroot (r V1A V0B : ℝ) : ℝ :=
  (-(V0B - V1A + r) + Real.sqrt ((V0B - V1A + r) ^ 2 + 6 * r * V1A)) / 3

/-- `e⁰_I(ρ)`, the instant-revelation effort (`prop:IR`). -/
def e0I (ρ : ℝ) : ℝ := e0Iroot ρ (V1A ρ 0) (V0B ρ 0)

/-- `Δ_I(ρ)`: the right side of `eq:revinstant` at `e⁰_I` (N3). -/
def ΔI (ρ : ℝ) : ℝ := revInstant 1 1 ρ (V1A ρ 0) (V1B ρ 0) (e0I ρ)

/-- The critical-point function `Φ(p)` of the planar mixing system along the asymmetric branch
(Lemma N5.1, `NumericalReductions.PhiN5`). -/
def PhiA (ρ p : ℝ) : ℝ := NumericalReductions.PhiN5 ρ (E1A ρ p) (E1B ρ p) (E0B ρ p) p

/-! ### The mixing phase in belief form (Appendix F.4 `apdx:mixed`; N7) -/

/-- `V̄(p) = V^{1,A}_A(p) + (1 − p)(V^{1,A}_A)'(p)`, with `(V^{1,A}_A)' = −slopeA`. -/
def VBar (ρ p : ℝ) : ℝ := V1A ρ p - (1 - p) * slopeA ρ p

/-- State-0 effort in the mixing phase, `e⁰ = V^{1,A}_A(p) − v⁰` (`a = 1`, indifference). -/
def e0M (ρ p v0 : ℝ) : ℝ := V1A ρ p - v0

/-- The mixing hazard `G_M` of `eq:revODEthetamix` at belief `p` and state-0 value `v⁰`. -/
def GM (ρ p v0 : ℝ) : ℝ :=
  thetaMix 1 ρ p (e0M ρ p v0) (E1A ρ p) (V1A ρ p) (VBar ρ p) (V1B ρ p)

/-- The slack `e⁰ − p E^{1,A}_A − G_M` (`ṗ = (1 − p) · slack`; Lemma 1 `lem:instantORnever` needs
`≥ 0`). -/
def slackM (ρ p v0 : ℝ) : ℝ := e0M ρ p v0 - p * E1A ρ p - GM ρ p v0

/-- Right side of the backward ODE for `V⁰_M(p)` (equation (36) `eq:V0M:ode`):
`(V⁰_M)' = −[(e⁰)²/2 + G V^{0,B}_A − (r + G + p E^{1,A}_A) V⁰_M] / ((1 − p) · slack)`. -/
def mixRHS (ρ p v0 : ℝ) : ℝ :=
  -(e0M ρ p v0 ^ 2 / 2 + GM ρ p v0 * V0B ρ p - (ρ + GM ρ p v0 + p * E1A ρ p) * v0) /
    ((1 - p) * slackM ρ p v0)

/-! ## Specifications under `hSM` -/

section Spec

variable {ρ : ℝ}

theorem critS_spec (hρ : 0 < ρ) :
    Symmetric.IsCritical ρ (critS ρ).1 (critS ρ).2.1 (critS ρ).2.2 ∧ 0 < (critS ρ).1 ∧
      (critS ρ).1 < 1 ∧ 0 < (critS ρ).2.1 ∧ (critS ρ).2.1 < (critS ρ).1 ∧ 0 < (critS ρ).2.2 ∧
      (critS ρ).2.2 < 1 := by
  obtain ⟨e1, e0, p, h⟩ := Symmetric.critical_exists hρ
  exact Classical.epsilon_spec (p := fun c : ℝ × ℝ × ℝ => Symmetric.IsCritical ρ c.1 c.2.1 c.2.2 ∧
    0 < c.1 ∧ c.1 < 1 ∧ 0 < c.2.1 ∧ c.2.1 < c.1 ∧ 0 < c.2.2 ∧ c.2.2 < 1) ⟨(e1, e0, p), h⟩

theorem pStarS_pos (hρ : 0 < ρ) : 0 < pStarS ρ := (critS_spec hρ).2.2.2.2.2.1
theorem pStarS_lt_one (hρ : 0 < ρ) : pStarS ρ < 1 := (critS_spec hρ).2.2.2.2.2.2

theorem critA_spec (hρ : 0 < ρ) :
    Asymmetric.IsCrit ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2 := by
  obtain ⟨c, hc, -⟩ := Asymmetric.lem_uniqueSS1p hρ
  exact Classical.epsilon_spec (p := fun c : ℝ × ℝ × ℝ × ℝ =>
    Asymmetric.IsCrit ρ c.1 c.2.1 c.2.2.1 c.2.2.2) ⟨c, hc⟩

theorem pStarA_pos (hρ : 0 < ρ) : 0 < pStarA ρ := (critA_spec hρ).p_pos
theorem pStarA_lt_one (hρ : 0 < ρ) : pStarA ρ < 1 := (critA_spec hρ).p_lt

variable (hSM : OneDimStableManifoldStatement)
include hSM

/-- Proposition 2 `prop:uniqeq`: for `p̂ ∈ [0, p*_S)`, `solS ρ p̂` solves Problem 1
`prob:ODEsyme`. -/
theorem solS_spec (hρ : 0 < ρ) {ph : ℝ} (hph : ph ∈ Ico 0 (pStarS ρ)) :
    Symmetric.Prob1Sol ρ ph (solS ρ ph).1 (solS ρ ph).2.1 (solS ρ ph).2.2 := by
  obtain ⟨hc, he1, -, -, -, hp0, hp1⟩ := critS_spec hρ
  obtain ⟨e1, e0, p, h, -⟩ := Symmetric.prop_uniqeq hSM hρ hc he1 hp0.le hp1 hph.1 hph.2
  exact Classical.epsilon_spec (p := fun s : (ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ) =>
    Symmetric.Prob1Sol ρ ph s.1 s.2.1 s.2.2) ⟨(e1, e0, p), h⟩

/-- Proposition 2 `prop:uniqeq`, uniqueness: every solution of Problem 1 `prob:ODEsyme` with prior
`p̂ ∈ [0, p*_S)` is `solS ρ p̂`. -/
theorem solS_unique (hρ : 0 < ρ) {ph : ℝ} (hph : ph ∈ Ico 0 (pStarS ρ)) {e1 e0 p : ℝ → ℝ}
    (h : Symmetric.Prob1Sol ρ ph e1 e0 p) {t : ℝ} (ht : 0 ≤ t) :
    e1 t = (solS ρ ph).1 t ∧ e0 t = (solS ρ ph).2.1 t ∧ p t = (solS ρ ph).2.2 t := by
  obtain ⟨hc, he1, -, -, -, hp0, hp1⟩ := critS_spec hρ
  obtain ⟨e1', e0', p', h', hu⟩ := Symmetric.prop_uniqeq hSM hρ hc he1 hp0.le hp1 hph.1 hph.2
  obtain ⟨a1, a2, a3⟩ := hu e1 e0 p h t ht
  obtain ⟨b1, b2, b3⟩ := hu _ _ _ (solS_spec hSM hρ hph) t ht
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩

/-- Proposition 4 `prop:uniqeq1p` (`p̂ < p*_{BA}`) and H0 (`p̂ ∈ (p*_{BA}, 1)`): `solA ρ p̂` solves
Problem S1 `prob:ODE1pe`. -/
theorem solA_spec (hρ : 0 < ρ) {ph : ℝ} (hph0 : 0 ≤ ph) (hph1 : ph < 1) (hne : ph ≠ pStarA ρ) :
    Asymmetric.IsProblemSol ρ ph (solA ρ ph) := by
  have hc := critA_spec hρ
  have hex : ∃ x, Asymmetric.IsProblemSol ρ ph x := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact (Asymmetric.prop_uniqeq1p_of_SM hSM hρ hc hph0 h).1
    · exact (Asymmetric.H0_upper_of_SM hSM hρ hc h hph1).1
  exact Classical.epsilon_spec (p := fun x : ℝ → Fin 4 → ℝ => Asymmetric.IsProblemSol ρ ph x) hex

/-- Uniqueness in Proposition 4 `prop:uniqeq1p` / H0: every solution of Problem S1 `prob:ODE1pe`
with prior `p̂ ≠ p*_{BA}` is `solA ρ p̂`. -/
theorem solA_unique (hρ : 0 < ρ) {ph : ℝ} (hph0 : 0 ≤ ph) (hph1 : ph < 1) (hne : ph ≠ pStarA ρ)
    {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol ρ ph x) : EqOn x (solA ρ ph) (Ici 0) := by
  have hc := critA_spec hρ
  have hs := solA_spec hSM hρ hph0 hph1 hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (Asymmetric.prop_uniqeq1p_of_SM hSM hρ hc hph0 h).2 x _ hx hs
  · exact (Asymmetric.H0_upper_of_SM hSM hρ hc h hph1).2.1 x _ hx hs

/-- Values at `p = 0` satisfy the constraints of Problem S1 `prob:ODE1pe`:
`0 < V^{1,A}_A(0) < 1`, `0 < V^{1,B}_A(0) < 1`, `0 < V^{0,B}_A(0)`. -/
theorem V_at_zero (hρ : 0 < ρ) :
    0 < V1A ρ 0 ∧ V1A ρ 0 < 1 ∧ 0 < V1B ρ 0 ∧ V1B ρ 0 < 1 ∧ 0 < V0B ρ 0 := by
  have hne : (0 : ℝ) ≠ pStarA ρ := (pStarA_pos hρ).ne
  have hs := solA_spec hSM hρ le_rfl zero_lt_one hne
  have ha := hs.adm 0 le_rfl
  have hx : xA ρ 0 = solA ρ 0 0 := by simp [xA, hne]
  simp only [V1A, V1B, V0B, E1A, E1B, E0B, hx]
  refine ⟨by linarith [ha.e1A_lt], by linarith [ha.e1A_pos], by linarith [ha.e1B_lt],
    by linarith [ha.e1B_pos], by linarith [ha.e0B_lt]⟩

end Spec

/-! ## The root `e⁰_I` of `eq:e0bullet` -/

theorem e0Iroot_spec {r V1A V0B : ℝ} (hr : 0 < r) (hV : 0 < V1A) :
    0 < e0Iroot r V1A V0B ∧ qIR 1 r V1A V0B (e0Iroot r V1A V0B) = 0 := by
  set b := V0B - V1A + r
  have hd : 0 ≤ b ^ 2 + 6 * r * V1A := by positivity
  have hs := Real.sq_sqrt hd
  have hlt : b < Real.sqrt (b ^ 2 + 6 * r * V1A) := by
    have h1 : b ^ 2 < b ^ 2 + 6 * r * V1A := by nlinarith [mul_pos hr hV]
    calc b ≤ |b| := le_abs_self b
      _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
      _ < _ := Real.sqrt_lt_sqrt (sq_nonneg _) h1
  refine ⟨by unfold e0Iroot; linarith, ?_⟩
  unfold qIR e0Iroot
  simp only [b] at hs ⊢
  nlinarith [hs]

/-! ## Real-analysis lemmas: a single sign change, zero counting -/

/-- **A single sign change** (the form of the certificates for N1, N3). If `f < 0` on `(0, a]`,
`f > 0` on `[b, ∞)`, and `f' > 0` on `[a, b]`, then `f` has exactly one zero `z` on `(0, ∞)`,
`z ∈ (a, b)`, with `f < 0` on `(0, z)` and `f > 0` on `(z, ∞)`. -/
theorem single_sign_change {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hder : ∀ x ∈ Icc a b, ∃ d, 0 < d ∧ HasDerivAt f d x) :
    ∃ z ∈ Ioo a b, ∀ x, 0 < x → (f x < 0 ↔ x < z) ∧ (f x = 0 ↔ x = z) ∧ (0 < f x ↔ z < x) := by
  have hcont : ContinuousOn f (Icc a b) := fun x hx =>
    (hder x hx).choose_spec.2.continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b) hcont
      (f' := fun x => if h : x ∈ Icc a b then (hder x h).choose else 1) (fun x hx => ?_)
      (fun x hx => ?_)
    · rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      simp only [hx', dite_true]
      exact (hder x hx').choose_spec.2.hasDerivWithinAt
    · rw [interior_Icc] at hx
      have hx' := Ioo_subset_Icc_self hx
      simp only [hx', dite_true]
      exact (hder x hx').choose_spec.1
  have hfa := hneg a ⟨ha, le_rfl⟩
  have hfb := hpos b le_rfl
  obtain ⟨z, hz, hfz⟩ := intermediate_value_Ioo hab.le hcont ⟨hfa, hfb⟩
  have hzI : z ∈ Icc a b := Ioo_subset_Icc_self hz
  -- the sign of `f` at every `x > 0`
  have key : ∀ x, 0 < x → (x < z → f x < 0) ∧ (z < x → 0 < f x) := by
    intro x hx
    refine ⟨fun hxz => ?_, fun hxz => ?_⟩
    · rcases le_or_gt x a with h | h
      · exact hneg x ⟨hx, h⟩
      · have := hmono ⟨h.le, hxz.le.trans hzI.2⟩ hzI hxz; linarith
    · rcases le_or_gt b x with h | h
      · exact hpos x h
      · have := hmono hzI ⟨hzI.1.trans hxz.le, h.le⟩ hxz; linarith
  refine ⟨z, hz, fun x hx => ⟨⟨fun h => ?_, (key x hx).1⟩, ⟨fun h => ?_, fun h => h ▸ hfz⟩,
    ⟨fun h => ?_, (key x hx).2⟩⟩⟩
  · by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h' | h'
    · linarith [(key x hx).2 h']
    · rw [← h'] at h; linarith
  · by_contra hc
    rcases lt_or_gt_of_ne hc with h' | h'
    · linarith [(key x hx).1 h']
    · linarith [(key x hx).2 h']
  · by_contra hc; push Not at hc
    rcases hc.lt_or_eq with h' | h'
    · linarith [(key x hx).1 h']
    · rw [h'] at h; linarith

/-- A derivative `< 0` (within `[0, ∞)`) at a zero `z ≥ 0`: `f < 0` just right of `z`, and, if
`z > 0`, `f > 0` just left of `z`. -/
theorem sign_near_zero {f : ℝ → ℝ} {z d : ℝ} (hz : 0 ≤ z) (hfz : f z = 0)
    (hd : HasDerivWithinAt f d (Ici 0) z) (hneg : d < 0) :
    (∃ δ > 0, ∀ x ∈ Ioo z (z + δ), f x < 0) ∧ (0 < z → ∃ δ > 0, ∀ x ∈ Ioo (z - δ) z, 0 < f x) := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hd
  have hev : ∀ᶠ y in 𝓝[Ici 0 \ {z}] z, slope f z y < 0 := hslope.eventually (gt_mem_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨⟨ε, hε, fun x hx => ?_⟩, fun hz0 => ⟨min ε z, lt_min hε hz0, fun x hx => ?_⟩⟩
  · have hx0 : 0 ≤ x := by linarith [hx.1]
    have hmem : x ∈ Metric.ball z ε ∩ (Ici 0 \ {z}) := by
      refine ⟨?_, hx0, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith [hx.1])]; linarith [hx.2]
      · exact ne_of_gt hx.1
    have : slope f z x < 0 := hball hmem
    rw [slope_def_field, hfz, sub_zero] at this
    exact (div_neg_iff.1 this).elim (fun h => absurd h.2 (not_lt.2 (by linarith [hx.1])))
      (fun h => h.1)
  · have hx0 : 0 ≤ x := by linarith [hx.1, min_le_right ε z]
    have hmem : x ∈ Metric.ball z ε ∩ (Ici 0 \ {z}) := by
      refine ⟨?_, hx0, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith [hx.2])]
        linarith [hx.1, min_le_left ε z]
      · exact ne_of_lt hx.2
    have : slope f z x < 0 := hball hmem
    rw [slope_def_field, hfz, sub_zero] at this
    exact (div_neg_iff.1 this).elim (fun h => h.1)
      (fun h => absurd h.2 (not_lt.2 (by linarith [hx.2])))

/-- **Zero counting, `f(0) ≤ 0`.** If `f` is continuous on `[0, c]`, `f(0) ≤ 0`, and at every zero
`z ∈ [0, c)` of `f` the derivative is negative, then `f ≤ 0` on `[0, c]` and `f < 0` on `(0, c)`. -/
theorem nonpos_of_zeros_down {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Icc 0 c)) (h0 : f 0 ≤ 0)
    (hz : ∀ z ∈ Ico 0 c, f z = 0 → ∃ d < 0, HasDerivWithinAt f d (Ici 0) z) :
    (∀ x ∈ Icc 0 c, f x ≤ 0) ∧ ∀ x ∈ Ioo 0 c, f x < 0 := by
  have hle : ∀ x ∈ Icc 0 c, f x ≤ 0 := by
    intro q hq
    by_contra hpos; push Not at hpos
    set S := Icc 0 q ∩ f ⁻¹' Iic 0
    have hne : S.Nonempty := ⟨0, ⟨le_rfl, hq.1⟩, h0⟩
    have hbdd : BddAbove S := ⟨q, fun t ht => ht.1.2⟩
    have hclosed : IsClosed S :=
      (hc.mono (Icc_subset_Icc le_rfl hq.2)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    set z := sSup S
    have hzS : z ∈ S := hclosed.csSup_mem hne hbdd
    have hzq : z < q := lt_of_le_of_ne hzS.1.2
      (fun h => by rw [h] at hzS; exact absurd hzS.2 (not_le.2 hpos))
    have hright : ∀ x ∈ Ioc z q, 0 < f x := fun x hx => by
      by_contra h; push Not at h
      exact absurd (le_csSup hbdd ⟨⟨hzS.1.1.trans hx.1.le, hx.2⟩, h⟩) (not_le.2 hx.1)
    -- `f z = 0` by continuity from the right
    have hfz : f z = 0 := by
      refine le_antisymm hzS.2 ?_
      have hcw : ContinuousWithinAt f (Ioc z q) z :=
        (hc z ⟨hzS.1.1, hzS.1.2.trans hq.2⟩).mono
          (fun x hx => ⟨hzS.1.1.trans hx.1.le, hx.2.trans hq.2⟩)
      have hne' : (𝓝[Ioc z q] z).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hzq.ne]; exact ⟨le_rfl, hzq.le⟩
      exact ge_of_tendsto hcw (eventually_nhdsWithin_of_forall fun x hx => (hright x hx).le)
    obtain ⟨d, hd, hder⟩ := hz z ⟨hzS.1.1, hzq.trans_le hq.2⟩ hfz
    obtain ⟨⟨δ, hδ, hneg⟩, -⟩ := sign_near_zero hzS.1.1 hfz hder hd
    set x := min (z + δ / 2) q
    have hx : x ∈ Ioc z q := ⟨lt_min (by linarith) hzq, min_le_right _ _⟩
    have h1 := hright x hx
    have h2 := hneg x ⟨hx.1, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    linarith
  refine ⟨hle, fun x hx => lt_of_le_of_ne (hle x (Ioo_subset_Icc_self hx)) fun hfx => ?_⟩
  obtain ⟨d, hd, hder⟩ := hz x ⟨hx.1.le, hx.2⟩ hfx
  obtain ⟨-, hleft⟩ := sign_near_zero hx.1.le hfx hder hd
  obtain ⟨δ, hδ, hpos⟩ := hleft hx.1
  set y := max (x - δ / 2) 0
  have hy : y ∈ Ioo (x - δ) x := ⟨lt_max_of_lt_left (by linarith), max_lt (by linarith) hx.1⟩
  have := hle y ⟨le_max_right _ _, hy.2.le.trans hx.2.le⟩
  linarith [hpos y hy]

/-- **Zero counting, at most one zero.** If `f` is continuous on `[0, c]` and at every zero
`z ∈ [0, c)` the derivative is negative, then `f` has at most one zero in `[0, c)`. -/
theorem zero_unique_of_zeros_down {f : ℝ → ℝ} {c : ℝ} (hc : ContinuousOn f (Icc 0 c))
    (hz : ∀ z ∈ Ico 0 c, f z = 0 → ∃ d < 0, HasDerivWithinAt f d (Ici 0) z)
    {z₁ z₂ : ℝ} (h₁ : z₁ ∈ Ico 0 c) (h₂ : z₂ ∈ Ico 0 c) (hf₁ : f z₁ = 0) (hf₂ : f z₂ = 0) :
    z₁ = z₂ := by
  -- on `[z₁, c]` the shifted function satisfies `nonpos_of_zeros_down`
  wlog hlt : z₁ < z₂ generalizing z₁ z₂
  · rcases lt_or_eq_of_le (not_lt.1 hlt) with h | h
    · exact (this h₂ h₁ hf₂ hf₁ h).symm
    · exact h.symm
  exfalso
  set g : ℝ → ℝ := fun x => f (z₁ + x)
  have hgc : ContinuousOn g (Icc 0 (c - z₁)) := by
    refine hc.comp (continuous_const_add z₁).continuousOn fun x hx => ?_
    exact ⟨by linarith [h₁.1, hx.1], by linarith [hx.2]⟩
  have hgz : ∀ z ∈ Ico 0 (c - z₁), g z = 0 → ∃ d < 0, HasDerivWithinAt g d (Ici 0) z := by
    intro z hzI hgz
    obtain ⟨d, hd, hder⟩ := hz (z₁ + z) ⟨by linarith [h₁.1, hzI.1], by linarith [hzI.2]⟩ hgz
    refine ⟨d, hd, ?_⟩
    have hadd : HasDerivWithinAt (fun x : ℝ => z₁ + x) 1 (Ici 0) z :=
      ((hasDerivAt_id z).const_add z₁).hasDerivWithinAt
    exact (hder.comp z hadd (fun x (hx : 0 ≤ x) => show 0 ≤ z₁ + x by linarith [h₁.1])).congr_deriv
      (mul_one d)
  have hneg := (nonpos_of_zeros_down hgc (by simp [g, hf₁]) hgz).2 (z₂ - z₁)
    ⟨by linarith, by linarith [h₂.2]⟩
  simp only [g, add_sub_cancel] at hneg
  linarith

/-! ## Equilibrium notions (Lean form of a symmetric MPBE, `nprop:alleq`)

A symmetric equilibrium is either the instant-revelation equilibrium (`IsIREq`, the definition
`IsInstantRevEq` of `prop:IR`) or an equilibrium other than instant revelation, described along
its pre-revelation path (`IsEqPath`): the conditions `MixedEqPath` of Appendix `apdx:mixed`, the
paper's constraints `v⁰, v¹ ∈ (0, 1)`, `v⁰ < v¹`, continuity of `v⁰` (as for `v¹`: "it is
associated with a fixed state"), `G(0) < E⁰(0)` (no revelation with certainty at `t = 0`;
Lemma 1 `lem:instantORnever`, `lem_instantORnever`), and piecewise continuity of `G`
(`PiecewiseCont`). Such an equilibrium is *no-revelation* if `G(p_t) = 0` for all `t`, and *mixed*
if `G(p_t) > 0` for some `t`. -/

/-- Piecewise continuity on `[0, 1)`, the paper's regularity requirement on the strategy
functions (main text before Lemma 1 `lem:instantORnever`): finitely many discontinuities and
one-sided limits. Imposed on the hazard `G` only; on path the efforts are continuous anyway
(`e¹ = 1 − v¹`, `e⁰ = v¹ − v⁰`).
-/
def PiecewiseCont (f : ℝ → ℝ) : Prop :=
  (∃ S : Set ℝ, S.Finite ∧ ∀ x ∈ Ico (0 : ℝ) 1, x ∉ S → ContinuousWithinAt f (Ico 0 1) x) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, ∃ l, Tendsto f (𝓝[<] x) (𝓝 l)) ∧
    ∀ x ∈ Ico (0 : ℝ) 1, ∃ l, Tendsto f (𝓝[>] x) (𝓝 l)

theorem piecewiseCont_const (c : ℝ) : PiecewiseCont fun _ => c :=
  ⟨⟨∅, finite_empty, fun _ _ _ => continuousWithinAt_const⟩, fun _ _ => ⟨c, tendsto_const_nhds⟩,
    fun _ _ => ⟨c, tendsto_const_nhds⟩⟩

/-- Instant-revelation equilibrium at `ρ` (`prop:IR`; `a = v = 1`). -/
def IsIREq (ρ e0 v0 : ℝ) : Prop :=
  IsInstantRevEq 1 1 ρ (V1A ρ 0) (V1B ρ 0) (V0B ρ 0) e0 v0

/-- A symmetric equilibrium other than instant revelation at `ρ`, along its pre-revelation path
(`a = v = 1`). Strategies are Markov: `e⁰_t = E0(p_t)`, `e¹_t = E1(p_t)`, `g_t = G(p_t)`. -/
structure IsEqPath (ρ : ℝ) (p E0 E1 G v0 v1 : ℝ → ℝ) : Prop where
  path : MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1
  v0_cont : ContinuousOn v0 (Ici 0)
  cons : ∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1
  notIR : G 0 < E0 0
  G_pw : PiecewiseCont G

/-- The equilibrium path randomizes over revelation at some date. -/
def Randomizes (p G : ℝ → ℝ) : Prop := ∃ t, 0 ≤ t ∧ 0 < G (p t)

/-! ### The tail of an equilibrium path after revelation has stopped is Problem 1 `prob:ODEsyme` -/

/-- Right derivatives with a continuous right side on `[T₀, ∞)` give, after the shift
`u ↦ T₀ + u`, a derivative within `[0, ∞)` (two-sided for `u > 0`). -/
theorem shift_deriv {f g : ℝ → ℝ} {T₀ : ℝ} (hf : ContinuousOn f (Ici T₀))
    (hg : ContinuousOn g (Ici T₀)) (hd : ∀ t, T₀ ≤ t → HasDerivWithinAt f (g t) (Ici t) t)
    {s : ℝ} (hs : 0 ≤ s) : HasDerivWithinAt (fun u => f (T₀ + u)) (g (T₀ + s)) (Ici 0) s := by
  rcases hs.lt_or_eq with h | h
  · have := Asymmetric.hasDerivAt_of_rderiv (show T₀ < T₀ + s by linarith) hf hg hd
    exact (this.comp_const_add T₀ s).hasDerivWithinAt
  · subst h
    have hadd : HasDerivWithinAt (fun u : ℝ => T₀ + u) 1 (Ici 0) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add T₀).hasDerivWithinAt
    have h0 := hd T₀ le_rfl
    rw [← add_zero T₀] at h0
    exact (h0.comp (0 : ℝ) hadd
      (fun x (hx : 0 ≤ x) => show T₀ + 0 ≤ T₀ + x by linarith)).congr_deriv
      (mul_one _)

section Tail

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- **Once revelation has stopped, the equilibrium continues as the private-information game**
(the analytic input `hNR` of `prop_charmix_core`, here proved): if `G(p_t) = 0` for `t ≥ T₀`, then
`(1 − v¹, v¹ − v⁰, p)` shifted by `T₀` solves Problem 1 `prob:ODEsyme` with prior `p_{T₀}`. -/
theorem IsEqPath.tail (hP : IsEqPath ρ p E0 E1 G v0 v1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hG : ∀ t, T₀ ≤ t → G (p t) = 0) :
    Symmetric.Prob1Sol ρ (p T₀) (fun s => 1 - v1 (T₀ + s))
      (fun s => v1 (T₀ + s) - v0 (T₀ + s)) (fun s => p (T₀ + s)) := by
  have hM := hP.path
  have hB := hM.belief
  set g1 : ℝ → ℝ := fun t => 1 / 2 * (1 - v1 t) ^ 2 - (ρ + p t * (1 - v1 t)) * v1 t
  set g0 : ℝ → ℝ := fun t => 1 / 2 * (v1 t - v0 t) ^ 2 - (ρ + p t * (1 - v1 t)) * v0 t
  set gp : ℝ → ℝ := fun t => (1 - p t) * ((v1 t - v0 t) - p t * (1 - v1 t))
  have hsub : Ici T₀ ⊆ Ici 0 := Ici_subset_Ici.2 hT₀
  have cv1 : ContinuousOn v1 (Ici T₀) := hM.v1_cont.mono hsub
  have cv0 : ContinuousOn v0 (Ici T₀) := hP.v0_cont.mono hsub
  have cp : ContinuousOn p (Ici T₀) := hB.cont.mono hsub
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by
    have := hM.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by
    have := hM.foc0 t ht; linarith
  have d1 : ∀ t, T₀ ≤ t → HasDerivWithinAt (fun t => 1 - v1 t) (g1 t) (Ici t) t := by
    intro t ht
    have h := (hM.v1_deriv t (hT₀.trans ht)).const_sub 1
    convert h using 1
    rw [hG t ht, hE1 t (hT₀.trans ht)]; simp only [g1]; ring
  have d0 : ∀ t, T₀ ≤ t → HasDerivWithinAt (fun t => v1 t - v0 t) (g0 t - g1 t) (Ici t) t := by
    intro t ht
    have h := (hM.v1_deriv t (hT₀.trans ht)).sub (hM.v0_deriv t (hT₀.trans ht))
    convert h using 1
    rw [hG t ht, hE1 t (hT₀.trans ht), hE0 t (hT₀.trans ht)]; simp only [g0, g1]; ring
  have dp : ∀ t, T₀ ≤ t → HasDerivWithinAt p (gp t) (Ici t) t := by
    intro t ht
    have h := hB.deriv t (mem_Ici.2 (hT₀.trans ht))
    convert h using 1
    simp only [drift, gp]
    rw [hG t ht, hE1 t (hT₀.trans ht), hE0 t (hT₀.trans ht)]; ring
  have cg1 : ContinuousOn g1 (Ici T₀) :=
    (continuousOn_const.mul ((continuousOn_const.sub cv1).pow 2)).sub
      ((continuousOn_const.add (cp.mul (continuousOn_const.sub cv1))).mul cv1)
  have cg0 : ContinuousOn g0 (Ici T₀) :=
    (continuousOn_const.mul ((cv1.sub cv0).pow 2)).sub
      ((continuousOn_const.add (cp.mul (continuousOn_const.sub cv1))).mul cv0)
  have cgp : ContinuousOn gp (Ici T₀) := by
    simp only [gp]
    exact (continuousOn_const.sub cp).mul ((cv1.sub cv0).sub (cp.mul (continuousOn_const.sub cv1)))
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, by simp, fun s hs => ?_, ?_⟩
  · have := shift_deriv (f := fun t => 1 - v1 t) (continuousOn_const.sub cv1) cg1 d1 hs
    convert this using 1
    simp only [g1, Symmetric.F1]; ring
  · have := shift_deriv (f := fun t => v1 t - v0 t) (g := fun t => g0 t - g1 t) (cv1.sub cv0)
      (cg0.sub cg1) d0 hs
    convert this using 1
    simp only [g0, g1, Symmetric.F0]; ring
  · have := shift_deriv cp cgp dp hs
    convert this using 1
    simp only [gp, Symmetric.Fp]
  · obtain ⟨c0, c01, c1⟩ := hP.cons (T₀ + s) (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith,
      hB.nonneg _ (mem_Ici.2 (by linarith)),
      hB.lt_one _ (mem_Ici.2 (by linarith))⟩
  · exact ⟨fun q => E1 q, fun q => E0 q, fun s hs =>
      ⟨(hE1 (T₀ + s) (by linarith)).symm, (hE0 (T₀ + s) (by linarith)).symm⟩⟩

end Tail

/-- Shifting a right derivative: `f'(a + u)` within `[a + u, ∞)` is the right derivative of
`x ↦ f (a + x)` at `u`. -/
theorem rderiv_comp_add {f : ℝ → ℝ} {d a u : ℝ} (h : HasDerivWithinAt f d (Ici (a + u)) (a + u)) :
    HasDerivWithinAt (fun x => f (a + x)) d (Ici u) u :=
  (h.comp u (((hasDerivAt_id u).const_add a).hasDerivWithinAt (s := Ici u))
    (fun x hx => by simp only [mem_Ici] at hx ⊢; linarith)).congr_deriv (mul_one d)

/-- **A solution of Problem 1 `prob:ODEsyme` that starts at the critical belief `p*_S` sits at the critical
point.** Its belief is monotone (Markov) and converges to `p*_S` (Lemma D.3 `lem:SalltoSS`), so it
is constant; then `ė¹ = F¹(e¹, p*_S) = k_t (e¹ − e¹_*)` with `k_t → (1/2 + p*_S) e¹_* + ρ/e¹_* > 0`,
and a bounded solution of such an equation vanishes (`nonpos_of_linODE_hom`); backward uniqueness
(`Prob1Sol.eq_crit_zero`) carries this to `t = 0`. -/
theorem prob1_at_crit {ρ : ℝ} (hρ : 0 < ρ) {e1 e0 p : ℝ → ℝ}
    (h : Symmetric.Prob1Sol ρ (pStarS ρ) e1 e0 p) : e1 0 = (critS ρ).1 ∧ e0 0 = (critS ρ).2.1 := by
  obtain ⟨hc, he1s, he1s1, -, -, hps0, hps1⟩ := critS_spec hρ
  set e1s := (critS ρ).1
  set e0s := (critS ρ).2.1
  set ps := (critS ρ).2.2
  have hpsdef : pStarS ρ = ps := rfl
  rw [hpsdef] at h
  obtain ⟨hl1, -, hlp, -⟩ := Symmetric.lem_SalltoSS hρ h hc he1s hps0.le hps1
  -- the belief is constant
  obtain ⟨E1, E0, hE⟩ := h.markov
  have hmono : MonotoneOn p (Ici 0) ∨ AntitoneOn p (Ici 0) := by
    refine RevealingRR.monotoneOn_or_antitoneOn_of_autonomous
      (Φ := fun q => Symmetric.Fp ρ (E1 q) (E0 q) q) h.cont_p ?_
    intro t ht
    have := (h.dp t ht).mono (Ici_subset_Ici.2 ht)
    obtain ⟨h1, h0⟩ := hE t ht
    rw [h1, h0] at this
    exact this
  have hconst : ∀ t, 0 ≤ t → p t = ps := by
    intro t ht
    rcases hmono with hm | hm
    · have h1 : ps ≤ p t := by rw [← h.init]; exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have h2 : p t ≤ ps := ge_of_tendsto hlp (eventually_atTop.2 ⟨t, fun s hs =>
        hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)
      linarith
    · have h1 : p t ≤ ps := by rw [← h.init]; exact hm (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have h2 : ps ≤ p t := le_of_tendsto hlp (eventually_atTop.2 ⟨t, fun s hs =>
        hm (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)
      linarith
  -- the rate `k_t` and its positive limit
  set k : ℝ → ℝ := fun t => (1 / 2 + ps) * (e1 t + e1s) + ρ - ps
  have hF1s : Symmetric.F1 ρ e1s e0s ps = 0 := hc.1
  set kinf := (1 / 2 + ps) * (e1s + e1s) + ρ - ps
  have hkinf : 0 < kinf := by
    have : kinf * e1s = (1 / 2 + ps) * e1s ^ 2 + ρ := by
      simp only [kinf]; simp only [Symmetric.F1] at hF1s; linear_combination hF1s
    have h2 : 0 < kinf * e1s := by rw [this]; positivity
    exact pos_of_mul_pos_left h2 he1s.le
  have hk : Tendsto k atTop (𝓝 kinf) :=
    ((hl1.add tendsto_const_nhds).const_mul (1 / 2 + ps)).add_const ρ |>.sub_const ps
  obtain ⟨t₁', ht₁'⟩ := eventually_atTop.1 (hk.eventually (lt_mem_nhds (half_lt_self hkinf)))
  set t₁ := max t₁' 0
  have ht₁ : 0 ≤ t₁ := le_max_right _ _
  -- `w_u = e¹(t₁ + u) − e¹_*` solves `ẇ = k w`
  have hd : ∀ t, 0 ≤ t → HasDerivWithinAt e1 (k t * (e1 t - e1s)) (Ici t) t := by
    intro t ht
    have := (h.d1 t ht).mono (Ici_subset_Ici.2 ht)
    convert this using 1
    rw [hconst t ht]
    simp only [k, Symmetric.F1] at hF1s ⊢
    linear_combination -hF1s
  set w : ℝ → ℝ := fun u => e1 (t₁ + u) - e1s
  have hwd : ∀ u, 0 ≤ u → HasDerivWithinAt w (k (t₁ + u) * w u) (Ici u) u := fun u hu =>
    (rderiv_comp_add (hd (t₁ + u) (by linarith))).sub_const e1s
  have hwc : ContinuousOn w (Ici 0) :=
    ((h.cont_e1.comp ((continuous_const_add t₁).continuousOn (s := Ici 0)) fun u hu => by
      simp only [mem_Ici] at hu ⊢; linarith)).sub continuousOn_const
  have hkc : ∀ u, 0 ≤ u → kinf / 2 ≤ k (t₁ + u) := fun u hu =>
    (ht₁' (t₁ + u) (by linarith [le_max_left t₁' 0])).le
  have hw1 := RevealingRR.nonpos_of_linODE_hom (by linarith) hkc hwc hwd (B := 1) fun u hu => by
    have := (h.cons (t₁ + u) (by linarith)).2.1; simp only [w]; linarith
  have hw2 := RevealingRR.nonpos_of_linODE_hom (w := fun u => -w u) (by linarith) hkc hwc.neg
    (fun u hu => by convert (hwd u hu).neg using 1; ring) (B := 1) fun u hu => by
      have := (h.cons (t₁ + u) (by linarith)).1; simp only [w]; linarith
  have he1t : e1 t₁ = e1s := by
    have a := hw1 0 le_rfl; have b := hw2 0 le_rfl
    simp only [w, add_zero] at a b; linarith
  -- `ṗ = 0` gives `e⁰ = p*_S e¹`
  have he0t : e0 t₁ = e0s := by
    have hd0 : HasDerivWithinAt p 0 (Ici 0) t₁ :=
      (hasDerivWithinAt_const t₁ (Ici 0) ps).congr (fun y hy => hconst y hy) (hconst t₁ ht₁)
    have hFp := (uniqueDiffOn_Ici 0 t₁ ht₁).eq_deriv _ (h.dp t₁ ht₁) hd0
    rw [hconst t₁ ht₁, he1t] at hFp
    simp only [Symmetric.Fp] at hFp
    have h1 : e0 t₁ - ps * e1s = 0 :=
      (mul_eq_zero.1 hFp).resolve_left (by linarith)
    have := (hc.eqs hps1).1
    linarith
  have hX := Symmetric.Prob1Sol.eq_crit_zero h hc ht₁ (by
    simp only [Symmetric.Prob1Sol.X]; rw [he1t, he0t, hconst t₁ ht₁])
  simp only [Symmetric.Prob1Sol.X] at hX
  obtain ⟨a, b, -⟩ := Symmetric.vec3_inj hX
  exact ⟨a, b⟩

namespace IsEqPath

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- After revelation stops, the belief converges to `p*_S` (Lemma D.3 `lem:SalltoSS` for the tail;
the input `hconv` of `prop_charmix_core`). -/
theorem conv (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hG : ∀ t, T₀ ≤ t → G (p t) = 0) : Tendsto p atTop (𝓝 (pStarS ρ)) := by
  obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  have hl := (Symmetric.lem_SalltoSS hρ (hP.tail hT₀ hG) hc he1s hps0.le hps1).2.2.1
  have hsh : Tendsto (fun t : ℝ => t + -T₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  exact (hl.comp hsh).congr fun t => by simp only [Function.comp]; congr 1; ring

theorem le_pStarS (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hG : ∀ t, T₀ ≤ t → G (p t) = 0) {t : ℝ} (ht : 0 ≤ t) : p t ≤ pStarS ρ :=
  ge_of_tendsto (hP.conv hρ hT₀ hG) (eventually_atTop.2 ⟨t, fun _s hs =>
    hP.path.belief.monotoneOn (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hs)) hs⟩)

variable (hSM : OneDimStableManifoldStatement)
include hSM

/-- **Once revelation has stopped, `v¹_t = V¹_S(p_t)`** (the analytic input `hNR` of
`prop_charmix_core`, proved here from Proposition 2 `prop:uniqeq` and `prob1_at_crit`). -/
theorem v1_eq (hρ : 0 < ρ) (hP : IsEqPath ρ p E0 E1 G v0 v1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hG : ∀ t, T₀ ≤ t → G (p t) = 0) {t : ℝ} (ht : T₀ ≤ t) : v1 t = V1S ρ (p t) := by
  have ht0 : 0 ≤ t := hT₀.trans ht
  have htail := hP.tail ht0 (fun s hs => hG s (ht.trans hs))
  have hle := hP.le_pStarS hρ hT₀ hG ht0
  have hnn := hP.path.belief.nonneg t (mem_Ici.2 ht0)
  rcases hle.lt_or_eq with hlt | heq
  · have := (solS_unique hSM hρ ⟨hnn, hlt⟩ htail le_rfl).1
    simp only [add_zero] at this
    have hE : E1S ρ (p t) = (solS ρ (p t)).1 0 := by simp [E1S, hlt.ne]
    simp only [V1S, hE]
    linarith
  · rw [heq] at htail
    have := (prob1_at_crit hρ htail).1
    simp only [add_zero] at this
    have hE : E1S ρ (p t) = (critS ρ).1 := by simp [E1S, heq]
    simp only [V1S, hE]
    linarith

end IsEqPath

/-! ### Proposition 12 `prop:charmix` along an equilibrium path -/

section Charmix

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- **Proposition 12 `prop:charmix` (i), (iii)** for an equilibrium path that randomizes and stops
revealing (`hstop`, Lemma F.3 (i) `nlem:mixing`). This is `prop_charmix_core` with its analytic
inputs `hNR`, `hconv` proved (`IsEqPath.v1_eq`, `IsEqPath.conv`) and `V^{1,A}_A` only continuous on
`[0, p*_S]`. `T = revEnd g > 0`; `g = 0` on `[T, ∞)` and `g > 0` arbitrarily close to `T` from the
left; `v¹_T = V^{1,A}_A(p_T)`, so `D(p_T) = 0`; `0 < p_T < p*_S`. -/
theorem charmix_main (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0)
    (hcont : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ))) (hN2a : D ρ (pStarS ρ) < 0) :
    0 < revEnd (fun t => G (p t)) ∧ (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
      (∀ ε, 0 < ε → ε ≤ revEnd (fun t => G (p t)) →
        ∃ s, revEnd (fun t => G (p t)) - ε < s ∧ s < revEnd (fun t => G (p t)) ∧ 0 < G (p s)) ∧
      v1 (revEnd fun t => G (p t)) = V1A ρ (p (revEnd fun t => G (p t))) ∧
      D ρ (p (revEnd fun t => G (p t))) = 0 ∧ 0 < p (revEnd fun t => G (p t)) ∧
      p (revEnd fun t => G (p t)) < pStarS ρ := by
  set T := revEnd fun t => G (p t)
  have hM := hP.path
  have hB := hM.belief
  obtain ⟨hTpos, hzero, hnear⟩ := revEnd_spec (g := fun t => G (p t)) hM.G_nonneg hM.G_rcont
    hstop hrand
  have hmaps : ∀ s, 0 ≤ s → p s ∈ Icc 0 (pStarS ρ) := fun s hs =>
    ⟨hB.nonneg s (mem_Ici.2 hs), hP.le_pStarS hρ hTpos.le hzero hs⟩
  -- (i) indifference at `T`, by continuity of `v¹ − V^{1,A}_A(p)`
  have hv1T : v1 T = V1A ρ (p T) := by
    have hTn : Ici (0 : ℝ) ∈ 𝓝 T := Ici_mem_nhds hTpos
    have hc1 : ContinuousAt v1 T := hM.v1_cont.continuousAt hTn
    have hc2 : ContinuousAt (fun s => V1A ρ (p s)) T := by
      have hcw : ContinuousWithinAt (fun s => V1A ρ (p s)) (Ici 0) T :=
        ContinuousWithinAt.comp (g := V1A ρ) (hcont (p T) (hmaps T hTpos.le))
          (hB.cont T (mem_Ici.2 hTpos.le)) (fun s hs => hmaps s hs)
      exact hcw.continuousAt hTn
    by_contra hne
    have hev : ∀ᶠ s in 𝓝 T, v1 s - V1A ρ (p s) ≠ 0 :=
      (hc1.sub hc2).eventually_ne (sub_ne_zero.2 hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    obtain ⟨s, hs1, hs2, hs3⟩ := hnear (min δ T) (lt_min hδ hTpos) (min_le_right _ _)
    have hs0 : 0 ≤ s := by have := min_le_right δ T; linarith
    have hds : dist s T < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
      have := min_le_left δ T; linarith
    exact hball hds (sub_eq_zero.2 (hM.indiff s hs0 hs3))
  have hDT : D ρ (p T) = 0 := by
    have := hP.v1_eq hSM hρ hTpos.le hzero le_rfl
    simp only [D]; linarith
  have hpT : p T < pStarS ρ := by
    refine lt_of_le_of_ne (hmaps T hTpos.le).2 fun h => ?_
    rw [h] at hDT; linarith
  exact ⟨hTpos, hzero, hnear, hv1T, hDT, hB.pos_of_G_lt hP.notIR hTpos, hpT⟩

/-- **Proposition `prop:charmix` (ii), the formula** `eq:revODEthetamix`: at a date `t < T` from
which the hazard stays positive up to `T`, `g_t = G_M(p_t, v⁰_t)`, given the slope of
`E^{1,A}_A` at `p_t` and N4 at `p_t` (`V̄(p_t) < V^{1,B}_A(p_t)`). -/
theorem charmix_formula (hP : IsEqPath ρ p E0 E1 G v0 v1) {t T : ℝ} (ht : 0 ≤ t) (htT : t < T)
    (hpos : ∀ s ∈ Ico t T, 0 < G (p s))
    (hdiff : HasDerivWithinAt (E1A ρ) (slopeA ρ (p t)) (Ici 0) (p t))
    (hN4 : VBar ρ (p t) < V1B ρ (p t)) : G (p t) = GM ρ (p t) (v0 t) := by
  have hM := hP.path
  have hB := hM.belief
  have hind : ∀ s ∈ Ico t T, v1 s = V1A ρ (p s) := fun s hs =>
    hM.indiff s (ht.trans hs.1) (hpos s hs)
  have hV : HasDerivWithinAt (V1A ρ) (-slopeA ρ (p t)) (Ici 0) (p t) := by
    have := hdiff.const_sub 1
    exact this
  have hcomp := hV.comp t (hB.deriv t (mem_Ici.2 ht))
    (fun s hs => mem_Ici.2 (hB.nonneg s (ht.trans hs)))
  have hevq : v1 =ᶠ[𝓝[Ici t] t] (V1A ρ ∘ p) := by
    filter_upwards [Ico_mem_nhdsGE htT] with s hs using hind s hs
  have h2 := hcomp.congr_of_eventuallyEq hevq (hind t ⟨le_rfl, htT⟩)
  have hderiv := (uniqueDiffWithinAt_Ici t).eq_deriv _ (hM.v1_deriv t ht) h2
  have hE0 : E0 (p t) = e0M ρ (p t) (v0 t) := by
    have := hM.foc0 t ht; simp only [e0M]; rw [← hind t ⟨le_rfl, htT⟩]; linarith
  have key := g_eq_thetaMix (a := 1) (v := 1) (r := ρ) (p := p t) (e0 := E0 (p t))
    (e1 := E1 (p t)) (g := G (p t)) (v1 := v1 t) (v1d := -slopeA ρ (p t) * drift E0 E1 G (p t))
    (VA := V1A ρ (p t)) (V1B := V1B ρ (p t)) (D := -slopeA ρ (p t)) one_pos
    (hind t ⟨le_rfl, htT⟩) (hM.foc1 t ht) (by rw [← hderiv]; ring) (by unfold drift; ring)
    (by have : V1A ρ (p t) + (1 - p t) * -slopeA ρ (p t) = VBar ρ (p t) := by
          simp only [VBar]; ring
        rw [this]; exact ne_of_lt hN4)
  rw [key, hE0]
  simp only [GM, VBar, V1A]
  congr 1 <;> ring

end Charmix

/-! ### The no-revelation equilibrium is the private-information path -/

section NR

variable {ρ : ℝ}

variable (hSM : OneDimStableManifoldStatement)
include hSM

/-- Along the private-information path: `p^S_t < p*_S` and `V¹_S(p^S_t) = 1 − e¹_t` (Proposition 2
`prop:uniqeq`, time shift). -/
theorem pS_props (hρ : 0 < ρ) :
    ContinuousOn (pS ρ) (Ici 0) ∧ MonotoneOn (pS ρ) (Ici 0) ∧ pS ρ 0 = 0 ∧
      (∀ t, 0 ≤ t → pS ρ t < pStarS ρ) ∧ Tendsto (pS ρ) atTop (𝓝 (pStarS ρ)) ∧
      ∀ t, 0 ≤ t → V1S ρ (pS ρ t) = 1 - (solS ρ 0).1 t := by
  obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  have h0 : (0 : ℝ) ∈ Ico 0 (pStarS ρ) := ⟨le_rfl, hps0⟩
  have h := solS_spec hSM hρ h0
  obtain ⟨hsm, hlim, -⟩ := Symmetric.prop_eincdec hSM hρ hc he1s hps0.le hps1 le_rfl hps0 h
  have hlt : ∀ t, 0 ≤ t → pS ρ t < pStarS ρ := fun t ht =>
    lt_of_lt_of_le (hsm (mem_Ici.2 ht) (mem_Ici.2 (by linarith : 0 ≤ t + 1)) (lt_add_one t))
      (ge_of_tendsto hlim (eventually_atTop.2 ⟨t + 1, fun s hs =>
        hsm.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hs⟩))
  refine ⟨h.cont_p, hsm.monotoneOn, h.init, hlt, hlim, fun t ht => ?_⟩
  have hsh := h.shift ht
  have hmem : pS ρ t ∈ Ico 0 (pStarS ρ) := ⟨(h.cons t ht).2.2.2.2.1, hlt t ht⟩
  have := (solS_unique hSM hρ hmem hsh le_rfl).1
  simp only [zero_add] at this
  have hE : E1S ρ (pS ρ t) = (solS ρ (pS ρ t)).1 0 := by simp [E1S, (hlt t ht).ne]
  simp only [V1S, hE]
  unfold pS at this ⊢; linarith

/-- An equilibrium path without revelation is the private-information path (Proposition 2
`prop:uniqeq`). -/
theorem IsEqPath.nr_path (hρ : 0 < ρ) {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hG : ∀ t, 0 ≤ t → G (p t) = 0) {t : ℝ} (ht : 0 ≤ t) :
    p t = pS ρ t ∧ v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t := by
  have htail := hP.tail le_rfl (fun s hs => hG s hs)
  rw [hP.path.belief.init] at htail
  obtain ⟨hps0, -⟩ := (critS_spec hρ).2.2.2.2.2
  obtain ⟨a, b, c⟩ := solS_unique hSM hρ ⟨le_rfl, hps0⟩ htail ht
  simp only [zero_add] at a b c
  exact ⟨c, by linarith, by linarith⟩

/-- **The no-revelation equilibrium of `prop:NR` is the equilibrium path without revelation.**
`IsNoRevEq` (the paper's date-by-date test, `prop_NR`) holds iff some equilibrium path
(`IsEqPath`) never reveals. -/
theorem isNoRevEq_iff (hρ : 0 < ρ) :
    IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔
      ∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 ∧ ∀ t, 0 ≤ t → G (p t) = 0 := by
  obtain ⟨-, -, -, -, -, hps0, -⟩ := critS_spec hρ
  have hS := solS_spec hSM hρ (⟨le_rfl, hps0⟩ : (0 : ℝ) ∈ Ico 0 (pStarS ρ))
  obtain ⟨-, -, -, -, -, hV⟩ := pS_props hSM hρ
  constructor
  · intro hNR
    set e1 := (solS ρ 0).1
    set e0 := (solS ρ 0).2.1
    set q := (solS ρ 0).2.2
    obtain ⟨E1f, E0f, hE⟩ := hS.markov
    have hq0 : q 0 = 0 := hS.init
    refine ⟨q, E0f, E1f, fun _ => 0, fun t => 1 - e1 t - e0 t, fun t => 1 - e1 t, ⟨⟨?_, ?_, ?_, ?_,
      ?_, ?_, fun _ _ => le_rfl, fun _ _ => continuousWithinAt_const, ?_, ?_⟩, ?_, ?_, ?_,
      piecewiseCont_const 0⟩, fun _ _ => rfl⟩
    · refine ⟨hS.cont_p, fun t ht => ?_, hq0, fun t ht => (hS.cons t ht).2.2.2.2.1,
        fun t ht => (hS.cons t ht).2.2.2.2.2⟩
      have := (hS.dp t ht).mono (Ici_subset_Ici.2 (mem_Ici.1 ht))
      convert this using 1
      obtain ⟨h1, h0⟩ := hE t ht
      simp only [drift, Symmetric.Fp, h1, h0]; ring
    · intro t ht
      have := ((hS.d1 t ht).mono (Ici_subset_Ici.2 ht)).const_sub 1
      convert this using 1
      obtain ⟨h1, -⟩ := hE t ht
      simp only [Symmetric.F1, ← h1]; ring
    · intro t ht; obtain ⟨h1, -⟩ := hE t ht; rw [← h1]; ring
    · intro t ht
      have := (((hS.d1 t ht).mono (Ici_subset_Ici.2 ht)).const_sub 1).sub
        ((hS.d0 t ht).mono (Ici_subset_Ici.2 ht))
      convert this using 1
      obtain ⟨h1, h0⟩ := hE t ht
      simp only [Symmetric.F1, Symmetric.F0, ← h1, ← h0]; ring
    · intro t ht; obtain ⟨-, h0⟩ := hE t ht; rw [← h0]; ring
    · exact continuousOn_const.sub hS.cont_e1
    · intro t ht
      rw [← hV t ht]
      exact hNR t ht
    · intro t ht h; exact absurd h (lt_irrefl 0)
    · exact (continuousOn_const.sub hS.cont_e1).sub hS.cont_e0
    · intro t ht
      obtain ⟨c1, c2, c3, c4, -⟩ := hS.cons t ht
      exact ⟨by linarith, by linarith, by linarith⟩
    · obtain ⟨-, h0⟩ := hE 0 le_rfl
      rw [hq0] at h0
      have := (hS.cons 0 le_rfl).2.2.1
      change (0 : ℝ) < E0f 0
      linarith
  · rintro ⟨p, E0, E1, G, v0, v1, hP, hG⟩ t ht
    obtain ⟨hp, hv1, -⟩ := hP.nr_path hSM hρ hG ht
    have hopt := hP.path.option t ht
    rw [hp] at hopt
    rw [hV t ht, ← hv1]
    exact hopt

end NR

/-! ## The thresholds `ρ_N`, `ρ_I` from the sign patterns (N1, N3) -/

/-- N1 on `ρ ∈ (0, 10]` together with the tail `ρ ≥ 6` gives the threshold
`ρ_N`. -/
theorem threshold_N
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∀ ρ, 0 < ρ →
      (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ) :=
  single_sign_change (by norm_num) (by norm_num) hN1.1
    (fun x hx => by
      rcases le_or_gt x 10 with h | h
      · exact hN1.2.1 x ⟨hx, h⟩
      · exact hN1_tail x (by linarith)) hN1.2.2

/-- N3 on `ρ ∈ (0, 10]` with the tail `ρ ≥ 6` gives the threshold `ρ_I`. -/
theorem threshold_I
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0) :
    ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000), ∀ ρ, 0 < ρ →
      (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ) := by
  obtain ⟨z, hz, h⟩ := single_sign_change (f := fun ρ => -ΔI ρ) (a := 1706 / 10000)
    (b := 1707 / 10000) (by norm_num) (by norm_num) (fun x hx => by simp [hN3.1 x hx])
    (fun x hx => by
      rcases le_or_gt x 10 with h | h
      · simp [hN3.2.1 x ⟨hx, h⟩]
      · simp [hN3_tail x (by linarith)])
    (fun x hx => by
      obtain ⟨d, hd, hder⟩ := hN3.2.2 x hx
      exact ⟨-d, by linarith, hder.neg⟩)
  refine ⟨z, hz, fun ρ hρ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h ρ hρ
  simp only [neg_neg_iff_pos, neg_eq_zero, Left.neg_pos_iff] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-! ## The shape of `D` (N2), the crossing `p̄_M`, and the junction (N7) -/

/-- `p*_{BA} < p*_S` (Proposition 7 `prop:compSS`, `prop_compSS`). -/
theorem pStarA_lt_pStarS {ρ : ℝ} (hρ : 0 < ρ) : pStarA ρ < pStarS ρ := by
  obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  exact (Asymmetric.prop_compSS hρ (critA_spec hρ) hc he1s hps0.le hps1).2.2.2

section Dshape

variable {ρ : ℝ}

/-- `D = E¹_S − E^{1,A}_A` has derivative `slopeS − slopeA` on `[0, p*_{BA})` (given the
regularity hypotheses `hRegS`, `hRegA` of the main theorem). -/
theorem D_hasDeriv (hρ : 0 < ρ)
    (hRegS : ∀ p ∈ Ico 0 (pStarS ρ), HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ p ∈ Ico 0 (pStarA ρ), HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    {z : ℝ} (hz : z ∈ Ico 0 (pStarA ρ)) :
    HasDerivWithinAt (D ρ) (slopeS ρ z - slopeA ρ z) (Ici 0) z := by
  have hzS : z ∈ Ico 0 (pStarS ρ) := ⟨hz.1, hz.2.trans (pStarA_lt_pStarS hρ)⟩
  have hDf : D ρ = fun p => E1S ρ p - E1A ρ p := by funext q; simp only [D, V1A, V1S]; ring
  rw [hDf]
  exact (hRegS z hzS).sub (hRegA z hz)

/-- **N2 as used by Proposition 8 `nprop:alleq`.** With N2 (`hN2i`: `D < 0` on
`[p*_{BA}, p*_S]`; `hN2ii`: `D' < 0` at every zero) and the regularity hypotheses:
(a) if `D(0) ≤ 0` then `D ≤ 0` on `[0, p*_S]` and `D < 0` on `(0, p*_S)`;
(b) if `D(0) > 0` then `D` has exactly one zero `p̄_M` in `(0, p*_S)`, and `p̄_M < p*_{BA}`
(`nlem:crossingPoint`). -/
theorem D_shape (hρ : 0 < ρ)
    (hN2i : ∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0)
    (hN2ii : ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hRegS : ∀ p ∈ Ico 0 (pStarS ρ), HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ p ∈ Ico 0 (pStarA ρ), HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ))) :
    (D ρ 0 ≤ 0 → (∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≤ 0) ∧ ∀ p ∈ Ioo 0 (pStarS ρ), D ρ p < 0) ∧
      (0 < D ρ 0 → (∃ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0) ∧
        ∀ z₁ ∈ Ioo 0 (pStarS ρ), ∀ z₂ ∈ Ioo 0 (pStarS ρ), D ρ z₁ = 0 → D ρ z₂ = 0 → z₁ = z₂) := by
  have hAS := pStarA_lt_pStarS hρ
  have hA0 := pStarA_pos hρ
  have hcont : ContinuousOn (D ρ) (Icc 0 (pStarA ρ)) := by
    have h1 : ContinuousOn (E1A ρ) (Icc 0 (pStarA ρ)) := hRegC.mono (Icc_subset_Icc le_rfl hAS.le)
    have h2 : ContinuousOn (E1S ρ) (Icc 0 (pStarA ρ)) := fun x hx =>
      ((hRegS x ⟨hx.1, hx.2.trans_lt hAS⟩).continuousWithinAt).mono
        (fun y hy => mem_Ici.2 hy.1)
    have hDf : D ρ = fun p => E1S ρ p - E1A ρ p := by funext q; simp only [D, V1A, V1S]; ring
    rw [hDf]; exact h2.sub h1
  have hz : ∀ z ∈ Ico 0 (pStarA ρ), D ρ z = 0 → ∃ d < 0, HasDerivWithinAt (D ρ) d (Ici 0) z :=
    fun z hzI hDz => ⟨_, hN2ii z hzI hDz, D_hasDeriv hρ hRegS hRegA hzI⟩
  -- zeros lie below `p*_{BA}`
  have hbelow : ∀ z ∈ Icc 0 (pStarS ρ), D ρ z = 0 → z < pStarA ρ := fun z hzI hDz => by
    by_contra h; push Not at h; linarith [hN2i z ⟨h, hzI.2⟩]
  refine ⟨fun h0 => ?_, fun h0 => ⟨?_, fun z₁ h₁ z₂ h₂ hD₁ hD₂ => ?_⟩⟩
  · obtain ⟨hle, hlt⟩ := nonpos_of_zeros_down hcont h0 hz
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · rcases le_or_gt x (pStarA ρ) with h | h
      · exact hle x ⟨hx.1, h⟩
      · exact (hN2i x ⟨h.le, hx.2⟩).le
    · rcases lt_or_ge x (pStarA ρ) with h | h
      · exact hlt x ⟨hx.1, h⟩
      · exact hN2i x ⟨h, hx.2.le⟩
  · obtain ⟨pb, hpb, hDpb⟩ := intermediate_value_Ioo' hA0.le hcont
      ⟨hN2i _ ⟨le_rfl, hAS.le⟩, h0⟩
    exact ⟨pb, hpb, hDpb⟩
  · have hz₁ := hbelow z₁ (Ioo_subset_Icc_self h₁) hD₁
    have hz₂ := hbelow z₂ (Ioo_subset_Icc_self h₂) hD₂
    exact zero_unique_of_zeros_down hcont hz ⟨h₁.1.le, hz₁⟩ ⟨h₂.1.le, hz₂⟩ hD₁ hD₂

end Dshape

/-- **N7 (J2), strict form** (cf. `NumericalReductions.N7_J2`): given N4 at `p̄`, `p̄ < 1` and
`e⁰ − p̄ e > 0`,
`G_M(p̄) < E⁰_S(p̄) − p̄ E¹_S(p̄) ⇔ E^{1,B}_A(p̄) − E¹_S(p̄) < (1 − p̄)(E¹_S)'(p̄)`. -/
theorem N7_J2_strict {r pb e e0 b dA dS : ℝ}
    (hS : dS * Symmetric.Fp r e e0 pb = Symmetric.F1 r e e0 pb)
    (hN4 : (1 - e) - (1 - pb) * dA < 1 - b) (hp : pb < 1) (hs : 0 < e0 - pb * e) :
    thetaMix 1 r pb e0 e (1 - e) ((1 - e) - (1 - pb) * dA) (1 - b) < e0 - pb * e ↔
      b - e < (1 - pb) * dS := by
  rw [NumericalReductions.N7_J1 hS, div_lt_iff_of_neg (by linarith)]
  unfold Symmetric.Fp
  have h1 : 0 < 1 - pb := by linarith
  constructor
  · intro H
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg hs.le (show 0 ≤ b - e - (1 - pb) * dS by linarith)]
  · intro H
    nlinarith [mul_pos hs (show 0 < (1 - pb) * dS - (b - e) by linarith)]

/-! ## The mixing phase: every equilibrium path follows the backward solution of N7(a)

Lemma F.2 (ii) `lem:postponeRcor` as used in the proof of Proposition 8 `nprop:alleq`: the
mixing phase that ends at `T` extends back to `t = 0`, and on `[0, T]` the path is the backward
mixing solution `V⁰_M` of N7(a) in the time parametrization `ṗ = (1 − p) · slack`. Hence two
equilibrium paths with the same junction belief coincide. -/

section MixPhase

variable {ρ pb : ℝ} {V0M : ℝ → ℝ}

/-- At indifference (`v¹ = V^{1,A}_A(p)`), the right derivative of `v¹ − V^{1,A}_A(p_t)` without
the revelation term is `G_M · (V^{1,B}_A − V̄)` (the identity behind Lemma F.2 (ii)
`lem:postponeRcor`). -/
theorem Q_at_indiff {q v0 : ℝ} (hN4 : VBar ρ q < V1B ρ q) :
    -((1 - V1A ρ q) ^ 2 / 2 - (ρ + q * (1 - V1A ρ q)) * V1A ρ q) +
      slopeA ρ q * ((1 - q) * ((V1A ρ q - v0) - q * (1 - V1A ρ q))) =
      GM ρ q v0 * (V1B ρ q - VBar ρ q) := by
  have hd : VBar ρ q - V1B ρ q ≠ 0 := (sub_neg.2 hN4).ne
  simp only [GM, thetaMix, e0M]
  rw [show V1B ρ q - VBar ρ q = -(VBar ρ q - V1B ρ q) by ring, mul_neg, div_mul_cancel₀ _ hd]
  simp only [VBar, V1A]; ring

/-- Slope of the affine map `v⁰ ↦ G_M(p, v⁰)`. -/
def gmSlope (ρ q : ℝ) : ℝ := (V1A ρ q - VBar ρ q) / (VBar ρ q - V1B ρ q)

theorem GM_affine {q v w : ℝ} (hN4 : VBar ρ q < V1B ρ q) :
    GM ρ q v = GM ρ q w + gmSlope ρ q * (v - w) := by
  have hd : VBar ρ q - V1B ρ q ≠ 0 := (sub_neg.2 hN4).ne
  simp only [GM, thetaMix, e0M, gmSlope]
  field_simp
  ring

/-- The coefficient `K` of the linear equation `(v⁰ − V⁰_M(p))˙ = K · (v⁰ − V⁰_M(p))` along a
mixing path (`v = v⁰_t`, `w = V⁰_M(p_t)`). -/
def Kmix (ρ q v w : ℝ) : ℝ :=
  -((v + w - 2 * V1A ρ q) / 2 + gmSlope ρ q * V0B ρ q -
      (ρ + (GM ρ q w - gmSlope ρ q * w) + q * E1A ρ q) - gmSlope ρ q * (v + w)) +
    -(e0M ρ q w ^ 2 / 2 + GM ρ q w * V0B ρ q - (ρ + GM ρ q w + q * E1A ρ q) * w) *
      (1 + gmSlope ρ q) / slackM ρ q w

theorem W_identity {q v w : ℝ} (hN4 : VBar ρ q < V1B ρ q) (hS : slackM ρ q w ≠ 0)
    (hq : q < 1) :
    -(1 / 2 * e0M ρ q v ^ 2 + GM ρ q v * V0B ρ q - (ρ + GM ρ q v + q * E1A ρ q) * v) -
      mixRHS ρ q w * ((1 - q) * (e0M ρ q v - q * E1A ρ q - GM ρ q v)) =
      Kmix ρ q v w * (v - w) := by
  rw [GM_affine (v := v) (w := w) hN4]
  simp only [mixRHS, Kmix, slackM, e0M] at hS ⊢
  generalize GM ρ q w = gw at hS ⊢
  generalize gmSlope ρ q = g1 at hS ⊢
  have h1q : 1 - q ≠ 0 := by linarith
  field_simp
  ring

/-- The backward mixing solution of N7(a) on `[0, p̄]`, with the facts about the asymmetric branch
used along it: N4 on `[0, p̄]`, the slope of `E^{1,A}_A` (`hRegA`) and continuity of
`E^{1,B}_A`, `E^{0,B}_A` and of that slope (`hRegB`). -/
structure MixSol (ρ pb : ℝ) (V0M : ℝ → ℝ) : Prop where
  pb_pos : 0 < pb
  pb_lt : pb < 1
  term : V0M pb = V0S ρ pb
  deriv : ∀ q ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc 0 pb) q
  GM_pos : ∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q)
  slack_pos : ∀ q ∈ Icc 0 pb, 0 < slackM ρ q (V0M q)
  N4 : ∀ q ∈ Icc 0 pb, VBar ρ q < V1B ρ q
  dA : ∀ q ∈ Icc 0 pb, HasDerivWithinAt (E1A ρ) (slopeA ρ q) (Ici 0) q
  cB : ContinuousOn (E1B ρ) (Icc 0 pb)
  c0B : ContinuousOn (E0B ρ) (Icc 0 pb)
  cS : ContinuousOn (slopeA ρ) (Icc 0 pb)

namespace MixSol

variable (hM : MixSol ρ pb V0M)
include hM

theorem cA : ContinuousOn (E1A ρ) (Icc 0 pb) := fun q hq =>
  (hM.dA q hq).continuousWithinAt.mono Icc_subset_Ici_self

theorem cW : ContinuousOn V0M (Icc 0 pb) := fun q hq => (hM.deriv q hq).continuousWithinAt

variable {s : Set ℝ} {x y z : ℝ → ℝ} (hx : ContinuousOn x s) (hmaps : ∀ t ∈ s, x t ∈ Icc 0 pb)
include hx hmaps

theorem cVA : ContinuousOn (fun t => V1A ρ (x t)) s := continuousOn_const.sub (hM.cA.comp hx hmaps)

theorem cVBar : ContinuousOn (fun t => VBar ρ (x t)) s :=
  (hM.cVA hx hmaps).sub ((continuousOn_const.sub hx).mul (hM.cS.comp hx hmaps))

theorem cV1B : ContinuousOn (fun t => V1B ρ (x t)) s := continuousOn_const.sub (hM.cB.comp hx hmaps)

theorem cV0B : ContinuousOn (fun t => V0B ρ (x t)) s :=
  (continuousOn_const.sub (hM.cB.comp hx hmaps)).sub (hM.c0B.comp hx hmaps)

theorem cden : ContinuousOn (fun t => VBar ρ (x t) - V1B ρ (x t)) s :=
  (hM.cVBar hx hmaps).sub (hM.cV1B hx hmaps)

omit hx in
theorem den_ne {t : ℝ} (ht : t ∈ s) : VBar ρ (x t) - V1B ρ (x t) ≠ 0 :=
  (sub_neg.2 (hM.N4 _ (hmaps t ht))).ne

theorem cg1 : ContinuousOn (fun t => gmSlope ρ (x t)) s :=
  ((hM.cVA hx hmaps).sub (hM.cVBar hx hmaps)).div (hM.cden hx hmaps) fun _ ht =>
    hM.den_ne hmaps ht

theorem cGM (hy : ContinuousOn y s) : ContinuousOn (fun t => GM ρ (x t) (y t)) s := by
  have cA := hM.cA.comp hx hmaps
  have cVA := hM.cVA hx hmaps
  have cVBar := hM.cVBar hx hmaps
  have h : ContinuousOn (fun t => 1 / 2 * E1A ρ (x t) ^ 2 -
      (ρ + (V1A ρ (x t) - y t)) * V1A ρ (x t) +
      ((V1A ρ (x t) - y t) - x t * E1A ρ (x t)) * VBar ρ (x t)) s :=
    ((continuousOn_const.mul (cA.pow 2)).sub ((continuousOn_const.add (cVA.sub hy)).mul cVA)).add
      (((cVA.sub hy).sub (hx.mul cA)).mul cVBar)
  exact h.div (hM.cden hx hmaps) fun _ ht => hM.den_ne hmaps ht

theorem cslack (hy : ContinuousOn y s) : ContinuousOn (fun t => slackM ρ (x t) (y t)) s :=
  (((hM.cVA hx hmaps).sub hy).sub (hx.mul (hM.cA.comp hx hmaps))).sub (hM.cGM hx hmaps hy)

theorem cK (hy : ContinuousOn y s) (hz : ContinuousOn z s)
    (hS : ∀ t ∈ s, slackM ρ (x t) (z t) ≠ 0) :
    ContinuousOn (fun t => Kmix ρ (x t) (y t) (z t)) s := by
  have cA := hM.cA.comp hx hmaps
  have cVA := hM.cVA hx hmaps
  have cV0B := hM.cV0B hx hmaps
  have cg1 := hM.cg1 hx hmaps
  have cGz := hM.cGM hx hmaps hz
  have h1 : ContinuousOn (fun t => -((y t + z t - 2 * V1A ρ (x t)) / 2 +
      gmSlope ρ (x t) * V0B ρ (x t) -
      (ρ + (GM ρ (x t) (z t) - gmSlope ρ (x t) * z t) + x t * E1A ρ (x t)) -
      gmSlope ρ (x t) * (y t + z t))) s :=
    (((((hy.add hz).sub (continuousOn_const.mul cVA)).div_const 2).add (cg1.mul cV0B)).sub
      ((continuousOn_const.add (cGz.sub (cg1.mul hz))).add (hx.mul cA))).sub
      (cg1.mul (hy.add hz)) |>.neg
  have h2 : ContinuousOn (fun t => -((V1A ρ (x t) - z t) ^ 2 / 2 + GM ρ (x t) (z t) * V0B ρ (x t) -
      (ρ + GM ρ (x t) (z t) + x t * E1A ρ (x t)) * z t) * (1 + gmSlope ρ (x t))) s :=
    ((((cVA.sub hz).pow 2).div_const 2).add (cGz.mul cV0B)).sub
      (((continuousOn_const.add cGz).add (hx.mul cA)).mul hz) |>.neg.mul
      (continuousOn_const.add cg1)
  exact h1.add (h2.div (hM.cslack hx hmaps hz) hS)

end MixSol

section Follow

variable {p E0 E1 G v0 v1 : ℝ → ℝ}

/-- **Lemma F.2 (ii) `lem:postponeRcor` along an equilibrium path** (in the form used by
Proposition 8 `nprop:alleq`). If the mixing phase of an equilibrium path ends at `T > 0`
at `p_T = p̄` with `v¹_T = V^{1,A}_A(p̄)`, `v⁰_T = V⁰_S(p̄)`, and `V⁰_M` is the backward mixing
solution of N7(a) on `[0, p̄]`, then on `[0, T]` the path is that solution: `v¹ = V^{1,A}_A(p)`,
`v⁰ = V⁰_M(p)`, and `g = G_M(p, V⁰_M(p)) > 0` on `[0, T)`.

Proof: downward induction from `T`. Where `Δ = v¹ − V^{1,A}_A(p) = 0` and `W = v⁰ − V⁰_M(p) = 0`,
the drift of `Δ` without revelation is `G_M (V^{1,B}_A − V̄) > 0` (N7(a), N4), so going back in
time `Δ` cannot have been positive (it would have grown with `g = 0`), hence `Δ ≡ 0`, the hazard is
`G_M(p, v⁰)` (indifference), and `W' = K W` gives `W ≡ 0` (Grönwall). -/
theorem IsEqPath.follows_mix (hP : IsEqPath ρ p E0 E1 G v0 v1) (hM : MixSol ρ pb V0M) {T : ℝ}
    (hT : 0 < T) (hpT : p T = pb) (hv1T : v1 T = V1A ρ pb) (hv0T : v0 T = V0S ρ pb) :
    (∀ t ∈ Icc 0 T, v1 t = V1A ρ (p t) ∧ v0 t = V0M (p t)) ∧
      ∀ t ∈ Ico 0 T, G (p t) = GM ρ (p t) (V0M (p t)) := by
  have hE := hP.path
  have hB := hE.belief
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hpT ▸ hB.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hT.le) ht.2⟩
  have hp1 : ∀ t ∈ Icc 0 T, p t < 1 := fun t ht => (hmaps t ht).2.trans_lt hM.pb_lt
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cv0 : ContinuousOn v0 (Icc 0 T) := hP.v0_cont.mono Icc_subset_Ici_self
  have cv1 : ContinuousOn v1 (Icc 0 T) := hE.v1_cont.mono Icc_subset_Ici_self
  have cS : ContinuousOn (fun t => slopeA ρ (p t)) (Icc 0 T) := hM.cS.comp cp hmaps
  have cW : ContinuousOn (fun t => V0M (p t)) (Icc 0 T) := hM.cW.comp cp hmaps
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) := cv1.sub (hM.cVA cp hmaps)
  have cWd : ContinuousOn (fun s => v0 s - V0M (p s)) (Icc 0 T) := cv0.sub cW
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set Qf : ℝ → ℝ := fun t => -((1 - v1 t) ^ 2 / 2 - (ρ + p t * (1 - v1 t)) * v1 t) +
    slopeA ρ (p t) * ((1 - p t) * ((v1 t - v0 t) - p t * (1 - v1 t))) with hQf
  set κf : ℝ → ℝ := fun t => V1B ρ (p t) - v1 t + (1 - p t) * slopeA ρ (p t) with hκf
  have cQ : ContinuousOn Qf (Icc 0 T) :=
    (((continuousOn_const.sub cv1).pow 2).div_const 2 |>.sub
      ((continuousOn_const.add (cp.mul (continuousOn_const.sub cv1))).mul cv1)).neg.add
      (cS.mul ((continuousOn_const.sub cp).mul ((cv1.sub cv0).sub
        (cp.mul (continuousOn_const.sub cv1)))))
  -- the right derivative of `Δ = v¹ − V^{1,A}_A(p)`
  have hΔd : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => v1 s - V1A ρ (p s))
      (Qf t - G (p t) * κf t) (Ici t) t := by
    intro t ht
    have h1 := hE.v1_deriv t ht.1
    have h2 := (hM.dA (p t) (hmaps t (Ico_subset_Icc_self ht))).comp t
      (hB.deriv t (mem_Ici.2 ht.1))
      (fun s hs => mem_Ici.2 (hB.nonneg s (mem_Ici.2 (ht.1.trans hs))))
    refine (h1.sub (h2.const_sub 1)).congr_deriv ?_
    simp only [hQf, hκf, drift, hE1 t ht.1, hE0 t ht.1]
    ring
  -- where `Δ ≡ 0` on a right neighbourhood, the hazard is `G_M(p, v⁰)`
  have hGeq : ∀ y ∈ Ico 0 T, ∀ z, y < z → (∀ x ∈ Icc y z, v1 x - V1A ρ (p x) = 0) →
      G (p y) = GM ρ (p y) (v0 y) := by
    intro y hy z hyz hz
    have h0 : HasDerivWithinAt (fun s => v1 s - V1A ρ (p s)) 0 (Ici y) y :=
      (hasDerivWithinAt_const y _ (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Icc_mem_nhdsGE hyz] with x hx using hz x hx) (hz y ⟨le_rfl, hyz.le⟩)
    have heq := (uniqueDiffWithinAt_Ici y).eq_deriv _ (hΔd y hy) h0
    have hv1 : v1 y = V1A ρ (p y) := by linarith [hz y ⟨le_rfl, hyz.le⟩]
    have hN4 := hM.N4 (p y) (hmaps y (Ico_subset_Icc_self hy))
    have hQ' : Qf y = GM ρ (p y) (v0 y) * (V1B ρ (p y) - VBar ρ (p y)) := by
      simp only [hQf]; rw [hv1]; exact Q_at_indiff hN4
    have hκ : κf y = V1B ρ (p y) - VBar ρ (p y) := by simp only [hκf, VBar, hv1]; ring
    rw [hQ', hκ] at heq
    exact mul_right_cancel₀ (sub_pos.2 hN4).ne' (by linarith)
  have key : ∀ t ∈ Icc 0 T, v1 t - V1A ρ (p t) = 0 ∧ v0 t - V0M (p t) = 0 := by
    refine MixedPhase.backward_induction (P := fun t => v1 t - V1A ρ (p t) = 0 ∧
      v0 t - V0M (p t) = 0) hT.le ⟨by rw [hv1T, hpT]; ring, by rw [hv0T, hpT, hM.term]; ring⟩
      (fun t ht hR => ?_) (fun t₁ ht₁ hP1 => ?_)
    · have hsub : Icc t T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
      exact ⟨MixedPhase.eq_of_right_lim (f := fun s => v1 s - V1A ρ (p s)) ht.2
          ((cΔ t (Ico_subset_Icc_self ht)).mono hsub)
          fun x hx => (hR x hx).1,
        MixedPhase.eq_of_right_lim (f := fun s => v0 s - V0M (p s)) ht.2
          ((cWd t (Ico_subset_Icc_self ht)).mono hsub)
          fun x hx => (hR x hx).2⟩
    have ht₁m : t₁ ∈ Icc 0 T := ⟨ht₁.1.le, ht₁.2⟩
    have hv1 : v1 t₁ = V1A ρ (p t₁) := by linarith [hP1.1]
    have hv0 : v0 t₁ = V0M (p t₁) := by linarith [hP1.2]
    have hQ1 : 0 < Qf t₁ := by
      have hN4 := hM.N4 _ (hmaps t₁ ht₁m)
      have hQ' : Qf t₁ = GM ρ (p t₁) (v0 t₁) * (V1B ρ (p t₁) - VBar ρ (p t₁)) := by
        simp only [hQf]; rw [hv1]; exact Q_at_indiff hN4
      rw [hQ', hv0]; exact mul_pos (hM.GM_pos _ (hmaps t₁ ht₁m)) (sub_pos.2 hN4)
    obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1
      (eventually_nhdsWithin_iff.1 ((cQ t₁ ht₁m).eventually (lt_mem_nhds hQ1)))
    set ε := min (δ / 2) t₁ with hε_def
    have hε : 0 < ε := lt_min (by linarith) ht₁.1
    have hεt : ε ≤ t₁ := min_le_right _ _
    have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hI : ∀ x ∈ Icc (t₁ - ε) t₁, x ∈ Icc 0 T := fun x hx =>
      ⟨by linarith [hx.1], hx.2.trans ht₁.2⟩
    have hQI : ∀ x ∈ Icc (t₁ - ε) t₁, 0 < Qf x := fun x hx => hδQ (by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])
      (hI x hx)
    -- (i) `Δ ≡ 0` on `[t₁ − ε, t₁]`
    have hΔI : ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
      intro x hx
      by_contra hne
      have hx0 := hI x hx
      have hpos : 0 < v1 x - V1A ρ (p x) :=
        lt_of_le_of_ne (by linarith [hE.option x hx0.1]) (Ne.symm hne)
      have hxt : x < t₁ := lt_of_le_of_ne hx.2 fun h => hne (h ▸ hP1.1)
      have hb := image_le_of_deriv_right_lt_deriv_boundary'
        (f := fun s => -(v1 s - V1A ρ (p s))) (f' := fun s => -(Qf s - G (p s) * κf s))
        (a := x) (b := t₁) (B := fun _ => -((v1 x - V1A ρ (p x)) / 2)) (B' := fun _ => 0)
        (cΔ.neg.mono (Icc_subset_Icc hx0.1 ht₁.2))
        (fun s hs => (hΔd s ⟨hx0.1.trans hs.1, hs.2.trans_le ht₁.2⟩).neg)
        (by linarith) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
        (fun s hs hfs => by
          have hs0 : 0 ≤ s := hx0.1.trans hs.1
          have hG0 : G (p s) = 0 := by
            rcases (hE.G_nonneg s hs0).lt_or_eq with h | h
            · have := hE.indiff s hs0 h; linarith
            · exact h.symm
          rw [hG0, zero_mul, sub_zero]
          linarith [hQI s ⟨hx.1.trans hs.1, hs.2.le⟩]) ⟨hxt.le, le_rfl⟩
      linarith [hP1.1]
    -- (iii) `W ≡ 0` on `[t₁ − ε, t₁]`, by Grönwall
    have hIsub : Icc (t₁ - ε) t₁ ⊆ Icc 0 T := fun x hx => hI x hx
    have cK : ContinuousOn (fun s => Kmix ρ (p s) (v0 s) (V0M (p s))) (Icc (t₁ - ε) t₁) :=
      hM.cK (cp.mono hIsub) (fun t ht => hmaps t (hI t ht)) (cv0.mono hIsub) (cW.mono hIsub)
        fun t ht => (hM.slack_pos _ (hmaps t (hI t ht))).ne'
    obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn cK
    have hWI : ∀ x ∈ Icc (t₁ - ε) t₁, v0 x - V0M (p x) = 0 := by
      intro x hx
      refine MixedPhase.eq_zero_of_rderiv_linear (K := fun s => Kmix ρ (p s) (v0 s) (V0M (p s)))
        (M := Mb) (cWd.mono hIsub) (fun s hs => ?_)
        (fun s hs => by have := hMb s (Ico_subset_Icc_self hs); rwa [Real.norm_eq_abs] at this)
        (by linarith [hP1.2]) hx
      have hsI : s ∈ Icc (t₁ - ε) t₁ := Ico_subset_Icc_self hs
      have hs0 : s ∈ Ico 0 T := ⟨(hI s hsI).1, hs.2.trans_le ht₁.2⟩
      have hv1s : v1 s = V1A ρ (p s) := by linarith [hΔI s hsI]
      have hGs : G (p s) = GM ρ (p s) (v0 s) :=
        hGeq s hs0 t₁ hs.2 fun x hx => hΔI x ⟨hs.1.trans hx.1, hx.2⟩
      have hms := hmaps s (Ico_subset_Icc_self hs0)
      have h1 := hE.v0_deriv s hs0.1
      have h2 : HasDerivWithinAt (fun r => V0M (p r))
          (mixRHS ρ (p s) (V0M (p s)) * drift E0 E1 G (p s)) (Ici s) s :=
        ((hM.deriv (p s) hms).comp s ((hB.deriv s (mem_Ici.2 hs0.1)).mono Icc_subset_Ici_self)
          (fun r hr => hmaps r ⟨hs0.1.trans hr.1, hr.2⟩)).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGE hs0.2)
      refine (h1.sub h2).congr_deriv ?_
      have hid := W_identity (ρ := ρ) (q := p s) (v := v0 s) (w := V0M (p s)) (hM.N4 _ hms)
        (hM.slack_pos _ hms).ne' (hp1 s (Ico_subset_Icc_self hs0))
      rw [drift, hE1 s hs0.1, hE0 s hs0.1, hGs, hv1s, ← hid]
      simp only [e0M, V1A]
      ring
    exact ⟨ε, hε, fun x hx => ⟨hΔI x hx, hWI x hx⟩⟩
  refine ⟨fun t ht => ⟨by linarith [(key t ht).1], by linarith [(key t ht).2]⟩, fun t ht => ?_⟩
  have hv0 : v0 t = V0M (p t) := by linarith [(key t (Ico_subset_Icc_self ht)).2]
  rw [← hv0]
  exact hGeq t ht T ht.2 fun x hx => (key x ⟨ht.1.trans hx.1, hx.2⟩).1

end Follow

/-- The belief drift along the backward mixing solution: `H(p) = (1 − p) · slack(p, V⁰_M(p))`. -/
def Hmix (ρ : ℝ) (V0M : ℝ → ℝ) (q : ℝ) : ℝ := (1 - q) * slackM ρ q (V0M q)

theorem MixSol.cH (hM : MixSol ρ pb V0M) : ContinuousOn (Hmix ρ V0M) (Icc 0 pb) :=
  (continuousOn_const.sub continuousOn_id).mul
    (hM.cslack continuousOn_id (fun _ ht => ht) hM.cW)

theorem MixSol.H_pos (hM : MixSol ρ pb V0M) : ∀ q ∈ Icc 0 pb, 0 < Hmix ρ V0M q := fun q hq =>
  mul_pos (by linarith [hq.2, hM.pb_lt]) (hM.slack_pos q hq)

section Unique

variable {p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ}

/-- After revelation has stopped at `T₀` with `p_{T₀} < p*_S`, `v⁰_{T₀} = V⁰_S(p_{T₀})`
(Proposition 2 `prop:uniqeq`). -/
theorem IsEqPath.v0_eq_at (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) (hG : ∀ t, T₀ ≤ t → G (p t) = 0)
    (hlt : p T₀ < pStarS ρ) : v0 T₀ = V0S ρ (p T₀) := by
  have htail := hP.tail hT₀ hG
  have hnn := hP.path.belief.nonneg T₀ (mem_Ici.2 hT₀)
  obtain ⟨h1, h2, -⟩ := solS_unique hSM hρ ⟨hnn, hlt⟩ htail le_rfl
  simp only [add_zero] at h1 h2
  have hE1 : E1S ρ (p T₀) = (solS ρ (p T₀)).1 0 := by simp [E1S, hlt.ne]
  have hE0 : E0S ρ (p T₀) = (solS ρ (p T₀)).2.1 0 := by simp [E0S, hlt.ne]
  simp only [V0S, hE1, hE0]; linarith

/-- Along the mixing phase the belief follows `ṗ = H(p)`. -/
theorem IsEqPath.p_deriv_of_follows (hP : IsEqPath ρ p E0 E1 G v0 v1) {T : ℝ}
    (hA : ∀ t ∈ Icc 0 T, v1 t = V1A ρ (p t) ∧ v0 t = V0M (p t))
    (hGA : ∀ t ∈ Ico 0 T, G (p t) = GM ρ (p t) (V0M (p t))) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt p (Hmix ρ V0M (p t)) (Ici t) t := by
  intro t ht
  have hE := hP.path
  refine (hE.belief.deriv t (mem_Ici.2 ht.1)).congr_deriv ?_
  have h1 := hE.foc1 t ht.1
  have h0 := hE.foc0 t ht.1
  obtain ⟨a1, a0⟩ := hA t (Ico_subset_Icc_self ht)
  have hE1 : E1 (p t) = E1A ρ (p t) := by simp only [V1A] at a1; linarith
  have hE0 : E0 (p t) = e0M ρ (p t) (V0M (p t)) := by simp only [e0M]; rw [← a0, ← a1]; linarith
  simp only [drift, Hmix, slackM, hE1, hE0, hGA t ht]

/-- **Uniqueness of the mixed equilibrium on path** (Proposition 8 `nprop:alleq` (b), uniqueness;
Lemma F.2 (ii) `lem:postponeRcor`). Two equilibrium paths whose mixing phases end at the same
belief `p̄` (with `v¹_T = V^{1,A}_A(p̄)` and `g = 0` after `T`) coincide: both follow the backward
mixing solution of N7(a) (`IsEqPath.follows_mix`), their beliefs solve the same scalar ODE
`ṗ = H(p)`, `H > 0`, from `p₀ = 0` (time change `τ`, so `T = T' = τ(p̄)`), and after `T` both are
Problem 1 `prob:ODEsyme` from `p̄`. -/
theorem IsEqPath.mix_unique (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hM : MixSol ρ pb V0M) (hpbS : pb < pStarS ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hP' : IsEqPath ρ p' E0' E1' G' v0' v1')
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T') (hpT : p T = pb) (hpT' : p' T' = pb)
    (hv1T : v1 T = V1A ρ pb) (hv1T' : v1' T' = V1A ρ pb)
    (hz : ∀ t, T ≤ t → G (p t) = 0) (hz' : ∀ t, T' ≤ t → G' (p' t) = 0) :
    ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t := by
  have hv0T : v0 T = V0S ρ pb := by
    rw [← hpT]; exact hP.v0_eq_at hSM hρ hT.le hz (hpT ▸ hpbS)
  have hv0T' : v0' T' = V0S ρ pb := by
    rw [← hpT']; exact hP'.v0_eq_at hSM hρ hT'.le hz' (hpT' ▸ hpbS)
  obtain ⟨hA, hGA⟩ := hP.follows_mix hM hT hpT hv1T hv0T
  obtain ⟨hA', hGA'⟩ := hP'.follows_mix hM hT' hpT' hv1T' hv0T'
  have hc : 0 ≤ pb := hM.pb_pos.le
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hP.path.belief.nonneg t (mem_Ici.2 ht.1),
      hpT ▸ hP.path.belief.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hT.le) ht.2⟩
  have hmaps' : ∀ t ∈ Icc 0 T', p' t ∈ Icc 0 pb := fun t ht =>
    ⟨hP'.path.belief.nonneg t (mem_Ici.2 ht.1),
      hpT' ▸ hP'.path.belief.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hT'.le) ht.2⟩
  have hτ := fun t (ht : t ∈ Icc 0 T) => MixedPhase.tau_comp hc hM.cH hM.H_pos
    hP.path.belief.init (hP.path.belief.cont.mono Icc_subset_Ici_self) hmaps
    (hP.p_deriv_of_follows hA hGA) ht
  have hτ' := fun t (ht : t ∈ Icc 0 T') => MixedPhase.tau_comp hc hM.cH hM.H_pos
    hP'.path.belief.init (hP'.path.belief.cont.mono Icc_subset_Ici_self) hmaps'
    (hP'.p_deriv_of_follows hA' hGA') ht
  have hTT : T = T' := by
    have a := hτ T ⟨hT.le, le_rfl⟩
    have b := hτ' T' ⟨hT'.le, le_rfl⟩
    rw [hpT] at a; rw [hpT'] at b
    rw [← a, ← b]
  subst hTT
  have hinj := (MixedPhase.tau_strictMono hc hM.cH hM.H_pos).injective
  intro t ht
  rcases lt_or_ge t T with htT | htT
  · have htI : t ∈ Icc 0 T := ⟨ht, htT.le⟩
    have hpp : p t = p' t := hinj ((hτ t htI).trans (hτ' t htI).symm)
    obtain ⟨a1, a0⟩ := hA t htI
    obtain ⟨b1, b0⟩ := hA' t htI
    refine ⟨hpp, ?_, ?_, ?_⟩
    · rw [hGA t ⟨ht, htT⟩, hGA' t ⟨ht, htT⟩, hpp]
    · rw [a0, b0, hpp]
    · rw [a1, b1, hpp]
  · -- after `T`: both paths are Problem 1 `prob:ODEsyme` from `p̄`
    have htail := hP.tail hT.le hz
    have htail' := hP'.tail hT.le hz'
    rw [hpT] at htail
    rw [hpT'] at htail'
    have hs : 0 ≤ t - T := by linarith
    obtain ⟨a1, a2, a3⟩ := solS_unique hSM hρ ⟨hc, hpbS⟩ htail hs
    obtain ⟨b1, b2, b3⟩ := solS_unique hSM hρ ⟨hc, hpbS⟩ htail' hs
    simp only [add_sub_cancel] at a1 a2 a3 b1 b2 b3
    refine ⟨a3.trans b3.symm, by rw [hz t htT, hz' t htT], by linarith, by linarith⟩

end Unique

/-- **Existence of the mixed equilibrium** (Proposition 8 `nprop:alleq` (b), existence; the construction after
Proposition 12 `prop:charmix`). From the backward mixing solution `V⁰_M` of N7(a) on `[0, p̄]`: the time path of the
mixing phase solves `ṗ = H(p) = (1 − p) · slack > 0` from `p₀ = 0` (`p = τ⁻¹`, so the phase lasts
`T = τ(p̄)`), with `v¹ = V^{1,A}_A(p)`, `v⁰ = V⁰_M(p)`, `g = G_M(p, V⁰_M(p))`; after `T` the path is
Problem 1 `prob:ODEsyme` from `p̄` with `g = 0` (`v¹ = V¹_S(p) ≥ V^{1,A}_A(p)` since `D ≤ 0` on `[p̄, p*_S)`). -/
theorem exists_mix_path (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hM : MixSol ρ pb V0M) (hpbA : pb < pStarA ρ)
    (hV : ∀ q ∈ Icc 0 pb, 0 < V0M q ∧ V0M q < V1A ρ q)
    (h0 : GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0)) (hDpb : D ρ pb = 0)
    (hDle : ∀ q ∈ Ico pb (pStarS ρ), D ρ q ≤ 0) :
    ∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 := by
  have hpbS : pb < pStarS ρ := hpbA.trans (pStarA_lt_pStarS hρ)
  have hc : 0 ≤ pb := hM.pb_pos.le
  -- the mixing phase in time: `φ = τ⁻¹`
  obtain ⟨φ, hφm, -, hφτ, hφd⟩ := MixedPhase.exists_inv hc hM.cH hM.H_pos
  set T := MixedPhase.tau (Hmix ρ V0M) pb pb with hT_def
  have hτ0 : MixedPhase.tau (Hmix ρ V0M) pb 0 = 0 := by simp [MixedPhase.tau]
  have hφ0 : φ 0 = 0 := by have := hφτ 0; rwa [hτ0] at this
  have hφT : φ T = pb := hφτ pb
  have hT : 0 < T := by
    have := MixedPhase.tau_strictMono hc hM.cH hM.H_pos hM.pb_pos; rwa [hτ0] at this
  have hφI : ∀ t ∈ Icc 0 T, φ t ∈ Icc 0 pb := fun t ht =>
    ⟨hφ0 ▸ hφm.monotone ht.1, hφT ▸ hφm.monotone ht.2⟩
  have hφlt : ∀ t, t < T → φ t < pb := fun t ht => hφT ▸ hφm ht
  have hφd' : ∀ t ∈ Icc 0 T, HasDerivAt φ (Hmix ρ V0M (φ t)) t := fun t ht => by
    have := hφd t; rwa [MixedPhase.clamp_of_mem (hφI t ht)] at this
  have cφ : Continuous φ := continuous_iff_continuousAt.2 fun y => (hφd y).continuousAt
  have hφnn : ∀ t, 0 ≤ t → 0 ≤ φ t := fun t ht => hφ0 ▸ hφm.monotone ht
  -- Problem 1 `prob:ODEsyme` from `p̄`
  obtain ⟨hcS, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  have hSol := solS_spec hSM hρ ⟨hc, hpbS⟩
  set e1S := (solS ρ pb).1
  set e0S := (solS ρ pb).2.1
  set pP := (solS ρ pb).2.2
  obtain ⟨hsm, hlim, -⟩ := Symmetric.prop_eincdec hSM hρ hcS he1s hps0.le hps1 hc hpbS hSol
  have hpPlt : ∀ s, 0 ≤ s → pP s < pStarS ρ := fun s hs =>
    lt_of_lt_of_le (hsm (mem_Ici.2 hs) (mem_Ici.2 (by linarith : 0 ≤ s + 1)) (lt_add_one s))
      (ge_of_tendsto hlim (eventually_atTop.2 ⟨s + 1, fun u hu =>
        hsm.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hu⟩))
  have hpPge : ∀ s, 0 ≤ s → pb ≤ pP s := fun s hs => by
    have := hsm.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hs) hs; rwa [hSol.init] at this
  have hmk : ∀ s, 0 ≤ s → E1S ρ (pP s) = e1S s ∧ E0S ρ (pP s) = e0S s := fun s hs => by
    have hmem : pP s ∈ Ico 0 (pStarS ρ) := ⟨hc.trans (hpPge s hs), hpPlt s hs⟩
    obtain ⟨a1, a2, -⟩ := solS_unique hSM hρ hmem (hSol.shift hs) le_rfl
    simp only [zero_add] at a1 a2
    exact ⟨by simp [E1S, (hpPlt s hs).ne, a1], by simp [E0S, (hpPlt s hs).ne, a2]⟩
  obtain ⟨hk1, hk0⟩ := hmk 0 le_rfl
  rw [hSol.init] at hk1 hk0
  -- the strategies (functions of the belief) and the path
  set G : ℝ → ℝ := fun x => if x < pb then GM ρ x (V0M x) else 0 with hG_def
  set E1 : ℝ → ℝ := fun x => if x < pb then E1A ρ x else E1S ρ x with hE1_def
  set E0 : ℝ → ℝ := fun x => if x < pb then e0M ρ x (V0M x) else E0S ρ x with hE0_def
  set p : ℝ → ℝ := fun t => if t ≤ T then φ t else pP (t - T) with hp_def
  set v1 : ℝ → ℝ := fun t => if t ≤ T then V1A ρ (φ t) else 1 - e1S (t - T) with hv1_def
  set v0 : ℝ → ℝ := fun t => if t ≤ T then V0M (φ t) else 1 - e1S (t - T) - e0S (t - T)
    with hv0_def
  have hGm : ∀ x, x < pb → G x = GM ρ x (V0M x) := fun x hx => ite_eq_left hx
  have hE1m : ∀ x, x < pb → E1 x = E1A ρ x := fun x hx => ite_eq_left hx
  have hE0m : ∀ x, x < pb → E0 x = e0M ρ x (V0M x) := fun x hx => ite_eq_left hx
  have hGt : ∀ x, pb ≤ x → G x = 0 := fun x hx => ite_eq_right (not_lt.2 hx)
  have hE1t : ∀ s, 0 ≤ s → E1 (pP s) = e1S s := fun s hs => by
    rw [← (hmk s hs).1]; exact ite_eq_right (not_lt.2 (hpPge s hs))
  have hE0t : ∀ s, 0 ≤ s → E0 (pP s) = e0S s := fun s hs => by
    rw [← (hmk s hs).2]; exact ite_eq_right (not_lt.2 (hpPge s hs))
  have hpm : ∀ t, t ≤ T → p t = φ t := fun t ht => ite_eq_left ht
  have hv1m : ∀ t, t ≤ T → v1 t = V1A ρ (φ t) := fun t ht => ite_eq_left ht
  have hv0m : ∀ t, t ≤ T → v0 t = V0M (φ t) := fun t ht => ite_eq_left ht
  have hEA : V1A ρ pb = 1 - e1S 0 := by
    have := hDpb; simp only [D, V1S] at this; rw [← hk1]; linarith
  have hE0A : V0M pb = 1 - e1S 0 - e0S 0 := by rw [hM.term, V0S, hk1, hk0]
  have tail_eq : ∀ {f fm ft : ℝ → ℝ}, (∀ t, t ≤ T → f t = fm t) →
      (∀ t, T < t → f t = ft t) → fm T = ft T → ∀ t, T ≤ t → f t = ft t :=
    fun hm ht hT' t htT => by
      rcases htT.lt_or_eq with h | h
      · exact ht t h
      · subst h; rw [hm _ le_rfl, hT']
  have hpt' : ∀ t, T < t → p t = pP (t - T) := fun t ht => ite_eq_right (not_le.2 ht)
  have hv1t' : ∀ t, T < t → v1 t = 1 - e1S (t - T) := fun t ht => ite_eq_right (not_le.2 ht)
  have hv0t' : ∀ t, T < t → v0 t = 1 - e1S (t - T) - e0S (t - T) := fun t ht =>
    ite_eq_right (not_le.2 ht)
  have hpt : ∀ t, T ≤ t → p t = pP (t - T) :=
    tail_eq hpm hpt' (by rw [sub_self, hSol.init, hφT])
  have hv1t : ∀ t, T ≤ t → v1 t = 1 - e1S (t - T) :=
    tail_eq hv1m hv1t' (by rw [sub_self, hφT, hEA])
  have hv0t : ∀ t, T ≤ t → v0 t = 1 - e1S (t - T) - e0S (t - T) :=
    tail_eq hv0m hv0t' (by rw [sub_self, hφT, hE0A])
  -- gluing tools
  have glue_m : ∀ {f fm : ℝ → ℝ} {d t : ℝ}, (∀ s, s ≤ T → f s = fm s) → t < T →
      HasDerivWithinAt fm d (Ici t) t → HasDerivWithinAt f d (Ici t) t := fun hf ht h =>
    h.congr_of_eventuallyEq (by filter_upwards [Icc_mem_nhdsGE ht] with s hs using hf s hs.2)
      (hf _ ht.le)
  have glue_t : ∀ {f ft : ℝ → ℝ} {d t : ℝ}, (∀ s, T ≤ s → f s = ft s) → T ≤ t →
      HasDerivWithinAt ft d (Ici t) t → HasDerivWithinAt f d (Ici t) t := fun hf ht h =>
    h.congr (fun s hs => hf s (ht.trans hs)) (hf _ ht)
  have tailD : ∀ {f f' : ℝ → ℝ}, (∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s) →
      ∀ t, T ≤ t → HasDerivWithinAt (fun u => f (u - T)) (f' (t - T)) (Ici t) t := by
    intro f f' hf t ht
    have h1 := (hf (t - T) (by linarith)).mono (Ici_subset_Ici.2 (by linarith : (0 : ℝ) ≤ t - T))
    have h2 : HasDerivWithinAt (fun u : ℝ => u - T) 1 (Ici t) t :=
      ((hasDerivAt_id' t).sub_const T).hasDerivWithinAt
    exact (h1.comp t h2 fun u (hu : t ≤ u) => show t - T ≤ u - T by linarith).congr_deriv
      (mul_one _)
  have glue_c : ∀ {f fm ft : ℝ → ℝ}, (∀ t, t ≤ T → f t = fm t) → (∀ t, T ≤ t → f t = ft t) →
      ContinuousOn fm (Icc 0 T) → ContinuousOn ft (Ici T) → ContinuousOn f (Ici 0) := by
    intro f fm ft hm ht cm ct
    rw [← Icc_union_Ici_eq_Ici hT.le]
    exact ContinuousOn.union_of_isClosed (cm.congr fun s hs => hm s hs.2)
      (ct.congr fun s hs => ht s hs) isClosed_Icc isClosed_Ici
  have tailC : ∀ {f : ℝ → ℝ}, ContinuousOn f (Ici 0) → ContinuousOn (fun u => f (u - T)) (Ici T) :=
    fun hf => hf.comp (continuous_sub_right T).continuousOn fun u (hu : T ≤ u) =>
      show 0 ≤ u - T by linarith
  have ce1 : ContinuousOn e1S (Ici 0) := fun s hs => (hSol.d1 s hs).continuousWithinAt
  have ce0 : ContinuousOn e0S (Ici 0) := fun s hs => (hSol.d0 s hs).continuousWithinAt
  have hφIo : ∀ t, 0 ≤ t → t < T → φ t ∈ Icc 0 pb := fun t h0 h1 => hφI t ⟨h0, h1.le⟩
  have hmixA : ∀ t, 0 ≤ t → t < T →
      HasDerivWithinAt (fun s => E1A ρ (φ s)) (slopeA ρ (φ t) * Hmix ρ V0M (φ t)) (Ici t) t :=
    fun t h0 h1 => (hM.dA (φ t) (hφIo t h0 h1)).comp t (hφd' t ⟨h0, h1.le⟩).hasDerivWithinAt
      fun s (hs : t ≤ s) => mem_Ici.2 (hφnn s (h0.trans hs))
  have hmixW : ∀ t, 0 ≤ t → t < T →
      HasDerivWithinAt (fun s => V0M (φ s)) (mixRHS ρ (φ t) (V0M (φ t)) * Hmix ρ V0M (φ t))
        (Ici t) t := fun t h0 h1 =>
    ((hM.deriv (φ t) (hφIo t h0 h1)).comp t (hφd' t ⟨h0, h1.le⟩).hasDerivWithinAt
      fun s (hs : s ∈ Icc t T) => hφI s ⟨h0.trans hs.1, hs.2⟩).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE h1)
  have hEApos : ∀ q ∈ Icc 0 pb, 0 < E1A ρ q := fun q hq => by
    have hne : q ≠ pStarA ρ := (hq.2.trans_lt hpbA).ne
    have := (solA_spec hSM hρ hq.1 (hq.2.trans_lt hM.pb_lt) hne).adm 0 le_rfl
    simpa [E1A, xA, hne] using this.e1A_pos
  have cmixT : ContinuousOn (fun t => GM ρ (φ t) (V0M (φ t))) (Icc 0 T) :=
    hM.cGM cφ.continuousOn hφI (hM.cW.comp cφ.continuousOn hφI)
  have cmix : ContinuousOn (fun x => GM ρ x (V0M x)) (Icc 0 pb) :=
    hM.cGM continuousOn_id (fun _ h => h) hM.cW
  have hG_nn : ∀ x, 0 ≤ x → 0 ≤ G x := fun x hx => by
    rcases lt_or_ge x pb with h | h
    · rw [hGm x h]; exact (hM.GM_pos x ⟨hx, h.le⟩).le
    · rw [hGt x h]
  have hp_nn : ∀ t, 0 ≤ t → 0 ≤ p t := fun t ht => by
    rcases le_or_gt t T with h | h
    · rw [hpm t h]; exact hφnn t ht
    · rw [hpt t h.le]; exact hc.trans (hpPge _ (by linarith))
  have hpb_le : ∀ t, T ≤ t → pb ≤ p t := fun t ht => by
    rw [hpt t ht]; exact hpPge _ (by linarith)
  have hBel : MarkovBeliefPath p E0 E1 G := by
    refine ⟨glue_c hpm hpt cφ.continuousOn (tailC hSol.cont_p), fun t ht => ?_, ?_, hp_nn,
      fun t ht => ?_⟩
    · rcases lt_or_ge t T with h | h
      · refine glue_m hpm h ((hφd' t ⟨ht, h.le⟩).hasDerivWithinAt.congr_deriv ?_)
        rw [hpm t h.le, drift, hGm _ (hφlt t h), hE1m _ (hφlt t h), hE0m _ (hφlt t h)]
        simp only [Hmix, slackM]
      · refine glue_t hpt h ((tailD hSol.dp t h).congr_deriv ?_)
        rw [hpt t h, drift, hGt _ (hpPge _ (by linarith)), hE1t _ (by linarith),
          hE0t _ (by linarith)]
        simp only [Symmetric.Fp]; ring
    · rw [hpm 0 hT.le, hφ0]
    · rcases le_or_gt t T with h | h
      · rw [hpm t h]; exact ((hφI t ⟨ht, h⟩).2).trans_lt hM.pb_lt
      · rw [hpt t h.le]; exact (hpPlt _ (by linarith)).trans hps1
  refine ⟨p, E0, E1, G, v0, v1, ⟨⟨hBel, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, ?_, fun t ht => hG_nn _ (hp_nn t ht), fun t ht => ?_, fun t ht => ?_,
    fun t ht hG => ?_⟩, ?_, fun t ht => ?_, ?_, ?_⟩⟩
  · -- `v¹`
    rcases lt_or_ge t T with h | h
    · have hq := hφIo t ht h
      refine glue_m (fm := fun s => 1 - E1A ρ (φ s)) hv1m h
        (((hmixA t ht h).const_sub 1).congr_deriv ?_)
      rw [hpm t h.le, hv1m t h.le, hGm _ (hφlt t h), hE1m _ (hφlt t h)]
      have hQ := Q_at_indiff (ρ := ρ) (q := φ t) (v0 := V0M (φ t)) (hM.N4 _ hq)
      simp only [Hmix, slackM, VBar, e0M, V1A] at hQ ⊢
      linear_combination (-1 : ℝ) * hQ
    · refine glue_t hv1t h (((tailD hSol.d1 t h).const_sub 1).congr_deriv ?_)
      rw [hpt t h, hv1t t h, hGt _ (hpPge _ (by linarith)), hE1t _ (by linarith)]
      simp only [Symmetric.F1]; ring
  · -- FOC of state 1
    rcases lt_or_ge t T with h | h
    · rw [hpm t h.le, hv1m t h.le, hE1m _ (hφlt t h), V1A]; ring
    · rw [hpt t h, hv1t t h, hE1t _ (by linarith)]; ring
  · -- `v⁰`
    rcases lt_or_ge t T with h | h
    · have hq := hφIo t ht h
      refine glue_m hv0m h ((hmixW t ht h).congr_deriv ?_)
      rw [hpm t h.le, hv0m t h.le, hGm _ (hφlt t h), hE1m _ (hφlt t h), hE0m _ (hφlt t h)]
      have hne : (1 - φ t) * slackM ρ (φ t) (V0M (φ t)) ≠ 0 := (hM.H_pos _ hq).ne'
      simp only [mixRHS, Hmix]
      rw [div_mul_cancel₀ _ hne]; ring
    · refine glue_t hv0t h ((((tailD hSol.d1 t h).const_sub 1).sub
        (tailD hSol.d0 t h)).congr_deriv ?_)
      rw [hpt t h, hv0t t h, hGt _ (hpPge _ (by linarith)), hE1t _ (by linarith),
        hE0t _ (by linarith)]
      simp only [Symmetric.F1, Symmetric.F0]; ring
  · -- FOC of state 0
    rcases lt_or_ge t T with h | h
    · rw [hpm t h.le, hv1m t h.le, hv0m t h.le, hE0m _ (hφlt t h), e0M]; ring
    · rw [hpt t h, hv1t t h, hv0t t h, hE0t _ (by linarith)]; ring
  · exact glue_c hv1m hv1t (hM.cVA cφ.continuousOn hφI) (continuousOn_const.sub (tailC ce1))
  · -- right-continuity of the hazard
    rcases lt_or_ge t T with h | h
    · have hc1 : ContinuousWithinAt (fun s => GM ρ (φ s) (V0M (φ s))) (Ici t) t :=
        (cmixT t ⟨ht, h.le⟩).mono_of_mem_nhdsWithin
          (mem_of_superset (Icc_mem_nhdsGE h) (Icc_subset_Icc ht le_rfl))
      refine hc1.congr_of_eventuallyEq ?_ (by rw [hpm t h.le, hGm _ (hφlt t h)])
      filter_upwards [Ico_mem_nhdsGE h] with s hs
      rw [hpm s hs.2.le, hGm _ (hφlt s hs.2)]
    · exact continuousWithinAt_const.congr (fun s hs => hGt _ (hpb_le s (h.trans hs)))
        (hGt _ (hpb_le t h))
  · -- the option to reveal
    rcases le_or_gt t T with h | h
    · rw [hpm t h, hv1m t h]
    · rw [hpt t h.le, hv1t t h.le]
      have hs : 0 ≤ t - T := by linarith
      have := hDle _ ⟨hpPge _ hs, hpPlt _ hs⟩
      simp only [D, V1S, (hmk _ hs).1] at this; linarith
  · -- indifference while mixing
    rcases le_or_gt t T with h | h
    · rw [hpm t h, hv1m t h]
    · exact absurd hG (by rw [hGt _ (hpb_le t h.le)]; exact lt_irrefl 0)
  · exact glue_c hv0m hv0t (hM.cW.comp cφ.continuousOn hφI)
      ((continuousOn_const.sub (tailC ce1)).sub (tailC ce0))
  · -- `0 < v⁰ < v¹ < 1`
    rcases le_or_gt t T with h | h
    · have hq := hφI t ⟨ht, h⟩
      rw [hv0m t h, hv1m t h]
      refine ⟨(hV _ hq).1, (hV _ hq).2, ?_⟩
      have := hEApos _ hq; simp only [V1A]; linarith
    · obtain ⟨c1, c2, c3, c4, -⟩ := hSol.cons (t - T) (by linarith)
      rw [hv0t t h.le, hv1t t h.le]
      exact ⟨by linarith, by linarith, by linarith⟩
  · -- Lemma 1 `lem:instantORnever`: `G(0) < E⁰(0)`
    rw [hGm 0 hM.pb_pos, hE0m 0 hM.pb_pos]; exact h0
  · -- piecewise continuity of `G`
    unfold PiecewiseCont
    refine ⟨⟨{pb}, finite_singleton pb, fun x hx hxS => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · rcases lt_or_gt_of_ne (show x ≠ pb from hxS) with h | h
      · have hmem : Icc 0 pb ∈ 𝓝[Ico 0 1] x :=
          mem_nhdsWithin.2 ⟨Iio pb, isOpen_Iio, h, fun y hy => ⟨hy.2.1, le_of_lt hy.1⟩⟩
        refine ((cmix x ⟨hx.1, h.le⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq ?_
          (hGm x h)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with y hy using hGm y hy
      · refine (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq ?_ (hGt x h.le)
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with y hy
        exact hGt y (le_of_lt hy)
    · rcases le_or_gt x pb with h | h
      · refine ⟨GM ρ x (V0M x), ((cmix x ⟨hx.1.le, h⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem ?_)).congr' ?_⟩
        · exact mem_of_superset (Ioo_mem_nhdsLT hx.1) fun y hy => ⟨hy.1.le, hy.2.le.trans h⟩
        · filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy using (hGm y (hy.2.trans_le h)).symm
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [Ioo_mem_nhdsLT h] with y hy using (hGt y hy.1.le).symm
    · rcases lt_or_ge x pb with h | h
      · refine ⟨GM ρ x (V0M x), ((cmix x ⟨hx.1, h.le⟩).tendsto.mono_left
          (nhdsWithin_le_of_mem ?_)).congr' ?_⟩
        · exact mem_of_superset (Ioo_mem_nhdsGT h) fun y hy => ⟨hx.1.trans hy.1.le, hy.2.le⟩
        · filter_upwards [Ioo_mem_nhdsGT h] with y hy using (hGm y hy.2).symm
      · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hGt y (h.trans (le_of_lt hy))).symm

end MixPhase

/-! ## The main theorem -/

/-- **Proposition 8 `nprop:alleq`, the pure-strategy part.** Only `hSM`, N1, N2, N3
(with the tails for `ρ ≥ 6`) and the regularity hypotheses enter: the thresholds `ρ_N`, `ρ_I`
are the unique sign changes of `Δ_N`, `Δ_I` on `(0, ∞)`; a no-revelation equilibrium exists iff
`ρ ≤ ρ_N` (Proposition 10 `prop:NR`, Lemma F.1 `nlem:singleCrossing`); an instant-revelation
equilibrium exists iff `ρ ≥ ρ_I` (`prop:IR`), and it is unique. The hypotheses are those of the same
name in `prop_alleq`. -/
theorem prop_alleq_pure (hSM : OneDimStableManifoldStatement)
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    (hRegS : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ),
      HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ),
      HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ))) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') := by
  obtain ⟨ρN, hρN, hN⟩ := threshold_N hN1 hN1_tail
  obtain ⟨ρI, hρI, hI⟩ := threshold_I hN3 hN3_tail
  refine ⟨ρN, hρN, ρI, hρI, hN, hI, fun ρ hρ => ?_⟩
  obtain ⟨-, -, hNgt⟩ := hN ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI ρ hρ
  obtain ⟨hV1A0, hV1A1, hV1B0, hV1B1, hV0B0⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  have hN2' : ∀ (hsmall : ρ ≤ 1707 / 10000), _ := fun hsmall =>
    D_shape hρ (hN2 ρ ⟨hρ, hsmall⟩).1 (hN2 ρ ⟨hρ, hsmall⟩).2 (hRegS ρ hρ) (hRegA ρ hρ)
      (hRegC ρ hρ)
  refine ⟨?_, ?_, ?_⟩
  · -- no revelation: `prop_NR_threshold` with N1 and N2
    obtain ⟨hc, hmono, h0, hlt, hlim, -⟩ := pS_props hSM hρ
    have hN1' : V1A ρ 0 ≤ V1S ρ 0 ↔ ρ ≤ ρN := by
      have : V1A ρ 0 ≤ V1S ρ 0 ↔ ΔN ρ ≤ 0 := by simp only [ΔN, D, sub_nonpos]
      rw [this, ← not_lt, hNgt, not_lt]
    refine prop_NR_threshold hc hmono h0 hlt hlim hN1' fun h0' q hq => ?_
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hN1'.1 h0', hρN.2]
    have := ((hN2' hsmall).1 (by simp only [D]; linarith)).1 q ⟨hq.1, hq.2.le⟩
    simp only [D] at this; linarith
  · -- instant revelation: `prop_IR_threshold` with N3
    refine prop_IR_threshold one_pos one_pos hρ hV1A0 hV1A1 hV1B0.le hV1B1 hV0B0.le
      fun e he hq => ?_
    have hee : e = e0I ρ := qIR_pos_root_unique one_pos hρ hV1A0 he he0I hq hqI
    rw [hee]
    change ΔI ρ ≤ 0 ↔ ρI ≤ ρ
    rw [← not_lt, hIgt, not_lt]
  · -- the instant-revelation equilibrium is unique
    intro e0 v0 e0' v0' h h'
    obtain ⟨a1, b1, c1⟩ := h.e0_root one_pos hρ hV1A0
    obtain ⟨a2, b2, c2⟩ := h'.e0_root one_pos hρ hV1A0
    have := qIR_pos_root_unique one_pos hρ hV1A0 a1 a2 b1 b2
    exact ⟨this, by rw [c1, c2, this]⟩

/-- **N4 (strategic substitutes on the lower branch) where Proposition 8 `nprop:alleq` uses it**
(Proposition 12 `prop:charmix`): N4 on `ρ ∈ (0, 3]`, `p ∈ [0, p*_{BA})`
restricted to `ρ ∈ (0.1113, 0.1707)` and the beliefs `[0, p̄]` below a zero
`p̄ ∈ (0, p*_{BA})` of `D` (`nlem:crossingPoint`): the hypothesis `hN4` of `prop_alleq_N4z`. -/
theorem N4z_of_N4 (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p) :
    ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p :=
  fun ρ hρ _ hpb _ p hp =>
    hN4 ρ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩ p ⟨hp.1, hp.2.trans_lt hpb.2⟩

/-- **Proposition 8 `nprop:alleq`: the equilibrium of the patent race with optional
revelation, for every research difficulty `ρ > 0`** (normalization `a = v = 1`, `r = ρ`).

The objects (`ΔN`, `ΔI`, `D`, `V1A`, `V1S`, `pS`, …) are the paper's, defined from the
solutions of Problem 1 `prob:ODEsyme`, Problem S1 `prob:ODE1pe` and H0 (`solS`, `solA`, `critS`, `critA`). "Equilibrium" is
`IsIREq` (instant revelation, `prop:IR`) or `IsEqPath` (any other symmetric equilibrium, along
its pre-revelation path); `isNoRevEq_iff` identifies the no-revelation equilibrium `IsNoRevEq` of
`prop:NR` with the paths that never reveal. The hypotheses, in four groups (each proved in later
modules):

* **Stable-manifold theorem:** `hSM` (proved: `oneDimStableManifoldStatement`, `SMProof.lean`).
* **Numerical facts**: `hN1` + `hN1_tail`, `hN2`, `hN3` + `hN3_tail`, `hN4`, `hN5`, `hN7_J2`;
  `hN5_low` (N5 below `ρ = 0.1113`, needed because Lemma F.3 (i) `nlem:mixing` is also used for
  `ρ ≤ ρ_N`; `F234LemmaC.lean`); `hN7a` (N7(a), interior and `p = 0`; derived from the others and
  two further certificates in `MainTheoremN7a.lean`); `hN7b` (N7(b); split into certificate form in
  `MainTheoremN7b.lean`). All are discharged by polynomial certificates checked in Lean
  (`MainTheoremTube.lean`, `MainTheoremF234.lean`, `MainTheoremN7bTube.lean`,
  `MainTheoremPoly.lean`, `MainTheoremInLean.lean`).
* **Analytic regularity** (proved from `hSM` in `Regularity.lean`): `hRegS`, `hRegA` (the efforts are
  differentiable along the lower branches with slope `F¹/F^p`), `hRegC` (`E^{1,A}_A` continuous on
  `[0, p*_S]`, across `p*_{BA}`, H0), `hRegB` (`E^{1,B}_A`, `E^{0,B}_A` and the slope `F^{1,A}/F^p`
  continuous on the lower branch `[0, p*_{BA})`).
* **Isolated step of the paper's proof** (proved in `D4ii.lean`): `hD4ii` (Lemma F.3 (i)
  `nlem:mixing`: N5 and N2(a) exclude permanent mixing; phase-plane argument). Existence and uniqueness of the mixed
  equilibrium (formerly `hMixExist`, `hMixUnique`) are proved: `exists_mix_path`,
  `IsEqPath.mix_unique`.

Conclusion: thresholds `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)`, the unique sign
changes of `Δ_N` and `Δ_I` on `(0, ∞)`; and for every `ρ > 0`:
(a) a no-revelation equilibrium exists iff `ρ ≤ ρ_N`, and then every equilibrium path is the
private-information path;
(b) for `ρ_N < ρ < ρ_I` there is no pure equilibrium, `D` has a unique zero `p̄_M`, every
equilibrium path randomizes with the structure of Proposition 12 `prop:charmix` (`T > 0`, `p_T = p̄_M`, `g = 0` after
`T`, `g = G_M` while mixing), and such a path exists and is unique (on path);
(c) an instant-revelation equilibrium exists iff `ρ ≥ ρ_I`, it is unique, and then there is no
other equilibrium path.

`hN4` here is N4 only where the proof uses it: for `ρ ∈ (0.1113, 0.1707)`
(which contains the mixed region `(ρ_N, ρ_I)`) and every zero `p̄ ∈ (0, p*_{BA})` of `D`, N4 on
`[0, p̄]` (Proposition 12 `prop:charmix` along the mixing phase, `p_t ≤ p_T = p̄`; the junction (J1),
(J2) at `p̄`; `MixSol.N4` on `[0, p̄_M]`). `prop_alleq` is this theorem with N4 on the full
range `(0, 3]` (`N4z_of_N4`). -/
theorem prop_alleq_N4z (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, with the tail `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4 on `[0, p̄]` below every zero `p̄ ∈ (0, p*_{BA})` of `D`, `ρ ∈ (0.1113, 0.1707)`: from
    -- N4 on `(0, 3]` by `N4z_of_N4`, or from N4 on `p ≤ 1/8` and N2P (`N4z_of_N4u`)
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: proved in `F234LemmaC.lean` (`n5Split`)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a), interior and `p = 0` (derived in `MainTheoremN7a.lean`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b): proved from certificates in `MainTheoremN7b.lean`
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    -- analytic regularity: proved from `hSM` in `Regularity.lean`
    (hRegS : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ),
      HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ),
      HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ)))
    (hRegB : ∀ ρ, 0 < ρ → ContinuousOn (E1B ρ) (Ico 0 (pStarA ρ)) ∧
      ContinuousOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ContinuousOn (slopeA ρ) (Ico 0 (pStarA ρ)))
    -- isolated step of the paper's proof: proved in `D4ii.lean`
    (hD4ii : ∀ ρ, 0 < ρ → 0 < ΔI ρ → D ρ (pStarS ρ) < 0 →
      (∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
      ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) := by
  obtain ⟨ρN, hρN, ρI, hρI, hN, hI, hpure⟩ :=
    prop_alleq_pure hSM hN1 hN1_tail hN2 hN3 hN3_tail hRegS hRegA hRegC
  refine ⟨ρN, hρN, ρI, hρI, hN, hI, fun ρ hρ => ?_⟩
  obtain ⟨hNR, hIR, hIRu⟩ := hpure ρ hρ
  obtain ⟨-, -, hNgt⟩ := hN ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI ρ hρ
  have hNI : ρN < ρI := by linarith [hρN.2, hρI.1]
  have hV1Ac : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ)) := continuousOn_const.sub (hRegC ρ hρ)
  -- small `ρ`: N2 applies
  have hN2' : ∀ (hsmall : ρ ≤ 1707 / 10000), _ := fun hsmall =>
    D_shape hρ (hN2 ρ ⟨hρ, hsmall⟩).1 (hN2 ρ ⟨hρ, hsmall⟩).2 (hRegS ρ hρ) (hRegA ρ hρ)
      (hRegC ρ hρ)
  -- Lemma F.3 (i) `nlem:mixing` for `ρ < ρ_I`, fed by N5 and N2(a)
  have hstop : ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
      ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := by
    intro hlt
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hΦ : ∀ q ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ q := by
      rcases lt_or_ge ρ (1113 / 10000) with h | h
      · exact hN5_low ρ ⟨hρ, h⟩
      · exact hN5 ρ ⟨h, hsmall⟩ (hIgt.2 hlt)
    exact hD4ii ρ hρ (hIgt.2 hlt) ((hN2 ρ ⟨hρ, hsmall⟩).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩) hΦ
  -- a path that never reveals is the no-revelation equilibrium
  have hnotNR : ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 → ¬ Randomizes p G →
      ρ ≤ ρN := fun p E0 E1 G v0 v1 hP hnr => by
    refine hNR.1 ((isNoRevEq_iff hSM hρ).2 ⟨p, E0, E1, G, v0, v1, hP, fun t ht => ?_⟩)
    exact le_antisymm (not_lt.1 fun h => hnr ⟨t, ht, h⟩) (hP.path.G_nonneg t ht)
  -- the mixed region: Proposition 12 `prop:charmix` along any equilibrium path
  have hmixpath : ρN < ρ → ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
      Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
        p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧ D ρ (p (revEnd fun t => G (p t))) = 0 ∧
        (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
        ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
          (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t) := by
    intro h1 h2 p E0 E1 G v0 v1 hP
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hrand : Randomizes p G := by
      by_contra hnr; exact absurd (hnotNR p E0 E1 G v0 v1 hP hnr) (not_le.2 h1)
    have hN2ρ := hN2 ρ ⟨hρ, hsmall⟩
    obtain ⟨hTpos, hzero, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
      (hstop h2 p E0 E1 G v0 v1 hP) hV1Ac (hN2ρ.1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
    set T := revEnd fun t => G (p t)
    have hpTA : p T < pStarA ρ := by
      by_contra h; push Not at h; linarith [hN2ρ.1 (p T) ⟨h, hpT.le⟩]
    refine ⟨hrand, hTpos, ⟨hpT0, hpTA⟩, hDT, hzero, fun t ht hpos => ?_⟩
    have hB := hP.path.belief
    have hptT : p t ≤ p T := hB.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hTpos.le) ht.2.le
    have hpt : p t ∈ Ico 0 (pStarA ρ) := ⟨hB.nonneg t (mem_Ici.2 ht.1), hptT.trans_lt hpTA⟩
    refine charmix_formula hP ht.1 ht.2 hpos (hRegA ρ hρ (p t) hpt) ?_
    have := hN4 ρ ⟨by linarith [hρN.1], by linarith [hρI.2]⟩ (p T) ⟨hpT0, hpTA⟩ hDT (p t)
      ⟨hpt.1, hptT⟩
    simp only [VBar, V1A, V1B]; linarith
  refine ⟨hNR, hIR, hIRu, fun p E0 E1 G v0 v1 hP => ⟨fun hle t ht => ?_,
    fun h1 h2 => hmixpath h1 h2 p E0 E1 G v0 v1 hP,
    fun hge => ?_⟩, fun h1 h2 => ?_⟩
  · -- (a): no randomization, so the path is the private-information path
    have hlt : ρ < ρI := by linarith
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hD0 : D ρ 0 ≤ 0 := by
      have : ΔN ρ ≤ 0 := by rw [← not_lt, hNgt, not_lt]; exact hle
      exact this
    have hnr : ¬ Randomizes p G := by
      intro hrand
      obtain ⟨-, -, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
        (hstop hlt p E0 E1 G v0 v1 hP) hV1Ac
        ((hN2 ρ ⟨hρ, hsmall⟩).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
      linarith [((hN2' hsmall).1 hD0).2 _ ⟨hpT0, hpT⟩]
    have hG0 : ∀ t, 0 ≤ t → G (p t) = 0 := fun t ht =>
      le_antisymm (not_lt.1 fun h => hnr ⟨t, ht, h⟩) (hP.path.G_nonneg t ht)
    obtain ⟨a, b, c⟩ := hP.nr_path hSM hρ hG0 ht
    exact ⟨hG0 t ht, a, b, c⟩
  · -- (c): no other equilibrium path
    by_cases hrand : Randomizes p G
    · have := hN7b ρ hρ (by rw [← not_lt, hIgt, not_lt]; exact hge) p E0 E1 G v0 v1 hP.path
        hP.v0_cont hP.cons hP.G_pw hrand
      rw [hP.path.belief.init] at this
      linarith [hP.notIR]
    · linarith [hnotNR p E0 E1 G v0 v1 hP hrand]
  · -- (b): the crossing, existence and uniqueness of the mixed equilibrium
    have hsmall : ρ ≤ 1707 / 10000 := by linarith [hρI.2]
    have hΔN : 0 < ΔN ρ := hNgt.2 h1
    have hΔI : 0 < ΔI ρ := hIgt.2 h2
    obtain ⟨hex, huniq⟩ := (hN2' hsmall).2 hΔN
    obtain ⟨pb, hpb, hDpb⟩ := hex
    have hpbS : pb ∈ Ioo 0 (pStarS ρ) := ⟨hpb.1, hpb.2.trans (pStarA_lt_pStarS hρ)⟩
    obtain ⟨V0M, hterm, hder, hint, h0⟩ := hN7a ρ hρ hΔN hΔI pb hpb hDpb
    -- the junction of N7 at `p̄_M`: (J1) and (J2)
    -- the symmetric state at `p̄_M`
    obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
    have hpbmem : pb ∈ Ico 0 (pStarS ρ) := ⟨hpb.1.le, hpbS.2⟩
    have hSol := solS_spec hSM hρ hpbmem
    obtain ⟨-, -, -, -, -, -, hsig⟩ :=
      Symmetric.prop_eincdec hSM hρ hc he1s hps0.le hps1 hpb.1.le hpbS.2 hSol
    obtain ⟨hσ, -, -⟩ := hsig 0 le_rfl
    obtain ⟨c1, c2, c3, c4, -⟩ := hSol.cons 0 le_rfl
    have hE1S : E1S ρ pb = (solS ρ pb).1 0 := by simp [E1S, hpbS.2.ne]
    have hE0S : E0S ρ pb = (solS ρ pb).2.1 0 := by simp [E0S, hpbS.2.ne]
    have hpb0 : (solS ρ pb).2.2 0 = pb := hSol.init
    rw [hpb0, ← hE1S, ← hE0S] at hσ
    rw [← hE1S] at c1 c2 c4
    rw [← hE0S] at c3 c4
    have hEA : E1A ρ pb = E1S ρ pb := by
      have := hDpb; simp only [D, V1A, V1S] at this; linarith
    set e := E1S ρ pb
    set e0 := E0S ρ pb
    have hS : slopeS ρ pb * Symmetric.Fp ρ e e0 pb = Symmetric.F1 ρ e e0 pb := by
      simp only [slopeS]; exact div_mul_cancel₀ _ hσ.ne'
    have hρ4 : ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000) :=
      ⟨by linarith [hρN.1], by linarith [hρI.2]⟩
    have hN4pb : (1 - e) - (1 - pb) * slopeA ρ pb < 1 - E1B ρ pb := by
      have := hN4 ρ hρ4 pb hpb hDpb pb ⟨hpb.1.le, le_rfl⟩; rw [hEA] at this; linarith
    have hGeq : GM ρ pb (V0M pb) = thetaMix 1 ρ pb e0 e (1 - e)
        ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
      rw [hterm]; simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
    have hsig' : 0 < e0 - pb * e := by
      have : 0 < (1 - pb) * (e0 - pb * e) := hσ
      exact pos_of_mul_pos_right this (by linarith [hpb.2, pStarA_lt_one hρ])
    have hJ1 : 0 < GM ρ pb (V0M pb) := by
      rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
      exact (hN2 ρ ⟨hρ, hsmall⟩).2 pb ⟨hpb.1.le, hpb.2⟩ hDpb
    have hJ2 : 0 < slackM ρ pb (V0M pb) := by
      have h := (N7_J2_strict hS hN4pb (by linarith [hpb.2, pStarA_lt_one hρ]) hsig').2
        (by have := hN7_J2 ρ ⟨hρ, hsmall⟩ pb ⟨hpb.1.le, hpb.2⟩ hDpb; linarith)
      rw [← hGeq] at h
      have he0M : e0M ρ pb (V0M pb) = e0 := by
        rw [hterm]; simp only [e0M, V1A, V0S, hEA]; ring
      simp only [slackM, he0M, hEA]; linarith
    have hintI : ∀ q ∈ Icc 0 pb, 0 < GM ρ q (V0M q) ∧ 0 < slackM ρ q (V0M q) ∧ 0 < V0M q ∧
        V0M q < V1A ρ q := by
      intro q hq
      rcases hq.2.lt_or_eq with h | h
      · exact hint q ⟨hq.1, h⟩
      · subst h
        refine ⟨hJ1, hJ2, ?_, ?_⟩ <;> rw [hterm] <;> simp only [V0S, V1A, hEA] <;> linarith
    have hpbA : Icc 0 pb ⊆ Ico 0 (pStarA ρ) := Icc_subset_Ico_right hpb.2
    have hMS : MixSol ρ pb V0M :=
      { pb_pos := hpb.1, pb_lt := hpb.2.trans (pStarA_lt_one hρ), term := hterm, deriv := hder
        GM_pos := fun q hq => (hintI q hq).1, slack_pos := fun q hq => (hintI q hq).2.1
        N4 := fun q hq => by
          have := hN4 ρ hρ4 pb hpb hDpb q hq; simp only [VBar, V1A, V1B]; linarith
        dA := fun q hq => hRegA ρ hρ q (hpbA hq), cB := (hRegB ρ hρ).1.mono hpbA
        c0B := (hRegB ρ hρ).2.1.mono hpbA, cS := (hRegB ρ hρ).2.2.mono hpbA }
    -- `D ≤ 0` on `[p̄_M, p*_S)` (the option to reveal after the mixing phase)
    have hDle : ∀ q ∈ Ico pb (pStarS ρ), D ρ q ≤ 0 := by
      intro q hq
      by_contra hpos
      push Not at hpos
      have hN2ρ := hN2 ρ ⟨hρ, hsmall⟩
      rcases lt_or_ge q (pStarA ρ) with hqA | hqA
      · have hsub : Icc q (pStarA ρ) ⊆ Icc 0 (pStarS ρ) :=
          Icc_subset_Icc (hpb.1.le.trans hq.1) (pStarA_lt_pStarS hρ).le
        have c1 : ContinuousOn (E1A ρ) (Icc q (pStarA ρ)) := (hRegC ρ hρ).mono hsub
        have c2 : ContinuousOn (E1S ρ) (Icc q (pStarA ρ)) := fun x hx =>
          (hRegS ρ hρ x ⟨(hsub hx).1, hx.2.trans_lt (pStarA_lt_pStarS hρ)⟩).continuousWithinAt.mono
            fun y hy => (hsub hy).1
        have hcD : ContinuousOn (D ρ) (Icc q (pStarA ρ)) :=
          (continuousOn_const.sub c1).sub (continuousOn_const.sub c2)
        obtain ⟨c, hc, hDc⟩ := intermediate_value_Icc' hqA.le hcD
          ⟨(hN2ρ.1 _ ⟨le_rfl, (pStarA_lt_pStarS hρ).le⟩).le, hpos.le⟩
        have hcpb := huniq c ⟨hpb.1.trans_le (hq.1.trans hc.1),
          hc.2.trans_lt (pStarA_lt_pStarS hρ)⟩ pb hpbS hDc hDpb
        have hqpb : q = pb := le_antisymm (hcpb ▸ hc.1) hq.1
        rw [hqpb] at hpos; linarith
      · linarith [hN2ρ.1 q ⟨hqA, hq.2.le⟩]
    refine ⟨⟨pb, ⟨hpbS, hDpb⟩, fun z hz => huniq z hz.1 pb hpbS hz.2 hDpb⟩,
      exists_mix_path hSM hρ hMS hpb.2 (fun q hq => (hintI q hq).2.2) h0 hDpb hDle, ?_⟩
    -- uniqueness: both paths end their mixing phase at `p̄_M` and follow `V⁰_M` before
    intro p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' hP hP'
    obtain ⟨-, hTp, hT, hDT, hz, -⟩ := hmixpath h1 h2 p E0 E1 G v0 v1 hP
    obtain ⟨-, hTp', hT', hDT', hz', -⟩ := hmixpath h1 h2 p' E0' E1' G' v0' v1' hP'
    have hpT := huniq _ ⟨hT.1, hT.2.trans (pStarA_lt_pStarS hρ)⟩ pb hpbS hDT hDpb
    have hpT' := huniq _ ⟨hT'.1, hT'.2.trans (pStarA_lt_pStarS hρ)⟩ pb hpbS hDT' hDpb
    have hv1T : v1 (revEnd fun t => G (p t)) = V1A ρ pb := by
      have := hP.v1_eq hSM hρ hTp.le hz le_rfl
      have hD := hDT; simp only [D] at hD; rw [this, ← hpT]; linarith
    have hv1T' : v1' (revEnd fun t => G' (p' t)) = V1A ρ pb := by
      have := hP'.v1_eq hSM hρ hTp'.le hz' le_rfl
      have hD := hDT'; simp only [D] at hD; rw [this, ← hpT']; linarith
    exact hP.mix_unique hSM hρ hMS hpbS.2 hP' hTp hTp' hpT hpT' hv1T hv1T' hz hz'

/-- **Proposition 8 `nprop:alleq`** with N4 on its full range (`hN4`: the lower
branch `[0, p*_{BA})` for `ρ ∈ (0, 3]`): `prop_alleq_N4z` with
`hN4` restricted by `N4z_of_N4`. Hypotheses and conclusion as in `prop_alleq_N4z` (whose docstring
explains them) except `hN4`. -/
theorem prop_alleq (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, with the tail `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4: on the lower branch, `ρ ∈ [0, 3]`
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: proved in `F234LemmaC.lean` (`n5Split`)
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a), interior and `p = 0` (derived in `MainTheoremN7a.lean`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b): proved from certificates in `MainTheoremN7b.lean`
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0))
    -- analytic regularity: proved from `hSM` in `Regularity.lean`
    (hRegS : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarS ρ),
      HasDerivWithinAt (E1S ρ) (slopeS ρ p) (Ici 0) p)
    (hRegA : ∀ ρ, 0 < ρ → ∀ p ∈ Ico 0 (pStarA ρ),
      HasDerivWithinAt (E1A ρ) (slopeA ρ p) (Ici 0) p)
    (hRegC : ∀ ρ, 0 < ρ → ContinuousOn (E1A ρ) (Icc 0 (pStarS ρ)))
    (hRegB : ∀ ρ, 0 < ρ → ContinuousOn (E1B ρ) (Ico 0 (pStarA ρ)) ∧
      ContinuousOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ContinuousOn (slopeA ρ) (Ico 0 (pStarA ρ)))
    -- isolated step of the paper's proof: proved in `D4ii.lean`
    (hD4ii : ∀ ρ, 0 < ρ → 0 < ΔI ρ → D ρ (pStarS ρ) < 0 →
      (∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p) →
      ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) :=
  prop_alleq_N4z hSM hN1 hN1_tail hN2 hN3 hN3_tail (N4z_of_N4 hN4) hN5 hN5_low hN7_J2 hN7a hN7b
    hRegS hRegA hRegC hRegB hD4ii

end

end RevealingRR.MainTheorem
