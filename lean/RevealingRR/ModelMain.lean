import RevealingRR.ModelAsymCrit
import RevealingRR.ModelV1BBound
import RevealingRR.ModelNRS
import RevealingRR.ModelRevelationNec
import RevealingRR.ModelRevelationSuf
import RevealingRR.ModelAsymmetric
import RevealingRR.ModelSymmetric
import RevealingRR.ModelPayoff
import RevealingRR.ModelVerification

/-!
# P10: the whole optional‑revelation game, subgame values, and Proposition 8 `nprop:alleq` for the game

This file proves the P10 statements of `ModelInterface.lean` and ends
in **Proposition 8 (`nprop:alleq`) for the equilibria of the game** (`Model.GameProp12Statement`,
theorem `gameProp12`), derived from its Lean form `F234.Prop12Conclusion` and the weakened N4
`F234.HN4w` (both consequences of the certificates: `Unconditional.prop_alleq_poly` and F3 of the
F2–F4 certificate, `F234.f234`; the certificate‑only corollary is `ModelMainPoly.lean`).

## Results

* `Main.symNec`, `Main.symSuf`, `Main.asymNec`, `Main.asymSuf`, `Main.informedODE`,
  `Main.nrsNec`, `Main.nrsSuf`, `Main.revNec`, `Main.revSuf`, `Main.irSuf`: the theorems
  P5–P9 with every P1/P2 hypothesis discharged by the P1/P2 theorems
  (`payoff_integrable`, `payoff_bound`, `payoff_bellman`, `payoff_local`, `payoff_deriv`,
  `payoff_mono`, `oneShot_admissible`, `verification`, `verificationEq`).
* `Main.completeInfo11`: `v^{11}_C = v11C ρ` with `e^{11}_C = 1 − v^{11}_C` is the
  complete‑information `(1,1)` equilibrium (`prop:pub`, `CompleteInfo.isSymMPE_iff`).
* `Main.subgameValues`: `SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ)` on all of
  `[0, 1)`: bounds from Problem S1 `prob:ODE1pe`'s constraints at the initial state of `solA`
  (`AsymCrit.xA_eq_solA`, `AsymCrit.solA_spec_all`), continuity from `D4ii.xA_coord_contOn` on
  every `[0, X]`, `X < 1`.
* `postValues : PostValuesStatement` (**P10.1**): P7.1 (`nrs_necessity`) turns a post‑revelation
  MPBE into an asymmetric MPBE; P6.1 and uniqueness of Problem S1 `prob:ODE1pe` for every prior
  (`AsymCrit.asymMPBE_values_zero`; the critical prior by `asymCritUnique`) pin
  the values at date `0`.
* `postExistence : PostExistenceStatement` (**P10.2**): one strategy
  `τ = (E1A ρ, E1B ρ, E0B ρ, G^B = 0)` for every prior (`AsymCrit.solA_eq_xA`),
  the paths of `solA ρ p̂`, P6.2 (`asym_mpbe_of_sol`) and P7.2 (`nrs_sufficiency`) with Proposition 9 `prop:NRS`
  part 1 along every branch (`v11C_lt_v1B_solA`, `ModelV1BBound.lean`).
* `asymCritUnique : AsymCritUniqueStatement` (**P10.3**) is proved in `ModelAsymCrit.lean`.
* **D‑LIP.** `Main.lipAtZero_of_hazardLip`: along an equilibrium path, D‑LIP follows from a
  hazard Lipschitz at date `0` in time (`|G(p_t) − G(p_0)| ≤ K t`): the belief leaves `0` at
  positive speed (`G(0) < E⁰(0)`), so time and belief are comparable, and `E⁰(p_t) = v¹_t − v⁰_t`
  has bounded right derivatives. A path that never reveals has `K = 0`. For a revealing path,
  `Main.hazardLip_of_N4`: where the hazard is positive it equals `G_M(p_t, v⁰_t)`
  (`MainTheorem.charmix_formula`, needs N4 at `p_t`), and `t ↦ G_M(p_t, v⁰_t)` has a right
  derivative at `0` (`Main.GM_path_hasDeriv`: belief `0` is a regular point of the asymmetric
  branch). `mixHazardLip : F234.HN4w → MixHazardLipStatement`.
* `assembly : MixHazardLipStatement → AssemblyStatement` (**P10.4**) and the headline
  `gameProp12 : F234.HN4w → F234.Prop12Conclusion → GameProp12Statement`.

`AssemblyStatement` is proved under `MixHazardLipStatement` (D‑LIP for the mixed path) because
P9.1 (`RevSufficiencyStatement`) needs D‑LIP and the mixed path of `F234.Prop12Conclusion` is
opaque; `MixHazardLipStatement` is in turn a theorem given N4 near belief `0` (`mixHazardLip`).

## Premises

`gameProp12` assumes `F234.HN4w` (N4 for `ρ ∈ [0.1113, 0.1707]`, `p ∈ [0, 1/8]`; F3 of the F2–F4
certificate) and `F234.Prop12Conclusion`. Inside: P1–P9 (with P1/P2 discharged), P10.1–P10.3,
`v11C_lt_v1B_solA`, the stable‑manifold theorem `oneDimStableManifoldStatement` (through
`MainTheorem.isNoRevEq_iff`, `V_at_zero`, `D4ii.xA_coord_contOn`, `N7b.hasDeriv_E1A`, …), and
from `Prop12Conclusion` exactly: the threshold intervals, `IsNoRevEq ↔ ρ ≤ ρ_N`,
`(∃ IsIREq) ↔ ρ_I ≤ ρ`, uniqueness of `IsIREq`, the classification clauses for `IsEqPath`, and
existence/uniqueness of the mixed `IsEqPath`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (MarkovBeliefPath drift hjbObj)
open RevealingRR.MainTheorem (IsEqPath IsIREq Randomizes V1A V1B V0B E1A E1B E0B xA solA)

noncomputable section

/-- **D‑LIP input of the assembly (the mixed equilibrium).** For
`ρ ∈ [0.1113, 0.1707]` (the range containing `(ρ_N, ρ_I)`), along every equilibrium path
(`IsEqPath`) that randomizes over revelation, the revelation hazard is Lipschitz at date `0` in
time: `|g_t − g_0| ≤ K t` on some `[0, t₀]`. With it, `Main.lipAtZero_of_hazardLip` gives D‑LIP
(`IsRevMPBE.lipAtZero`). It is a theorem given N4 near belief `0` (`mixHazardLip`, from
`F234.HN4w`). -/
def MixHazardLipStatement : Prop :=
  ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ (p E0 E1 G v0 v1 : ℝ → ℝ),
    IsEqPath ρ p E0 E1 G v0 v1 → Randomizes p G →
      ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, |G (p t) - G (p 0)| ≤ K * t

namespace Main

/-! ## The bridges with the P1/P2 statements discharged -/

/-- P8.1 (`revNecessity`) with P1.1, P1.3, P1.4, P1.5, P1.7 proved (`ModelPayoff.lean`). -/
theorem revNec : RevNecessityStatement :=
  revNecessity payoff_integrable payoff_bellman payoff_local payoff_deriv oneShot_admissible

/-- P9.1 (`revSufficiency`) with P1.1 proved. -/
theorem revSuf : RevSufficiencyStatement := revSufficiency payoff_integrable

/-- P9.2 (`irSufficiency`) with P1.1 proved. -/
theorem irSuf : IRSufficiencyStatement := irSufficiency payoff_integrable

/-- P6.1 (`asym_necessity`) with P1.1, P1.3–P1.5, P1.7 and P2.1 proved. -/
theorem asymNec : AsymNecessityStatement :=
  asym_necessity payoff_integrable payoff_bellman payoff_local payoff_deriv oneShot_admissible
    (verification payoff_integrable)

/-- P7.1 (`nrs_necessity`, Proposition 9 `prop:NRS` at the game level) with P1.1–P1.5, P1.7 proved. -/
theorem nrsNec : NRSNecessityStatement :=
  nrs_necessity payoff_integrable payoff_bound payoff_bellman payoff_local payoff_deriv
    oneShot_admissible

/-- P7.2 (`nrs_sufficiency`) with P1.1, P1.3–P1.5, P1.7 proved. -/
theorem nrsSuf : NRSSufficiencyStatement :=
  nrs_sufficiency payoff_integrable payoff_bellman payoff_local payoff_deriv oneShot_admissible

/-- P5.1 (`symNecessity`, MPBE ⇒ Problem 1 `prob:ODEsyme`) with P1.2–P1.5, P1.7 proved. -/
theorem symNec : SymNecessityStatement :=
  symNecessity payoff_bound payoff_bellman payoff_local payoff_deriv oneShot_admissible

/-- P5.2 (`symSufficiency`, Problem 1 `prob:ODEsyme` ⇒ MPBE) with P1.6, P2.1, P2.3 proved. -/
theorem symSuf : SymSufficiencyStatement :=
  symSufficiency payoff_mono (verification payoff_integrable) (verificationEq payoff_integrable)

/-- P6.2 (`asym_sufficiency`, Problem S1 `prob:ODE1pe` ⇒ MPBE) with P1.6, P2.1, P2.3 proved. -/
theorem asymSuf : AsymSufficiencyStatement :=
  asym_sufficiency payoff_mono (verification payoff_integrable) (verificationEq payoff_integrable)

/-- P6.3 (`informedValue_ode`, the informed value of Proposition 6 `prop:e1Ae1B`) with P1.2, P1.5
proved. -/
theorem informedODE : InformedValueODEStatement := informedValue_ode payoff_bound payoff_deriv

/-! ## Complete information `(1,1)` and the regularity of the subgame values -/

/-- The complete‑information value `v^{11}_C = v11C ρ` with effort `e^{11}_C = 1 − v^{11}_C` solves
the `(1,1)` equations of `prop:pub` (`a = v = 1`): `e^{11} > 0`, `e^{11} = 1 − v^{11}`,
`(ρ + e^{11}) v^{11} = (e^{11})²/2` (`CompleteInfo.isSymMPE_iff`, state `(1,1)` of `eq:pubvyzi`). -/
theorem completeInfo11 {ρ : ℝ} (hρ : 0 < ρ) : CompleteInfo11 1 1 ρ (1 - v11C ρ) (v11C ρ) := by
  have hspec : CompleteInfo.IsSymMPE ρ (pubProfile ρ) := by
    obtain ⟨q, hq, -⟩ := CompleteInfo.exists_unique_isSymMPE hρ
    exact Classical.epsilon_spec (p := CompleteInfo.IsSymMPE ρ) ⟨q, hq⟩
  obtain ⟨hP, -⟩ := (CompleteInfo.isSymMPE_iff hρ).1 hspec
  obtain ⟨hpos, hq⟩ := hP 1 1
  simp only [CompleteInfo.effort, CompleteInfo.vUp_one, CompleteInfo.vDown_one] at hpos hq
  refine ⟨hpos, by ring, ?_⟩
  unfold v11C
  linear_combination (-1 : ℝ) * hq

/-- Continuity on `[0, 1)` from continuity on every `[0, X]`, `X < 1`. -/
theorem continuousOn_Ico_of_Icc {f : ℝ → ℝ} (h : ∀ X < 1, ContinuousOn f (Icc 0 X)) :
    ContinuousOn f (Ico 0 1) := by
  intro x hx
  have hX : (x + 1) / 2 < 1 := by linarith [hx.2]
  have hxX : x < (x + 1) / 2 := by linarith [hx.2]
  refine ((h _ hX) x ⟨hx.1, hxX.le⟩).mono_of_mem_nhdsWithin ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hxX)] with y hy1 hy2
  exact ⟨hy1.1, le_of_lt hy2⟩

/-- The values of `MainTheorem` satisfy `SubgameValues` on all of `[0, 1)`: they
lie in `[0, 1]` (Problem S1 `prob:ODE1pe`'s constraints at the initial state of `solA ρ p̂`,
which is `xA ρ p̂` for every prior, `p*_{BA}` included) and are continuous
(`D4ii.xA_coord_contOn`: lower branch, critical point, upper branch of H0). -/
theorem subgameValues {ρ : ℝ} (hρ : 0 < ρ) : SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ) := by
  have hadm : ∀ x ∈ Ico (0 : ℝ) 1, Asymmetric.Admissible (xA ρ x) := fun x hx => by
    rw [AsymCrit.xA_eq_solA hρ hx.1 hx.2]
    exact (AsymCrit.solA_spec_all hρ hx.1 hx.2).adm 0 le_rfl
  have hc : ∀ i : Fin 4, ContinuousOn (fun q => xA ρ q i) (Ico 0 1) := fun i =>
    continuousOn_Ico_of_Icc fun X hX => D4ii.xA_coord_contOn oneDimStableManifoldStatement hρ i hX
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, continuousOn_const.sub (hc 0),
    continuousOn_const.sub (hc 1), (continuousOn_const.sub (hc 1)).sub (hc 2)⟩
  · have h := hadm x hx
    simp only [MainTheorem.V1A, MainTheorem.E1A]
    exact ⟨by linarith [h.e1A_lt], by linarith [h.e1A_pos]⟩
  · have h := hadm x hx
    simp only [MainTheorem.V1B, MainTheorem.E1B]
    exact ⟨by linarith [h.e1B_lt], by linarith [h.e1B_pos]⟩
  · have h := hadm x hx
    simp only [MainTheorem.V0B, MainTheorem.E1B, MainTheorem.E0B]
    exact ⟨by linarith [h.e0B_lt], by linarith [h.e1B_pos, h.e0B_pos]⟩

end Main

open Main

/-! ## P10.1 and P10.2: the post‑revelation subgames -/

/-- **P10.1 `PostValuesStatement`** (Proposition 9 `prop:NRS`, Lemma E.1
`lem:uniqueSS1p`, Proposition 4 `prop:uniqeq1p`, H0). In every whole‑game MPBE the subgame values at
date `0` are `V1A ρ p̂`, `V1B ρ p̂`, `V0B ρ p̂` for every prior `p̂ ∈ [0, 1)`: P7.1 makes the
post‑revelation MPBE an asymmetric MPBE (`nrs_necessity`, with the `(1,1)` values
`completeInfo11`); P6.1 and the uniqueness of Problem S1 `prob:ODE1pe` for every prior
(`AsymCrit.asymMPBE_values_zero`, the critical prior `p*_{BA}` included by `asymCritUnique`) give
the values.

Premises: P1 (all, through `nrsNec`, `asymNec`), P2.1, P6.1, P7.1, `asymCritUnique`; Proposition 4 `prop:uniqeq1p` and H0 via
`oneDimStableManifoldStatement`. -/
theorem postValues : PostValuesStatement := by
  intro ρ τ post σ p v0 v1 hρ hG ph hph0 hph1
  have hPR := hG.post_eq ph hph0 hph1
  have hA := (nrsNec 1 1 ρ ph (1 - v11C ρ) (v11C ρ) τ (post ph).p (post ph).v1A (post ph).v1B
    (post ph).v0B one_pos one_pos hρ hph0 hph1 (completeInfo11 hρ) hPR).2
  exact AsymCrit.asymMPBE_values_zero asymNec hρ hph0 hph1 hA

/-- **P10.2 `PostExistenceStatement`** (Section 6 `sec:ass`, Proposition 4 `prop:uniqeq1p`, H0, Proposition 9 `prop:NRS`).
One post‑revelation Markov strategy for all priors, `τ = (E1A ρ, E1B ρ, E0B ρ)` with `B` never
revealing (`G^B = 0`), and for each prior `p̂ ∈ [0, 1)` the path of `solA ρ p̂` with values
`1 − e^{1,A}`, `1 − e^{1,B}`, `1 − e^{1,B} − e^{0,B}` (`eq:ODE1p:efforts`):
* Problem S1 `prob:ODE1pe` is solved by `solA ρ p̂` for every prior (`AsymCrit.solA_spec_all`);
* Markov consistency `solA ρ p̂ t = xA ρ (p_t)` (`AsymCrit.solA_eq_xA`), so `τ` reproduces
  the efforts and P6.2 (`asym_mpbe_of_sol`) gives an asymmetric MPBE;
* Proposition 9 `prop:NRS` part 1 along the branch, `v^{11}_C < 1 − e^{1,B}_t` (`v11C_lt_v1B_solA`), and P7.2
  (`nrs_sufficiency`) make it a post‑revelation MPBE;
* at date `0` the values are `V1A ρ p̂`, … (`AsymCrit.xA_eq_solA`).

Premises: P1.1, P1.3–P1.7 and P2.1, P2.3 (through `asym_mpbe_of_sol`, `nrsSuf`). -/
theorem postExistence : PostExistenceStatement := by
  intro ρ hρ
  refine ⟨⟨E1A ρ, E1B ρ, E0B ρ, fun _ => 0⟩, fun ph => ⟨fun t => solA ρ ph t 3,
    fun t => 1 - solA ρ ph t 0, fun t => 1 - solA ρ ph t 1,
    fun t => 1 - solA ρ ph t 1 - solA ρ ph t 2⟩, fun ph hph0 hph1 => ?_, fun ph hph0 hph1 => ?_⟩
  · have hx := AsymCrit.solA_spec_all hρ hph0 hph1
    have hτ : ∀ t, 0 ≤ t → solA ρ ph t 0 = E1A ρ (solA ρ ph t 3) ∧
        solA ρ ph t 1 = E1B ρ (solA ρ ph t 3) ∧ solA ρ ph t 2 = E0B ρ (solA ρ ph t 3) :=
      fun t ht => by
        have h := AsymCrit.solA_eq_xA hρ hph0 hph1 t ht
        exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
    have hM := asym_mpbe_of_sol payoff_mono (verification payoff_integrable)
      (verificationEq payoff_integrable) hρ hx ⟨E1A ρ, E1B ρ, E0B ρ⟩ hτ
    exact nrsSuf 1 1 ρ ph (1 - v11C ρ) (v11C ρ) ⟨E1A ρ, E1B ρ, E0B ρ⟩ _ _ _ _ one_pos one_pos hρ
      (completeInfo11 hρ) hM (v11C_lt_v1B_solA hρ hph0 hph1)
  · have h0 := AsymCrit.xA_eq_solA hρ hph0 hph1
    simp only [MainTheorem.V1A, MainTheorem.V1B, MainTheorem.V0B, MainTheorem.E1A,
      MainTheorem.E1B, MainTheorem.E0B, h0]
    exact ⟨trivial, trivial, trivial⟩

namespace Main

/-! ## Changing the subgame value functions off the path -/

/-- `payoffUpTo` depends on the flow value `J` only on `[0, ∞)`. -/
theorem payoffUpTo_congrJ {a r : ℝ} {U J J' h e : ℝ → ℝ} (hJ : EqOn J J' (Ici 0)) {t T V : ℝ}
    (ht : 0 ≤ t) (htT : t ≤ T) :
    payoffUpTo a r U J h e t T V = payoffUpTo a r U J' h e t T V := by
  unfold payoffUpTo
  congr 1
  refine intervalIntegral.integral_congr (fun s hs => ?_)
  rw [uIcc_of_le htT] at hs
  simp only [flow, hJ (mem_Ici.2 (ht.trans hs.1))]

/-- **D‑POST, memorylessness.** The pre‑revelation equilibrium conditions read the subgame value
functions only at beliefs in `[0, 1)` (along the path): `IsRevMPBE` is invariant under changing
`V1A`, `V1B`, `V0B` outside `[0, 1)`. Used to pass between the game's `(post p̂).v1A 0`, … and
`MainTheorem.V1A ρ p̂`, … (P10.1, P10.2). -/
theorem IsRevMPBE.congrV {a v r : ℝ} {VA VB1 VB0 VA' VB1' VB0' : ℝ → ℝ} {σ : RevStrategy}
    {p v0 v1 : ℝ → ℝ} (h : IsRevMPBE a v r VA VB1 VB0 σ p v0 v1) (hA : EqOn VA VA' (Ico 0 1))
    (hB1 : EqOn VB1 VB1' (Ico 0 1)) (hB0 : EqOn VB0 VB0' (Ico 0 1)) :
    IsRevMPBE a v r VA' VB1' VB0' σ p v0 v1 := by
  have hp : ∀ s, 0 ≤ s → p s ∈ Ico (0 : ℝ) 1 := fun s hs =>
    ⟨h.bayes.nonneg s hs, h.bayes.lt_one s hs⟩
  have hJ1 : EqOn (revJ1 VB1 σ p) (revJ1 VB1' σ p) (Ici 0) := fun s hs => by
    simp only [revJ1, hB1 (hp s hs)]
  have hJ0 : EqOn (revJ0 VB0 σ p) (revJ0 VB0' σ p) (Ici 0) := fun s hs => by
    simp only [revJ0, hB0 (hp s hs)]
  have pc1 : ∀ (U h e : ℝ → ℝ) (t : ℝ), 0 ≤ t →
      payoff a r U (revJ1 VB1 σ p) h e t = payoff a r U (revJ1 VB1' σ p) h e t :=
    fun U h e t ht => RevNec.payoff_congr (fun _ _ => rfl) hJ1 (fun _ _ => rfl) (fun _ _ => rfl) ht
  have pc0 : ∀ (U h e : ℝ → ℝ) (t : ℝ), 0 ≤ t →
      payoff a r U (revJ0 VB0 σ p) h e t = payoff a r U (revJ0 VB0' σ p) h e t :=
    fun U h e t ht => RevNec.payoff_congr (fun _ _ => rfl) hJ0 (fun _ _ => rfl) (fun _ _ => rfl) ht
  exact
    { adm1 := h.adm1
      adm0 := h.adm0
      admG := h.admG
      G_pw := h.G_pw
      lipAtZero := h.lipAtZero
      bayes := h.bayes
      opt1 := fun t ht e he => by rw [← pc1 _ _ _ t ht]; exact h.opt1 t ht e he
      opt1_reveal := fun t ht e s he hts => by
        rw [← payoffUpTo_congrJ hJ1 ht hts, ← hA (hp s (ht.trans hts))]
        exact h.opt1_reveal t ht e s he hts
      supp_reveal := fun t ht hG => by rw [← hA (hp t ht)]; exact h.supp_reveal t ht hG
      supp_withhold := fun t ht hG => by
        unfold revWithhold; rw [← pc1 _ _ _ t ht]; exact h.supp_withhold t ht hG
      val0 := fun t ht => by rw [← pc0 _ _ _ t ht]; exact h.val0 t ht
      opt0 := fun t ht e W he hW hWv => by
        rw [← pc0 _ _ _ t ht]; exact h.opt0 t ht e W he hW hWv }

/-! ## Instant revelation: the values are constant -/

/-- In an instant‑revelation equilibrium `IsIREq ρ e⁰ v⁰` the effort is positive (`prop:IR`;
with `e⁰ = 0` the stationary equation forces `v⁰ = 0`, and then effort `V^{1,A}_A(0) > 0` would
be a profitable deviation). -/
theorem isIREq_e0_pos {ρ e0 v0 : ℝ} (hρ : 0 < ρ) (h : IsIREq ρ e0 v0) : 0 < e0 := by
  have hV := (MainTheorem.V_at_zero oneDimStableManifoldStatement hρ).1
  have h' : Revelation.IsInstantRevEq 1 1 ρ (V1A ρ 0) (V1B ρ 0) (V0B ρ 0) e0 v0 := h
  obtain ⟨⟨he0, heq, hmax⟩, -⟩ := h'
  rcases he0.lt_or_eq with hlt | heq0
  · exact hlt
  · subst heq0
    have hm := hmax (V1A ρ 0) hV.le
    simp only [hjbObj] at heq hm
    have hv0 : v0 = 0 := by
      have : ρ * v0 = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact h1
    subst hv0
    nlinarith

/-- **Values of an instant‑revelation MPBE** (`prop:IR`, D‑REV): with `p ≡ 0` and
`G(0) = E⁰(0) > 0`, revealing is in the support, so `v¹ ≡ V^{1,A}_A(0)` (`supp_reveal`), and all
inputs of `val0` are constant, so `v⁰` is constant (`RevNec.payoff_const`). -/
theorem ir_values {ρ : ℝ} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (hM : IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1)
    (hp : ∀ t, 0 ≤ t → p t = 0) (hG : σ.G 0 = σ.E0 0) (hE : 0 < σ.E0 0) :
    ∀ t, 0 ≤ t → v1 t = V1A ρ 0 ∧ v0 t = v0 0 := by
  have hv1 : ∀ t, 0 ≤ t → v1 t = V1A ρ 0 := fun t ht => by
    have := hM.supp_reveal t ht (by rw [hp t ht, hG]; exact hE)
    rw [← this, hp t ht]
  have hval : ∀ t, 0 ≤ t → v0 t =
      (V1A ρ 0 * σ.E0 0 - 1 / 2 * σ.E0 0 ^ 2 + σ.G 0 * V0B ρ 0) / (ρ + σ.E0 0 + σ.G 0) := by
    intro t ht
    rw [hM.val0 t ht, RevNec.payoff_congr (U' := fun _ => V1A ρ 0)
      (J' := fun _ => σ.G 0 * V0B ρ 0) (h' := fun _ => σ.G 0) (e' := fun _ => σ.E0 0)
      (fun s hs => hv1 s hs) (fun s hs => by simp only [revJ0, hp s hs])
      (fun s hs => by simp only [revHaz, hp s hs, zero_mul, zero_add])
      (fun s hs => by simp only [Function.comp_apply, hp s hs]) ht]
    exact RevNec.payoff_const payoff_integrable hρ (hG ▸ hE.le) hE.le ht
  exact fun t ht => ⟨hv1 t ht, by rw [hval t ht, hval 0 le_rfl]⟩

/-! ## D‑LIP from a hazard that is Lipschitz in time -/

/-- Mean value bound from `0` with right derivatives
(`norm_image_sub_le_of_norm_deriv_right_le_segment`). -/
theorem abs_sub_le_of_rderiv {f f' : ℝ → ℝ} {M : ℝ} (hc : ContinuousOn f (Ici 0))
    (hd : ∀ t, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hb : ∀ t, 0 ≤ t → |f' t| ≤ M)
    {t : ℝ} (ht : 0 ≤ t) : |f t - f 0| ≤ M * t := by
  have := norm_image_sub_le_of_norm_deriv_right_le_segment (f := f) (f' := f') (C := M) (a := 0)
    (b := t) (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1)
    (fun x hx => by rw [Real.norm_eq_abs]; exact hb x hx.1) t ⟨ht, le_rfl⟩
  rwa [Real.norm_eq_abs, sub_zero] at this

/-- The right sides of `eq:revODE1`, `eq:revODE0` are bounded by `ρ + 4` when all inputs lie in
`[0, 1]`. -/
theorem abs_valueRHS_le {ρ a g b q c w : ℝ} (hρ : 0 ≤ ρ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hg0 : 0 ≤ g)
    (hg1 : g ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hc0 : 0 ≤ c)
    (hc1 : c ≤ 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |-(1 / 2 * a ^ 2 + g * b - (ρ + g + q * c) * w)| ≤ ρ + 4 := by
  have h1 : a ^ 2 ≤ 1 := by nlinarith
  have h2 : g * b ≤ 1 := by nlinarith
  have h3 : q * c ≤ 1 := by nlinarith
  have h4 : 0 ≤ q * c := mul_nonneg hq0 hc0
  have h5 : 0 ≤ g * b := mul_nonneg hg0 hb0
  have h6 : (ρ + g + q * c) * w ≤ ρ + 2 := by
    have := mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ ρ + g + q * c)
    linarith
  have h7 : 0 ≤ (ρ + g + q * c) * w := mul_nonneg (by positivity) hw0
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg a]

/-- Along an equilibrium path the inputs of the belief drift (equation (15) `eq:dotpt:mixed`) lie in
`[0, 1]`, so the belief moves at speed at most `2`: `p_t ≤ 2 t`. -/
theorem p_le_two_mul {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (H : IsEqPath ρ p E0 E1 G v0 v1) :
    ∀ t, 0 ≤ t → p t ≤ 2 * t := by
  have hB := H.path.belief
  have hdr : ∀ t, 0 ≤ t → |drift E0 E1 G (p t)| ≤ 2 := by
    intro t ht
    obtain ⟨c0, c1, c2⟩ := H.cons t ht
    have e0 := RevSuf.E0_eq H ht
    have e1 := RevSuf.E1_eq H ht
    have hq0 := hB.nonneg t ht
    have hq1 := hB.lt_one t ht
    have h4 : 0 ≤ p t * E1 (p t) := mul_nonneg hq0 (by rw [e1]; linarith)
    have h5 : p t * E1 (p t) ≤ 1 := by rw [e1]; nlinarith
    have g0 := H.path.G_nonneg t ht
    have g1 : G (p t) ≤ 1 := by have := hB.G_le ht; linarith
    unfold drift
    have k1 : 0 ≤ 1 - p t := by linarith
    set Y := E0 (p t) - p t * E1 (p t) - G (p t) with hY
    have y1 : -2 ≤ Y := by rw [hY, e0]; linarith
    have y2 : Y ≤ 1 := by rw [hY, e0]; linarith
    rw [abs_le]; constructor
    · nlinarith [mul_nonneg k1 (by linarith : 0 ≤ Y + 2)]
    · nlinarith [mul_nonneg k1 (by linarith : 0 ≤ 1 - Y)]
  intro t ht
  have := abs_le.1 (abs_sub_le_of_rderiv hB.cont (fun s hs => hB.deriv s hs) hdr ht)
  rw [hB.init] at this; linarith [this.2]

/-- **D‑LIP from a hazard Lipschitz in time.** Along an
equilibrium path `IsEqPath` whose hazard satisfies `|G(p_t) − G(p_0)| ≤ K t` on `[0, t₀]`, the
strategy satisfies D‑LIP: `|(E⁰ − G)(x) − (E⁰ − G)(0)| ≤ L x` near `x = 0`.

Proof: `E⁰(p_t) = v¹_t − v⁰_t` (`foc0`) and the right derivatives of `v¹`, `v⁰` (`eq:revODE1`,
`eq:revODE0`) are bounded by `ρ + 4`, so `f_t = (E⁰ − G)(p_t)` moves by at most `M' t`; the belief
leaves `0` at speed at least `c = (E⁰(0) − G(0))/4 > 0` (`notIR`) on a short interval `[0, t₁]`
(the drift of equation (15) `eq:dotpt:mixed`), so `p_t ≥ c t`; every `x ∈ [0, p_{t₁})` is some `p_t`
(intermediate values) and `|f_t − f_0| ≤ M' t ≤ (M'/c) x`. -/
theorem lipAtZero_of_hazardLip {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (H : IsEqPath ρ p E0 E1 G v0 v1) {K t₀ : ℝ} (ht₀ : 0 < t₀)
    (hK : ∀ t ∈ Icc 0 t₀, |G (p t) - G (p 0)| ≤ K * t) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Ico (0 : ℝ) δ, |(E0 x - G x) - (E0 0 - G 0)| ≤ L * x := by
  have hSV := subgameValues hρ
  have hB := H.path.belief
  have hp0 : p 0 = 0 := hB.init
  have hK0 : 0 ≤ K :=
    (mul_nonneg_iff_of_pos_right ht₀).1 ((abs_nonneg _).trans (hK t₀ ⟨ht₀.le, le_rfl⟩))
  -- pointwise facts along the path
  have hpI : ∀ t, 0 ≤ t → 0 ≤ p t ∧ p t < 1 := fun t ht => ⟨hB.nonneg t ht, hB.lt_one t ht⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => RevSuf.E1_eq H ht
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => RevSuf.E0_eq H ht
  have hGn : ∀ t, 0 ≤ t → 0 ≤ G (p t) := H.path.G_nonneg
  have hGl : ∀ t, 0 ≤ t → G (p t) ≤ 1 := fun t ht => by
    have h1 := hB.G_le ht
    have h2 := hE0 t ht
    obtain ⟨c0, c1, c2⟩ := H.cons t ht
    have h4 : 0 ≤ p t * E1 (p t) := mul_nonneg (hpI t ht).1 (by rw [hE1 t ht]; linarith)
    linarith
  -- the values move at bounded speed
  set M : ℝ := ρ + 4 with hM
  have hv1 : ∀ t, 0 ≤ t → |v1 t - v1 0| ≤ M * t := fun t ht =>
    abs_sub_le_of_rderiv H.path.v1_cont H.path.v1_deriv (fun s hs => by
      obtain ⟨c0, c1, c2⟩ := H.cons s hs
      have hB1 := hSV.bddB1 _ (hpI s hs)
      exact abs_valueRHS_le hρ.le (by rw [hE1 s hs]; linarith) (by rw [hE1 s hs]; linarith)
        (hGn s hs) (hGl s hs) hB1.1 hB1.2 (hpI s hs).1 (hpI s hs).2.le
        (by rw [hE1 s hs]; linarith) (by rw [hE1 s hs]; linarith) (by linarith) c2.le) ht
  have hv0 : ∀ t, 0 ≤ t → |v0 t - v0 0| ≤ M * t := fun t ht =>
    abs_sub_le_of_rderiv H.v0_cont H.path.v0_deriv (fun s hs => by
      obtain ⟨c0, c1, c2⟩ := H.cons s hs
      have hB0 := hSV.bddB0 _ (hpI s hs)
      exact abs_valueRHS_le hρ.le (by rw [hE0 s hs]; linarith) (by rw [hE0 s hs]; linarith)
        (hGn s hs) (hGl s hs) hB0.1 hB0.2 (hpI s hs).1 (hpI s hs).2.le
        (by rw [hE1 s hs]; linarith) (by rw [hE1 s hs]; linarith) c0.le (by linarith)) ht
  have hM0 : 0 ≤ M := by rw [hM]; linarith
  set M' : ℝ := 2 * M + K with hM'
  have hM'0 : 0 ≤ M' := by rw [hM']; linarith
  have hE00 : E0 0 = v1 0 - v0 0 := by have := hE0 0 le_rfl; rwa [hp0] at this
  have hfL : ∀ t ∈ Icc 0 t₀, |(E0 (p t) - G (p t)) - (E0 0 - G 0)| ≤ M' * t := by
    intro t ht
    have g1 := hK t ht
    rw [hp0] at g1
    have a1 := abs_le.1 (hv1 t ht.1)
    have a0 := abs_le.1 (hv0 t ht.1)
    have b1 := abs_le.1 g1
    rw [hE0 t ht.1, hE00, abs_le, hM']
    constructor <;> linarith [a1.1, a1.2, a0.1, a0.2, b1.1, b1.2]
  -- the belief leaves `0` at a positive speed
  have hf0 : 0 < E0 0 - G 0 := by have := H.notIR; linarith
  set f0 : ℝ := E0 0 - G 0 with hf0def
  have hp2 := p_le_two_mul H
  have hD : 0 < 4 * (M' + 2) := by linarith
  set t₁ : ℝ := min t₀ (min (f0 / (4 * (M' + 2))) (1 / 4)) with ht₁
  have ht₁pos : 0 < t₁ := lt_min ht₀ (lt_min (div_pos hf0 hD) (by norm_num))
  have hdlow : ∀ t ∈ Icc 0 t₁, f0 / 4 ≤ drift E0 E1 G (p t) := by
    intro t ht
    have hta : t ≤ t₀ := ht.2.trans (min_le_left _ _)
    have htb : t ≤ f0 / (4 * (M' + 2)) := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have htc : t ≤ 1 / 4 := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have htb' : t * (4 * (M' + 2)) ≤ f0 := (le_div_iff₀ hD).1 htb
    have hf := abs_le.1 (hfL t ⟨ht.1, hta⟩)
    have hpt := hp2 t ht.1
    have hq := hpI t ht.1
    obtain ⟨c0, c1, c2⟩ := H.cons t ht.1
    have h5 : p t * E1 (p t) ≤ p t := by
      rw [hE1 t ht.1]; nlinarith
    have hMt : 0 ≤ M' * t := mul_nonneg hM'0 ht.1
    have hY : f0 / 2 ≤ E0 (p t) - p t * E1 (p t) - G (p t) := by
      rw [hf0def]; nlinarith
    have k1 : 1 / 2 ≤ 1 - p t := by linarith
    unfold drift
    have := mul_le_mul k1 hY (by linarith) (by linarith)
    linarith
  have hplow : ∀ t ∈ Icc 0 t₁, f0 / 4 * t ≤ p t := by
    intro t ht
    have := ge_of_rderiv_ge (f := p) (f' := fun s => drift E0 E1 G (p s)) (c := f0 / 4) ht.1
      (hB.cont.mono Icc_subset_Ici_self) (fun s hs => hB.deriv s hs.1)
      (fun s hs => hdlow s ⟨hs.1, hs.2.le.trans ht.2⟩)
    rw [hp0] at this; linarith
  -- conclusion
  refine ⟨M' / (f0 / 4), p t₁, lt_of_lt_of_le (by positivity) (hplow t₁ ⟨ht₁pos.le, le_rfl⟩),
    fun x hx => ?_⟩
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ht₁pos.le (hB.cont.mono Icc_subset_Ici_self)
    (⟨by rw [hp0]; exact hx.1, hx.2.le⟩ : x ∈ Icc (p 0) (p t₁))
  have h1 := hfL t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  have h2 := hplow t ht
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 hM'0]

/-! ## D‑LIP for the mixed path: the mixing hazard is Lipschitz at date `0` (given N4 at `0`) -/

/-- A function with a right derivative at `0` is Lipschitz at `0` from the right:
`|f t − f 0| ≤ (|d| + 1) t` on some `[0, t₀]`. -/
theorem lipAt0_of_hasDerivWithinAt {f : ℝ → ℝ} {d : ℝ} (h : HasDerivWithinAt f d (Ici 0) 0) :
    ∃ K t₀ : ℝ, 0 ≤ K ∧ 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, |f t - f 0| ≤ K * t := by
  have h2 := (hasDerivWithinAt_iff_isLittleO.1 h).def one_pos
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 h2
  have hu0 : (0 : ℝ) < u := hu
  refine ⟨|d| + 1, u / 2, by positivity, by positivity, fun t ht => ?_⟩
  have h3 : ‖f t - f 0 - (t - 0) • d‖ ≤ 1 * ‖t - 0‖ := hsub ⟨ht.1, by linarith [ht.2]⟩
  simp only [smul_eq_mul, sub_zero, Real.norm_eq_abs, one_mul, abs_of_nonneg ht.1] at h3
  have h4 : |t * d| = t * |d| := by rw [abs_mul, abs_of_nonneg ht.1]
  calc |f t - f 0| = |(f t - f 0 - t * d) + t * d| := by congr 1; ring
    _ ≤ |f t - f 0 - t * d| + |t * d| := abs_add_le _ _
    _ ≤ t + t * |d| := by rw [h4]; linarith
    _ = (|d| + 1) * t := by ring

/-- **The mixing hazard along the path is right‑differentiable at `0`** (Proposition 12 `prop:charmix`,
`eq:revODEthetamix`): `t ↦ G_M(p_t, v⁰_t)` is a rational function of `p_t`, `v⁰_t` and of
`E^{1,A}_A`, `E^{1,B}_A`, `slopeA` at `p_t`; belief `0` is a regular point of the asymmetric branch
(`N7b.hasDeriv_E1A`, `hasDeriv_E1B`, `hasDeriv_slopeA`), `p` and `v⁰` have right derivatives
(equation (15) `eq:dotpt:mixed`, `eq:revODE0`), and the denominator `V̄ − V^{1,B}_A` is nonzero at
belief `0` (N4 at `0`). -/
theorem GM_path_hasDeriv {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (H : IsEqPath ρ p E0 E1 G v0 v1) (hN40 : MainTheorem.VBar ρ 0 < V1B ρ 0) :
    ∃ d, HasDerivWithinAt (fun t => MainTheorem.GM ρ (p t) (v0 t)) d (Ici 0) 0 := by
  have hSM := oneDimStableManifoldStatement
  have hB := H.path.belief
  have hp0 : p 0 = 0 := hB.init
  have hq0 : N7b.RegPt ρ (p 0) := by
    rw [hp0]; exact ⟨le_rfl, one_pos, (MainTheorem.pStarA_pos hρ).ne⟩
  have hmaps : MapsTo p (Ici 0) (Ici 0) := fun s hs => hB.nonneg s hs
  have dP := hB.deriv 0 (mem_Ici.2 le_rfl)
  have dA := (N7b.hasDeriv_E1A hSM hρ hq0).comp 0 dP hmaps
  have dB := (N7b.hasDeriv_E1B hSM hρ hq0).comp 0 dP hmaps
  have dS := (N7b.hasDeriv_slopeA hSM hρ hq0).comp 0 dP hmaps
  have dW := H.path.v0_deriv 0 le_rfl
  have dVA := dA.const_sub 1
  have dVBar := dVA.sub ((dP.const_sub 1).mul dS)
  have de0 := dVA.sub dW
  have dNum := (((dA.pow 2).const_mul (1 / 2 : ℝ)).sub ((de0.const_add ρ).mul dVA)).add
    ((de0.sub (dP.mul dA)).mul dVBar)
  have dDen := dVBar.sub (dB.const_sub 1)
  have hden : (1 - (E1A ρ ∘ p) 0 - (1 - p 0) * (MainTheorem.slopeA ρ ∘ p) 0) -
      (1 - (E1B ρ ∘ p) 0) ≠ 0 := by
    simp only [Function.comp_apply, hp0]
    simp only [MainTheorem.VBar, MainTheorem.V1A, MainTheorem.V1B] at hN40
    linarith
  exact ⟨_, dNum.div dDen hden⟩

/-- **For a revealing path, the hazard is Lipschitz at date `0`, given N4 near belief `0`**
(Proposition 12 `prop:charmix` (ii), `eq:revODEthetamix`; `MainTheorem.charmix_formula`). Wherever the
hazard is positive it is positive on a right neighbourhood (right‑continuity), so it equals
`Γ_t = G_M(p_t, v⁰_t)` (indifference `eq:mix:indifference` differentiated, given N4 at `p_t`), and
`Γ` is Lipschitz at `0` (`GM_path_hasDeriv`). Three cases: `g_0 > 0` (then `g = Γ` near `0`);
`g_0 = 0 < Γ_0` (then `g ≡ 0` near `0` by right‑continuity of `g` and continuity of `Γ`);
`g_0 = 0 ≥ Γ_0` (then `0 ≤ g_t ≤ Γ_t − Γ_0`). -/
theorem hazardLip_of_N4 {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (H : IsEqPath ρ p E0 E1 G v0 v1) {δ : ℝ} (hδ : 0 < δ)
    (hN4 : ∀ q ∈ Icc 0 δ, MainTheorem.VBar ρ q < V1B ρ q) :
    ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, |G (p t) - G (p 0)| ≤ K * t := by
  have hSM := oneDimStableManifoldStatement
  have hB := H.path.belief
  obtain ⟨d, hd⟩ := GM_path_hasDeriv hρ H (hN4 0 ⟨le_rfl, hδ.le⟩)
  obtain ⟨K, t₁, hK, ht₁, hΓ⟩ := lipAt0_of_hasDerivWithinAt hd
  have hA := MainTheorem.pStarA_pos hρ
  have hδ'0 : 0 < min δ (MainTheorem.pStarA ρ / 2) := lt_min hδ (by linarith)
  -- the mixing formula `eq:revODEthetamix` where the hazard is positive
  have hform : ∀ t, 0 ≤ t → t ≤ min δ (MainTheorem.pStarA ρ / 2) / 2 → 0 < G (p t) →
      G (p t) = MainTheorem.GM ρ (p t) (v0 t) := by
    intro t ht htd hg
    have hpt : p t ≤ min δ (MainTheorem.pStarA ρ / 2) := (p_le_two_mul H t ht).trans (by linarith)
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((H.path.G_rcont t ht).eventually (lt_mem_nhds hg))
    have hq : N7b.RegPt ρ (p t) := ⟨hB.nonneg t ht, hB.lt_one t ht,
      (lt_of_le_of_lt (hpt.trans (min_le_right _ _)) (by linarith)).ne⟩
    exact MainTheorem.charmix_formula H ht hu (fun s hs => hsub hs)
      (N7b.hasDeriv_E1A hSM hρ hq) (hN4 (p t) ⟨hB.nonneg t ht, hpt.trans (min_le_left _ _)⟩)
  have hgn := H.path.G_nonneg
  rcases (hgn 0 le_rfl).lt_or_eq with hg0 | hg0
  · -- revealing at `t = 0`: the hazard is `G_M` on a right neighbourhood of `0`
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      ((H.path.G_rcont 0 le_rfl).eventually (lt_mem_nhds hg0))
    have hu0 : (0 : ℝ) < u := hu
    have e0 := hform 0 le_rfl (by positivity) hg0
    refine ⟨K, min t₁ (min (min δ (MainTheorem.pStarA ρ / 2) / 2) (u / 2)),
      lt_min ht₁ (lt_min (by positivity) (by positivity)), fun t ht => ?_⟩
    have ht2 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 := ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hgt : 0 < G (p t) := hsub ⟨ht.1, by linarith⟩
    rw [hform t ht.1 ht2 hgt, e0]
    exact hΓ t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩
  · rw [← hg0]
    by_cases hΓ0 : 0 < MainTheorem.GM ρ (p 0) (v0 0)
    · -- `g_0 = 0 < Γ_0`: no revelation near `0`
      obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
        ((H.path.G_rcont 0 le_rfl).eventually (gt_mem_nhds
          (show G (p 0) < MainTheorem.GM ρ (p 0) (v0 0) / 2 by rw [← hg0]; linarith)))
      have hu0 : (0 : ℝ) < u := hu
      refine ⟨K, min t₁ (min (min δ (MainTheorem.pStarA ρ / 2) / 2)
        (min (u / 2) (MainTheorem.GM ρ (p 0) (v0 0) / (2 * (K + 1))))),
        lt_min ht₁ (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
        fun t ht => ?_⟩
      have ht1 := ht.2.trans (min_le_left _ _)
      have ht2 := ht.2.trans ((min_le_right _ _).trans (min_le_left _ _))
      have ht3 := ht.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have ht4 :=
        ht.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have hsmall : G (p t) < MainTheorem.GM ρ (p 0) (v0 0) / 2 := hsub ⟨ht.1, by linarith⟩
      have hzero : G (p t) = 0 := by
        by_contra hne
        have hpos : 0 < G (p t) := lt_of_le_of_ne (hgn t ht.1) (Ne.symm hne)
        have h1 := hform t ht.1 ht2 hpos
        have h2 := abs_le.1 (hΓ t ⟨ht.1, ht1⟩)
        have h3 : K * t ≤ MainTheorem.GM ρ (p 0) (v0 0) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (K + 1))).1 ht4
          nlinarith [ht.1]
        linarith [h2.1]
      rw [hzero, sub_self, abs_zero]
      exact mul_nonneg hK ht.1
    · -- `g_0 = 0 ≥ Γ_0`: `0 ≤ g_t ≤ Γ_t − Γ_0`
      push Not at hΓ0
      refine ⟨K, min t₁ (min δ (MainTheorem.pStarA ρ / 2) / 2), lt_min ht₁ (by positivity),
        fun t ht => ?_⟩
      have ht1 := ht.2.trans (min_le_left _ _)
      have ht2 := ht.2.trans (min_le_right _ _)
      rcases (hgn t ht.1).lt_or_eq with hpos | hz
      · have h1 := hform t ht.1 ht2 hpos
        have h2 := abs_le.1 (hΓ t ⟨ht.1, ht1⟩)
        rw [sub_zero, abs_of_pos hpos]
        linarith [h2.2]
      · rw [← hz, sub_self, abs_zero]; exact mul_nonneg hK ht.1

/-- D‑LIP for an equilibrium path, given the time‑Lipschitz property of its hazard when it
randomizes; a path that never reveals has `G(p_t) = G(p_0) = 0` (`K = 0`). -/
theorem lipAtZero_of_isEqPath {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hρ : 0 < ρ)
    (H : IsEqPath ρ p E0 E1 G v0 v1)
    (hR : Randomizes p G → ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, |G (p t) - G (p 0)| ≤ K * t) :
    ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Ico (0 : ℝ) δ, |(E0 x - G x) - (E0 0 - G 0)| ≤ L * x := by
  by_cases hRa : Randomizes p G
  · obtain ⟨K, t₀, ht₀, hK⟩ := hR hRa
    exact lipAtZero_of_hazardLip hρ H ht₀ hK
  · have hz : ∀ t, 0 ≤ t → G (p t) = 0 := fun t ht =>
      le_antisymm (not_lt.1 fun h => hRa ⟨t, ht, h⟩) (H.path.G_nonneg t ht)
    exact lipAtZero_of_hazardLip (K := 0) hρ H one_pos fun t ht => by
      rw [hz t ht.1, hz 0 le_rfl]; simp

end Main

/-- **`MixHazardLipStatement` from N4 near belief `0`**: with the
weakened N4 of the F2–F4 certificate (`F234.HN4w`: `E^{1,B}_A − E^{1,A}_A < (1 − p) slopeA`, i.e.
`V̄ < V^{1,B}_A`, for `ρ ∈ [0.1113, 0.1707]`, `p ∈ [0, 1/8]`), every equilibrium path in that
`ρ`‑range has a hazard Lipschitz at date `0` (`Main.hazardLip_of_N4`). -/
theorem mixHazardLip (hN4 : F234.HN4w) : MixHazardLipStatement := by
  intro ρ hρI p E0 E1 G v0 v1 H _
  have hρ : 0 < ρ := lt_of_lt_of_le (by norm_num) hρI.1
  refine Main.hazardLip_of_N4 hρ H (by norm_num : (0 : ℝ) < 1 / 8) fun q hq => ?_
  have := hN4 ρ hρI q hq
  simp only [MainTheorem.VBar, MainTheorem.V1A, MainTheorem.V1B]
  linarith

/-! ## P10.4: the assembly and Proposition 8 `nprop:alleq` for the game -/

/-- **P10.4 `AssemblyStatement`, given D‑LIP for the mixed path (`MixHazardLipStatement`)**.
Proposition 8 `nprop:alleq` in its Lean form (`F234.Prop12Conclusion`) and the bridges P8.1,
P9.1, P9.2, P10.1, P10.2 give Proposition 8 (`nprop:alleq`) for the equilibria of the game
(`GameProp12Statement`):
* **existence** for every `ρ > 0`: the post‑revelation equilibria of P10.2; before revelation
  the no‑revelation path (`ρ ≤ ρ_N`; `prop:NR` and `MainTheorem.isNoRevEq_iff`), the mixed path
  (`ρ_N < ρ < ρ_I`) or instant revelation (`ρ ≥ ρ_I`; `prop:IR`), turned into MPBE by P9.1 (D‑LIP
  from `Main.lipAtZero_of_isEqPath`) or P9.2, with the subgame values changed to the game's
  (`IsRevMPBE.congrV`, P10.2's values);
* **uniqueness** on path and of the subgame values: P10.1 makes every whole‑game MPBE an
  `IsRevMPBE` at `MainTheorem`'s values, P8.1 makes it `IsEqPath` or instant revelation, and the
  uniqueness clauses of Proposition 8 `nprop:alleq` decide (instant revelation: `IsIREq` is unique and the values
  are constant, `Main.ir_values`);
* **classification**: from the clauses of Proposition 8 `nprop:alleq` for `IsEqPath` and `(∃ IsIREq) ↔ ρ_I ≤ ρ`.

The proof uses the hypotheses of `AssemblyStatement` for P8.1, P9.1, P9.2, P10.1, P10.2 and, besides
them, `Main.subgameValues`, `MainTheorem.isNoRevEq_iff`, `MainTheorem.V_at_zero` and
`RevSuf.admG_of_isEqPath`; `hLip` only for the mixed path (`ρ_N < ρ < ρ_I`). -/
theorem assembly (hLip : MixHazardLipStatement) : AssemblyStatement := by
  intro hP12 hNec hSuf hIR hPV hPE
  obtain ⟨ρN, hρN, ρI, hρI, -, -, hmain⟩ := hP12
  refine ⟨ρN, hρN, ρI, hρI, fun ρ hρ => ?_⟩
  obtain ⟨hNRiff, hIRiff, hIRuniq, hpath, hmix⟩ := hmain ρ hρ
  have hSV := subgameValues hρ
  have hNI : ρN < ρI := by linarith [hρN.2, hρI.1]
  -- a whole‑game MPBE is a pre‑revelation MPBE at `MainTheorem`'s values (P10.1)
  have toV : ∀ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
      IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 →
        IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1 := by
    intro τ post σ p v0 v1 hG
    have hv := hPV ρ τ post σ p v0 v1 hρ hG
    exact Main.IsRevMPBE.congrV hG.pre_eq (fun x hx => (hv x hx.1 hx.2).1)
      (fun x hx => (hv x hx.1 hx.2).2.1)
      (fun x hx => (hv x hx.1 hx.2).2.2)
  have dich := fun σ p v0 v1 h => hNec ρ σ p v0 v1 hρ hSV h
  refine ⟨?_, ?_, ?_⟩
  · -- existence
    obtain ⟨τ, post, hpost, hval⟩ := hPE ρ hρ
    have mk : ∀ (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
        IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1 →
          ∃ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
            IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 :=
      fun σ p v0 v1 h => ⟨τ, post, σ, p, v0, v1, hpost,
        Main.IsRevMPBE.congrV h (fun x hx => (hval x hx.1 hx.2).1.symm)
          (fun x hx => (hval x hx.1 hx.2).2.1.symm)
          (fun x hx => (hval x hx.1 hx.2).2.2.symm)⟩
    have ofPath : ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        (Randomizes p G →
          ∃ K t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Icc 0 t₀, |G (p t) - G (p 0)| ≤ K * t) →
        ∃ (τ : PostRevStrategy) (post : ℝ → PostPath) (σ : RevStrategy) (p v0 v1 : ℝ → ℝ),
          IsRevGameMPBE 1 1 ρ (v11C ρ) τ post σ p v0 v1 := fun p E0 E1 G v0 v1 hP hR =>
      mk _ _ _ _ (hSuf ρ p E0 E1 G v0 v1 hρ hSV hP (Main.lipAtZero_of_isEqPath hρ hP hR)
        (RevSuf.admG_of_isEqPath hP))
    rcases le_or_gt ρ ρN with h1 | h1
    · obtain ⟨p, E0, E1, G, v0, v1, hP, hG0⟩ :=
        (MainTheorem.isNoRevEq_iff oneDimStableManifoldStatement hρ).1 (hNRiff.2 h1)
      exact ofPath p E0 E1 G v0 v1 hP fun ⟨t, ht, hpos⟩ => absurd (hG0 t ht) hpos.ne'
    rcases lt_or_ge ρ ρI with h2 | h2
    · obtain ⟨-, ⟨p, E0, E1, G, v0, v1, hP⟩, -⟩ := hmix h1 h2
      exact ofPath p E0 E1 G v0 v1 hP
        (hLip ρ ⟨by linarith [hρN.1], by linarith [hρI.2]⟩ p E0 E1 G v0 v1 hP)
    · obtain ⟨e0, v0, hI⟩ := hIRiff.2 h2
      exact mk _ _ _ _ (hIR ρ e0 v0 hρ hSV hI)
  · -- uniqueness
    intro τ τ' post post' σ σ' p v0 v1 p' v0' v1' hG hG'
    refine ⟨?_, fun ph h0 h1 => ?_⟩
    · have h := toV _ _ _ _ _ _ hG
      have h' := toV _ _ _ _ _ _ hG'
      rcases dich _ _ _ _ h with hP | ⟨hp, hGE, hI⟩ <;>
        rcases dich _ _ _ _ h' with hP' | ⟨hp', hGE', hI'⟩
      · rcases le_or_gt ρ ρN with h1 | h1
        · intro t ht
          obtain ⟨a1, a2, a3, a4⟩ := (hpath _ _ _ _ _ _ hP).1 h1 t ht
          obtain ⟨b1, b2, b3, b4⟩ := (hpath _ _ _ _ _ _ hP').1 h1 t ht
          exact ⟨a2.trans b2.symm, a1.trans b1.symm, a4.trans b4.symm, a3.trans b3.symm⟩
        rcases lt_or_ge ρ ρI with h2 | h2
        · exact (hmix h1 h2).2.2 _ _ _ _ _ _ _ _ _ _ _ _ hP hP'
        · exact ((hpath _ _ _ _ _ _ hP).2.2 h2).elim
      · exact ((hpath _ _ _ _ _ _ hP).2.2 (hIRiff.1 ⟨_, _, hI'⟩)).elim
      · exact ((hpath _ _ _ _ _ _ hP').2.2 (hIRiff.1 ⟨_, _, hI⟩)).elim
      · obtain ⟨e1, e2⟩ := hIRuniq _ _ _ _ hI hI'
        have hv := Main.ir_values hρ h hp hGE (Main.isIREq_e0_pos hρ hI)
        have hv' := Main.ir_values hρ h' hp' hGE' (Main.isIREq_e0_pos hρ hI')
        intro t ht
        refine ⟨by rw [hp t ht, hp' t ht], by rw [hp t ht, hp' t ht, hGE, hGE', e1], ?_, ?_⟩
        · rw [(hv t ht).2, (hv' t ht).2, e2]
        · rw [(hv t ht).1, (hv' t ht).1]
    · have hv := hPV ρ τ post σ p v0 v1 hρ hG ph h0 h1
      have hv' := hPV ρ τ' post' σ' p' v0' v1' hρ hG' ph h0 h1
      exact ⟨hv.1.trans hv'.1.symm, hv.2.1.trans hv'.2.1.symm, hv.2.2.trans hv'.2.2.symm⟩
  · -- classification
    intro τ post σ p v0 v1 hG
    rcases dich _ _ _ _ (toV _ _ _ _ _ _ hG) with hP | ⟨hp, hGE, hI⟩
    · have hc := hpath _ _ _ _ _ _ hP
      exact ⟨fun h1 t ht => (hc.1 h1 t ht).1, fun h1 h2 => (hc.2.1 h1 h2).1,
        fun h3 => (hc.2.2 h3).elim⟩
    · have h3 : ρI ≤ ρ := hIRiff.1 ⟨_, _, hI⟩
      exact ⟨fun h1 => absurd (h3.trans h1) (not_le.2 hNI), fun _ h2 => absurd h2 (not_lt.2 h3),
        fun _ => ⟨hp, hGE⟩⟩

/-- **Proposition 8 (`nprop:alleq`) for the equilibria of the game**
(`GameProp12Statement`): for every `ρ > 0` the optional‑revelation game has a symmetric MPBE; any
two coincide on the pre‑revelation path (`p_t`, `G(p_t)`, `v⁰_t`, `v¹_t`) and in the subgame
values; the equilibrium is no revelation for `ρ ≤ ρ_N`, mixed for `ρ_N < ρ < ρ_I`, instant
revelation for `ρ ≥ ρ_I`, with `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)`.

Hypotheses: `hN4` (`F234.HN4w`, the weakened N4 of F3, used only for D‑LIP of the mixed path,
`mixHazardLip`) and `hP12` (`F234.Prop12Conclusion`); both follow from the certificates
(`F234.f234`, `Unconditional.prop_alleq_poly`; `ModelMainPoly.gameProp12_poly`). Everything else is
proved: P1–P9 with the P1/P2 statements discharged, P10.1 `postValues`, P10.2 `postExistence`,
P10.3 `asymCritUnique`. -/
theorem gameProp12 (hN4 : F234.HN4w) (hP12 : F234.Prop12Conclusion) : GameProp12Statement :=
  assembly (mixHazardLip hN4) hP12 revNec revSuf irSuf postValues postExistence

end

end RevealingRR.Model
