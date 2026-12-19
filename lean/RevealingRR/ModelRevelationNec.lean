import RevealingRR.ModelInterface
import RevealingRR.ModelNecessity
import RevealingRR.ModelVerification
import RevealingRR.D4ii
import RevealingRR.SMProof

/-!
# P8: pre‑revelation MPBE ⇒ `IsEqPath` or instant revelation

Definitions used: D‑PAY, D‑DEV, D‑BAYES, D‑MARKOV, D‑REV, D‑LIP (`ModelInterface.lean`).
This file proves the statement `RevNecessityStatement` (**P8.1**) of `ModelInterface.lean`:
every symmetric MPBE of the optional‑revelation game before any revelation (`IsRevMPBE`, prior
`0`, `a = v = 1`, `r = ρ`, with the subgame values `MainTheorem.V1A ρ`, `V1B ρ`, `V0B ρ`) is
either an equilibrium path in the sense of `MainTheorem.IsEqPath` (with the strategy's own `E⁰`,
`E¹`, `G`), or the belief stays at `0` and `(E⁰(0), v⁰(0))` is the instant‑revelation equilibrium
`MainTheorem.IsIREq` of Proposition `prop:IR`. This is the paper's Lemma 1 `lem:instantORnever`
together with the HJB derivation of Section `sec:optional` (`eq:revODE1`,
`eq:revODE0`, the identities `a e¹ = v − v¹`, `a e⁰ = v¹ − v⁰`, the constraints
`v⁰, v¹ ∈ (0, v)`, `v⁰ < v¹`, the option to reveal and `eq:mix:indifference`), and of the proof
of Proposition `prop:IR` (Appendix, stationary HJB equations `hjb0`, `noDev`).

## Proof

Always `G(0) ≤ E⁰(0)` (`MarkovBeliefPath.G_le` at `t = 0`). Dichotomy:

* **`G(0) < E⁰(0)`** (`isEqPath_of_lt`): `p_t > 0` for `t > 0` (`pos_of_G_lt`), so the trigger of
  `supp_withhold` holds at every `t ≥ 0` and `v¹` is the withholding payoff (D‑REV). P3
  (`hjbEq_of_opt`, from `opt1`; and from `opt0` with `W = v¹`) gives the HJB equations with the
  equilibrium efforts as maximizers and the right derivatives of P1.5; the first‑order conditions
  (`foc_of_hjbEq`) need `v¹ ≤ 1`, `v⁰ ≤ v¹`. The value bounds are proved with the verification
  theorem (P2.1, `verification`) against constant or shifted comparison values, and its converse
  for subsolutions (`le_payoff_of_obj_ge`):
  `m ≤ v¹ ≤ 1 − ε`, `m' ≤ v⁰`, `v⁰ ≤ v¹ − δ` (`lower_bounds`, `isEqPath_of_lt`). The last one
  uses `V^{0,B}_A ≤ V^{1,B}_A` along the path (`V0B_le_V1B`: `E^{0,B}_A > 0`,
  `D4ii.xA_bounds`, which rests on the proved stable‑manifold theorem
  `oneDimStableManifoldStatement`); without it a large `V^{0,B}_A` could make the state‑0 firm
  better off than the state‑1 firm. The option `V^{1,A}_A(p_t) ≤ v¹_t` is `opt1_reveal` at
  `s = t`; `eq:mix:indifference` is `supp_reveal`.
* **`G(0) = E⁰(0)`** (`isIREq_of_eq`): by D‑LIP the drift is at most `L p` near `p = 0`, so the
  belief stays at `0` (`eq_zero_of_lipAtZero`, a local Grönwall argument at the last zero of
  `p`). All hazards are then constant; `E⁰(0) > 0` (otherwise `v⁰ = 0`, contradicting
  `v⁰ ≥ m' > 0`); `supp_reveal` gives `v¹ ≡ V^{1,A}_A(0)`; payoffs of constant paths are explicit
  (`payoff_const`, from P2.3), and `opt0`, `opt1` with constant efforts give `hjb0` and `noDev`.

## Premises

`revNecessity` assumes the P1 statements (proved in `ModelPayoff.lean`, not imported):
`PayoffIntegrableStatement` (P1.1; for P2 and the converse verification),
`PayoffBellmanStatement` (P1.3), `PayoffLocalStatement` (P1.4), `PayoffDerivStatement` (P1.5;
continuity of `v¹`, `v⁰` and their right derivatives), `OneShotAdmissibleStatement` (P1.7); the
last four only through `hjbEq_of_opt` (P3) in the case `G(0) < E⁰(0)`. Proved inputs used: P2
(`verification`, `verificationEq`, the `Verif` process lemmas), P3 (`hjbEq_of_opt`,
`admissible_const`), `Revelation.MarkovBeliefPath` (`G_le`, `pos_of_G_lt`, `drift_nonneg`),
`D4ii.xA_bounds` and `oneDimStableManifoldStatement` (for `V^{0,B}_A ≤ V^{1,B}_A`).
Fields of `IsRevMPBE` used: all twelve (`adm1`, `adm0`, `admG`, `G_pw`, `lipAtZero`, `bayes`,
`opt1`, `opt1_reveal`, `supp_reveal`, `supp_withhold`, `val0`, `opt0`). Fields of
`SubgameValues` used: `bddB1`, `bddB0`, `contB1`, `contB0` (not `bddA`, `contA`).
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (hjbObj HJBRel IsInstantRevEq MarkovBeliefPath drift)
open RevealingRR.MainTheorem (IsEqPath IsIREq V1A V1B V0B)

noncomputable section

namespace RevNec

/-! ## Generic lemmas on the payoff functional -/

/-- A constant path is a bounded path. -/
theorem boundedPath_const (c : ℝ) : BoundedPath (fun _ => c) where
  meas := aestronglyMeasurable_const
  bdd := ⟨|c|, fun _ _ => le_rfl⟩
  rcont := fun _ _ => continuousWithinAt_const

/-- The deviation that reveals at once (`s = t`, D‑REV) is worth its terminal value:
`payoffUpTo t t V = V`. -/
theorem payoffUpTo_self (a r : ℝ) (U J h e : ℝ → ℝ) (t V : ℝ) :
    payoffUpTo a r U J h e t t V = V := by
  simp [payoffUpTo, Verif.disc_self]

/-- **Converse verification (subsolutions)** (value bounds): if `w` is
continuous and bounded on `[0, ∞)` with right derivatives `wd` and `−wd ≤ obj(e)` along an
admissible path `e`, then `w ≤ payoff e`. Same process as P2 (`Verif.vproc`), with the sign
reversed. Assumes P1.1. -/
theorem le_payoff_of_obj_ge (hInt : PayoffIntegrableStatement) {a r : ℝ}
    {U J h e w wd : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) (hw : ContinuousOn w (Ici 0))
    (hwb : ∃ M, ∀ t, 0 ≤ t → |w t| ≤ M)
    (hwd : ∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t)
    (hsub : ∀ t, 0 ≤ t → -wd t ≤ obj a r (U t) (J t) (h t) (w t) (e t)) {t : ℝ} (ht : 0 ≤ t) :
    w t ≤ payoff a r U J h e t := by
  refine ge_of_tendsto (Verif.tendsto_payoffUpTo hInt hr hU hJ hh he hwb ht) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  have key := RevealingRR.ge_of_rderiv_ge (c := 0) hT
    (Verif.vproc_continuousOn (a := a) hInt hr hU hJ hh he hw ht hT)
    (fun s hs => Verif.vproc_hasDerivWithinAt hInt hr hU hJ hh he hwd ht hs.1) (fun s hs => by
      have h1 := hsub s (ht.trans hs.1)
      exact mul_nonneg (Verif.disc_pos _ _ _).le (by linarith))
  rw [Verif.vproc_self, Verif.vproc_eq_payoffUpTo] at key
  linarith

/-- Lower bound by a constant: if `obj(e s) ≥ 0` at the constant value `m` along `e`, then
`m ≤ payoff e`. -/
theorem const_le_payoff (hInt : PayoffIntegrableStatement) {a r m : ℝ} {U J h e : ℝ → ℝ}
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hsub : ∀ t, 0 ≤ t → 0 ≤ obj a r (U t) (J t) (h t) m (e t))
    {t : ℝ} (ht : 0 ≤ t) : m ≤ payoff a r U J h e t :=
  le_payoff_of_obj_ge hInt (w := fun _ => m) (wd := fun _ => 0) hr hU hJ hh he
    continuousOn_const ⟨|m|, fun _ _ => le_refl _⟩
    (fun _ _ => hasDerivWithinAt_const _ _ _) (fun s hs => by simpa using hsub s hs) ht

/-- Upper bound by a constant (P2.1 with `w ≡ m`): if `obj(e) ≤ 0` at `m` for every effort
`e ≥ 0`, then every admissible path earns at most `m`. -/
theorem payoff_le_const (hInt : PayoffIntegrableStatement) {a r m : ℝ} {U J h : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (hsup : ∀ t, 0 ≤ t → ∀ e, 0 ≤ e → obj a r (U t) (J t) (h t) m e ≤ 0) (e : ℝ → ℝ)
    (he : AdmissiblePath e) {t : ℝ} (ht : 0 ≤ t) : payoff a r U J h e t ≤ m :=
  verification hInt a r U J h (fun _ => m) (fun _ => 0) ha hr hU hJ hh continuousOn_const
    ⟨|m|, fun _ _ => le_refl _⟩ (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun s hs c hc => by simpa using hsup s hs c hc) e he t ht

/-- The payoff from `t ≥ 0` depends on its inputs only on `[0, ∞)`. -/
theorem payoff_congr {a r : ℝ} {U U' J J' h h' e e' : ℝ → ℝ} (hU : EqOn U U' (Ici 0))
    (hJ : EqOn J J' (Ici 0)) (hh : EqOn h h' (Ici 0)) (he : EqOn e e' (Ici 0)) {t : ℝ}
    (ht : 0 ≤ t) : payoff a r U J h e t = payoff a r U' J' h' e' t := by
  unfold payoff
  refine setIntegral_congr_fun measurableSet_Ioi (fun s hs => ?_)
  have hs0 : 0 ≤ s := ht.trans (le_of_lt hs)
  have hI : (∫ u in t..s, exitRate r h e u) = ∫ u in t..s, exitRate r h' e' u := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le (le_of_lt hs)] at hu
    have hu0 : (u : ℝ) ∈ Ici 0 := mem_Ici.2 (ht.trans hu.1)
    simp only [exitRate, hh hu0, he hu0]
  have hs0' : s ∈ Ici (0 : ℝ) := mem_Ici.2 hs0
  simp only [disc, hI, flow, hU hs0', hJ hs0', he hs0']

/-- **Payoff of constant paths** (stationary environment): with constant up‑value `u`, flow
value `j`, exogenous hazard `k ≥ 0` and effort `c ≥ 0`, the payoff is
`(u c − c²/2 + j)/(r + c + k)` (P2.3, `verificationEq`, with the constant `w`). Assumes P1.1. -/
theorem payoff_const (hInt : PayoffIntegrableStatement) {r u j k c : ℝ} (hr : 0 < r)
    (hk : 0 ≤ k) (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    payoff 1 r (fun _ => u) (fun _ => j) (fun _ => k) (fun _ => c) t =
      (u * c - 1 / 2 * c ^ 2 + j) / (r + c + k) := by
  have hK : r + c + k ≠ 0 := by positivity
  refine (verificationEq hInt 1 r (fun _ => u) (fun _ => j) (fun _ => k)
    (fun _ => (u * c - 1 / 2 * c ^ 2 + j) / (r + c + k)) (fun _ => 0) (fun _ => c) one_pos hr
    (boundedPath_const u) (boundedPath_const j) (admissible_const hk) (admissible_const hc)
    continuousOn_const ⟨_, fun _ _ => le_refl _⟩ (fun _ _ => hasDerivWithinAt_const _ _ _)
    (fun _ _ => ?_) t ht).symm
  simp only [obj]
  field_simp
  ring

/-- **First‑order condition** (`Revelation.HJBRel_iff`, `a = 1`): if `e₀` attains the HJB
maximum and `w ≤ U`, then `e₀ = U − w` (the objective is `(U − w) e − e²/2 + const`). -/
theorem foc_of_hjbEq {r U J h w wd e₀ : ℝ} (hH : HJBEq 1 r U J h w wd e₀) (hw : w ≤ U) :
    e₀ = U - w := by
  obtain ⟨_, heq, hle⟩ := hH
  have h1 := hle (U - w) (sub_nonneg.2 hw)
  simp only [obj] at heq h1
  have hsq : (e₀ - (U - w)) ^ 2 ≤ 0 := by nlinarith
  have h0 : (e₀ - (U - w)) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
  linarith

/-! ## The belief stays at `0` under D‑LIP (Lemma `lem:instantORnever`) -/

/-- **Revealing with certainty at belief `0` keeps the belief at `0`** (Lemma
`lem:instantORnever`, the paper's "the payoff‑relevant state does not change";
D‑LIP). If `G(0) = E⁰(0)` and `E⁰ − G` is Lipschitz at `0` (`lipAtZero`, only on some
`[0, δ)`), and the on‑path efforts `E¹(p_t)` are non‑negative, then `p ≡ 0`. Local version of
`MarkovBeliefPath.eq_zero_of_lip`: at a zero `x` of `p` the path stays below `δ` on some
`[x, u]`, where `|ṗ| ≤ |L| p` (Grönwall); the zero set is closed, so it is all of `[0, ∞)`. -/
theorem eq_zero_of_lipAtZero {p E0 E1 G : ℝ → ℝ} (hb : MarkovBeliefPath p E0 E1 G)
    (hE1 : ∀ t, 0 ≤ t → 0 ≤ E1 (p t)) (hG : G 0 = E0 0)
    (hlip : ∃ L δ : ℝ, 0 < δ ∧ ∀ x ∈ Ico (0 : ℝ) δ, |(E0 x - G x) - (E0 0 - G 0)| ≤ L * x) :
    ∀ t, 0 ≤ t → p t = 0 := by
  obtain ⟨L, δ, hδ, hL⟩ := hlip
  have hloc : ∀ x, 0 ≤ x → p x = 0 → ∃ u, x < u ∧ ∀ y ∈ Icc x u, p y = 0 := by
    intro x hx hpx
    have hc : ContinuousWithinAt p (Ici x) x := (hb.cont x hx).mono (Ici_subset_Ici.2 hx)
    have hev : ∀ᶠ y in 𝓝[Ici x] x, p y < δ :=
      hc.eventually (Iio_mem_nhds (by rw [hpx]; exact hδ))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 hev
    refine ⟨u, hu, fun y hy => ?_⟩
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := |L|)
      (hb.cont.mono fun z hz => mem_Ici.2 (hx.trans hz.1))
      (fun z hz => hb.deriv z (mem_Ici.2 (hx.trans hz.1))) hpx ?_ y hy
    intro z hz
    have hz0 : 0 ≤ z := hx.trans hz.1
    have hp0 := hb.nonneg z hz0
    have hp1 := hb.lt_one z hz0
    have hpδ : p z < δ := hsub ⟨hz.1, hz.2.le⟩
    have hdn := hb.drift_nonneg hz0
    have hl := hL (p z) ⟨hp0, hpδ⟩
    rw [hG, sub_self, sub_zero] at hl
    have hle : E0 (p z) - G (p z) ≤ |L| * p z :=
      (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_right (le_abs_self L) hp0))
    have he := hE1 z hz0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hdn, abs_of_nonneg hp0]
    simp only [drift] at hdn ⊢
    have hpe : 0 ≤ p z * E1 (p z) := mul_nonneg hp0 he
    have h1p : 0 ≤ 1 - p z := by linarith
    rcases le_or_gt (E0 (p z) - G (p z)) 0 with hneg | hpos
    · nlinarith [mul_nonneg (abs_nonneg L) hp0, mul_nonneg h1p hpe]
    · nlinarith [mul_nonneg h1p hpe, mul_nonneg hp0 hpos.le]
  intro t ht
  have hclosed : IsClosed ({y | p y = 0} ∩ Icc 0 t) := by
    have hsub0 : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
    have := (hb.cont.mono hsub0).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_singleton (x := (0 : ℝ)))
    rw [inter_comm] at this
    exact this
  have hsub := IsClosed.Icc_subset_of_forall_mem_nhdsWithin hclosed (show p 0 = 0 from hb.init)
    (fun x hx => by
      obtain ⟨u, hu, hzero⟩ := hloc x hx.2.1 hx.1
      exact mem_of_superset (Ioo_mem_nhdsGT hu) fun y hy => hzero y ⟨hy.1.le, hy.2.le⟩)
  exact hsub ⟨ht, le_rfl⟩

/-! ## The paths of a pre‑revelation MPBE -/

/-- Admissibility of the exogenous hazard `p E¹(p) + G(p)` (rival patents, rival reveals). -/
theorem revHaz_adm {σ : RevStrategy} {p : ℝ → ℝ} (hb : MarkovBeliefPath p σ.E0 σ.E1 σ.G)
    (h1 : AdmissiblePath (σ.E1 ∘ p)) (hG : AdmissiblePath (σ.G ∘ p)) :
    AdmissiblePath (revHaz σ p) where
  meas := ((hb.cont.aestronglyMeasurable measurableSet_Ici).mul h1.meas).add hG.meas
  nonneg := fun s hs => add_nonneg (mul_nonneg (hb.nonneg s hs) (h1.nonneg s hs)) (hG.nonneg s hs)
  bdd := by
    obtain ⟨M1, hM1⟩ := h1.bdd
    obtain ⟨MG, hMG⟩ := hG.bdd
    refine ⟨M1 + MG, fun s hs => ?_⟩
    have a1 := hb.lt_one s hs
    have a2 := hb.nonneg s hs
    have a3 : 0 ≤ σ.E1 (p s) := h1.nonneg s hs
    have a4 : σ.E1 (p s) ≤ M1 := hM1 s hs
    have a5 : σ.G (p s) ≤ MG := hMG s hs
    change p s * σ.E1 (p s) + σ.G (p s) ≤ M1 + MG
    nlinarith
  rcont := fun s hs =>
    (((hb.cont s hs).mono (Ici_subset_Ici.2 hs)).mul (h1.rcont s hs)).add (hG.rcont s hs)

/-- The flow value `G(p) V(p)` of the rival's revelation is a bounded path when `V ∈ [0, 1]` is
continuous on `[0, 1)` (`SubgameValues`). -/
theorem boundedPath_GV {G V p : ℝ → ℝ} (hc : ContinuousOn p (Ici 0))
    (hp : ∀ s, 0 ≤ s → p s ∈ Ico (0 : ℝ) 1) (hG : AdmissiblePath (G ∘ p))
    (hV : ContinuousOn V (Ico 0 1)) (hVb : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ V x ∧ V x ≤ 1) :
    BoundedPath (fun s => G (p s) * V (p s)) := by
  have hVp : ContinuousOn (V ∘ p) (Ici 0) := hV.comp hc fun s hs => hp s hs
  obtain ⟨MG, hMG⟩ := hG.bdd
  refine ⟨hG.meas.mul (hVp.aestronglyMeasurable measurableSet_Ici), ⟨MG, fun s hs => ?_⟩,
    fun s hs => (hG.rcont s hs).mul ((hVp s hs).mono (Ici_subset_Ici.2 hs))⟩
  have hg : 0 ≤ G (p s) := hG.nonneg s hs
  have hgM : G (p s) ≤ MG := hMG s hs
  obtain ⟨hv0, hv1⟩ := hVb _ (hp s hs)
  rw [abs_of_nonneg (mul_nonneg hg hv0)]
  nlinarith

/-- The shared facts on the paths of a pre‑revelation MPBE. -/
structure Setup (ρ : ℝ) (σ : RevStrategy) (p : ℝ → ℝ) : Prop where
  hh : AdmissiblePath (revHaz σ p)
  J1 : BoundedPath (revJ1 (V1B ρ) σ p)
  J0 : BoundedPath (revJ0 (V0B ρ) σ p)
  J1_nonneg : ∀ s, 0 ≤ s → 0 ≤ revJ1 (V1B ρ) σ p s
  J1_le : ∀ s, 0 ≤ s → revJ1 (V1B ρ) σ p s ≤ revHaz σ p s
  J0_nonneg : ∀ s, 0 ≤ s → 0 ≤ revJ0 (V0B ρ) σ p s
  H : ∃ H, 0 ≤ H ∧ ∀ s, 0 ≤ s → revHaz σ p s ≤ H

/-- The facts of `Setup` from `IsRevMPBE` (fields `bayes`, `adm1`, `admG`) and `SubgameValues`
(`bddB1`, `bddB0`, `contB1`, `contB0`). -/
theorem setup {ρ : ℝ} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (hSV : SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ))
    (hM : IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1) : Setup ρ σ p := by
  have hb := hM.bayes
  have hp : ∀ s, 0 ≤ s → p s ∈ Ico (0 : ℝ) 1 := fun s hs => ⟨hb.nonneg s hs, hb.lt_one s hs⟩
  have hh := revHaz_adm hb hM.adm1 hM.admG
  refine ⟨hh, boundedPath_GV hb.cont hp hM.admG hSV.contB1 hSV.bddB1,
    boundedPath_GV hb.cont hp hM.admG hSV.contB0 hSV.bddB0,
    fun s hs => mul_nonneg (hM.admG.nonneg s hs) (hSV.bddB1 _ (hp s hs)).1,
    fun s hs => ?_, fun s hs => mul_nonneg (hM.admG.nonneg s hs) (hSV.bddB0 _ (hp s hs)).1, ?_⟩
  · have hg : 0 ≤ σ.G (p s) := hM.admG.nonneg s hs
    have hpe : 0 ≤ p s * σ.E1 (p s) := mul_nonneg (hb.nonneg s hs) (hM.adm1.nonneg s hs)
    have := mul_le_of_le_one_right hg (hSV.bddB1 _ (hp s hs)).2
    simp only [revJ1, revHaz]
    linarith
  · obtain ⟨H, hH⟩ := hh.bdd
    exact ⟨H, (hh.nonneg 0 le_rfl).trans (hH 0 le_rfl), hH⟩

/-- **Uniform positive lower bounds** on the values: `v¹ ≥ m > 0`
(`opt1` with the constant effort `1`) and `v⁰ ≥ m' > 0` (`opt0` with the continuation `W ≡ m`
and the constant effort `m`), via `const_le_payoff`. Uses only the optimality fields, so it
holds in both cases of the dichotomy. Assumes P1.1. -/
theorem lower_bounds (hInt : PayoffIntegrableStatement) {ρ : ℝ} {σ : RevStrategy}
    {p v0 v1 : ℝ → ℝ} (hρ : 0 < ρ) (hSV : SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ))
    (hM : IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1) :
    ∃ m m' : ℝ, 0 < m ∧ 0 < m' ∧ ∀ t, 0 ≤ t → m ≤ v1 t ∧ m' ≤ v0 t := by
  have S := setup hSV hM
  obtain ⟨H, hH0, hH⟩ := S.H
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ (ρ + 1 + H) * m = 1 / 2 :=
    ⟨1 / (2 * (ρ + 1 + H)), by positivity, by field_simp⟩
  have hv1 : ∀ t, 0 ≤ t → m ≤ v1 t := by
    intro t ht
    refine le_trans ?_ (hM.opt1 t ht (fun _ => 1) (admissible_const zero_le_one))
    refine const_le_payoff hInt hρ (boundedPath_const 1) S.J1 S.hh
      (admissible_const zero_le_one) (fun s hs => ?_) ht
    have := S.J1_nonneg s hs
    simp only [obj]
    nlinarith [mul_le_mul_of_nonneg_right (hH s hs) hm.le]
  obtain ⟨m', hm', hm'K⟩ : ∃ m' : ℝ, 0 < m' ∧ (ρ + m + H) * m' = m ^ 2 / 2 :=
    ⟨m ^ 2 / (2 * (ρ + m + H)), by positivity, by field_simp⟩
  refine ⟨m, m', hm, hm', fun t ht => ⟨hv1 t ht, ?_⟩⟩
  refine le_trans ?_ (hM.opt0 t ht (fun _ => m) (fun _ => m) (admissible_const hm.le)
    (boundedPath_const m) (fun s hs => hv1 s hs))
  refine const_le_payoff hInt hρ (boundedPath_const m) S.J0 S.hh (admissible_const hm.le)
    (fun s hs => ?_) ht
  have := S.J0_nonneg s hs
  simp only [obj]
  nlinarith [mul_le_mul_of_nonneg_right (hH s hs) hm'.le]

/-- `V^{0,B}_A ≤ V^{1,B}_A` on `[0, 1)`, i.e. `E^{0,B}_A ≥ 0` (`D4ii.xA_bounds`, the admissibility
along the branch of Problem S1 `prob:ODE1pe`, which rests on the proved stable‑manifold
theorem). Used for `v⁰ < v¹`: the rival's revelation is worth less to a firm in state 0 than in
state 1. -/
theorem V0B_le_V1B {ρ x : ℝ} (hρ : 0 < ρ) (hx0 : 0 ≤ x) (hx1 : x < 1) : V0B ρ x ≤ V1B ρ x := by
  have := (D4ii.xA_bounds oneDimStableManifoldStatement hρ hx0 hx1).2.2.2.1
  simp only [MainTheorem.V0B, MainTheorem.V1B]
  linarith

/-! ## Case `G(0) < E⁰(0)`: an equilibrium path `IsEqPath` -/

/-- **Case `G(0) < E⁰(0)` of the dichotomy** (Section
`sec:optional`: `eq:revODE1`, `eq:revODE0`, the identities `a e¹ = v − v¹`, `a e⁰ = v¹ − v⁰`,
the constraints `v⁰, v¹ ∈ (0, v)`, `v⁰ < v¹`, the option to reveal and `eq:mix:indifference`;
Lemma `lem:instantORnever` for `p_t > 0`). Every field of `IsEqPath` / `MixedEqPath`:
* `belief` is `bayes`; `notIR` is the case hypothesis; `G_pw` is `G_pw`;
* `G_nonneg`, `G_rcont` are `admG.nonneg`, `admG.rcont`;
* `v1_deriv`, `foc1`: `v¹` is the withholding payoff (`supp_withhold`, whose trigger holds at
  `t = 0` by `G(0) < E⁰(0)` and at `t > 0` by `p_t > 0`), so `hjbEq_of_opt` (P3) with `opt1`;
  the FOC needs `v¹ ≤ 1`;
* `v0_deriv`, `foc0`: `val0`, `opt0` with `W = v¹` and P3; the FOC needs `v⁰ ≤ v¹`;
* `v1_cont`, `v0_cont`: P1.5 continuity of the payoffs;
* `option`: `opt1_reveal` at `s = t`; `indiff`: `supp_reveal`;
* `cons`: `m' ≤ v⁰` (`lower_bounds`), `v¹ ≤ 1 − ε` (P2.1 with `w ≡ 1 − ε`, using
  `J = G V^{1,B}_A ≤ G ≤ h`), `v⁰ ≤ v¹ − δ` (P2.1 for the state‑0 problem with `w = v¹ − δ`,
  using `V^{0,B}_A ≤ V^{1,B}_A` along the path, hypothesis `hVB`, and `e¹ = 1 − v¹ ≥ ε`).
Premises: P1.1, P1.3, P1.4, P1.5, P1.7 as hypotheses. -/
theorem isEqPath_of_lt (hInt : PayoffIntegrableStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) {ρ : ℝ} {σ : RevStrategy} {p v0 v1 : ℝ → ℝ}
    (hρ : 0 < ρ) (hSV : SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ))
    (hM : IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1)
    (hVB : ∀ t, 0 ≤ t → V0B ρ (p t) ≤ V1B ρ (p t)) (hG : σ.G 0 < σ.E0 0) :
    IsEqPath ρ p σ.E0 σ.E1 σ.G v0 v1 := by
  have hb := hM.bayes
  have S := setup hSV hM
  obtain ⟨H, hH0, hH⟩ := S.H
  have hU1 : BoundedPath (fun _ => (1 : ℝ)) := boundedPath_const 1
  -- `v¹` is the withholding payoff (D‑REV, `supp_withhold`)
  have hval1 : ∀ t, 0 ≤ t → v1 t =
      payoff 1 ρ (fun _ => 1) (revJ1 (V1B ρ) σ p) (revHaz σ p) (σ.E1 ∘ p) t := by
    intro t ht
    refine (hM.supp_withhold t ht ?_).symm
    rcases eq_or_lt_of_le ht with h0 | hpos
    · left; rw [← h0, hb.init]; exact hG
    · right; exact hb.pos_of_G_lt hG hpos
  obtain ⟨m, m', hm, hm', hlow⟩ := lower_bounds hInt hρ hSV hM
  -- upper bound `v¹ ≤ 1 − ε` (P2.1 with `w ≡ 1 − ε`)
  obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ (H + ρ + 1) * ε = ρ / 2 :=
    ⟨ρ / (2 * (H + ρ + 1)), by positivity, by field_simp⟩
  have hε1 : ε ≤ 1 / 2 := by nlinarith [mul_nonneg hH0 hε.le, mul_pos hρ hε]
  have hup : ∀ t, 0 ≤ t → v1 t ≤ 1 - ε := by
    intro t ht
    rw [hval1 t ht]
    refine payoff_le_const hInt one_pos hρ hU1 S.J1 S.hh (fun s hs e _ => ?_) _ hM.adm1 ht
    have a1 := S.J1_le s hs
    have a2 := hH s hs
    simp only [obj]
    nlinarith [sq_nonneg (e - ε), mul_le_mul_of_nonneg_left a2 hε.le,
      mul_le_mul_of_nonneg_left hε1 hε.le]
  -- continuity and boundedness of `v¹`
  have hv1c : ContinuousOn v1 (Ici 0) :=
    (hDeriv 1 ρ _ _ _ _ hρ hU1 S.J1 S.hh hM.adm1).1.congr fun t ht => hval1 t ht
  have hv1B : BoundedPath v1 :=
    { meas := hv1c.aestronglyMeasurable measurableSet_Ici
      bdd := ⟨1, fun s hs => abs_le.2 ⟨by linarith [(hlow s hs).1], by linarith [hup s hs]⟩⟩
      rcont := fun s hs => (hv1c s hs).mono (Ici_subset_Ici.2 hs) }
  -- HJB in state 1 (P3) and the FOC `e¹ = 1 − v¹`
  have hHJB1 := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ hU1 S.J1 S.hh hM.adm1 hval1
    hM.opt1
  have hfoc1 : ∀ t, 0 ≤ t → σ.E1 (p t) = 1 - v1 t := fun t ht =>
    foc_of_hjbEq (hHJB1 t ht).2 (by linarith [hup t ht])
  -- HJB in state 0 (P3, `opt0` with `W = v¹`)
  have hopt0 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
      payoff 1 ρ v1 (revJ0 (V0B ρ) σ p) (revHaz σ p) e t ≤ v0 t :=
    fun t ht e he => hM.opt0 t ht e v1 he hv1B fun _ _ => le_rfl
  have hHJB0 := hjbEq_of_opt hBell hLoc hDeriv hOne one_pos hρ hv1B S.J0 S.hh hM.adm0 hM.val0
    hopt0
  have hv0c : ContinuousOn v0 (Ici 0) :=
    (hDeriv 1 ρ _ _ _ _ hρ hv1B S.J0 S.hh hM.adm0).1.congr fun t ht => hM.val0 t ht
  -- `v⁰ ≤ v¹ − δ` (P2.1 for the state‑0 problem with `w = v¹ − δ`)
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ (ρ + H + 1) * δ = ε ^ 2 / 2 :=
    ⟨ε ^ 2 / (2 * (ρ + H + 1)), by positivity, by field_simp⟩
  have hδ1 : δ ≤ 1 := by nlinarith [mul_nonneg hH0 hδ.le, mul_pos hρ hδ]
  have hv0v1 : ∀ t, 0 ≤ t → v0 t ≤ v1 t - δ := by
    intro t ht
    rw [hM.val0 t ht]
    refine verification hInt 1 ρ v1 (revJ0 (V0B ρ) σ p) (revHaz σ p) (fun s => v1 s - δ)
      (fun s => exitRate ρ (revHaz σ p) (σ.E1 ∘ p) s * v1 s -
        flow 1 (fun _ => 1) (revJ1 (V1B ρ) σ p) (σ.E1 ∘ p) s)
      one_pos hρ hv1B S.J0 S.hh (hv1c.sub continuousOn_const)
      ⟨1 + δ, fun s hs => abs_le.2 ⟨by linarith [(hlow s hs).1], by linarith [hup s hs]⟩⟩
      (fun s hs => (hHJB1 s hs).1.sub_const δ) (fun s hs e _ => ?_) _ hM.adm0 t ht
    have hf := hfoc1 s hs
    have hE : ε ≤ σ.E1 (p s) := by linarith [hup s hs]
    have hJ : revJ0 (V0B ρ) σ p s ≤ revJ1 (V1B ρ) σ p s :=
      mul_le_mul_of_nonneg_left (hVB s hs) (hM.admG.nonneg s hs)
    have a2 := hH s hs
    have hv : v1 s = 1 - σ.E1 (p s) := by linarith
    simp only [obj, exitRate, flow, Function.comp]
    rw [hv]
    nlinarith [sq_nonneg (e - δ), mul_le_mul hE hE hε.le (hε.le.trans hE),
      mul_le_mul_of_nonneg_left a2 hδ.le, mul_le_mul_of_nonneg_left hδ1 hδ.le]
  have hfoc0 : ∀ t, 0 ≤ t → σ.E0 (p t) = v1 t - v0 t := fun t ht =>
    foc_of_hjbEq (hHJB0 t ht).2 (by linarith [hv0v1 t ht])
  refine
    { path :=
        { belief := hb
          v1_deriv := fun t ht => (hHJB1 t ht).1.congr_deriv ?_
          foc1 := fun t ht => by rw [one_mul]; exact hfoc1 t ht
          v0_deriv := fun t ht => (hHJB0 t ht).1.congr_deriv ?_
          foc0 := fun t ht => by rw [one_mul]; exact hfoc0 t ht
          v1_cont := hv1c
          G_nonneg := fun t ht => hM.admG.nonneg t ht
          G_rcont := fun t ht => hM.admG.rcont t ht
          option := fun t ht => by
            have := hM.opt1_reveal t ht (fun _ => 0) t (admissible_const le_rfl) le_rfl
            rwa [payoffUpTo_self] at this
          indiff := fun t ht hg => (hM.supp_reveal t ht hg).symm }
      v0_cont := hv0c
      cons := fun t ht => ⟨hm'.trans_le (hlow t ht).2, by linarith [hv0v1 t ht],
        by linarith [hup t ht]⟩
      notIR := hG
      G_pw := hM.G_pw }
  · simp only [exitRate, flow, revHaz, revJ1, Function.comp]
    linear_combination σ.E1 (p t) * hfoc1 t ht
  · simp only [exitRate, flow, revHaz, revJ0, Function.comp]
    linear_combination σ.E0 (p t) * hfoc0 t ht

/-! ## Case `G(0) = E⁰(0)`: instant revelation `IsIREq` -/

/-- **Case `G(0) = E⁰(0)` of the dichotomy** (Lemma
`lem:instantORnever` and Proposition `prop:IR`). By D‑LIP the belief stays at `0`
(`eq_zero_of_lipAtZero`), so every hazard is constant: `E⁰(p_t) = G(p_t) = g := E⁰(0)`, the
exogenous hazard is `g`, the flow values are `g V^{k,B}_A(0)`. Then:
* `g > 0`: otherwise the state‑0 firm's equilibrium payoff is `0` (zero effort, no revelation),
  against `v⁰ ≥ m' > 0` (`lower_bounds`);
* `v¹ ≡ V^{1,A}_A(0)` (`supp_reveal`, `G(p_t) = g > 0`);
* `hjb0`: `v⁰(0)` is the payoff of constant paths (`payoff_const`, from P2.3), so the HJB
  objective at `e = g` vanishes; `opt0` with `W ≡ V^{1,A}_A(0)` and constant efforts `e ≥ 0`
  gives the inequality;
* `noDev`: a solution `w` of the withholding HJB equation with maximizer `e` is the payoff of the
  constant effort `e` (`payoff_const`), which `opt1` bounds by `v¹(0) = V^{1,A}_A(0)`.
Premise: P1.1 only. -/
theorem isIREq_of_eq (hInt : PayoffIntegrableStatement) {ρ : ℝ} {σ : RevStrategy}
    {p v0 v1 : ℝ → ℝ} (hρ : 0 < ρ) (hSV : SubgameValues 1 (V1A ρ) (V1B ρ) (V0B ρ))
    (hM : IsRevMPBE 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) σ p v0 v1) (hG : σ.G 0 = σ.E0 0) :
    (∀ t, 0 ≤ t → p t = 0) ∧ IsIREq ρ (σ.E0 0) (v0 0) := by
  have hb := hM.bayes
  have S := setup hSV hM
  have hp0 : ∀ t, 0 ≤ t → p t = 0 :=
    eq_zero_of_lipAtZero hb (fun t ht => hM.adm1.nonneg t ht) hG hM.lipAtZero
  refine ⟨hp0, ?_⟩
  have hg0 : 0 ≤ σ.E0 0 := by
    have := hM.adm0.nonneg 0 le_rfl
    simpa [Function.comp, hb.init] using this
  -- the paths are constant on `[0, ∞)`
  have hE0 : EqOn (σ.E0 ∘ p) (fun _ => σ.E0 0) (Ici 0) := fun s hs => by
    simp [Function.comp, hp0 s hs]
  have hhz : EqOn (revHaz σ p) (fun _ => σ.E0 0) (Ici 0) := fun s hs => by
    simp [revHaz, hp0 s hs, hG]
  have hJ0z : EqOn (revJ0 (V0B ρ) σ p) (fun _ => σ.E0 0 * V0B ρ 0) (Ici 0) := fun s hs => by
    simp [revJ0, hp0 s hs, hG]
  have hJ1z : EqOn (revJ1 (V1B ρ) σ p) (fun _ => σ.E0 0 * V1B ρ 0) (Ici 0) := fun s hs => by
    simp [revJ1, hp0 s hs, hG]
  obtain ⟨m, m', hm, hm', hlow⟩ := lower_bounds hInt hρ hSV hM
  -- `g = E⁰(0) > 0`
  have hgpos : 0 < σ.E0 0 := by
    rcases eq_or_lt_of_le hg0 with h0 | h0
    · exfalso
      have hv00 : v0 0 = 0 := by
        rw [hM.val0 0 le_rfl]
        unfold payoff
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hs0 : 0 ≤ s := le_of_lt hs
        simp [flow, revJ0, Function.comp, hp0 s hs0, hG, ← h0]
      linarith [(hlow 0 le_rfl).2]
    · exact h0
  have hv1 : ∀ t, 0 ≤ t → v1 t = V1A ρ 0 := fun t ht => by
    have := hM.supp_reveal t ht (by rw [hp0 t ht, hG]; exact hgpos)
    rw [← this, hp0 t ht]
  -- payoffs of constant paths
  have hpay : ∀ (U J e : ℝ → ℝ) (u j c : ℝ), 0 ≤ c → EqOn U (fun _ => u) (Ici 0) →
      EqOn J (fun _ => j) (Ici 0) → EqOn e (fun _ => c) (Ici 0) →
      payoff 1 ρ U J (revHaz σ p) e 0 = (u * c - 1 / 2 * c ^ 2 + j) / (ρ + c + σ.E0 0) := by
    intro U J e u j c hc hU hJ he
    rw [payoff_congr hU hJ hhz he le_rfl, payoff_const hInt hρ hg0 hc le_rfl]
  have hconst : ∀ c : ℝ, EqOn (fun _ => c) (fun _ => c) (Ici (0 : ℝ)) := fun _ _ _ => rfl
  have hK : 0 < ρ + σ.E0 0 + σ.E0 0 := by linarith
  have hv00 : (ρ + σ.E0 0 + σ.E0 0) * v0 0 =
      V1A ρ 0 * σ.E0 0 - 1 / 2 * σ.E0 0 ^ 2 + σ.E0 0 * V0B ρ 0 := by
    rw [hM.val0 0 le_rfl, hpay v1 _ _ (V1A ρ 0) _ _ hg0 (fun s hs => hv1 s hs) hJ0z hE0]
    field_simp
  have hopt0 : ∀ c, 0 ≤ c →
      V1A ρ 0 * c - 1 / 2 * c ^ 2 + σ.E0 0 * V0B ρ 0 ≤ (ρ + c + σ.E0 0) * v0 0 := by
    intro c hc
    have := hM.opt0 0 le_rfl (fun _ => c) (fun _ => V1A ρ 0) (admissible_const hc)
      (boundedPath_const _) (fun s hs => (hv1 s hs).ge)
    rw [hpay _ _ _ (V1A ρ 0) _ c hc (hconst _) hJ0z (hconst c),
      div_le_iff₀ (by linarith)] at this
    linarith
  refine IsInstantRevEq.mk ⟨hg0, ?_, fun e he => ?_⟩ fun w e hH => ?_
  · simp only [hjbObj]
    linarith
  · have := hopt0 e he
    simp only [hjbObj]
    linarith
  · obtain ⟨he, heq, -⟩ := hH
    simp only [hjbObj] at heq
    have hKe : 0 < ρ + e + σ.E0 0 := by linarith
    have hw : w = (1 * e - 1 / 2 * e ^ 2 + σ.E0 0 * V1B ρ 0) / (ρ + e + σ.E0 0) := by
      rw [eq_div_iff hKe.ne']
      linarith
    have := hM.opt1 0 le_rfl (fun _ => e) (admissible_const he)
    rw [hpay _ _ _ 1 _ e he (hconst _) hJ1z (hconst e), hv1 0 le_rfl] at this
    rw [hw]
    exact this

end RevNec

open RevNec

/-! ## P8.1 -/

/-- **P8.1 Necessity: pre‑revelation MPBE ⇒ `IsEqPath` or instant revelation**
(`RevNecessityStatement`; the paper's Lemma `lem:instantORnever`, the HJB
derivation of Section `sec:optional` — `eq:revODE1`, `eq:revODE0`, `eq:revODEp`,
`eq:mix:indifference` — and the stationary equations of Proposition `prop:IR`). At `a = v = 1`,
`r = ρ > 0` with the subgame values of `MainTheorem`, an MPBE `IsRevMPBE` either satisfies
`IsEqPath` (case `G(0) < E⁰(0)`, `isEqPath_of_lt`) or has `p ≡ 0`, `G(0) = E⁰(0)` and
`IsIREq ρ (E⁰(0)) (v⁰(0))` (`isIREq_of_eq`). Always `G(0) ≤ E⁰(0)` (`MarkovBeliefPath.G_le`).

Premises (hypotheses; proved in `ModelPayoff.lean`, P1): `PayoffIntegrableStatement`
(P1.1), `PayoffBellmanStatement` (P1.3), `PayoffLocalStatement` (P1.4), `PayoffDerivStatement`
(P1.5), `OneShotAdmissibleStatement` (P1.7). The ordering `V^{0,B}_A ≤ V^{1,B}_A` is discharged
by `V0B_le_V1B` (`D4ii.xA_bounds`, `oneDimStableManifoldStatement`). -/
theorem revNecessity (hInt : PayoffIntegrableStatement) (hBell : PayoffBellmanStatement)
    (hLoc : PayoffLocalStatement) (hDeriv : PayoffDerivStatement)
    (hOne : OneShotAdmissibleStatement) : RevNecessityStatement := by
  intro ρ σ p v0 v1 hρ hSV hM
  have hle : σ.G 0 ≤ σ.E0 0 := by
    have := hM.bayes.G_le (t := 0) le_rfl
    rw [hM.bayes.init] at this
    linarith
  rcases lt_or_eq_of_le hle with hG | hG
  · exact Or.inl (isEqPath_of_lt hInt hBell hLoc hDeriv hOne hρ hSV hM
      (fun t ht => V0B_le_V1B hρ (hM.bayes.nonneg t ht) (hM.bayes.lt_one t ht)) hG)
  · obtain ⟨h1, h2⟩ := isIREq_of_eq hInt hρ hSV hM hG
    exact Or.inr ⟨h1, hG, h2⟩

end

end RevealingRR.Model
