import RevealingRR.ModelInterface

/-!
# P2: the verification theorem (HJB solution ⇒ value bound; attainment)

This file proves the three P2 statements of
`ModelInterface.lean`:

* `verification : PayoffIntegrableStatement → VerificationStatement` (**P2.1**): a bounded
  continuous `w` with right derivatives `wd` satisfying the HJB inequality `HJBIneq` at every date
  dominates the payoff (D‑PAY) of every admissible effort path (D‑DEV);
* `verificationUpTo : PayoffIntegrableStatement → VerificationUpToStatement` (**P2.2**): the same
  with a terminal date `T` and a terminal value `Vterm ≤ w T` (a deviation that reveals at `T`);
* `verificationEq : PayoffIntegrableStatement → VerificationEqStatement` (**P2.3**): if the HJB
  objective at `e* t` equals `−wd t` along an admissible path `e*`, then `w = payoff e*`.

This is the sufficiency half of the paper's derivation of the HJB equations from the
`Δt`‑recursions: Appendix A (`apdx:prelim:effort`, equation (24) `eq:max` ⇒ equation (25)
`eq:bench:maxe`) and Appendix C (`apdx:value`, the HJB before `eq:priv:foc`, and the linear
equations (28) `eq:ODEs-eq1`, (29) `eq:ODEs-eq2` for the values of a fixed strategy).

**Assumed (P1, `ModelPayoff.lean`, not imported):** only `PayoffIntegrableStatement` (P1.1),
taken as the hypothesis `hInt` of the three theorems and of the lemmas that need it. It is used
for (i) the interval integrability of the payoff integrand on `[t, s]`, (ii) its strong
measurability at `𝓝[>] s` (one‑sided FTC), and (iii) the limit
`∫_t^T … → payoff t` as `T → ∞` (`intervalIntegral_tendsto_integral_Ioi`).
`PayoffBellmanStatement` is not needed (the limit (iii) replaces it).

## Proof

With `K = exitRate r h e = r + e + h` and the integrand `g u = disc K t u · flow u`, the
*verification process* `φ(s) = disc K t s · w s + ∫_t^s g` (`vproc`) is continuous on `[t, T]`,
`φ(t) = w t`, `φ(T) = payoffUpTo t T (w T)`, and its right derivative at `s ≥ t` is
`disc K t s · (wd s + obj(e s))` (`vproc_hasDerivWithinAt`), where
`obj(e s) = flow s − K s · w s`. The HJB inequality at `e = e s ≥ 0` makes it `≤ 0`, so
`φ(T) ≤ φ(t)` (`Common.le_of_rderiv_le`): this is P2.2 for `Vterm = w T`
(`payoffUpTo_le_of_HJBIneq`), and P2.2 follows because `disc > 0`. With equality in the HJB
along `e`, `φ` is constant (`payoffUpTo_eq_of_obj_eq`). Finally `disc K t T ≤ e^{−r(T−t)}` and `w`
bounded give `disc K t T · w T → 0` (`tendsto_disc_mul`), so `φ(T) → payoff t` as `T → ∞`:
P2.1 and P2.3 follow by passing to the limit.

Premises used, field by field:
* `AdmissiblePath e`, `AdmissiblePath h`: `meas`, `nonneg`, `bdd`, `rcont` (all four; `nonneg`
  gives `K ≥ r` and `e s ≥ 0` for the HJB inequality);
* `BoundedPath U`, `BoundedPath J`: `rcont` only (right‑continuity of `flow`), besides being passed
  to `hInt`;
* `w`: `ContinuousOn w (Ici 0)`, right derivatives `wd`; the bound on `|w|` only in P2.1, P2.3;
* `0 < r`: for `hInt` and for `disc K t T → 0`; `0 < a` is not used.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

noncomputable section

/-! The auxiliary lemmas live in the namespace `Model.Verif`, so that a later file importing both
this module and `ModelPayoff` (P1, which proves similar `disc` facts) meets no name clash. -/

namespace Verif

/-! ## Paths on `[0, ∞)`: interval integrability and measurability at a point -/

/-- A path that is a.e.‑strongly measurable and bounded on `[0, ∞)` is interval integrable between
any two non‑negative dates. -/
theorem intervalIntegrable_of_Ici {f : ℝ → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ici 0))) {M : ℝ}
    (hM : ∀ s, 0 ≤ s → |f s| ≤ M) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable f volume a b := by
  have hsub : uIoc a b ⊆ Ici 0 := fun x hx => by
    rcases mem_uIoc.1 hx with hx | hx
    · exact mem_Ici.2 (ha.trans hx.1.le)
    · exact mem_Ici.2 (hb.trans hx.1.le)
  rw [intervalIntegrable_iff]
  refine Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp)) (hf.mono_set hsub) ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun x hx => ?_)
  rw [Real.norm_eq_abs]
  exact hM x (hsub hx)

/-- `StronglyMeasurableAtFilter` at `𝓝[>] b`, `b ≥ 0`, from a.e.‑strong measurability on
`[0, ∞)` (probe `ProbeFTC.probe_smaf`). -/
theorem smaf_of_Ici {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ici 0))) {b : ℝ}
    (hb : 0 ≤ b) : StronglyMeasurableAtFilter f (𝓝[Ioi b] b) :=
  ⟨Ici 0, mem_of_superset self_mem_nhdsWithin fun _x hx => le_trans hb (le_of_lt hx), hf⟩

/-! ## The exit rate `K = r + e + h` and the flow payoff -/

/-- The exit rate of admissible `e`, `h` is a.e.‑strongly measurable on `[0, ∞)`
(fields `AdmissiblePath.meas`). -/
theorem exitRate_meas {r : ℝ} {h e : ℝ → ℝ} (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    AEStronglyMeasurable (exitRate r h e) (volume.restrict (Ici 0)) :=
  (aestronglyMeasurable_const.add he.meas).add hh.meas

/-- The exit rate is bounded on `[0, ∞)` (fields `nonneg`, `bdd`). -/
theorem exitRate_bdd {r : ℝ} {h e : ℝ → ℝ} (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    ∃ M, ∀ s, 0 ≤ s → |exitRate r h e s| ≤ M := by
  obtain ⟨Me, hMe⟩ := he.bdd
  obtain ⟨Mh, hMh⟩ := hh.bdd
  refine ⟨|r| + Me + Mh, fun s hs => abs_le.2 ⟨?_, ?_⟩⟩ <;>
  · have h1 := he.nonneg s hs; have h2 := hh.nonneg s hs
    have h3 := hMe s hs; have h4 := hMh s hs
    have h5 := neg_abs_le r; have h6 := le_abs_self r
    simp only [exitRate]
    linarith

/-- The exit rate is at least `r` on `[0, ∞)` (field `nonneg`). -/
theorem le_exitRate {r : ℝ} {h e : ℝ → ℝ} (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {s : ℝ} (hs : 0 ≤ s) : r ≤ exitRate r h e s := by
  have h1 := he.nonneg s hs
  have h2 := hh.nonneg s hs
  simp only [exitRate]
  linarith

/-- The exit rate is right‑continuous on `[0, ∞)` (field `rcont`). -/
theorem exitRate_rcont {r : ℝ} {h e : ℝ → ℝ} (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {s : ℝ} (hs : 0 ≤ s) : ContinuousWithinAt (exitRate r h e) (Ici s) s :=
  (continuousWithinAt_const.add (he.rcont s hs)).add (hh.rcont s hs)

/-- The flow payoff `U e − a e²/2 + J` is right‑continuous on `[0, ∞)` (fields
`BoundedPath.rcont`, `AdmissiblePath.rcont`). -/
theorem flow_rcont {a : ℝ} {U J e : ℝ → ℝ} (hU : BoundedPath U) (hJ : BoundedPath J)
    (he : AdmissiblePath e) {s : ℝ} (hs : 0 ≤ s) : ContinuousWithinAt (flow a U J e) (Ici s) s :=
  (((hU.rcont s hs).mul (he.rcont s hs)).sub
    (continuousWithinAt_const.mul ((he.rcont s hs).pow 2))).add (hJ.rcont s hs)

/-- The HJB objective at the path's own effort is the flow minus the exit rate times the value:
`obj(e s) = flow s − K s · w s`. -/
theorem obj_eq_flow_sub (a r : ℝ) (U J h e w : ℝ → ℝ) (s : ℝ) :
    obj a r (U s) (J s) (h s) (w s) (e s) = flow a U J e s - exitRate r h e s * w s :=
  rfl

/-! ## The discount factor `disc K t s = exp(−∫_t^s K)` -/

/-- `disc K t t = 1`. -/
theorem disc_self (K : ℝ → ℝ) (t : ℝ) : disc K t t = 1 := by
  simp [disc]

/-- `disc K t s > 0`. -/
theorem disc_pos (K : ℝ → ℝ) (t s : ℝ) : 0 < disc K t s := Real.exp_pos _

/-- Right derivative of the discount factor in its upper date: `∂ₛ disc K t s = −K s · disc K t s`
at a point `s ≥ 0` of right‑continuity of `K` (one‑sided FTC, probe `ProbeFTC`). -/
theorem disc_hasDerivWithinAt {K : ℝ → ℝ} (hKm : AEStronglyMeasurable K (volume.restrict (Ici 0)))
    {M : ℝ} (hKb : ∀ s, 0 ≤ s → |K s| ≤ M) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hKc : ContinuousWithinAt K (Ici s) s) :
    HasDerivWithinAt (disc K t) (disc K t s * -K s) (Ici s) s := by
  have h1 : HasDerivWithinAt (fun u => ∫ x in t..u, K x) (K s) (Ici s) s :=
    intervalIntegral.integral_hasDerivWithinAt_right (intervalIntegrable_of_Ici hKm hKb ht hs)
      (smaf_of_Ici hKm hs) (hKc.mono Ioi_subset_Ici_self)
  exact h1.neg.exp

/-- The discount factor is continuous in its upper date on `[t, T]`, `0 ≤ t ≤ T`. -/
theorem disc_continuousOn {K : ℝ → ℝ} (hKm : AEStronglyMeasurable K (volume.restrict (Ici 0)))
    {M : ℝ} (hKb : ∀ s, 0 ≤ s → |K s| ≤ M) {t T : ℝ} (ht : 0 ≤ t) (htT : t ≤ T) :
    ContinuousOn (disc K t) (Icc t T) := by
  have h := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_Ici hKm hKb ht (ht.trans htT)) left_mem_uIcc
  rw [uIcc_of_le htT] at h
  exact Real.continuous_exp.comp_continuousOn h.neg

/-- `disc K t s ≤ exp(−r (s − t))` when `K ≥ r` on `[t, s]` (probe `ProbeIntegrable`). -/
theorem disc_le_exp {K : ℝ → ℝ} {r t s : ℝ} (hts : t ≤ s)
    (hint : IntervalIntegrable K volume t s) (hr : ∀ u ∈ Icc t s, r ≤ K u) :
    disc K t s ≤ Real.exp (-(r * (s - t))) := by
  have h := intervalIntegral.integral_mono_on hts intervalIntegrable_const hint hr
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact Real.exp_le_exp.2 (neg_le_neg h)

/-- **Discounted bounded values vanish at infinity:** for admissible `e`, `h`, `r > 0` and `w`
bounded on `[0, ∞)`, `disc K t T · w T → 0` as `T → ∞`. -/
theorem tendsto_disc_mul {r : ℝ} {h e w : ℝ → ℝ} (hr : 0 < r) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hwb : ∃ M, ∀ t, 0 ≤ t → |w t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun T => disc (exitRate r h e) t T * w T) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hwb
  obtain ⟨MK, hMK⟩ := exitRate_bdd (r := r) hh he
  have h1 : Tendsto (fun T : ℝ => r * (T - t)) atTop atTop := by
    refine Tendsto.const_mul_atTop hr ?_
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-t) tendsto_id
  have h2 : Tendsto (fun T : ℝ => Real.exp (-(r * (T - t))) * M) atTop (𝓝 (0 * M)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).mul_const M
  rw [zero_mul] at h2
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop t] with T hT
  have hT0 : 0 ≤ T := ht.trans hT
  have hd := disc_le_exp hT (intervalIntegrable_of_Ici (exitRate_meas hh he) hMK ht hT0)
    (fun u hu => le_exitRate hh he (ht.trans hu.1))
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (disc_pos _ _ _)]
  exact mul_le_mul hd (hM T hT0) (abs_nonneg _) (Real.exp_pos _).le

/-! ## The verification process `φ(s) = disc t s · w s + ∫_t^s disc t u · flow u du` -/

/-- The verification process of P2: the value `w s` discounted to `t`
plus the payoff accrued on `[t, s]` by the path `e`. -/
def vproc (a r : ℝ) (U J h e w : ℝ → ℝ) (t s : ℝ) : ℝ :=
  disc (exitRate r h e) t s * w s + ∫ u in t..s, disc (exitRate r h e) t u * flow a U J e u

/-- `φ(t) = w t`. -/
theorem vproc_self (a r : ℝ) (U J h e w : ℝ → ℝ) (t : ℝ) : vproc a r U J h e w t t = w t := by
  simp [vproc, disc_self]

/-- `φ(T) = payoffUpTo t T (w T)`. -/
theorem vproc_eq_payoffUpTo (a r : ℝ) (U J h e w : ℝ → ℝ) (t T : ℝ) :
    vproc a r U J h e w t T = payoffUpTo a r U J h e t T (w T) := by
  simp only [vproc, payoffUpTo]
  ring

/-- Interval integrability of the payoff integrand on `[t, s]`, from P1.1. -/
theorem integrand_intervalIntegrable (hInt : PayoffIntegrableStatement) {a r : ℝ}
    {U J h e : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    IntervalIntegrable (fun u => disc (exitRate r h e) t u * flow a U J e u) volume t s :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hts).2
    ((hInt a r U J h e hr hU hJ hh he t ht).mono_set Ioc_subset_Ioi_self)

/-- **Right derivative of the verification process** at `s ≥ t ≥ 0`:
`disc K t s · (wd s + obj(e s))`, where `obj(e s) = flow s − K s · w s`. Uses P1.1 (`hInt`) for the
integrand's integrability and measurability, and right‑continuity of `K` and `flow`. -/
theorem vproc_hasDerivWithinAt (hInt : PayoffIntegrableStatement) {a r : ℝ}
    {U J h e w wd : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e)
    (hwd : ∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t) {t s : ℝ} (ht : 0 ≤ t)
    (hts : t ≤ s) :
    HasDerivWithinAt (vproc a r U J h e w t)
      (disc (exitRate r h e) t s * (wd s + obj a r (U s) (J s) (h s) (w s) (e s))) (Ici s) s := by
  have hs : 0 ≤ s := ht.trans hts
  obtain ⟨MK, hMK⟩ := exitRate_bdd (r := r) hh he
  have hD : HasDerivWithinAt (disc (exitRate r h e) t)
      (disc (exitRate r h e) t s * -exitRate r h e s) (Ici s) s :=
    disc_hasDerivWithinAt (exitRate_meas hh he) hMK ht hs (exitRate_rcont hh he hs)
  have hI := hInt a r U J h e hr hU hJ hh he t ht
  have hgmeas : StronglyMeasurableAtFilter
      (fun u => disc (exitRate r h e) t u * flow a U J e u) (𝓝[Ioi s] s) :=
    AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
      (hI.mono_set (Ioi_subset_Ioi hts)).aestronglyMeasurable self_mem_nhdsWithin
  have hgc : ContinuousWithinAt (fun u => disc (exitRate r h e) t u * flow a U J e u) (Ioi s) s :=
    (hD.continuousWithinAt.mul (flow_rcont hU hJ he hs)).mono Ioi_subset_Ici_self
  have hF : HasDerivWithinAt (fun y => ∫ u in t..y, disc (exitRate r h e) t u * flow a U J e u)
      (disc (exitRate r h e) t s * flow a U J e s) (Ici s) s :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (integrand_intervalIntegrable hInt hr hU hJ hh he ht hts) hgmeas hgc
  have hsum := (hD.mul (hwd s hs)).add hF
  refine hsum.congr_deriv ?_
  rw [obj_eq_flow_sub]
  ring

/-- The verification process is continuous on `[t, T]`, `0 ≤ t ≤ T`. -/
theorem vproc_continuousOn (hInt : PayoffIntegrableStatement) {a r : ℝ} {U J h e w : ℝ → ℝ}
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hw : ContinuousOn w (Ici 0)) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) : ContinuousOn (vproc a r U J h e w t) (Icc t T) := by
  obtain ⟨MK, hMK⟩ := exitRate_bdd (r := r) hh he
  have hP := intervalIntegral.continuousOn_primitive_interval'
    (integrand_intervalIntegrable (a := a) hInt hr hU hJ hh he ht htT) left_mem_uIcc
  rw [uIcc_of_le htT] at hP
  exact ((disc_continuousOn (exitRate_meas hh he) hMK ht htT).mul
    (hw.mono fun x hx => mem_Ici.2 (ht.trans hx.1))).add hP

/-- `payoffUpTo t T (w T) → payoff t` as `T → ∞` for bounded `w` (P1.1 and `tendsto_disc_mul`). -/
theorem tendsto_payoffUpTo (hInt : PayoffIntegrableStatement) {a r : ℝ} {U J h e w : ℝ → ℝ}
    (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) (hwb : ∃ M, ∀ t, 0 ≤ t → |w t| ≤ M) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun T => payoffUpTo a r U J h e t T (w T)) atTop (𝓝 (payoff a r U J h e t)) := by
  have h1 : Tendsto (fun T => ∫ s in t..T, disc (exitRate r h e) t s * flow a U J e s) atTop
      (𝓝 (payoff a r U J h e t)) :=
    intervalIntegral_tendsto_integral_Ioi t (hInt a r U J h e hr hU hJ hh he t ht) tendsto_id
  simpa [payoffUpTo] using h1.add (tendsto_disc_mul hr hh he hwb ht)

end Verif

open Verif

/-! ## Finite horizon -/

/-- **Finite‑horizon verification** (first step): under the HJB inequality,
`payoffUpTo t T (w T) ≤ w t` for every admissible `e` and `0 ≤ t ≤ T`. The process `φ` has right
derivative `disc · (wd + obj(e s)) ≤ 0` (`HJBIneq` at the effort `e s ≥ 0`, field
`AdmissiblePath.nonneg`), so `φ(T) ≤ φ(t)` (`Common.le_of_rderiv_le`). -/
theorem payoffUpTo_le_of_HJBIneq (hInt : PayoffIntegrableStatement) {a r : ℝ}
    {U J h e w wd : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) (hw : ContinuousOn w (Ici 0))
    (hwd : ∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t)
    (hHJB : ∀ t, 0 ≤ t → HJBIneq a r (U t) (J t) (h t) (w t) (wd t)) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) : payoffUpTo a r U J h e t T (w T) ≤ w t := by
  have key := RevealingRR.le_of_rderiv_le (c := 0) htT
    (vproc_continuousOn hInt hr hU hJ hh he hw ht htT)
    (fun s hs => vproc_hasDerivWithinAt hInt hr hU hJ hh he hwd ht hs.1) (fun s hs => by
      have hs0 : 0 ≤ s := ht.trans hs.1
      have h1 := hHJB s hs0 (e s) (he.nonneg s hs0)
      exact mul_nonpos_of_nonneg_of_nonpos (disc_pos _ _ _).le (by linarith))
  rw [vproc_self, vproc_eq_payoffUpTo] at key
  linarith

/-- **Finite‑horizon attainment:** if `−wd s = obj(e s)` at every date, then
`payoffUpTo t T (w T) = w t` for `0 ≤ t ≤ T` (the process `φ` has right derivative `0`). -/
theorem payoffUpTo_eq_of_obj_eq (hInt : PayoffIntegrableStatement) {a r : ℝ}
    {U J h e w wd : ℝ → ℝ} (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) (hw : ContinuousOn w (Ici 0))
    (hwd : ∀ t, 0 ≤ t → HasDerivWithinAt w (wd t) (Ici t) t)
    (hEq : ∀ t, 0 ≤ t → -wd t = obj a r (U t) (J t) (h t) (w t) (e t)) {t T : ℝ} (ht : 0 ≤ t)
    (htT : t ≤ T) : payoffUpTo a r U J h e t T (w T) = w t := by
  have hzero : ∀ s ∈ Ico t T,
      disc (exitRate r h e) t s * (wd s + obj a r (U s) (J s) (h s) (w s) (e s)) = 0 := by
    intro s hs
    have h1 := hEq s (ht.trans hs.1)
    rw [show wd s + obj a r (U s) (J s) (h s) (w s) (e s) = 0 by linarith, mul_zero]
  have hc := vproc_continuousOn (a := a) hInt hr hU hJ hh he hw ht htT
  have hd : ∀ s ∈ Ico t T, HasDerivWithinAt (vproc a r U J h e w t)
      (disc (exitRate r h e) t s * (wd s + obj a r (U s) (J s) (h s) (w s) (e s))) (Ici s) s :=
    fun s hs => vproc_hasDerivWithinAt hInt hr hU hJ hh he hwd ht hs.1
  have k1 := RevealingRR.le_of_rderiv_le (c := 0) htT hc hd (fun s hs => (hzero s hs).le)
  have k2 := RevealingRR.ge_of_rderiv_ge (c := 0) htT hc hd (fun s hs => (hzero s hs).ge)
  rw [vproc_self, vproc_eq_payoffUpTo] at k1 k2
  linarith

/-! ## Infinite horizon: the three P2 statements -/

/-- **P2.1 Verification (sufficiency)** (the "≤" half of Appendix C, `apdx:value`: a solution
of the HJB inequality bounds the value of every deviation, D‑DEV).
Assumes P1.1 (`PayoffIntegrableStatement`). Proof: `payoffUpTo t T (w T) ≤ w t` for every `T ≥ t`
(`payoffUpTo_le_of_HJBIneq`) and `payoffUpTo t T (w T) → payoff t` (`tendsto_payoffUpTo`). -/
theorem verification (hInt : PayoffIntegrableStatement) : VerificationStatement := by
  intro a r U J h w wd _ha hr hU hJ hh hw hwb hwd hHJB e he t ht
  refine le_of_tendsto (tendsto_payoffUpTo hInt hr hU hJ hh he hwb ht) ?_
  filter_upwards [eventually_ge_atTop t] with T hT
  exact payoffUpTo_le_of_HJBIneq hInt hr hU hJ hh he hw hwd hHJB ht hT

/-- **P2.2 Verification with a terminal date**: a path used until `T` and then
the terminal value `Vterm ≤ w T` (a deviation that reveals at `T`, D‑REV) earns at most `w t`.
Assumes P1.1. Proof: `payoffUpTo_le_of_HJBIneq` and monotonicity in `Vterm` (`disc > 0`). -/
theorem verificationUpTo (hInt : PayoffIntegrableStatement) : VerificationUpToStatement := by
  intro a r U J h w wd _ha hr hU hJ hh hw hwd hHJB e he t T Vterm ht htT hV
  have h1 := payoffUpTo_le_of_HJBIneq hInt hr hU hJ hh he hw hwd hHJB ht htT
  have h2 := mul_le_mul_of_nonneg_left hV (disc_pos (exitRate r h e) t T).le
  simp only [payoffUpTo] at h1 ⊢
  linarith

/-- **P2.3 Attainment** (the "=" half of Appendix C, `apdx:value`, and the linear equations (28)
`eq:ODEs-eq1`, (29) `eq:ODEs-eq2` for the value of a fixed strategy): a bounded
continuous `w` whose right derivative satisfies `−wd = obj(e*)` along an admissible `e*` is the
payoff of `e*`. No HJB inequality is needed. Assumes P1.1. Proof: `payoffUpTo t T (w T) = w t`
(`payoffUpTo_eq_of_obj_eq`) and `payoffUpTo t T (w T) → payoff t`. -/
theorem verificationEq (hInt : PayoffIntegrableStatement) : VerificationEqStatement := by
  intro a r U J h w wd e _ha hr hU hJ hh he hw hwb hwd hEq t ht
  have hconst : Tendsto (fun T => payoffUpTo a r U J h e t T (w T)) atTop (𝓝 (w t)) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop t] with T hT
      exact (payoffUpTo_eq_of_obj_eq hInt hr hU hJ hh he hw hwd hEq ht hT).symm)
  exact tendsto_nhds_unique hconst (tendsto_payoffUpTo hInt hr hU hJ hh he hwb ht)

end

end RevealingRR.Model
