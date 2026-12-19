import RevealingRR.ModelInterface

/-!
# P1: the payoff functional (D‑PAY)

Proves the eight P1 statements of
`RevealingRR/ModelInterface.lean` about the expected discounted payoff (definition **D‑PAY**,
Section `sec:model` and Appendix A, `eq:max`)
`payoff t = ∫_t^∞ exp(−∫_t^s (r + e + h)) · (U e − a e²/2 + J) ds`:

* `payoff_integrable` (P1.1, `PayoffIntegrableStatement`), `payoff_bound` (P1.2),
  `payoff_bellman` (P1.3), `payoff_local` (P1.4), `payoff_deriv` (P1.5, the linear ODE of
  Appendix A for the value of a fixed strategy), `payoff_mono` (P1.6),
  `oneShot_admissible` (P1.7, D‑DEV), `hjbEq_iff_hjbRel` (`HJBEqIffHJBRelStatement`).

The eight statements live in `RevealingRR.Model`; every helper lives in the sub-namespace
`RevealingRR.Model.Payoff` (no clash with `ModelNecessity`, `ModelVerification`). Further lemmas,
in `Payoff`: `payoffUpTo_self`, `payoff_bdd`, `flow_bdd`, `disc_exitRate_mul`,
`disc_exitRate_le`, `disc_exitRate_continuousOn`, `disc_exitRate_hasDerivWithinAt`,
`integrand_intervalIntegrable`, `integral_upTo_continuousOn`, `integral_upTo_hasDerivWithinAt`.

Method. The paths are only controlled on `[0, ∞)`, so the rate `K` and
the flow `F` are extended by `0` to the left (`Payoff.ext0`); with `Λ t = ∫_0^t K`
(`Payoff.Lam`) and `g = e^{−Λ} F` (`Payoff.gfun`) the payoff is, for `t ≥ 0`,
`e^{Λ t} (∫_{Ioi 0} g − ∫_0^t g)` (`Payoff.Hyp.pay_eq`), which gives continuity and, by the
one‑sided fundamental theorem of calculus at a point of right‑continuity, the right derivative.
All the analysis is done once for an abstract pair `(K, F)` under `Payoff.Hyp`.
-/

namespace RevealingRR.Model

open Set Filter Topology MeasureTheory

noncomputable section

namespace Payoff

section Core

/-! ## Extension by zero and the primitive of the rate -/

/-- Extension by `0` to the left of `0` (paths are only controlled on `[0, ∞)`). -/
def ext0 (f : ℝ → ℝ) : ℝ → ℝ := (Ici (0 : ℝ)).indicator f

lemma ext0_of_nonneg {f : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) : ext0 f s = f s :=
  indicator_of_mem (mem_Ici.2 hs) f

lemma ext0_of_neg {f : ℝ → ℝ} {s : ℝ} (hs : s < 0) : ext0 f s = 0 :=
  indicator_of_notMem (by simpa using hs) f

lemma ext0_aesm {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (ext0 f) volume :=
  (aestronglyMeasurable_indicator_iff measurableSet_Ici).2 hf

lemma abs_ext0_le {f : ℝ → ℝ} {B : ℝ} (hB : ∀ s, 0 ≤ s → |f s| ≤ B) (s : ℝ) :
    |ext0 f s| ≤ B := by
  rcases le_or_gt 0 s with hs | hs
  · rw [ext0_of_nonneg hs]; exact hB s hs
  · rw [ext0_of_neg hs, abs_zero]; exact (abs_nonneg _).trans (hB 0 le_rfl)

lemma ext0_rcont {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) (hf : ContinuousWithinAt f (Ici t) t) :
    ContinuousWithinAt (ext0 f) (Ioi t) t :=
  (hf.mono Ioi_subset_Ici_self).congr (fun _y hy => ext0_of_nonneg (ht.trans (le_of_lt hy)))
    (ext0_of_nonneg ht)

/-- A globally bounded a.e.-strongly measurable function is interval integrable. -/
lemma intervalIntegrable_of_bdd {f : ℝ → ℝ} {M : ℝ} (hf : AEStronglyMeasurable f volume)
    (hb : ∀ s, |f s| ≤ M) (a b : ℝ) : IntervalIntegrable f volume a b := by
  refine ⟨?_, ?_⟩ <;>
  · exact Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hf
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hb x)

lemma integral_ext0 {f : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ u in a..b, ext0 f u = ∫ u in a..b, f u :=
  intervalIntegral.integral_congr fun _x hx => ext0_of_nonneg ((le_inf ha hb).trans hx.1)

/-- The standing hypotheses on an abstract exit rate `K` and flow `F` (`K = exitRate r h e`,
`F = flow a U J e`): a.e.-strongly measurable and bounded on `[0, ∞)`, `K ≥ r > 0`. -/
structure Hyp (r : ℝ) (K F : ℝ → ℝ) : Prop where
  pos : 0 < r
  Kmeas : AEStronglyMeasurable K (volume.restrict (Ici 0))
  Fmeas : AEStronglyMeasurable F (volume.restrict (Ici 0))
  Kbdd : ∃ B, ∀ s, 0 ≤ s → |K s| ≤ B
  Fbdd : ∃ B, ∀ s, 0 ≤ s → |F s| ≤ B
  Kge : ∀ s, 0 ≤ s → r ≤ K s

/-- `Λ t = ∫_0^t K` (with `K` extended by `0`). -/
def Lam (K : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, ext0 K u

/-- `g = e^{−Λ} F` (with `F` extended by `0`). -/
def gfun (K F : ℝ → ℝ) (s : ℝ) : ℝ := Real.exp (-Lam K s) * ext0 F s

variable {r : ℝ} {K F : ℝ → ℝ} {t s u : ℝ}

lemma Hyp.intK (H : Hyp r K F) (a b : ℝ) : IntervalIntegrable (ext0 K) volume a b := by
  obtain ⟨B, hB⟩ := H.Kbdd
  exact intervalIntegrable_of_bdd (ext0_aesm H.Kmeas) (abs_ext0_le hB) a b

lemma Hyp.lam_cont (H : Hyp r K F) : Continuous (Lam K) :=
  intervalIntegral.continuous_primitive H.intK 0

lemma Hyp.integral_eq (H : Hyp r K F) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    ∫ u in t..s, K u = Lam K s - Lam K t := by
  rw [← integral_ext0 ht hs, Lam, Lam,
    intervalIntegral.integral_interval_sub_left (H.intK 0 s) (H.intK 0 t)]

lemma Hyp.disc_eq (H : Hyp r K F) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    disc K t s = Real.exp (Lam K t - Lam K s) := by
  rw [disc, H.integral_eq ht hs, neg_sub]

lemma Hyp.lam_sub_ge (H : Hyp r K F) (ht : 0 ≤ t) (hts : t ≤ s) :
    r * (s - t) ≤ Lam K s - Lam K t := by
  rw [← H.integral_eq ht (ht.trans hts), ← integral_ext0 ht (ht.trans hts)]
  have := intervalIntegral.integral_mono_on hts intervalIntegrable_const (H.intK t s)
    (fun u hu => by rw [ext0_of_nonneg (ht.trans hu.1)]; exact H.Kge u (ht.trans hu.1))
  simpa [mul_comm] using this

lemma disc_pos (K : ℝ → ℝ) (t s : ℝ) : 0 < disc K t s := Real.exp_pos _

lemma lam_zero : Lam K 0 = 0 := intervalIntegral.integral_same

lemma Hyp.lam_ge (H : Hyp r K F) (hs : 0 ≤ s) : r * s ≤ Lam K s := by
  simpa [lam_zero] using H.lam_sub_ge le_rfl hs

lemma Hyp.disc_mul (H : Hyp r K F) (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    disc K t u = disc K t s * disc K s u := by
  rw [H.disc_eq ht hu, H.disc_eq ht hs, H.disc_eq hs hu, ← Real.exp_add]
  ring_nf

lemma Hyp.disc_le (H : Hyp r K F) (ht : 0 ≤ t) (hts : t ≤ s) :
    disc K t s ≤ Real.exp (-(r * (s - t))) := by
  rw [H.disc_eq ht (ht.trans hts)]
  exact Real.exp_le_exp.2 (by linarith [H.lam_sub_ge ht hts])

/-! ## The weighted flow `g = e^{−Λ} F` -/

lemma Hyp.g_aesm (H : Hyp r K F) : AEStronglyMeasurable (gfun K F) volume :=
  (Real.continuous_exp.comp H.lam_cont.neg).aestronglyMeasurable.mul (ext0_aesm H.Fmeas)

lemma Hyp.g_intInt (H : Hyp r K F) (a b : ℝ) : IntervalIntegrable (gfun K F) volume a b := by
  obtain ⟨B, hB⟩ := H.Fbdd
  refine intervalIntegrable_of_bdd (M := B) H.g_aesm (fun s => ?_) a b
  rw [gfun, abs_mul, Real.abs_exp]
  rcases le_or_gt 0 s with hs | hs
  · have h1 : Real.exp (-Lam K s) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith [H.lam_ge hs, mul_nonneg H.pos.le hs])
    calc Real.exp (-Lam K s) * |ext0 F s| ≤ 1 * B :=
          mul_le_mul h1 (abs_ext0_le hB s) (abs_nonneg _) zero_le_one
      _ = B := one_mul B
  · rw [ext0_of_neg hs, abs_zero, mul_zero]; exact (abs_nonneg _).trans (hB 0 le_rfl)

lemma Hyp.g_int (H : Hyp r K F) : IntegrableOn (gfun K F) (Ioi 0) := by
  obtain ⟨B, hB⟩ := H.Fbdd
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 H.pos).const_mul B) H.g_aesm.restrict
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_))
  have hs' : 0 ≤ s := le_of_lt hs
  rw [Real.norm_eq_abs, gfun, abs_mul, Real.abs_exp, ext0_of_nonneg hs', mul_comm]
  have h1 : Real.exp (-Lam K s) ≤ Real.exp (-r * s) :=
    Real.exp_le_exp.2 (by linarith [H.lam_ge hs'])
  exact mul_le_mul (hB s hs') h1 (Real.exp_pos _).le ((abs_nonneg _).trans (hB s hs'))

lemma Hyp.integrand_eq (H : Hyp r K F) (ht : 0 ≤ t) (hts : t ≤ s) :
    disc K t s * F s = Real.exp (Lam K t) * gfun K F s := by
  rw [H.disc_eq ht (ht.trans hts), gfun, ext0_of_nonneg (ht.trans hts), sub_eq_add_neg,
    Real.exp_add]
  ring

/-! ## The abstract payoff `∫_{Ioi t} disc K t s · F s` -/

lemma Hyp.integrableOn (H : Hyp r K F) (ht : 0 ≤ t) :
    IntegrableOn (fun s => disc K t s * F s) (Ioi t) := by
  have h1 : IntegrableOn (fun s => Real.exp (Lam K t) * gfun K F s) (Ioi t) :=
    (H.g_int.mono_set (Ioi_subset_Ioi ht)).const_mul _
  exact h1.congr_fun (fun s hs => (H.integrand_eq ht (le_of_lt hs)).symm) measurableSet_Ioi

/-- The representation `∫_{Ioi t} disc K t s F s = e^{Λ t} (∫_{Ioi 0} g − ∫_0^t g)`. -/
lemma Hyp.pay_eq (H : Hyp r K F) (ht : 0 ≤ t) :
    ∫ s in Ioi t, disc K t s * F s =
      Real.exp (Lam K t) * ((∫ s in Ioi 0, gfun K F s) - ∫ s in (0 : ℝ)..t, gfun K F s) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun s hs => H.integrand_eq ht (le_of_lt hs)),
    integral_const_mul]
  congr 1
  have := intervalIntegral.integral_Ioi_sub_Ioi H.g_int ht
  linarith

lemma Hyp.bound (H : Hyp r K F) {M : ℝ} (hM : ∀ s, 0 ≤ s → |F s| ≤ M) (ht : 0 ≤ t) :
    |∫ s in Ioi t, disc K t s * F s| ≤ M / r := by
  have hdom : IntegrableOn (fun s => M * Real.exp (r * t) * Real.exp (-r * s)) (Ioi t) :=
    (exp_neg_integrableOn_Ioi t H.pos).const_mul _
  have hle := norm_integral_le_of_norm_le (f := fun s => disc K t s * F s) hdom
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s (hs : t < s) => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (disc_pos K t s)]
      have h1 := H.disc_le ht (le_of_lt hs)
      have h2 := hM s (ht.trans (le_of_lt hs))
      calc disc K t s * |F s| ≤ Real.exp (-(r * (s - t))) * M :=
            mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
        _ = M * Real.exp (r * t) * Real.exp (-r * s) := by
            rw [show -(r * (s - t)) = r * t + -r * s by ring, Real.exp_add]; ring))
  have hval : ∫ s in Ioi t, M * Real.exp (r * t) * Real.exp (-r * s) = M / r := by
    rw [integral_const_mul, integral_exp_mul_Ioi (by linarith [H.pos] : -r < 0) t]
    have : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add]; simp
    rw [neg_div_neg_eq, ← mul_div_assoc, mul_assoc, this, mul_one]
  rw [hval, Real.norm_eq_abs] at hle
  exact hle

lemma Hyp.bellman (H : Hyp r K F) {T : ℝ} (ht : 0 ≤ t) (hT : t ≤ T) :
    ∫ s in Ioi t, disc K t s * F s =
      (∫ s in t..T, disc K t s * F s) + disc K t T * ∫ s in Ioi T, disc K T s * F s := by
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (H.integrableOn ht) hT
  have htail : ∫ s in Ioi T, disc K t s * F s = disc K t T * ∫ s in Ioi T, disc K T s * F s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : T < s) => ?_
    rw [H.disc_mul ht (ht.trans hT) ((ht.trans hT).trans (le_of_lt hs))]
    ring
  linarith

lemma Hyp.mono {F' : ℝ → ℝ} (H : Hyp r K F) (H' : Hyp r K F') (hle : ∀ s, 0 ≤ s → F s ≤ F' s)
    (ht : 0 ≤ t) :
    ∫ s in Ioi t, disc K t s * F s ≤ ∫ s in Ioi t, disc K t s * F' s :=
  setIntegral_mono_on (H.integrableOn ht) (H'.integrableOn ht) measurableSet_Ioi fun s hs =>
    mul_le_mul_of_nonneg_left (hle s (ht.trans (le_of_lt hs))) (disc_pos K t s).le

/-- Right derivative of `Λ` at a point of right-continuity of `K`. -/
lemma Hyp.lam_deriv (H : Hyp r K F) (ht : 0 ≤ t) (hK : ContinuousWithinAt K (Ici t) t) :
    HasDerivWithinAt (Lam K) (K t) (Ici t) t := by
  have := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (s := Ici t) (t := Ioi t)
    (H.intK 0 t) (ext0_aesm H.Kmeas).stronglyMeasurableAtFilter (ext0_rcont ht hK)
  rw [ext0_of_nonneg ht] at this
  exact this

/-- Continuity and right derivative `K t · P t − F t` of `P t = ∫_{Ioi t} disc K t s F s`. -/
lemma Hyp.deriv (H : Hyp r K F) :
    ContinuousOn (fun t => ∫ s in Ioi t, disc K t s * F s) (Ici 0) ∧
    ∀ t, 0 ≤ t → ContinuousWithinAt K (Ici t) t → ContinuousWithinAt F (Ici t) t →
      HasDerivWithinAt (fun t => ∫ s in Ioi t, disc K t s * F s)
        (K t * (∫ s in Ioi t, disc K t s * F s) - F t) (Ici t) t := by
  set C := ∫ s in Ioi 0, gfun K F s
  set Q : ℝ → ℝ := fun t => Real.exp (Lam K t) * (C - ∫ s in (0 : ℝ)..t, gfun K F s) with hQ
  have hPQ : ∀ t, 0 ≤ t → (∫ s in Ioi t, disc K t s * F s) = Q t := fun t ht => H.pay_eq ht
  have hexpc : Continuous fun t => Real.exp (-Lam K t) :=
    Real.continuous_exp.comp H.lam_cont.neg
  refine ⟨?_, fun t ht hK hF => ?_⟩
  · have hQc : Continuous Q := (Real.continuous_exp.comp H.lam_cont).mul
      (continuous_const.sub (intervalIntegral.continuous_primitive H.g_intInt 0))
    exact hQc.continuousOn.congr fun t ht => hPQ t ht
  · have hgc : ContinuousWithinAt (gfun K F) (Ioi t) t :=
      hexpc.continuousWithinAt.mul (ext0_rcont ht hF)
    have hI := intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (s := Ici t) (t := Ioi t)
      (H.g_intInt 0 t) H.g_aesm.stronglyMeasurableAtFilter hgc
    have hQd := ((H.lam_deriv ht hK).exp).mul (hI.const_sub C)
    refine (hQd.congr_of_mem (fun y hy => hPQ y (ht.trans hy)) self_mem_Ici).congr_deriv ?_
    rw [hPQ t ht, hQ, gfun, ext0_of_nonneg ht, Real.exp_neg]
    have : Real.exp (Lam K t) * (Real.exp (Lam K t))⁻¹ = 1 :=
      mul_inv_cancel₀ (Real.exp_pos _).ne'
    linear_combination (-F t) * this

/-! ## Discount factor and partial integrals as functions of the end date (for P2, P3) -/

lemma Hyp.disc_deriv (H : Hyp r K F) (ht : 0 ≤ t) (hs : 0 ≤ s)
    (hK : ContinuousWithinAt K (Ici s) s) :
    HasDerivWithinAt (disc K t) (-(K s) * disc K t s) (Ici s) s := by
  have h := ((hasDerivWithinAt_const s (Ici s) (Lam K t)).sub (H.lam_deriv hs hK)).exp
  refine (h.congr_of_mem (fun u hu => H.disc_eq ht (hs.trans hu)) self_mem_Ici).congr_deriv ?_
  rw [H.disc_eq ht hs]
  simp only [Pi.sub_apply]
  ring

lemma Hyp.disc_continuousOn (H : Hyp r K F) (ht : 0 ≤ t) : ContinuousOn (disc K t) (Ici 0) :=
  (Real.continuous_exp.comp (continuous_const.sub H.lam_cont)).continuousOn.congr
    fun _s hs => H.disc_eq ht hs

lemma Hyp.intervalIntegrable (H : Hyp r K F) (ht : 0 ≤ t) (htu : t ≤ u) :
    IntervalIntegrable (fun s => disc K t s * F s) volume t u :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le htu).2
    ((H.integrableOn ht).mono_set Ioc_subset_Ioi_self)

/-- The partial integral `v ↦ ∫_t^v disc K t s F s` is continuous on `[t, ∞)`. -/
lemma Hyp.integral_upTo_continuousOn (H : Hyp r K F) (ht : 0 ≤ t) :
    ContinuousOn (fun v => ∫ s in t..v, disc K t s * F s) (Ici t) := by
  have hc : Continuous fun v => Real.exp (Lam K t) *
      ((∫ s in (0 : ℝ)..v, gfun K F s) - ∫ s in (0 : ℝ)..t, gfun K F s) :=
    continuous_const.mul ((intervalIntegral.continuous_primitive H.g_intInt 0).sub continuous_const)
  refine hc.continuousOn.congr fun v (hv : t ≤ v) => ?_
  simp only
  rw [intervalIntegral.integral_interval_sub_left (H.g_intInt 0 v) (H.g_intInt 0 t),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hv] at hs
  exact H.integrand_eq ht hs.1

/-- Right derivative of `v ↦ ∫_t^v disc K t s F s` at a point of right-continuity. -/
lemma Hyp.integral_upTo_deriv (H : Hyp r K F) (ht : 0 ≤ t) (htu : t ≤ u)
    (hK : ContinuousWithinAt K (Ici u) u) (hF : ContinuousWithinAt F (Ici u) u) :
    HasDerivWithinAt (fun v => ∫ s in t..v, disc K t s * F s) (disc K t u * F u) (Ici u) u := by
  have hmeas : StronglyMeasurableAtFilter (fun s => disc K t s * F s) (𝓝[Ioi u] u) :=
    ⟨Ioi t, mem_of_superset self_mem_nhdsWithin (Ioi_subset_Ioi htu),
      (H.integrableOn ht).aestronglyMeasurable⟩
  have hc : ContinuousWithinAt (fun s => disc K t s * F s) (Ioi u) u :=
    ((H.disc_deriv ht (ht.trans htu) hK).continuousWithinAt.mono Ioi_subset_Ici_self).mul
      (hF.mono Ioi_subset_Ici_self)
  exact intervalIntegral.integral_hasDerivWithinAt_right (H.intervalIntegrable ht htu) hmeas hc

end Core

/-! ## The hypotheses hold for the payoff functional -/

variable {a r : ℝ} {U J h e : ℝ → ℝ}

/-- The flow `U e − a e²/2 + J` is bounded on `[0, ∞)`. -/
theorem flow_bdd (hU : BoundedPath U) (hJ : BoundedPath J) (he : AdmissiblePath e) :
    ∃ B, ∀ s, 0 ≤ s → |flow a U J e s| ≤ B := by
  obtain ⟨BU, hBU⟩ := hU.bdd
  obtain ⟨BJ, hBJ⟩ := hJ.bdd
  obtain ⟨Me, hMe⟩ := he.bdd
  refine ⟨BU * Me + |a| / 2 * Me ^ 2 + BJ, fun s hs => ?_⟩
  have he0 := he.nonneg s hs
  have heM := hMe s hs
  have hUs := hBU s hs
  have hJs := hBJ s hs
  have h1 : |U s * e s| ≤ BU * Me := by
    rw [abs_mul, abs_of_nonneg he0]
    exact mul_le_mul hUs heM he0 ((abs_nonneg _).trans hUs)
  have h2 : |a / 2 * e s ^ 2| ≤ |a| / 2 * Me ^ 2 := by
    rw [abs_mul, abs_div, abs_two, abs_of_nonneg (pow_nonneg he0 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 heM 2) (by positivity)
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have h3' := abs_le.1 hJs
  rw [flow, abs_le]
  constructor <;> linarith

theorem exitRate_rcont (hh : AdmissiblePath h) (he : AdmissiblePath e) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt (exitRate r h e) (Ici s) s :=
  (continuousWithinAt_const.add (he.rcont s hs)).add (hh.rcont s hs)

theorem flow_rcont (hU : BoundedPath U) (hJ : BoundedPath J) (he : AdmissiblePath e) {s : ℝ}
    (hs : 0 ≤ s) : ContinuousWithinAt (flow a U J e) (Ici s) s :=
  (((hU.rcont s hs).mul (he.rcont s hs)).sub
    (continuousWithinAt_const.mul ((he.rcont s hs).pow 2))).add (hJ.rcont s hs)

theorem exitRate_meas (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    AEStronglyMeasurable (exitRate r h e) (volume.restrict (Ici 0)) :=
  (aestronglyMeasurable_const.add he.meas).add hh.meas

theorem exitRate_bdd (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    ∃ B, ∀ s, 0 ≤ s → |exitRate r h e s| ≤ B := by
  obtain ⟨Me, hMe⟩ := he.bdd
  obtain ⟨Mh, hMh⟩ := hh.bdd
  refine ⟨|r| + Me + Mh, fun s hs => ?_⟩
  have := he.nonneg s hs
  have := hh.nonneg s hs
  have := hMe s hs
  have := hMh s hs
  have := le_abs_self r
  have := neg_abs_le r
  rw [exitRate, abs_le]
  constructor <;> linarith

theorem exitRate_ge (hh : AdmissiblePath h) (he : AdmissiblePath e) {s : ℝ} (hs : 0 ≤ s) :
    r ≤ exitRate r h e s := by
  have := he.nonneg s hs
  have := hh.nonneg s hs
  rw [exitRate]
  linarith

/-- The standing hypotheses `Payoff.Hyp` for `K = exitRate r h e`, `F = flow a U J e`. -/
theorem hyp_of (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) : Hyp r (exitRate r h e) (flow a U J e) where
  pos := hr
  Kmeas := exitRate_meas hh he
  Fmeas := ((hU.meas.mul he.meas).sub ((he.meas.pow 2).const_mul (a / 2))).add hJ.meas
  Kbdd := exitRate_bdd hh he
  Fbdd := flow_bdd hU hJ he
  Kge _s hs := exitRate_ge hh he hs

/-- The rate-only hypotheses (flow `0`), for statements about `disc` alone. -/
theorem hypK_of (hr : 0 < r) (hh : AdmissiblePath h) (he : AdmissiblePath e) :
    Hyp r (exitRate r h e) (fun _ => 0) where
  pos := hr
  Kmeas := exitRate_meas hh he
  Fmeas := aestronglyMeasurable_const
  Kbdd := exitRate_bdd hh he
  Fbdd := ⟨0, fun _ _ => by simp⟩
  Kge _s hs := exitRate_ge hh he hs

/-! ## Further lemmas -/

/-- `payoffUpTo t t V = V` (reveal at once; used for `opt1_reveal` at `s = t`). -/
theorem payoffUpTo_self (a r : ℝ) (U J h e : ℝ → ℝ) (t V : ℝ) :
    payoffUpTo a r U J h e t t V = V := by
  simp [payoffUpTo, disc]

/-- The payoff is bounded on `[0, ∞)` (P1.2 with the bound of `flow_bdd`). -/
theorem payoff_bdd (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) : ∃ M, ∀ t, 0 ≤ t → |payoff a r U J h e t| ≤ M := by
  obtain ⟨B, hB⟩ := flow_bdd (a := a) hU hJ he
  exact ⟨B / r, fun t ht => (hyp_of hr hU hJ hh he).bound hB ht⟩

/-- `disc t u = disc t s · disc s u` for `t, s, u ≥ 0` -/
theorem disc_exitRate_mul (hr : 0 < r) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {t s u : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (hu : 0 ≤ u) :
    disc (exitRate r h e) t u = disc (exitRate r h e) t s * disc (exitRate r h e) s u :=
  (hypK_of hr hh he).disc_mul ht hs hu

/-- `disc t s ≤ e^{−r(s−t)}` for `0 ≤ t ≤ s` -/
theorem disc_exitRate_le (hr : 0 < r) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    disc (exitRate r h e) t s ≤ Real.exp (-(r * (s - t))) :=
  (hypK_of hr hh he).disc_le ht hts

/-- `s ↦ disc t s` is continuous on `[0, ∞)` (for `t ≥ 0`). -/
theorem disc_exitRate_continuousOn (hr : 0 < r) (hh : AdmissiblePath h) (he : AdmissiblePath e)
    {t : ℝ} (ht : 0 ≤ t) : ContinuousOn (disc (exitRate r h e) t) (Ici 0) :=
  (hypK_of hr hh he).disc_continuousOn ht

/-- Right derivative of `s ↦ disc t s`: `−(r + e s + h s) · disc t s`, for `t, s ≥ 0`. -/
theorem disc_exitRate_hasDerivWithinAt (hr : 0 < r) (hh : AdmissiblePath h)
    (he : AdmissiblePath e) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    HasDerivWithinAt (disc (exitRate r h e) t) (-(exitRate r h e s) * disc (exitRate r h e) t s)
      (Ici s) s :=
  (hypK_of hr hh he).disc_deriv ht hs (exitRate_rcont hh he hs)

/-- The integrand of `payoff`/`payoffUpTo` is interval integrable on `[t, u]`, `0 ≤ t ≤ u`. -/
theorem integrand_intervalIntegrable (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    IntervalIntegrable (fun s => disc (exitRate r h e) t s * flow a U J e s) volume t u :=
  (hyp_of hr hU hJ hh he).intervalIntegrable ht htu

/-- The partial payoff `v ↦ ∫_t^v disc t s · flow s` is continuous on `[t, ∞)`. -/
theorem integral_upTo_continuousOn (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun v => ∫ s in t..v, disc (exitRate r h e) t s * flow a U J e s) (Ici t) :=
  (hyp_of hr hU hJ hh he).integral_upTo_continuousOn ht

/-- Right derivative of the partial payoff: `disc t u · flow u` at every `u ≥ t ≥ 0`. -/
theorem integral_upTo_hasDerivWithinAt (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {t u : ℝ} (ht : 0 ≤ t) (htu : t ≤ u) :
    HasDerivWithinAt (fun v => ∫ s in t..v, disc (exitRate r h e) t s * flow a U J e s)
      (disc (exitRate r h e) t u * flow a U J e u) (Ici u) u :=
  (hyp_of hr hU hJ hh he).integral_upTo_deriv ht htu (exitRate_rcont hh he (ht.trans htu))
    (flow_rcont hU hJ he (ht.trans htu))

end Payoff

open Payoff

/-! ## The P1 statements -/

/-- **P1.1** (`PayoffIntegrableStatement`; D‑PAY, Section `sec:model`, Appendix A `eq:max`).
Premises used: `0 < r`; `U`, `J` bounded and measurable; `h`, `e`
non-negative, bounded and measurable on `[0, ∞)`; `t ≥ 0`. Not used: right-continuity. -/
theorem payoff_integrable : PayoffIntegrableStatement :=
  fun _a _r _U _J _h _e hr hU hJ hh he _t ht => (hyp_of hr hU hJ hh he).integrableOn ht

/-- **P1.2** (`PayoffBoundStatement`): `|payoff t| ≤ M / r` when
`|flow| ≤ M` on `[0, ∞)`. Premises: those of P1.1 and the bound on the flow. -/
theorem payoff_bound : PayoffBoundStatement :=
  fun _a _r _M _U _J _h _e hr hU hJ hh he hM _t ht => (hyp_of hr hU hJ hh he).bound hM ht

/-- **P1.3 Bellman identity** (`PayoffBellmanStatement`; the dynamic-programming step behind
Appendix A `eq:max`): for `0 ≤ t ≤ T`,
`payoff t = ∫_t^T disc · flow + disc t T · payoff T`. Premises: those of P1.1. -/
theorem payoff_bellman : PayoffBellmanStatement :=
  fun _a _r _U _J _h _e hr hU hJ hh he _t _T ht hT => (hyp_of hr hU hJ hh he).bellman ht hT

/-- **P1.4 Locality** (`PayoffLocalStatement`): the payoff from `t` depends
only on the effort path on `[t, ∞)`. Premise used: only `e = e'` on `[t, ∞)` (the integrands
coincide pointwise on `(t, ∞)`); the regularity premises of the statement are not needed. -/
theorem payoff_local : PayoffLocalStatement := by
  intro a r U J h e e' _ _ _ _ _ _ t _ hee'
  unfold payoff
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : t < s) => ?_
  have hd : disc (exitRate r h e) t s = disc (exitRate r h e') t s := by
    unfold disc
    congr 2
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le hs.le] at hu
    simp only [exitRate, hee' u hu.1]
  simp only [hd, flow, hee' s hs.le]

/-- **P1.5 Continuity and the linear ODE** (`PayoffDerivStatement`; Appendix A: the value of a
fixed strategy solves `−v̇ = U e − a e²/2 + J − (r + e + h) v`). The payoff
is continuous on `[0, ∞)` and has at each `t ≥ 0` the right derivative
`exitRate t · payoff t − flow t`. Premises: those of P1.1 plus right-continuity of `U`, `J`, `h`,
`e` at `t` (fields `rcont`); the derivative is one-sided (FTC at a point of right-continuity). -/
theorem payoff_deriv : PayoffDerivStatement := by
  intro a r U J h e hr hU hJ hh he
  obtain ⟨hc, hd⟩ := (hyp_of (a := a) hr hU hJ hh he).deriv
  exact ⟨hc, fun t ht => hd t ht (exitRate_rcont hh he ht) (flow_rcont hU hJ he ht)⟩

/-- **P1.6 Monotonicity in the continuation values** (`PayoffMonoStatement`; used for D‑DEV's
`opt0`, a continuation `W ≤ v1`). Premises: those of P1.1 for both
`(U, J)` and `(U', J')`, `U ≤ U'`, `J ≤ J'` on `[0, ∞)`, and `e ≥ 0` (field `nonneg`). -/
theorem payoff_mono : PayoffMonoStatement := by
  intro a r U U' J J' h e hr hU hU' hJ hJ' hh he hUU' hJJ' t ht
  refine (hyp_of hr hU hJ hh he).mono (hyp_of hr hU' hJ' hh he) (fun s hs => ?_) ht
  simp only [flow]
  have := mul_le_mul_of_nonneg_right (hUU' s hs) (he.nonneg s hs)
  linarith [hJJ' s hs]

/-- **P1.7 One-shot deviations are admissible** (`OneShotAdmissibleStatement`; D‑DEV: the paper's
`Δt` deviations of Appendix A, `eq:max`, are special cases). The fields of
`AdmissiblePath (oneShot e t Δ c)`, one by one: `meas` (piecewise of a constant and `e`),
`nonneg` (`c ≥ 0`, `e ≥ 0`), `bdd` (`max c M`), `rcont` (constant to the right of `s < t + Δ`,
equal to `e` to the right of `s ≥ t + Δ`). -/
theorem oneShot_admissible : OneShotAdmissibleStatement := by
  intro e t Δ c he hc
  refine ⟨?_, fun s hs => ?_, ?_, fun s hs => ?_⟩
  · have hpw : oneShot e t Δ c = (Iio (t + Δ)).piecewise (fun _ => c) e := by
      funext s
      simp [oneShot, Set.piecewise, mem_Iio]
    rw [hpw]
    exact AEStronglyMeasurable.piecewise measurableSet_Iio.nullMeasurableSet
      aestronglyMeasurable_const he.meas.restrict
  · simp only [oneShot]
    split_ifs
    exacts [hc, he.nonneg s hs]
  · obtain ⟨M, hM⟩ := he.bdd
    refine ⟨max c M, fun s hs => ?_⟩
    simp only [oneShot]
    split_ifs
    exacts [le_max_left _ _, (hM s hs).trans (le_max_right _ _)]
  · rcases lt_or_ge s (t + Δ) with hlt | hge
    · have hev : ∀ᶠ u in 𝓝[Ici s] s, oneShot e t Δ c u = c := by
        filter_upwards [Ico_mem_nhdsGE hlt] with u hu
        simp [oneShot, hu.2]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [oneShot, hlt])
    · have hev : ∀ᶠ u in 𝓝[Ici s] s, oneShot e t Δ c u = e u := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : s ≤ u)
        simp [oneShot, not_lt.2 (hge.trans hu)]
      exact (he.rcont s hs).congr_of_eventuallyEq hev (by simp [oneShot, not_lt.2 hge])

/-- **`HJBEq` is `Revelation.HJBRel` with the exogenous terms summed**
(`HJBEqIffHJBRelStatement`; the HJB equations `eq:max` (Appendix A) and Section 7):
`obj a r U (J₁h₁ + J₂h₂) (h₁ + h₂) w e = hjbObj a r U J₁ h₁ J₂ h₂ w e` for every `e`. -/
theorem hjbEq_iff_hjbRel : HJBEqIffHJBRelStatement := by
  intro a r U J₁ h₁ J₂ h₂ w wd e₀
  have hobj : ∀ x, obj a r U (J₁ * h₁ + J₂ * h₂) (h₁ + h₂) w x =
      Revelation.hjbObj a r U J₁ h₁ J₂ h₂ w x := fun x => by
    unfold obj Revelation.hjbObj
    ring
  simp only [HJBEq, HJBIneq, Revelation.HJBRel, hobj]

end

end RevealingRR.Model
