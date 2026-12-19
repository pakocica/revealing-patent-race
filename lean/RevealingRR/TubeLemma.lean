import RevealingRR.TubeInterface

/-!
# Theorem S in Lean: Lemma T′ (the repelling tube), generic

The proof is that of Lemma T: the last exit time from the tube is a boundary point where the radial
speed is positive, which is impossible for a last exit.

Proved here: `tubeLemma : TubeLemmaStatement`. Fix the system (`ρ` absorbed into `Fe`, `Fp`, `Z`),
a solution `(e, p)` on `[0, ∞)` with `p(t) ∈ [0, p_max]`, converging to `(e*, p*)` strictly inside
the tube, and write `N(t) = |e(t) − Z(p(t))|²` (`sqDist`). Then

1. `N` is continuous on `[0, ∞)`, has right derivative `2 d · (F_e − Z_p F_p)` (`hasDeriv_sqDist`)
   and tends to `N* = |e* − Z(p*)|² < θ′²`; so `N < θ′²` on `[T, ∞)`.
2. On `[0, max T t₀]`, downward real induction (`MixedPhase.backward_induction`) for
   `P t :≡ N t < θ′²`: the left step is continuity at `t > 0`; the closure step at `t` (with
   `N < θ′²` on `(t, b]`) gives `N t ≤ θ′²` by right-continuity, and `N t = θ′²` is excluded since
   then the right derivative at `t` is `> 0` (boundary repulsion) while `N < N t` just right of `t`
   (`rderiv_nonpos`).

Model-free: nothing here refers to the paper's systems.
-/

namespace RevealingRR.Tube

open Set Filter Topology

/-- Right derivative of the squared distance to the tube centre along a solution:
`d/dt |e − Z(p)|² = Σ_i 2 (e_i − Z_i(p)) (F_{e,i} − Z_{p,i} F_p)` (Lemma T′:
`ḋ = h(e; p)` for `d = e − Z(p)`). -/
theorem hasDeriv_sqDist {m : ℕ} {Fe : (Fin m → ℝ) → ℝ → Fin m → ℝ} {Fp : (Fin m → ℝ) → ℝ → ℝ}
    {Z Zp : ℝ → Fin m → ℝ} {e : ℝ → Fin m → ℝ} {p : ℝ → ℝ} {t : ℝ}
    (hZ : ∀ p i, HasDerivAt (fun q => Z q i) (Zp p i) p)
    (he : ∀ i, HasDerivWithinAt (fun s => e s i) (Fe (e t) (p t) i) (Ici t) t)
    (hp : HasDerivWithinAt p (Fp (e t) (p t)) (Ici t) t) :
    HasDerivWithinAt (fun s => sqDist (e s) (Z (p s)))
      (∑ i, 2 * ((e t i - Z (p t) i) * (Fe (e t) (p t) i - Zp (p t) i * Fp (e t) (p t))))
      (Ici t) t := by
  unfold sqDist
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hc := (hZ (p t) i).comp_hasDerivWithinAt t hp
  have := ((he i).sub hc).pow 2
  convert this using 1
  · funext s; simp [Function.comp_def]
  · simp [Function.comp_def]; ring

/-- **Lemma T′** (the tube version of Lemma T), generic:
if the radial speed `d · (F_e − Z_p F_p)` is positive on the tube boundary `|d| = θ′` for
`p ∈ [0, p_max]`, then a solution on `[0, ∞)` with `p(t) ∈ [0, p_max]` converging to a point
strictly inside the tube stays strictly inside for all `t ≥ 0` (last-exit argument via
`MixedPhase.backward_induction`). -/
theorem tubeLemma : TubeLemmaStatement := by
  intro m Fe Fp Z Zp pmax θ' hZ hbd e p estar pstar hec hpc hed hpd hpr hel hpl hlim t₀ ht₀
  set N : ℝ → ℝ := fun s => sqDist (e s) (Z (p s)) with hN
  have hZc : ∀ i, Continuous fun q => Z q i := fun i =>
    continuous_iff_continuousAt.2 fun q => (hZ q i).continuousAt
  -- `N` is continuous on `[0, ∞)` and tends to `N* < θ′²`.
  have hNc : ContinuousOn N (Ici 0) := by
    have := continuousOn_finsetSum (Finset.univ : Finset (Fin m))
      (f := fun i s => (e s i - Z (p s) i) ^ 2) (t := Ici 0)
      fun i _ => ((hec i).sub ((hZc i).comp_continuousOn hpc)).pow 2
    simpa [hN, sqDist] using this
  have hNl : Tendsto N atTop (𝓝 (sqDist estar (Z pstar))) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin m))
      (f := fun i s => (e s i - Z (p s) i) ^ 2) (a := fun i => (estar i - Z pstar i) ^ 2)
      fun i _ => ((hel i).sub (((hZc i).tendsto pstar).comp hpl)).pow 2
    simpa [hN, sqDist] using this
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hNl.eventually_lt_const hlim)
  -- Downward induction on `[0, b]`, `b = max T t₀`, starting from `N b < θ′²`.
  set b := max T t₀ with hb
  have key := MixedPhase.backward_induction (P := fun s => N s < θ' ^ 2) (a := 0) (b := b)
    (ht₀.trans (le_max_right _ _)) (hT b (le_max_left _ _)) ?_ ?_
  · exact key t₀ ⟨ht₀, le_max_right _ _⟩
  · -- closure step: `N < θ′²` on `(t, b]` gives `N t < θ′²`
    intro t ht hgt
    have ht0 : (0 : ℝ) ≤ t := ht.1
    have hcw : Tendsto N (𝓝[>] t) (𝓝 (N t)) :=
      ((hNc t ht0).mono fun x hx => le_of_lt (lt_of_le_of_lt ht0 hx)).tendsto
    have hev : ∀ᶠ x in 𝓝[>] t, N x < θ' ^ 2 := by
      filter_upwards [Ioc_mem_nhdsGT ht.2] with x hx using hgt x hx
    have hle : N t ≤ θ' ^ 2 := le_of_tendsto hcw (hev.mono fun x hx => hx.le)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hd := hasDeriv_sqDist (Fe := Fe) (Fp := Fp) hZ (hed t ht0) (hpd t ht0)
    have hpos := hbd (p t) (hpr t ht0) (e t) heq
    have hnp := RevealingRR.rderiv_nonpos hd
      (hev.mono fun x hx => show N x ≤ N t by rw [heq]; exact hx.le)
    rw [← Finset.mul_sum] at hnp
    linarith
  · -- left step: continuity of `N` at `t > 0`
    intro t ht hPt
    have hca : ContinuousAt N t := (hNc t (le_of_lt ht.1)).continuousAt (Ici_mem_nhds ht.1)
    have hmem : {x | N x < θ' ^ 2} ∈ 𝓝 t := hca.preimage_mem_nhds (Iio_mem_nhds hPt)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem
    refine ⟨ε, hε, fun x hx => hball ?_⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨hx.1, by linarith [hx.2]⟩

end RevealingRR.Tube
