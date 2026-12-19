import RevealingRR.TubeLemma

/-!
# Lemma T′ with a weighted norm and a boundary condition on an invariant set (`TubeLemmaK`)

A generalization of the generic Lemma T′ (`TubeLemma.tubeLemma`,
`TubeInterface.TubeLemmaStatement`) in two directions,
both needed by the pair (secant) tube that replaces the `C¹` root boxes of N1 and N3
(`nlem:singleCrossing`, the thresholds `ρ_N`, `ρ_I` of Proposition 8 `nprop:alleq`):

* **weights** `wt : Fin m → ℝ`: the distance is `Σ_i wt_i (e_i − Z_i(p))²` (`wsqDist`). Weights
  `(1, …, 1, λ, …, λ, 0, …, 0)` give the clock-1 face of the pair tube (state `(e₁, W₁)` with the
  weighted norm `(1, λ)`), weights `(0, …, 0, 1, …, 1)` its `w` face (a coordinate subset);
  `wt = 1` is `sqDist` (`wsqDist_one`). No sign condition on the weights is needed by the proof;
* **an invariant set** `K` of states and beliefs: the boundary repulsion is required only at
  boundary points `(e, p)` with `K e p`, and the path must satisfy `K (e t) (p t)` for all `t ≥ 0`.
  For the `w` face, `K` = "the clock-1 face holds and `F_p(e₂, p₂) > 0`" (positivity of the second
  clock is known on the path, not on the cube).

The proof is that of `tubeLemma` verbatim (last exit from the tube by downward real induction,
`MixedPhase.backward_induction`): at a last-exit time `t` the path is on the boundary and in `K`, so
the weighted radial speed is positive there, which contradicts `N < N t` just right of `t`.
`tubeLemma_of_tubeLemmaK` recovers `TubeLemmaStatement` (`wt = 1`, `K = True`).

Model-free: nothing here refers to the paper's systems.
-/

namespace RevealingRR.Tube

open Set Filter Topology

/-- Weighted squared distance on `ℝᵐ = Fin m → ℝ`: `Σ_i wt_i (x_i − y_i)²` (the
weighted norm `(1, λ)` of the clock-1 face, the coordinate subset of the `w` face). -/
def wsqDist {m : ℕ} (wt : Fin m → ℝ) (x y : Fin m → ℝ) : ℝ := ∑ i, wt i * (x i - y i) ^ 2

/-- Unit weights give `sqDist`. -/
theorem wsqDist_one {m : ℕ} (x y : Fin m → ℝ) : wsqDist (fun _ => (1 : ℝ)) x y = sqDist x y := by
  simp [wsqDist, sqDist]

/-- **Lemma T′ with weights and an invariant set** (generalizes
`TubeLemmaStatement`): for one fixed `ρ` (absorbed into `Fe`, `Fp`, `Z`), if
the weighted radial speed `Σ_i wt_i (e_i − Z_i(p)) (F_{e,i} − Z_{p,i} F_p)` is positive at every
point of the weighted tube boundary `wsqDist wt e (Z p) = θ′²` with `p ∈ [0, p_max]` **and
`K e p`**, then a solution with `p(t) ∈ [0, p_max]` and `K (e t) (p t)` for all `t ≥ 0`, converging
to a point strictly inside the weighted tube, stays strictly inside for all `t ≥ 0`. -/
def TubeLemmaKStatement : Prop :=
  ∀ (m : ℕ) (wt : Fin m → ℝ) (K : (Fin m → ℝ) → ℝ → Prop) (Fe : (Fin m → ℝ) → ℝ → Fin m → ℝ)
    (Fp : (Fin m → ℝ) → ℝ → ℝ) (Z Zp : ℝ → Fin m → ℝ) (pmax θ' : ℝ),
    (∀ p i, HasDerivAt (fun q => Z q i) (Zp p i) p) →
    (∀ p ∈ Icc 0 pmax, ∀ e : Fin m → ℝ, K e p → wsqDist wt e (Z p) = θ' ^ 2 →
      0 < ∑ i, wt i * ((e i - Z p i) * (Fe e p i - Zp p i * Fp e p))) →
    ∀ (e : ℝ → Fin m → ℝ) (p : ℝ → ℝ) (estar : Fin m → ℝ) (pstar : ℝ),
    (∀ i, ContinuousOn (fun t => e t i) (Ici 0)) → ContinuousOn p (Ici 0) →
    (∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => e s i) (Fe (e t) (p t) i) (Ici t) t) →
    (∀ t, 0 ≤ t → HasDerivWithinAt p (Fp (e t) (p t)) (Ici t) t) →
    (∀ t, 0 ≤ t → p t ∈ Icc 0 pmax) →
    (∀ t, 0 ≤ t → K (e t) (p t)) →
    (∀ i, Tendsto (fun t => e t i) atTop (𝓝 (estar i))) → Tendsto p atTop (𝓝 pstar) →
    wsqDist wt estar (Z pstar) < θ' ^ 2 →
    ∀ t, 0 ≤ t → wsqDist wt (e t) (Z (p t)) < θ' ^ 2

/-- Right derivative of the weighted squared distance along a solution:
`d/dt Σ wt_i (e_i − Z_i(p))² = Σ_i wt_i · 2 (e_i − Z_i(p)) (F_{e,i} − Z_{p,i} F_p)`. -/
theorem hasDeriv_wsqDist {m : ℕ} (wt : Fin m → ℝ) {Fe : (Fin m → ℝ) → ℝ → Fin m → ℝ}
    {Fp : (Fin m → ℝ) → ℝ → ℝ} {Z Zp : ℝ → Fin m → ℝ} {e : ℝ → Fin m → ℝ} {p : ℝ → ℝ} {t : ℝ}
    (hZ : ∀ p i, HasDerivAt (fun q => Z q i) (Zp p i) p)
    (he : ∀ i, HasDerivWithinAt (fun s => e s i) (Fe (e t) (p t) i) (Ici t) t)
    (hp : HasDerivWithinAt p (Fp (e t) (p t)) (Ici t) t) :
    HasDerivWithinAt (fun s => wsqDist wt (e s) (Z (p s)))
      (∑ i, wt i * (2 * ((e t i - Z (p t) i) * (Fe (e t) (p t) i - Zp (p t) i * Fp (e t) (p t)))))
      (Ici t) t := by
  unfold wsqDist
  refine HasDerivWithinAt.fun_sum fun i _ => ?_
  have hc := (hZ (p t) i).comp_hasDerivWithinAt t hp
  have := (((he i).sub hc).pow 2).const_mul (wt i)
  convert this using 1
  · funext s; simp [Function.comp_def]
  · simp only [Function.comp_def, Pi.sub_apply, Nat.cast_ofNat]; ring

/-- **Lemma T′ with weights and an invariant set** (`TubeLemmaKStatement`): the proof of
`tubeLemma`, with the boundary
repulsion used only at the last-exit point, which lies in `K` because the whole path does. -/
theorem tubeLemmaK : TubeLemmaKStatement := by
  intro m wt K Fe Fp Z Zp pmax θ' hZ hbd e p estar pstar hec hpc hed hpd hpr hK hel hpl hlim t₀
    ht₀
  set N : ℝ → ℝ := fun s => wsqDist wt (e s) (Z (p s)) with hN
  have hZc : ∀ i, Continuous fun q => Z q i := fun i =>
    continuous_iff_continuousAt.2 fun q => (hZ q i).continuousAt
  -- `N` is continuous on `[0, ∞)` and tends to `N* < θ′²`.
  have hNc : ContinuousOn N (Ici 0) := by
    have := continuousOn_finsetSum (Finset.univ : Finset (Fin m))
      (f := fun i s => wt i * (e s i - Z (p s) i) ^ 2) (t := Ici 0)
      fun i _ => continuousOn_const.mul (((hec i).sub ((hZc i).comp_continuousOn hpc)).pow 2)
    simpa [hN, wsqDist] using this
  have hNl : Tendsto N atTop (𝓝 (wsqDist wt estar (Z pstar))) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin m))
      (f := fun i s => wt i * (e s i - Z (p s) i) ^ 2)
      (a := fun i => wt i * (estar i - Z pstar i) ^ 2)
      fun i _ => ((hel i).sub (((hZc i).tendsto pstar).comp hpl)).pow 2 |>.const_mul (wt i)
    simpa [hN, wsqDist] using this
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
    have hd := hasDeriv_wsqDist wt (Fe := Fe) (Fp := Fp) hZ (hed t ht0) (hpd t ht0)
    have hpos := hbd (p t) (hpr t ht0) (e t) (hK t ht0) heq
    have hnp := RevealingRR.rderiv_nonpos hd
      (hev.mono fun x hx => show N x ≤ N t by rw [heq]; exact hx.le)
    have h2 : ∑ i, wt i * (2 * ((e t i - Z (p t) i) * (Fe (e t) (p t) i - Zp (p t) i *
        Fp (e t) (p t)))) = 2 * ∑ i, wt i * ((e t i - Z (p t) i) * (Fe (e t) (p t) i -
        Zp (p t) i * Fp (e t) (p t))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; ring
    rw [h2] at hnp
    linarith
  · -- left step: continuity of `N` at `t > 0`
    intro t ht hPt
    have hca : ContinuousAt N t := (hNc t (le_of_lt ht.1)).continuousAt (Ici_mem_nhds ht.1)
    have hmem : {x | N x < θ' ^ 2} ∈ 𝓝 t := hca.preimage_mem_nhds (Iio_mem_nhds hPt)
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hmem
    refine ⟨ε, hε, fun x hx => hball ?_⟩
    rw [Real.closedBall_eq_Icc]
    exact ⟨hx.1, by linarith [hx.2]⟩

/-- `TubeLemmaKStatement` contains `TubeLemmaStatement` (unit weights, `K = True`): `tubeLemmaK`
is a generalization of `tubeLemma`. -/
theorem tubeLemma_of_tubeLemmaK (h : TubeLemmaKStatement) : TubeLemmaStatement := by
  intro m Fe Fp Z Zp pmax θ' hZ hbd e p estar pstar hec hpc hed hpd hpr hel hpl hlim t ht
  have key := h m (fun _ => 1) (fun _ _ => True) Fe Fp Z Zp pmax θ' hZ
    (fun q hq e' _ he' => by
      rw [wsqDist_one] at he'
      simpa using hbd q hq e' he')
    e p estar pstar hec hpc hed hpd hpr (fun _ _ => trivial) hel hpl (by rwa [wsqDist_one]) t ht
  rwa [wsqDist_one] at key

/-- **Two faces** (the product tube of the pair system): if the first
(weighted) face `wsqDist wt₁ e (Z p) < θ₁²` holds along the path, and the second face is repulsive
on its boundary wherever the first face holds and `K e p`, then the second face holds along the
path too (`tubeLemmaK` with the invariant set `{first face} ∩ K`). -/
theorem tubeLemmaK_two_faces {m : ℕ} {wt₁ wt₂ : Fin m → ℝ} {K : (Fin m → ℝ) → ℝ → Prop}
    {Fe : (Fin m → ℝ) → ℝ → Fin m → ℝ} {Fp : (Fin m → ℝ) → ℝ → ℝ} {Z Zp : ℝ → Fin m → ℝ}
    {pmax θ₁ θ₂ : ℝ} (hZ : ∀ p i, HasDerivAt (fun q => Z q i) (Zp p i) p)
    (hbd₂ : ∀ p ∈ Icc 0 pmax, ∀ e : Fin m → ℝ, wsqDist wt₁ e (Z p) < θ₁ ^ 2 → K e p →
      wsqDist wt₂ e (Z p) = θ₂ ^ 2 →
      0 < ∑ i, wt₂ i * ((e i - Z p i) * (Fe e p i - Zp p i * Fp e p)))
    {e : ℝ → Fin m → ℝ} {p : ℝ → ℝ} {estar : Fin m → ℝ} {pstar : ℝ}
    (hec : ∀ i, ContinuousOn (fun t => e t i) (Ici 0)) (hpc : ContinuousOn p (Ici 0))
    (hed : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => e s i) (Fe (e t) (p t) i) (Ici t) t)
    (hpd : ∀ t, 0 ≤ t → HasDerivWithinAt p (Fp (e t) (p t)) (Ici t) t)
    (hpr : ∀ t, 0 ≤ t → p t ∈ Icc 0 pmax)
    (h₁ : ∀ t, 0 ≤ t → wsqDist wt₁ (e t) (Z (p t)) < θ₁ ^ 2) (hK : ∀ t, 0 ≤ t → K (e t) (p t))
    (hel : ∀ i, Tendsto (fun t => e t i) atTop (𝓝 (estar i))) (hpl : Tendsto p atTop (𝓝 pstar))
    (hlim : wsqDist wt₂ estar (Z pstar) < θ₂ ^ 2) :
    ∀ t, 0 ≤ t → wsqDist wt₂ (e t) (Z (p t)) < θ₂ ^ 2 :=
  tubeLemmaK m wt₂ (fun e q => wsqDist wt₁ e (Z q) < θ₁ ^ 2 ∧ K e q) Fe Fp Z Zp pmax θ₂ hZ
    (fun q hq e' hK' he' => hbd₂ q hq e' hK'.1 hK'.2 he') e p estar pstar hec hpc hed hpd hpr
    (fun t ht => ⟨h₁ t ht, hK t ht⟩) hel hpl hlim

end RevealingRR.Tube
