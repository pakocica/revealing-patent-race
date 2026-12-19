import RevealingRR.TubeLemmaK

/-!
# The `w` face of the pair (secant) tube, model-free

Two branches `E₁ = E(ρ₁, ·)` on `[0, P₁)` and `E₂ = E(ρ₂, ·)` on `[0, P₂)` (`P_k` the critical
beliefs, `h = ρ₂ − ρ₁ > 0`), synchronised by the **normalised belief** `u = p/P_k ∈ [0, 1)`, give
the difference quotient `w(u) = (E₂(u P₂) − E₁(u P₁))/h` (the divided difference in `ρ` of the
starting efforts at `u = 0`, used for the root boxes of N1, N3: `nlem:singleCrossing`, Proposition 8
`nprop:alleq`). Along a time path `u(t)` (in the application: the belief path of the `ρ₁` branch
from `p̂ = 0`, `u = p₁/P₁`, `u̇ = F^p/P₁ > 0`), `w` solves
`ẇ = φ(u) · ((P₂ Ŝ₂(w, u) − P₁ S₁(u P₁))/h)`, where `S₁` is the slope of branch 1 and
`Ŝ₂(w, u) = F/F^p` of system 2 at `E₁(u P₁) + h w`, which is `E₂(u P₂)` on the path. So `w` solves
an equation in `(w, u)` alone, and the tube lemma with an invariant set (`Tube.tubeLemmaK`;
`K` = "`u < 1` and `F^p > 0` at `E₁(u P₁) + h w`") applies.

`wface_tube` is that application: the boundary repulsion is a hypothesis (`hbd`, proved per system
from polynomial inequalities on the clock-1 cube); the clock-1 face (branch 1
with its slopes in a cube) enters only through `hbd`, pointwise in `u`.
-/

namespace RevealingRR.Tube

open Set Filter Topology

/-- **The `w` face of the pair tube** (model-free): branch `E₁` with right derivatives `S₁` on
`[0, P₁)`, branch `E₂` of the field `(F, F^p)` with `F^p > 0` on `[0, P₂)`, both with limits at
their critical beliefs, and a time path `u(t) ∈ [0, 1)`, `u̇ = φ(u) > 0`, `u → 1`. If the radial
speed of `w ↦ (P₂ Ŝ₂(w, u) − P₁ S₁(u P₁))/h` relative to the centre `Zw(u)` is positive on the
sphere `|w − Zw(u)| = θ` wherever `u < 1` and `F^p(E₁(u P₁) + h w, u P₂) > 0` (`hbd`), and the
limit `(e₂* − e₁*)/h` is strictly inside the tube at `u = 1` (`hlim`), then the whole difference
quotient path stays strictly inside: `|w(u(t)) − Zw(u(t))| < θ` for all `t ≥ 0`. -/
theorem wface_tube {m : ℕ} {F : (Fin m → ℝ) → ℝ → Fin m → ℝ} {Fp : (Fin m → ℝ) → ℝ → ℝ}
    {E₁ E₂ S₁ Zw Zw' : ℝ → Fin m → ℝ} {u φ : ℝ → ℝ} {P₁ P₂ h θ : ℝ} {e₁s e₂s : Fin m → ℝ}
    (hh : 0 < h) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hZ : ∀ v i, HasDerivAt (fun x => Zw x i) (Zw' v i) v)
    (hE₁ : ∀ q ∈ Ico 0 P₁, ∀ i, HasDerivWithinAt (fun r => E₁ r i) (S₁ q i) (Ici 0) q)
    (hE₂ : ∀ q ∈ Ico 0 P₂, ∀ i,
      HasDerivWithinAt (fun r => E₂ r i) (F (E₂ q) q i / Fp (E₂ q) q) (Ici 0) q)
    (hFp₂ : ∀ q ∈ Ico 0 P₂, 0 < Fp (E₂ q) q)
    (hE₁l : ∀ i, Tendsto (fun r => E₁ r i) (𝓝[<] P₁) (𝓝 (e₁s i)))
    (hE₂l : ∀ i, Tendsto (fun r => E₂ r i) (𝓝[<] P₂) (𝓝 (e₂s i)))
    (huc : ContinuousOn u (Ici 0)) (hu : ∀ t, 0 ≤ t → HasDerivWithinAt u (φ (u t)) (Ici t) t)
    (hu01 : ∀ t, 0 ≤ t → 0 ≤ u t ∧ u t < 1) (hul : Tendsto u atTop (𝓝 1))
    (hφ : ∀ v ∈ Ico (0 : ℝ) 1, 0 < φ v)
    (hbd : ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin m → ℝ, 0 < Fp (E₁ (v * P₁) + h • w) (v * P₂) →
      ∑ i, (w i - Zw v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw v i) * ((P₂ * (F (E₁ (v * P₁) + h • w) (v * P₂) i /
        Fp (E₁ (v * P₁) + h • w) (v * P₂)) - P₁ * S₁ (v * P₁) i) / h - Zw' v i))
    (hlim : ∑ i, ((e₂s i - e₁s i) / h - Zw 1 i) ^ 2 < θ ^ 2) :
    ∀ t, 0 ≤ t → ∑ i, ((E₂ (u t * P₂) i - E₁ (u t * P₁) i) / h - Zw (u t) i) ^ 2 < θ ^ 2 := by
  -- the state `w(t)` and its field `Fw(w, v)` in `(w, v)` alone
  set w : ℝ → Fin m → ℝ := fun t i => (E₂ (u t * P₂) i - E₁ (u t * P₁) i) / h with hw
  set Fw : (Fin m → ℝ) → ℝ → Fin m → ℝ := fun x v i =>
    (P₂ * (F (E₁ (v * P₁) + h • x) (v * P₂) i / Fp (E₁ (v * P₁) + h • x) (v * P₂)) -
      P₁ * S₁ (v * P₁) i) / h * φ v with hFw
  -- on the path, `E₁(u P₁) + h w = E₂(u P₂)`
  have he₂ : ∀ t, E₁ (u t * P₁) + h • w t = E₂ (u t * P₂) := fun t => by
    funext i
    simp only [hw, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hq₁ : ∀ t, 0 ≤ t → u t * P₁ ∈ Ico 0 P₁ := fun t ht =>
    ⟨mul_nonneg (hu01 t ht).1 hP₁.le, by nlinarith [(hu01 t ht).2]⟩
  have hq₂ : ∀ t, 0 ≤ t → u t * P₂ ∈ Ico 0 P₂ := fun t ht =>
    ⟨mul_nonneg (hu01 t ht).1 hP₂.le, by nlinarith [(hu01 t ht).2]⟩
  -- derivatives of `E_k(u(t) P_k)` by the chain rule
  have hmaps : ∀ {P : ℝ}, 0 < P → ∀ t, 0 ≤ t → MapsTo (fun s => u s * P) (Ici t) (Ici 0) :=
    fun hP t ht s hs => mem_Ici.2 (mul_nonneg (hu01 s (ht.trans hs)).1 hP.le)
  have hdE₁ : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => E₁ (u s * P₁) i)
      (S₁ (u t * P₁) i * (φ (u t) * P₁)) (Ici t) t := fun t ht i => by
    have h := (hE₁ _ (hq₁ t ht) i).comp t ((hu t ht).mul_const P₁) (hmaps hP₁ t ht)
    exact h
  have hdE₂ : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => E₂ (u s * P₂) i)
      (F (E₂ (u t * P₂)) (u t * P₂) i / Fp (E₂ (u t * P₂)) (u t * P₂) * (φ (u t) * P₂))
      (Ici t) t := fun t ht i => by
    have h := (hE₂ _ (hq₂ t ht) i).comp t ((hu t ht).mul_const P₂) (hmaps hP₂ t ht)
    exact h
  have hdw : ∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => w s i) (Fw (w t) (u t) i) (Ici t) t := by
    intro t ht i
    have := ((hdE₂ t ht i).sub (hdE₁ t ht i)).div_const h
    refine this.congr_deriv ?_
    simp only [hFw, he₂ t]
    ring
  -- continuity of `w` and of `u`
  have hcE : ∀ {E : ℝ → Fin m → ℝ} {S : ℝ → Fin m → ℝ} {P : ℝ}, 0 < P →
      (∀ q ∈ Ico 0 P, ∀ i, HasDerivWithinAt (fun r => E r i) (S q i) (Ici 0) q) →
      ∀ i, ContinuousOn (fun s => E (u s * P) i) (Ici 0) := by
    intro E S P hP hd i t ht
    have hq : u t * P ∈ Ico 0 P :=
      ⟨mul_nonneg (hu01 t ht).1 hP.le, by nlinarith [(hu01 t ht).2]⟩
    have hf : ContinuousWithinAt (fun s => u s * P) (Ici 0) t :=
      (huc t ht).mul continuousWithinAt_const
    have h := ((hd _ hq i).continuousWithinAt).comp (f := fun s => u s * P) (x := t) hf
      (fun s hs => mem_Ici.2 (mul_nonneg (hu01 s (mem_Ici.1 hs)).1 hP.le))
    exact h
  have hwc : ∀ i, ContinuousOn (fun t => w t i) (Ici 0) := fun i =>
    ((hcE hP₂ hE₂ i).sub (hcE hP₁ hE₁ i)).div_const h
  -- the limit of `w`
  have hlu : ∀ P : ℝ, 0 < P → Tendsto (fun t => u t * P) atTop (𝓝[<] P) := fun P hP =>
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hul.mul_const P,
      eventually_atTop.2 ⟨0, fun t ht => by
        change u t * P < P; nlinarith [(hu01 t ht).2]⟩⟩
  have hwl : ∀ i, Tendsto (fun t => w t i) atTop (𝓝 ((e₂s i - e₁s i) / h)) := fun i =>
    (((hE₂l i).comp (hlu P₂ hP₂)).sub ((hE₁l i).comp (hlu P₁ hP₁))).div_const h
  -- Lemma T′ with weights `1` and the invariant set `{u < 1, F^p > 0 at E₁(u P₁) + h w}`
  have key := tubeLemmaK m (fun _ => 1)
    (fun x v => v < 1 ∧ 0 < Fp (E₁ (v * P₁) + h • x) (v * P₂)) Fw (fun _ v => φ v) Zw Zw' 1 θ hZ
    (fun v hv x hK hx => by
      have hv' : v ∈ Ico (0 : ℝ) 1 := ⟨hv.1, hK.1⟩
      have hb := hbd v hv' x hK.2 (by simpa [wsqDist] using hx)
      have : ∑ i, (1 : ℝ) * ((x i - Zw v i) * (Fw x v i - Zw' v i * φ v)) =
          φ v * ∑ i, (x i - Zw v i) * ((P₂ * (F (E₁ (v * P₁) + h • x) (v * P₂) i /
            Fp (E₁ (v * P₁) + h • x) (v * P₂)) - P₁ * S₁ (v * P₁) i) / h - Zw' v i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hFw]
        ring
      rw [this]
      exact mul_pos (hφ v hv') hb)
    w u (fun i => (e₂s i - e₁s i) / h) 1 hwc huc hdw hu
    (fun t ht => ⟨(hu01 t ht).1, (hu01 t ht).2.le⟩)
    (fun t ht => ⟨(hu01 t ht).2, by rw [he₂ t]; exact hFp₂ _ (hq₂ t ht)⟩)
    hwl hul (by simpa [wsqDist] using hlim)
  intro t ht
  simpa [wsqDist, hw] using key t ht

/-- **The `w` face of the pair tube for two branches** (model-free): `wface_tube`
with the dummy clock `u(t) = 1 − e^{−t}` (`u̇ = 1 − u`). Time plays no role:
the conclusion is about the two branch functions only, at every normalised belief `v ∈ [0, 1)`;
at `v = 0` it encloses the divided difference `(E₂(0) − E₁(0))/h` of the starting efforts (the input
`DDAtZero` of `RootBox.hN1Pair_of_DD`, `hN3Pair_of_DD`; N1, N3, `nlem:singleCrossing`). -/
theorem wface_branch {m : ℕ} {F : (Fin m → ℝ) → ℝ → Fin m → ℝ} {Fp : (Fin m → ℝ) → ℝ → ℝ}
    {E₁ E₂ S₁ Zw Zw' : ℝ → Fin m → ℝ} {P₁ P₂ h θ : ℝ} {e₁s e₂s : Fin m → ℝ}
    (hh : 0 < h) (hP₁ : 0 < P₁) (hP₂ : 0 < P₂)
    (hZ : ∀ v i, HasDerivAt (fun x => Zw x i) (Zw' v i) v)
    (hE₁ : ∀ q ∈ Ico 0 P₁, ∀ i, HasDerivWithinAt (fun r => E₁ r i) (S₁ q i) (Ici 0) q)
    (hE₂ : ∀ q ∈ Ico 0 P₂, ∀ i,
      HasDerivWithinAt (fun r => E₂ r i) (F (E₂ q) q i / Fp (E₂ q) q) (Ici 0) q)
    (hFp₂ : ∀ q ∈ Ico 0 P₂, 0 < Fp (E₂ q) q)
    (hE₁l : ∀ i, Tendsto (fun r => E₁ r i) (𝓝[<] P₁) (𝓝 (e₁s i)))
    (hE₂l : ∀ i, Tendsto (fun r => E₂ r i) (𝓝[<] P₂) (𝓝 (e₂s i)))
    (hbd : ∀ v ∈ Ico (0 : ℝ) 1, ∀ w : Fin m → ℝ, 0 < Fp (E₁ (v * P₁) + h • w) (v * P₂) →
      ∑ i, (w i - Zw v i) ^ 2 = θ ^ 2 →
      0 < ∑ i, (w i - Zw v i) * ((P₂ * (F (E₁ (v * P₁) + h • w) (v * P₂) i /
        Fp (E₁ (v * P₁) + h • w) (v * P₂)) - P₁ * S₁ (v * P₁) i) / h - Zw' v i))
    (hlim : ∑ i, ((e₂s i - e₁s i) / h - Zw 1 i) ^ 2 < θ ^ 2) :
    ∀ v ∈ Ico (0 : ℝ) 1, ∑ i, ((E₂ (v * P₂) i - E₁ (v * P₁) i) / h - Zw v i) ^ 2 < θ ^ 2 := by
  set u : ℝ → ℝ := fun t => 1 - Real.exp (-t) with hu
  have key := wface_tube (φ := fun v => 1 - v) (u := u) hh hP₁ hP₂ hZ hE₁ hE₂ hFp₂ hE₁l hE₂l
    (by fun_prop)
    (fun t _ => by
      have := ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).const_sub 1
      refine this.hasDerivWithinAt.congr_deriv ?_
      simp [hu])
    (fun t ht => ⟨by simp only [hu, sub_nonneg, Real.exp_le_one_iff, neg_nonpos]; exact ht,
      by simp only [hu]; linarith [Real.exp_pos (-t)]⟩)
    (by
      have h0 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero
      simpa [hu] using h0.const_sub (1 : ℝ))
    (fun v hv => by linarith [hv.2]) hbd hlim
  intro v hv
  have hv1 : 0 < 1 - v := by linarith [hv.2]
  have ht : 0 ≤ -Real.log (1 - v) := by
    rw [neg_nonneg]; exact Real.log_nonpos hv1.le (by linarith [hv.1])
  have huv : u (-Real.log (1 - v)) = v := by
    simp only [hu, neg_neg, Real.exp_log hv1]; ring
  simpa [huv] using key _ ht

end RevealingRR.Tube
