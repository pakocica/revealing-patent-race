import RevealingRR.CertCheck
import RevealingRR.N7bRhoXTube
import RevealingRR.N6Interface

/-!
# CertCheckFam: from checked goals to the interface inequality families

For every field of a certificate, the generated data provide one or two `Goal`s whose real
meaning `Goal.holds` is **definitionally** the hypothesis `H` of the matching `…_of` theorem
below at the field's data (so the per-field proof is `…_of … (fun … => checkG_sound … chk _ henv)`,
the reification being checked by `exact`, i.e. by `rfl`).

Families: `SepIneq`, `DPosIneq` (bounded `K`), `VJuncIneq`, `CJuncIneq`, `VJuncIneq1`,
`VRegionIneq`, `VRegionIneq1`, `CRegionIneq`, `CMVTIneq`, `SigmaZeroIneq`, `SourceDecIneq`,
`SourceDecIneq1`, `NPosIneq`, `NNegIneq`, `IPosIneq`, `INegIneq`, `N6.HazIneq`, `N6.DPosIneq`,
`N6.J3Ineq`, the five cube fields of `RhoXIneqs`, and `DNegIneq`, `F2bIneq`, `N4Ineq`, `EtaIneq`,
`DPhiIneq`, `PhiIneq`. Not here: unbounded `K` (chart `s = 1/(1 + ρ)`, not `rfl`), the root-box
families (divided differences), the tube fields.

Each `…_of` theorem turns such a hypothesis, quantified over a box of
* `ρ ∈ [a, b]` (with `K ⊆ [a, b]`),
* belief parameters `t ∈ [0, 1]` (`p = lo ρ + t (hi ρ − lo ρ)`),
* cube coordinates `η_i ∈ [−1, 1]` (`δ_i = θ(ρ) η_i`; also when `θ(ρ) = 0`),

into the interface `Prop` (`N7bTubeInterface.lean`, `N7bRhoXTube.lean`, `N6Interface.lean`,
`TubeInterface.lean`). Strict atoms `0 < e` stand in for non-strict ones; an implication `A → B`
is either dropped (`B` checked on the closed range) or a disjunct (`¬A ∨ B`); the junction premise
`x 0 = y 0` is used by substitution, with the vacuity disjunct `|Z_S0 − Z_A0| > θ_S + θ_A`.

No kernel computation here.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.Fam

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT

/-! ## 1. Changes of variables -/

/-- A cube coordinate: `|d| ≤ θ` gives `d/θ ∈ [−1, 1]` and `θ (d/θ) = d` (also for `θ = 0`). -/
theorem cube_eta {θ d : ℝ} (h : |d| ≤ θ) : d / θ ∈ Icc (-1 : ℝ) 1 ∧ θ * (d / θ) = d := by
  rcases eq_or_lt_of_le ((abs_nonneg d).trans h) with h0 | h0
  · rw [← h0] at h ⊢
    have hd : d = 0 := abs_nonpos_iff.1 h
    subst hd; norm_num
  · refine ⟨⟨?_, ?_⟩, by field_simp⟩
    · rw [le_div_iff₀ h0]; linarith [neg_abs_le d]
    · rw [div_le_iff₀ h0]; linarith [le_abs_self d]

/-- An affine belief parameter: `p ∈ [lo, hi]` is `lo + t (hi − lo)` with `t ∈ [0, 1]`. -/
theorem param {lo hi p : ℝ} (h : p ∈ Icc lo hi) :
    (p - lo) / (hi - lo) ∈ Icc (0 : ℝ) 1 ∧ lo + (p - lo) / (hi - lo) * (hi - lo) = p := by
  rcases eq_or_lt_of_le (h.1.trans h.2) with he | hlt
  · have hp : p = lo := le_antisymm (he ▸ h.2) h.1
    subst hp; norm_num
  · have hd : 0 < hi - lo := sub_pos.2 hlt
    refine ⟨⟨div_nonneg (by linarith [h.1]) hd.le, ?_⟩, ?_⟩
    · rw [div_le_one hd]; linarith [h.2]
    · field_simp; ring

/-- `min`, `max` as the checker writes them. -/
theorem min_eq_abs (u v : ℝ) : min u v = (u + v - |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

theorem max_eq_abs (u v : ℝ) : max u v = (u + v + |u - v|) / 2 := by
  rcases le_total u v with h | h
  · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring

/-! ## 2. Generic boxes: a belief range, one or two cubes -/

/-- A belief range, no cube. -/
theorem range_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (lo hi : ℝ → ℝ)
    (P : ℝ → ℝ → Prop)
    (H : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 → P ρ (lo ρ + t * (hi ρ - lo ρ))) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), P ρ p := by
  intro ρ hρ p hp
  obtain ⟨ht, hpt⟩ := param hp
  have key := H ρ _ (hK ρ hρ) ht
  rwa [hpt] at key

/-- A belief range and one cube around the centre `c`. -/
theorem cube_of {m : ℕ} {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b)
    (c : TubeCenter m) (θ lo hi : ℝ → ℝ) (P : ℝ → ℝ → (Fin m → ℝ) → Prop)
    (H : ∀ (ρ t : ℝ) (η : Fin m → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      P ρ (lo ρ + t * (hi ρ - lo ρ)) (fun i => c.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θ ρ * η i)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ δ : Fin m → ℝ, (∀ i, |δ i| ≤ θ ρ) →
      P ρ p (c.Z p ρ + δ) := by
  intro ρ hρ p hp δ hδ
  obtain ⟨ht, hpt⟩ := param hp
  have key := H ρ _ (fun i => δ i / θ ρ) (hK ρ hρ) ht (fun i => (cube_eta (hδ i)).1)
  have e : ∀ i, θ ρ * (δ i / θ ρ) = δ i := fun i => (cube_eta (hδ i)).2
  simp only [hpt, e] at key
  exact key

/-- One cube around the centre at a fixed belief `pf ρ`. -/
theorem cubeAt_of {m : ℕ} {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b)
    (c : TubeCenter m) (θ pf : ℝ → ℝ) (P : ℝ → (Fin m → ℝ) → Prop)
    (H : ∀ (ρ : ℝ) (η : Fin m → ℝ), ρ ∈ Icc a b → (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      P ρ (fun i => c.Z (pf ρ) ρ i + θ ρ * η i)) :
    ∀ ρ ∈ K, ∀ δ : Fin m → ℝ, (∀ i, |δ i| ≤ θ ρ) → P ρ (c.Z (pf ρ) ρ + δ) := by
  intro ρ hρ δ hδ
  have key := H ρ (fun i => δ i / θ ρ) (hK ρ hρ) (fun i => (cube_eta (hδ i)).1)
  have e : ∀ i, θ ρ * (δ i / θ ρ) = δ i := fun i => (cube_eta (hδ i)).2
  simp only [e] at key
  exact key

/-- A belief range and two cubes (S and A centres, independent radii). -/
theorem cube2_of {mS mA : ℕ} {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b)
    (cS : TubeCenter mS) (cA : TubeCenter mA) (θS θA lo hi : ℝ → ℝ)
    (P : ℝ → ℝ → (Fin mS → ℝ) → (Fin mA → ℝ) → Prop)
    (H : ∀ (ρ t : ℝ) (ηS : Fin mS → ℝ) (ηA : Fin mA → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      P ρ (lo ρ + t * (hi ρ - lo ρ))
        (fun i => cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θA ρ * ηA i)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (lo ρ) (hi ρ), ∀ (δS : Fin mS → ℝ) (δA : Fin mA → ℝ),
      (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) → P ρ p (cS.Z p ρ + δS) (cA.Z p ρ + δA) := by
  intro ρ hρ p hp δS δA hδS hδA
  obtain ⟨ht, hpt⟩ := param hp
  have key := H ρ _ (fun i => δS i / θS ρ) (fun i => δA i / θA ρ) (hK ρ hρ) ht
    (fun i => (cube_eta (hδS i)).1) (fun i => (cube_eta (hδA i)).1)
  have eS : ∀ i, θS ρ * (δS i / θS ρ) = δS i := fun i => (cube_eta (hδS i)).2
  have eA : ∀ i, θA ρ * (δA i / θA ρ) = δA i := fun i => (cube_eta (hδA i)).2
  simp only [hpt, eS, eA] at key
  exact key

/-- The vacuity disjunct of a junction: if `x 0 = y 0` on the two cubes, the centres are within
`θ_S + θ_A`. -/
theorem junc_vac {zS zA dS dA θS θA : ℝ} (hS : |dS| ≤ θS) (hA : |dA| ≤ θA)
    (h : zS + dS = zA + dA) : ¬ 0 < |zS - zA| - (θS + θA) := by
  have : zS - zA = dA - dS := by linarith
  rw [this, not_lt, sub_nonpos]
  calc |dA - dS| ≤ |dA| + |dS| := abs_sub _ _
    _ ≤ θS + θA := by linarith

/-! ## 3. N7(b) families (`N7bTubeInterface.lean` §3, §7) -/

/-- `SepIneq`, below `lo` (atom on `p = t lo ρ`). -/
def SepBelowGoal {mS mA : ℕ} (cS : TubeCenter (mS + 1)) (cA : TubeCenter (mA + 1)) (θS θA : ℝ → ℝ)
    (ρ p : ℝ) : Prop :=
  0 < cS.Z p ρ 0 - cA.Z p ρ 0 - (θS ρ + θA ρ)

/-- `SepIneq`, above `hi` (atom on `p = hi + t (phi − hi)`). -/
def SepAboveGoal {mS mA : ℕ} (cS : TubeCenter (mS + 1)) (cA : TubeCenter (mA + 1)) (θS θA : ℝ → ℝ)
    (ρ p : ℝ) : Prop :=
  0 < -(cS.Z p ρ 0 - cA.Z p ρ 0 + θS ρ + θA ρ)

/-- **`SepIneq`** from the two range goals. -/
theorem sep_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA lo hi phi : ℝ → ℝ)
    (Hb : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      SepBelowGoal cS cA θS θA ρ (0 + t * (lo ρ - 0)))
    (Ha : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      SepAboveGoal cS cA θS θA ρ (hi ρ + t * (phi ρ - hi ρ))) :
    SepIneq K cS cA θS θA lo hi phi := by
  intro ρ hρ p hp
  refine ⟨fun hlo => ?_, fun hhi => ?_⟩
  · have := range_of hK (fun _ => 0) lo (fun ρ p => SepBelowGoal cS cA θS θA ρ p) Hb ρ hρ p
      ⟨hp.1, hlo.le⟩
    exact sub_pos.1 this
  · have := range_of hK hi phi (fun ρ p => SepAboveGoal cS cA θS θA ρ p) Ha ρ hρ p ⟨hhi.le, hp.2⟩
    have h := neg_pos.1 this
    exact h

/-- `DPosIneq`: vacuous where `p > 0` and `ρ > ρ_S(p)`. -/
def DPosGoal (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ) (ρ p : ℝ) : Prop :=
  (0 < p ∧ 0 < ρ - Tube.rhoSq p) ∨ 0 < cS.Z p ρ 0 - cA.Z p ρ 0 - (θS ρ + θA ρ)

/-- **`DPosIneq`** (bounded `K`). -/
theorem dPos_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ)
    (H : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      DPosGoal cS cA θS θA ρ (0 + t * (phi ρ - 0))) :
    DPosIneq K cS cA θS θA phi := by
  intro ρ hρ p hp hpre
  rcases range_of hK (fun _ => 0) phi (fun ρ p => DPosGoal cS cA θS θA ρ p) H ρ hρ p hp
    with ⟨h0, h1⟩ | h
  · rcases hpre with h2 | h2
    · exact absurd h0 (by rw [h2]; exact lt_irrefl 0)
    · exact absurd h2 (not_le.2 (sub_pos.1 h1))
  · exact sub_pos.1 h

/-- The v0-barrier junction (`VJuncIneq`), `x 0 := y 0`. -/
def VJuncGoal (ρ p m pv zS0 zA0 θS θA : ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < |zS0 - zA0| - (θS + θA) ∨
    (0 < slackMS ρ p (y 0) (y 1) (y 2) (1 - y 0 - x 1) ∧
      0 < m * (p - pv) - ((1 - y 0 - x 1) - v0sS ρ p (y 0) (y 1)) ∧
      0 < GMS ρ p (y 0) (y 1) (y 2) (1 - y 0 - x 1))

/-- **`VJuncIneq`**. -/
theorem vJunc_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA lo hi pv m : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (ηS : Fin 2 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      VJuncGoal ρ (lo ρ + t * (hi ρ - lo ρ)) (m ρ) (pv ρ)
        (cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (θS ρ) (θA ρ)
        (fun i => cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θA ρ * ηA i)) :
    VJuncIneq K cS cA θS θA lo hi pv m := by
  intro ρ hρ p hp δS δA hδS hδA x y hxy
  have key := cube2_of hK cS cA θS θA lo hi
    (fun ρ p x y => VJuncGoal ρ p (m ρ) (pv ρ) (cS.Z p ρ 0) (cA.Z p ρ 0) (θS ρ) (θA ρ) x y) H
    ρ hρ p hp δS δA hδS hδA
  rcases key with hv | hc
  · exact absurd hv (junc_vac (hδS 0) (hδA 0) hxy)
  · have e : x 0 = y 0 := hxy
    simp only [x, y] at e ⊢
    rw [e]
    exact ⟨hc.1, sub_pos.1 hc.2.1, hc.2.2⟩

/-- The cone junction (`CJuncIneq`), `x 0 := y 0`. -/
def CJuncGoal (ρ p m zS0 zA0 θS θA : ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < |zS0 - zA0| - (θS + θA) ∨
    (0 < slackMS ρ p (y 0) (y 1) (y 2) (1 - y 0 - x 1) ∧
      0 < m * p - slackMS ρ p (y 0) (y 1) (y 2) (1 - y 0 - x 1) ∧
      0 < GMS ρ p (y 0) (y 1) (y 2) (1 - y 0 - x 1))

/-- **`CJuncIneq`**. -/
theorem cJunc_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA lo hi m : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (ηS : Fin 2 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      CJuncGoal ρ (lo ρ + t * (hi ρ - lo ρ)) (m ρ)
        (cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (θS ρ) (θA ρ)
        (fun i => cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θA ρ * ηA i)) :
    CJuncIneq K cS cA θS θA lo hi m := by
  intro ρ hρ p hp δS δA hδS hδA x y hxy
  have key := cube2_of hK cS cA θS θA lo hi
    (fun ρ p x y => CJuncGoal ρ p (m ρ) (cS.Z p ρ 0) (cA.Z p ρ 0) (θS ρ) (θA ρ) x y) H
    ρ hρ p hp δS δA hδS hδA
  rcases key with hv | hc
  · exact absurd hv (junc_vac (hδS 0) (hδA 0) hxy)
  · have e : x 0 = y 0 := hxy
    simp only [x, y] at e ⊢
    rw [e]
    exact ⟨hc.1, sub_pos.1 hc.2.1, hc.2.2⟩

/-- The stage-2 junction (`VJuncIneq1`), `x 0 := y 0`. -/
def VJunc1Goal (ρ p m pv zS0 zA0 θS θA : ℝ) (x : Fin 2 → ℝ) (y : Fin 6 → ℝ) : Prop :=
  0 < |zS0 - zA0| - (θS + θA) ∨
    (0 < slackMGS ρ p (y 0) (y 1) (y 3) (1 - y 0 - x 1) ∧
      0 < m * (p - pv) - ((1 - y 0 - x 1) - v0sS ρ p (y 0) (y 1)) ∧
      0 < GMGS ρ p (y 0) (y 1) (y 3) (1 - y 0 - x 1))

/-- **`VJuncIneq1`**. -/
theorem vJunc1_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (c : TubeCenter 6) (θS θ lo hi pv m : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (ηS : Fin 2 → ℝ) (η : Fin 6 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      VJunc1Goal ρ (lo ρ + t * (hi ρ - lo ρ)) (m ρ) (pv ρ)
        (cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (c.Z (lo ρ + t * (hi ρ - lo ρ)) ρ 0) (θS ρ) (θ ρ)
        (fun i => cS.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θS ρ * ηS i)
        (fun i => c.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θ ρ * η i)) :
    VJuncIneq1 K cS c θS θ lo hi pv m := by
  intro ρ hρ p hp δS δA hδS hδA x y hxy
  have key := cube2_of hK cS c θS θ lo hi
    (fun ρ p x y => VJunc1Goal ρ p (m ρ) (pv ρ) (cS.Z p ρ 0) (c.Z p ρ 0) (θS ρ) (θ ρ) x y) H
    ρ hρ p hp δS δA hδS hδA
  rcases key with hv | hc
  · exact absurd hv (junc_vac (hδS 0) (hδA 0) hxy)
  · have e : x 0 = y 0 := hxy
    simp only [x, y] at e ⊢
    rw [e]
    exact ⟨hc.1, sub_pos.1 hc.2.1, hc.2.2⟩

/-- The v0-barrier region (`VRegionIneq`); the crossing atom on the closed range (stronger). -/
def VRegionGoal (ρ m pv sg q : ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < sg * (y 2 - q * y 1) ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ q (y 0) (y 1) (y 2) ∧
    0 < crossVS ρ m pv q (y 0) (y 1) (y 2) ∧ 0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
    0 < e0cS ρ q (y 0) (y 1) - q * y 0 - m * (q - pv) * (dsdvS ρ q (y 0) (y 1) (y 2) + 1)

/-- **`VRegionIneq`**. -/
theorem vRegion_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA pv m hi sg : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      VRegionGoal ρ (m ρ) (pv ρ) (sg ρ) (pv ρ + t * (hi ρ - pv ρ))
        (fun i => cA.Z (pv ρ + t * (hi ρ - pv ρ)) ρ i + θA ρ * η i)) :
    VRegionIneq K cA θA pv m hi sg := by
  intro ρ hρ q hq δ hδ y
  have h := cube_of hK cA θA pv hi (fun ρ q y => VRegionGoal ρ (m ρ) (pv ρ) (sg ρ) q y) H
    ρ hρ q hq δ hδ
  exact ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- The stage-2 region (`VRegionIneq1`). -/
def VRegion1Goal (ρ m pv q : ℝ) (y : Fin 6 → ℝ) : Prop :=
  0 < y 1 - y 0 ∧ 0 < ZqGS q (y 0) (y 1) (y 3) ∧
    0 < crossVGS ρ m pv q (y 0) (y 1) (y 2) (y 3) (y 4) ∧ 0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
    0 < e0cS ρ q (y 0) (y 1) - q * y 0 - m * (q - pv) * (dsdvGS q (y 0) (y 1) (y 3) + 1)

/-- **`VRegionIneq1`**. -/
theorem vRegion1_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (c : TubeCenter 6)
    (θ pv m hi : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 6 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      VRegion1Goal ρ (m ρ) (pv ρ) (pv ρ + t * (hi ρ - pv ρ))
        (fun i => c.Z (pv ρ + t * (hi ρ - pv ρ)) ρ i + θ ρ * η i)) :
    VRegionIneq1 K c θ pv m hi := by
  intro ρ hρ q hq δ hδ y
  have h := cube_of hK c θ pv hi (fun ρ q y => VRegion1Goal ρ (m ρ) (pv ρ) q y) H ρ hρ q hq δ hδ
  exact ⟨h.1, h.2.1, fun _ => h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- The cone region (`CRegionIneq`): the interface conclusion verbatim. -/
def CRegionGoal (ρ m q : ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < y 2 - q * y 1 ∧ 0 < y 1 - y 0 ∧ 0 < MS ρ q y ∧
    0 < e0cS ρ q (y 0) (y 1) - q * y 0 ∧
    0 < e0cS ρ q (y 0) (y 1) - q * y 0 - m * q * (1 + 1 / dsdvS ρ q (y 0) (y 1) (y 2))

/-- **`CRegionIneq`**. -/
theorem cRegion_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA m hi : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      CRegionGoal ρ (m ρ) (0 + t * (hi ρ - 0))
        (fun i => cA.Z (0 + t * (hi ρ - 0)) ρ i + θA ρ * η i)) :
    CRegionIneq K cA θA m hi := fun ρ hρ q hq δ hδ =>
  cube_of hK cA θA (fun _ => 0) hi (fun ρ q y => CRegionGoal ρ (m ρ) q y) H ρ hρ q hq δ hδ

/-- **`CMVTIneq`**: `q = t₁ hi`, `ξ = t₂ q`, two cubes around the same centre. -/
theorem cMVT_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA m hi : ℝ → ℝ)
    (H : ∀ (ρ t₁ t₂ : ℝ) (η η' : Fin 3 → ℝ), ρ ∈ Icc a b → t₁ ∈ Icc (0 : ℝ) 1 →
      t₂ ∈ Icc (0 : ℝ) 1 → (∀ i, η i ∈ Icc (-1 : ℝ) 1) → (∀ i, η' i ∈ Icc (-1 : ℝ) 1) →
      0 < WcMVTS ρ (m ρ) (0 + t₁ * (hi ρ - 0)) (0 + t₂ * ((0 + t₁ * (hi ρ - 0)) - 0))
        (fun i => cA.Z (0 + t₁ * (hi ρ - 0)) ρ i + θA ρ * η i)
        (fun i => cA.Z (0 + t₂ * ((0 + t₁ * (hi ρ - 0)) - 0)) ρ i + θA ρ * η' i)) :
    CMVTIneq K cA θA m hi := by
  intro ρ hρ q hq ξ hξ δ δ' hδ hδ'
  obtain ⟨ht₁, hq'⟩ := param (lo := 0) (hi := hi ρ) ⟨hq.1.le, hq.2⟩
  obtain ⟨ht₂, hξ'⟩ := param (lo := 0) (hi := q) hξ
  have key := H ρ _ _ (fun i => δ i / θA ρ) (fun i => δ' i / θA ρ) (hK ρ hρ) ht₁ ht₂
    (fun i => (cube_eta (hδ i)).1) (fun i => (cube_eta (hδ' i)).1)
  have e : ∀ i, θA ρ * (δ i / θA ρ) = δ i := fun i => (cube_eta (hδ i)).2
  have e' : ∀ i, θA ρ * (δ' i / θA ρ) = δ' i := fun i => (cube_eta (hδ' i)).2
  simp only [hq', e, e'] at key
  simp only [hξ'] at key
  exact key

/-- **`SigmaZeroIneq`** (`F234Interface`; cube at `p = 0`). -/
theorem sigmaZero_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      0 < sigmaI ρ (cA.Z 0 ρ 0 + θA ρ * η 0) (cA.Z 0 ρ 1 + θA ρ * η 1)) :
    SigmaZeroIneq K cA θA := fun ρ hρ δ hδ =>
  cubeAt_of hK cA θA (fun _ => 0) (fun ρ y => 0 < sigmaI ρ (y 0) (y 1)) H ρ hρ δ hδ

/-- The source decision (`SourceDecIneq`): `≠ 0` as two strict atoms, `G_crit ≤ 0` strict. -/
def SourceDecGoal (ρ p : ℝ) (y : Fin 3 → ℝ) : Prop :=
  (0 < NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p ∨
      0 < -NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p) ∨
    0 < -NumericalReductions.Gcrit ρ (y 0) (y 1) p ∨
    ((0 < y 2 - p * y 1 ∨ 0 < -(y 2 - p * y 1)) ∧ 0 < y 1 - y 0 ∧
      SourceCertGS ρ p (y 0) (y 1) (y 2) (slopeAS ρ p (y 0) (y 1) (y 2))
        (slopeBS ρ p (y 0) (y 1) (y 2)) (slope0BS ρ p (y 0) (y 1) (y 2)))

theorem ne_of_or {x : ℝ} (h : 0 < x ∨ 0 < -x) : x ≠ 0 := by
  rcases h with h | h
  · exact h.ne'
  · intro e; rw [e, neg_zero] at h; exact lt_irrefl 0 h

/-- **`SourceDecIneq`**. -/
theorem sourceDec_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA lo hi : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      SourceDecGoal ρ (lo ρ + t * (hi ρ - lo ρ))
        (fun i => cA.Z (lo ρ + t * (hi ρ - lo ρ)) ρ i + θA ρ * η i)) :
    SourceDecIneq K cA θA lo hi := by
  intro ρ hρ p hp δ hδ y
  rcases cube_of hK cA θA lo hi SourceDecGoal H ρ hρ p hp δ hδ with h | h | h
  · exact Or.inl (ne_of_or h)
  · exact Or.inr (Or.inl (neg_pos.1 h).le)
  · exact Or.inr (Or.inr ⟨ne_of_or h.1, h.2.1, h.2.2⟩)

/-- The stage-2 source decision (`SourceDecIneq1`). -/
def SourceDec1Goal (ρ p : ℝ) (y : Fin 6 → ℝ) : Prop :=
  (0 < NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p ∨
      0 < -NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p) ∨
    0 < -NumericalReductions.Gcrit ρ (y 0) (y 1) p ∨
    (0 < y 1 - y 0 ∧ SourceCertGS ρ p (y 0) (y 1) (y 2) (y 3) (y 4) (y 5))

/-- **`SourceDecIneq1`** (`p ∈ [0, 19/20]`). -/
theorem sourceDec1_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (c : TubeCenter 6)
    (θ : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 6 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      SourceDec1Goal ρ (0 + t * (19 / 20 - 0))
        (fun i => c.Z (0 + t * (19 / 20 - 0)) ρ i + θ ρ * η i)) :
    SourceDecIneq1 K c θ := by
  intro ρ hρ p hp δ hδ y
  rcases cube_of hK c θ (fun _ => 0) (fun _ => 19 / 20) SourceDec1Goal H ρ hρ p hp δ hδ with
    h | h | h
  · exact Or.inl (ne_of_or h)
  · exact Or.inr (Or.inl (neg_pos.1 h).le)
  · exact Or.inr (Or.inr h)

/-! ## 4. Signs at `p = 0` (`TubeInterface.lean` §6: thresholds, exclusivity) -/

/-- **`NPosIneq`** (no cube). -/
theorem nPos_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA : ℝ → ℝ)
    (H : ∀ ρ : ℝ, ρ ∈ Icc a b → 0 < cS.Z 0 ρ 0 - cA.Z 0 ρ 0 - (θS ρ + θA ρ)) :
    NPosIneq K cS cA θS θA := fun ρ hρ => (sub_pos.1 (H ρ (hK ρ hρ))).le

/-- **`NNegIneq`** (no cube). -/
theorem nNeg_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA : ℝ → ℝ)
    (H : ∀ ρ : ℝ, ρ ∈ Icc a b → 0 < -(cS.Z 0 ρ 0 - cA.Z 0 ρ 0 + θS ρ + θA ρ)) :
    NNegIneq K cS cA θS θA := fun ρ hρ => (neg_pos.1 (H ρ (hK ρ hρ))).le

/-- `IPosIneq` at a cube point. -/
def IPosGoal (ρ : ℝ) (x : Fin 3 → ℝ) : Prop :=
  0 < x 1 - x 0 ∧ 0 < sigmaI ρ (x 0) (x 1) ∧ 0 < PiI ρ (x 0) (x 1) (x 2)

/-- **`IPosIneq`**. -/
theorem iPos_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      IPosGoal ρ (fun i => cA.Z 0 ρ i + θA ρ * η i)) :
    IPosIneq K cA θA := by
  intro ρ hρ δ hδ x
  have h := cubeAt_of hK cA θA (fun _ => 0) IPosGoal H ρ hρ δ hδ
  exact ⟨sub_pos.1 h.1, h.2.1, h.2.2⟩

/-- `INegIneq` at a cube point. -/
def INegGoal (ρ : ℝ) (x : Fin 3 → ℝ) : Prop :=
  0 < x 1 - x 0 ∧ (0 < -sigmaI ρ (x 0) (x 1) ∨ 0 < -PiI ρ (x 0) (x 1) (x 2))

/-- **`INegIneq`**. -/
theorem iNeg_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      INegGoal ρ (fun i => cA.Z 0 ρ i + θA ρ * η i)) :
    INegIneq K cA θA := by
  intro ρ hρ δ hδ x
  have h := cubeAt_of hK cA θA (fun _ => 0) INegGoal H ρ hρ δ hδ
  refine ⟨sub_pos.1 h.1, ?_⟩
  rcases h.2 with h2 | h2
  · exact Or.inl (neg_pos.1 h2).le
  · exact Or.inr (neg_pos.1 h2)

/-! ## 5. N6 (`N6Interface.lean`) -/

/-- **`N6.HazIneq`** (`p ∈ [0, 1/8]`). -/
theorem haz_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ) (θ : ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      (fun ρ p (y : Fin 3 → ℝ) =>
        0 < N6.hzIS ρ θ p (y 0) (y 1) (y 2) ∧ 0 < N6.hzIIS ρ θ p (y 0) (y 1) (y 2))
        ρ (0 + t * (1 / 8 - 0)) (fun i => cA.Z (0 + t * (1 / 8 - 0)) ρ i + θA ρ * η i)) :
    N6.HazIneq K cA θA θ := fun ρ hρ p hp δ hδ =>
  cube_of hK cA θA (fun _ => 0) (fun _ => 1 / 8) (fun ρ p (y : Fin 3 → ℝ) =>
    0 < N6.hzIS ρ θ p (y 0) (y 1) (y 2) ∧ 0 < N6.hzIIS ρ θ p (y 0) (y 1) (y 2)) H ρ hρ p hp δ hδ

/-- **`N6.DPosIneq`** (`p ∈ [0, P_lo)`, checked on `[0, P_lo]`). -/
theorem n6DPos_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA Plo : ℝ → ℝ)
    (H : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      SepBelowGoal cS cA θS θA ρ (0 + t * (Plo ρ - 0))) :
    N6.DPosIneq K cS cA θS θA Plo := fun ρ hρ p hp =>
  sub_pos.1 (range_of hK (fun _ => 0) Plo (fun ρ p => SepBelowGoal cS cA θS θA ρ p) H ρ hρ p
    ⟨hp.1, hp.2.le⟩)

/-- **`N6.J3Ineq`** (`p ∈ [P_lo, 1/8]`, two cubes; only `x 1` of the S cube enters). -/
theorem j3_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA Plo : ℝ → ℝ) (θ : ℝ)
    (H : ∀ (ρ t : ℝ) (ηS : Fin 2 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      (fun ρ p (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) => 0 < N6.J3JS ρ θ p (x 1) (y 0) (y 1) (y 2))
        ρ (Plo ρ + t * (1 / 8 - Plo ρ))
        (fun i => cS.Z (Plo ρ + t * (1 / 8 - Plo ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (Plo ρ + t * (1 / 8 - Plo ρ)) ρ i + θA ρ * ηA i)) :
    N6.J3Ineq K cS cA θS θA Plo θ := fun ρ hρ p hp δS δA hδS hδA =>
  cube2_of hK cS cA θS θA Plo (fun _ => 1 / 8)
    (fun ρ p (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) => 0 < N6.J3JS ρ θ p (x 1) (y 0) (y 1) (y 2)) H
    ρ hρ p hp δS δA hδS hδA

/-! ## 6. The `ρ_x` piece (`N7bRhoXTube.lean`, `RhoXIneqs`): the cube fields -/

/-- **`RhoXIneqs.D_pos_low`** (`p ∈ [0, u₀]`, C¹ S centre). -/
theorem rhoX_DPosLow_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 4)
    (cA : TubeCenter 3) (θS θA u0 : ℝ → ℝ)
    (H : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      SepBelowGoal cS cA θS θA ρ (0 + t * (u0 ρ - 0))) :
    ∀ ρ ∈ K, ∀ p ∈ Icc 0 (u0 ρ), θS ρ + θA ρ < cS.Z p ρ 0 - cA.Z p ρ 0 := fun ρ hρ p hp =>
  sub_pos.1 (range_of hK (fun _ => 0) u0 (fun ρ p => SepBelowGoal cS cA θS θA ρ p) H ρ hρ p hp)

/-- **`RhoXIneqs.D_u_pos`** (at `p = u ρ`). -/
theorem rhoX_DuPos_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 4)
    (cA : TubeCenter 3) (θS θA u : ℝ → ℝ)
    (H : ∀ ρ : ℝ, ρ ∈ Icc a b → SepBelowGoal cS cA θS θA ρ (u ρ)) :
    ∀ ρ ∈ K, θS ρ + θA ρ < cS.Z (u ρ) ρ 0 - cA.Z (u ρ) ρ 0 := fun ρ hρ =>
  sub_pos.1 (H ρ (hK ρ hρ))

/-- `RhoXIneqs.dD` on `[u₀, phi]`: upper branch and `D′ < 0`. -/
def RhoXdD1Goal (ρ p : ℝ) (x : Fin 4 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < -(y 2 - p * y 1) ∧ 0 < -(x 2 - slopeAS ρ p (y 0) (y 1) (y 2))

/-- `RhoXIneqs.dD` on `[u, phi]`: the bounds on `D′`, `σ′`, `Q_J` (strict). -/
def RhoXdD2Goal (ρ p dl dh σl σh Ql Qh : ℝ) (x : Fin 4 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < x 2 - slopeAS ρ p (y 0) (y 1) (y 2) - dl ∧ 0 < dh - (x 2 - slopeAS ρ p (y 0) (y 1) (y 2)) ∧
    0 < sigSDS p (x 0) (x 2) (x 3) - σl ∧ 0 < σh - sigSDS p (x 0) (x 2) (x 3) ∧
    0 < QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) - Ql ∧ 0 < Qh - QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2)

/-- **`RhoXIneqs.dD`** from the two goals. -/
theorem rhoX_dD_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 4)
    (cA : TubeCenter 3) (θS θA u0 u phi dl dh σl σh Ql Qh : ℝ → ℝ)
    (H1 : ∀ (ρ t : ℝ) (ηS : Fin 4 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      RhoXdD1Goal ρ (u0 ρ + t * (phi ρ - u0 ρ))
        (fun i => cS.Z (u0 ρ + t * (phi ρ - u0 ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (u0 ρ + t * (phi ρ - u0 ρ)) ρ i + θA ρ * ηA i))
    (H2 : ∀ (ρ t : ℝ) (ηS : Fin 4 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      RhoXdD2Goal ρ (u ρ + t * (phi ρ - u ρ)) (dl ρ) (dh ρ) (σl ρ) (σh ρ) (Ql ρ) (Qh ρ)
        (fun i => cS.Z (u ρ + t * (phi ρ - u ρ)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (u ρ + t * (phi ρ - u ρ)) ρ i + θA ρ * ηA i)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (u0 ρ) (phi ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
      (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
      let x := cS.Z p ρ + δS
      let y := cA.Z p ρ + δA
      y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
        (u ρ ≤ p → dl ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
          x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ dh ρ ∧
          σl ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ σh ρ ∧
          Ql ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧
          QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ Qh ρ) := by
  intro ρ hρ p hp δS δA hδS hδA x y
  have h1 := cube2_of hK cS cA θS θA u0 phi (fun ρ p x y => RhoXdD1Goal ρ p x y) H1
    ρ hρ p hp δS δA hδS hδA
  refine ⟨neg_pos.1 h1.1, neg_pos.1 h1.2, fun hu => ?_⟩
  have h2 := cube2_of hK cS cA θS θA u phi
    (fun ρ p x y => RhoXdD2Goal ρ p (dl ρ) (dh ρ) (σl ρ) (σh ρ) (Ql ρ) (Qh ρ) x y) H2
    ρ hρ p ⟨hu, hp.2⟩ δS δA hδS hδA
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h2
  exact ⟨(sub_pos.1 g1).le, (sub_pos.1 g2).le, (sub_pos.1 g3).le, (sub_pos.1 g4).le,
    (sub_pos.1 g5).le, (sub_pos.1 g6).le⟩

/-- `RhoXIneqs.coeffs` at a cube point and a value `S` (strict). -/
def RhoXCoeffsGoal (ρ p S kl kh fl fh gl gh Hl Hh : ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < -(y 2 - p * y 1) ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
    0 < dsdvS ρ p (y 0) (y 1) (y 2) - kl ∧ 0 < kh - dsdvS ρ p (y 0) (y 1) (y 2) ∧
    0 < dPhiS ρ p (y 0) (y 1) (y 2) - fl ∧ 0 < fh - dPhiS ρ p (y 0) (y 1) (y 2) ∧
    0 < GcDS ρ p (y 0) (y 1) (y 2) - gl ∧ 0 < gh - GcDS ρ p (y 0) (y 1) (y 2) ∧
    0 < HcS ρ p (y 0) (y 1) (y 2) S - Hl ∧ 0 < Hh - HcS ρ p (y 0) (y 1) (y 2) S

/-- **`RhoXIneqs.coeffs`** (`p = pK + t (phi − pK)`, `S = t₂ Smax`; the `S`-free atoms are used at
`t₂ = 0`). -/
theorem rhoX_coeffs_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA u pK phi dl : ℝ → ℝ) (h : ℝ) (kl kh fl fh gl gh Hl Hh : ℝ → ℝ)
    (H : ∀ (ρ t t₂ : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 → t₂ ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      RhoXCoeffsGoal ρ (pK ρ + t * (phi ρ - pK ρ))
        (0 + t₂ * ((phi ρ - u ρ) * (-dl ρ) * h - 0))
        (kl ρ) (kh ρ) (fl ρ) (fh ρ) (gl ρ) (gh ρ) (Hl ρ) (Hh ρ)
        (fun i => cA.Z (pK ρ + t * (phi ρ - pK ρ)) ρ i + θA ρ * η i)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (pK ρ) (phi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
      let y := cA.Z p ρ + δ
      y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
        kl ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ kh ρ ∧
        fl ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ fh ρ ∧
        gl ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ gh ρ ∧
        ∀ S ∈ Icc 0 ((phi ρ - u ρ) * (-dl ρ) * h),
          Hl ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ Hh ρ := by
  intro ρ hρ p hp δ hδ y
  obtain ⟨ht, hpt⟩ := param hp
  have e : ∀ i, θA ρ * (δ i / θA ρ) = δ i := fun i => (cube_eta (hδ i)).2
  have k0 := H ρ _ 0 (fun i => δ i / θA ρ) (hK ρ hρ) ht ⟨le_rfl, zero_le_one⟩
    (fun i => (cube_eta (hδ i)).1)
  simp only [hpt, e] at k0
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, -, -⟩ := k0
  refine ⟨neg_pos.1 g1, g2, g3, (sub_pos.1 g4).le, (sub_pos.1 g5).le, (sub_pos.1 g6).le,
    (sub_pos.1 g7).le, (sub_pos.1 g8).le, (sub_pos.1 g9).le, fun S hS => ?_⟩
  obtain ⟨ht₂, hS2⟩ := param hS
  have k := H ρ _ _ (fun i => δ i / θA ρ) (hK ρ hρ) ht ht₂ (fun i => (cube_eta (hδ i)).1)
  simp only [hpt, hS2, e] at k
  exact ⟨(sub_pos.1 k.2.2.2.2.2.2.2.2.2.1).le, (sub_pos.1 k.2.2.2.2.2.2.2.2.2.2).le⟩

/-- `RhoXIneqs.phigam` at a cube point and a value `a` of the hull (strict). -/
def RhoXPhigamGoal (ρ p a φl φh γl γh : ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < y 1 - a ∧ 0 < dPhidaS ρ p a (y 1) (y 2) - φl ∧ 0 < φh - dPhidaS ρ p a (y 1) (y 2) ∧
    0 < dGcdaS ρ p a (y 1) - γl ∧ 0 < γh - dGcdaS ρ p a (y 1)

/-- The hull of `phigam` with `min`, `max` written by `|·|`: lower end. -/
noncomputable def hullLo (u v : ℝ) : ℝ := (u + v - |u - v|) / 2
/-- Upper end. -/
noncomputable def hullHi (u v : ℝ) : ℝ := (u + v + |u - v|) / 2

/-- **`RhoXIneqs.phigam`** (`p = plo + t (phi − plo)`, `a = L + t_a (U − L)` on the hull). -/
theorem rhoX_phigam_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 4)
    (cA : TubeCenter 3) (θS θA plo phi φl φh γl γh : ℝ → ℝ)
    (H : ∀ (ρ t ta : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 → ta ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      RhoXPhigamGoal ρ (plo ρ + t * (phi ρ - plo ρ))
        (hullLo (cS.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 - θS ρ)
            (cA.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 - θA ρ) +
          ta * (hullHi (cS.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 + θS ρ)
              (cA.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 + θA ρ) -
            hullLo (cS.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 - θS ρ)
              (cA.Z (plo ρ + t * (phi ρ - plo ρ)) ρ 0 - θA ρ)))
        (φl ρ) (φh ρ) (γl ρ) (γh ρ)
        (fun i => cA.Z (plo ρ + t * (phi ρ - plo ρ)) ρ i + θA ρ * η i)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc (plo ρ) (phi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
      let y := cA.Z p ρ + δ
      ∀ a ∈ Icc (min (cS.Z p ρ 0 - θS ρ) (cA.Z p ρ 0 - θA ρ))
          (max (cS.Z p ρ 0 + θS ρ) (cA.Z p ρ 0 + θA ρ)),
        0 < y 1 - a ∧ φl ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ φh ρ ∧
          γl ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ γh ρ := by
  intro ρ hρ p hp δ hδ y a' ha
  obtain ⟨ht, hpt⟩ := param hp
  rw [min_eq_abs, max_eq_abs] at ha
  obtain ⟨hta, hA⟩ := param ha
  have e : ∀ i, θA ρ * (δ i / θA ρ) = δ i := fun i => (cube_eta (hδ i)).2
  have k := H ρ _ _ (fun i => δ i / θA ρ) (hK ρ hρ) ht hta (fun i => (cube_eta (hδ i)).1)
  simp only [hullLo, hullHi, hpt, e] at k
  simp only [hA] at k
  exact ⟨k.1, (sub_pos.1 k.2.1).le, (sub_pos.1 k.2.2.1).le, (sub_pos.1 k.2.2.2.1).le,
    (sub_pos.1 k.2.2.2.2).le⟩

/-! ## 7. F2–F4 (`F234Interface.lean` §3) -/

/-- **`DNegIneq`** (`p = 1/8 + t (phi − 1/8)`; the atom of `SepAboveGoal`). -/
theorem dNeg_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ)
    (H : ∀ ρ t : ℝ, ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      SepAboveGoal cS cA θS θA ρ (1 / 8 + t * (phi ρ - 1 / 8))) :
    DNegIneq K cS cA θS θA phi := fun ρ hρ p hp =>
  (neg_pos.1 (range_of hK (fun _ => 1 / 8) phi (fun ρ p => SepAboveGoal cS cA θS θA ρ p) H
    ρ hρ p hp)).le

/-- (F2-b) at a point of the product cube (`bD < 0` as `0 < −bD`). -/
def F2bGoal (ρ p : ℝ) (x : Fin 2 → ℝ) (y : Fin 3 → ℝ) : Prop :=
  0 < x 1 - p * x 0 ∧ 0 < y 2 - p * y 1 ∧ 0 < -bDS ρ p x y ∧ 0 < bJS ρ p x y

/-- **`F2bIneq`** (`p = t/8`, two full cubes). -/
theorem f2b_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cS : TubeCenter 2)
    (cA : TubeCenter 3) (θS θA : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (ηS : Fin 2 → ℝ) (ηA : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, ηS i ∈ Icc (-1 : ℝ) 1) → (∀ i, ηA i ∈ Icc (-1 : ℝ) 1) →
      F2bGoal ρ (0 + t * (1 / 8 - 0))
        (fun i => cS.Z (0 + t * (1 / 8 - 0)) ρ i + θS ρ * ηS i)
        (fun i => cA.Z (0 + t * (1 / 8 - 0)) ρ i + θA ρ * ηA i)) :
    F2bIneq K cS cA θS θA := by
  intro ρ hρ p hp δS δA hδS hδA x y
  have h := cube2_of hK cS cA θS θA (fun _ => 0) (fun _ => 1 / 8) F2bGoal H ρ hρ p hp δS δA hδS hδA
  exact ⟨h.1, h.2.1, neg_pos.1 h.2.2.1, h.2.2.2⟩

/-- **`N4Ineq`** (`p = t/8`; the interface conclusion verbatim). -/
theorem n4_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      (fun ρ p (y : Fin 3 → ℝ) => 0 < y 2 - p * y 1 ∧ 0 < MS ρ p y) ρ (0 + t * (1 / 8 - 0))
        (fun i => cA.Z (0 + t * (1 / 8 - 0)) ρ i + θA ρ * η i)) :
    N4Ineq K cA θA := fun ρ hρ p hp δ hδ =>
  cube_of hK cA θA (fun _ => 0) (fun _ => 1 / 8)
    (fun ρ p (y : Fin 3 → ℝ) => 0 < y 2 - p * y 1 ∧ 0 < MS ρ p y) H ρ hρ p hp δ hδ

/-- **`EtaIneq`** (`p = t/8`). -/
theorem eta_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      0 < etaPS ρ (0 + t * (1 / 8 - 0)) (cA.Z (0 + t * (1 / 8 - 0)) ρ 0 + θA ρ * η 0)
        (cA.Z (0 + t * (1 / 8 - 0)) ρ 1 + θA ρ * η 1)
        (cA.Z (0 + t * (1 / 8 - 0)) ρ 2 + θA ρ * η 2)) :
    EtaIneq K cA θA := fun ρ hρ p hp δ hδ =>
  cube_of hK cA θA (fun _ => 0) (fun _ => 1 / 8)
    (fun ρ p (y : Fin 3 → ℝ) => 0 < etaPS ρ p (y 0) (y 1) (y 2)) H ρ hρ p hp δ hδ

/-- **`DPhiIneq`** (`p = t/8`). -/
theorem dPhi_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      0 < dPhiS ρ (0 + t * (1 / 8 - 0)) (cA.Z (0 + t * (1 / 8 - 0)) ρ 0 + θA ρ * η 0)
        (cA.Z (0 + t * (1 / 8 - 0)) ρ 1 + θA ρ * η 1)
        (cA.Z (0 + t * (1 / 8 - 0)) ρ 2 + θA ρ * η 2)) :
    DPhiIneq K cA θA := fun ρ hρ p hp δ hδ =>
  cube_of hK cA θA (fun _ => 0) (fun _ => 1 / 8)
    (fun ρ p (y : Fin 3 → ℝ) => 0 < dPhiS ρ p (y 0) (y 1) (y 2)) H ρ hρ p hp δ hδ

/-- **`PhiIneq`** (`p = lo + t (hi − lo)`). -/
theorem phi_of {K : Set ℝ} {a b : ℝ} (hK : ∀ ρ ∈ K, ρ ∈ Icc a b) (cA : TubeCenter 3)
    (θA : ℝ → ℝ) (lo hi : ℝ)
    (H : ∀ (ρ t : ℝ) (η : Fin 3 → ℝ), ρ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (∀ i, η i ∈ Icc (-1 : ℝ) 1) →
      0 < NumericalReductions.PhiN5 ρ (cA.Z (lo + t * (hi - lo)) ρ 0 + θA ρ * η 0)
        (cA.Z (lo + t * (hi - lo)) ρ 1 + θA ρ * η 1) (cA.Z (lo + t * (hi - lo)) ρ 2 + θA ρ * η 2)
        (lo + t * (hi - lo))) :
    PhiIneq K cA θA lo hi := fun ρ hρ p hp δ hδ =>
  cube_of hK cA θA (fun _ => lo) (fun _ => hi)
    (fun ρ p (y : Fin 3 → ℝ) => 0 < NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p) H
    ρ hρ p hp δ hδ

end RevealingRR.CertCheck.Fam
