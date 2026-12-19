import RevealingRR.MainTheoremSM

-- statements mirror `MainTheorem`'s; long lines kept for diffability with `prop_alleq`
set_option linter.style.longLine false

/-!
# A qualitative Proposition 8 (`nprop:alleq`): the classification without numerical values

`MainTheorem.prop_alleq` proves Proposition 8 `nprop:alleq` from `hSM` and the numerical facts N1–N7 *in the form of
their certificates* (all proved in Lean: `Unconditional.prop_alleq_inLean`), so its statement
carries the numbers `0.1113`, `0.1114`, `0.1706`, `0.1707`, `10`, `6`, `3`. This file proves the same classification from **qualitative** hypotheses only: no
numerical value appears in any statement. It is the answer to "how much of Proposition 8 `nprop:alleq` can be stated and
proved without numbers".

## Layers

1. **Generic real analysis.** `CrossesUpAt f z` / `CrossesDownAt f z`: `f` changes sign exactly once on
   `(0, ∞)`, at `z`. Two ways to obtain it: `crossesUpAt_of_deriv` (the derivative form of the
   certificates, with abstract endpoints `a < b`) and `crossesUpAt_of_rescaling` (a positive weight `w`
   with `w · f` strictly increasing: the monotone-comparative-statics form; numerically
   `w(ρ) = (1 + ρ)⁶` works for `Δ_N` and `(1 + ρ)⁵` for `−Δ_I`). Without any
   single-crossing input, `weak_thresholds` builds `ρ⁻ := inf {Δ ≥ 0}` and `ρ⁺ := sup {Δ ≤ 0}` from the
   signs near `0` and near `∞` alone.
2. **The paper's objects, in sign form.** `isNoRevEq_iff_ΔN` (Proposition 10 `prop:NR` with Lemma F.1 `nlem:singleCrossing`): given `hSM` and
   N2 at `ρ`, a no-revelation equilibrium exists iff `Δ_N(ρ) ≤ 0`. `isIREq_iff_ΔI` (Proposition 11 `prop:IR`): an
   instant-revelation equilibrium exists iff `Δ_I(ρ) ≤ 0`; `isIREq_unique`. These need no threshold.
3. **Proposition 8 `nprop:alleq`, qualitative.**
   * `prop_alleq_weak`: from `hSM`, the signs of `Δ_N`, `Δ_I` for small and for large `ρ` (the two
     *limits*), and N2 on the no-revelation set: there are `0 < ρ_N⁻ ≤ ρ_N⁺` and `0 < ρ_I⁻ ≤ ρ_I⁺` with
     no revelation for `ρ < ρ_N⁻`, none for `ρ > ρ_N⁺`, instant revelation for `ρ > ρ_I⁺`, none for
     `ρ < ρ_I⁻`. No single-crossing input.
   * `prop_alleq_pure_qual`: from `hSM`, single crossings of `Δ_N` (at `ρ_N`) and `Δ_I` (at `ρ_I`),
     `ρ_N < ρ_I`, and N2 below `ρ_I`: no revelation iff `ρ ≤ ρ_N`, instant revelation iff `ρ ≥ ρ_I`
     (unique). `prop_alleq_pure_qual'` packages the existence of the thresholds from the derivative
     form of the single crossings and the disjointness `Δ_N ≤ 0 → Δ_I > 0` (which is `ρ_N < ρ_I`,
     `ρN_lt_ρI_of_disjoint`).
   * `prop_alleq_qual`: the full classification of `prop_alleq` (mixed region included) with every
     range hypothesis phrased by the thresholds themselves (`ρ < ρ_I`, `ρ_N < ρ < ρ_I`, `ρ_I ≤ ρ`).

## Status of the qualitative hypotheses

* Single crossing of `Δ_N`, `Δ_I` on `(0, ∞)`: the tails are proved analytically (tube lemma,
  for `ρ ≥ 6`; a by-hand version with `N = 5` gives `ρ ≥ 80`); the
  compact range is computer-assisted (step (C1); in Lean `Unconditional.thresholds_inLean`). No
  argument without computation is known for the compact range, for the signs at `ρ → 0`, or for
  the single crossing itself.
* `ρ_N < ρ_I` (no coexistence of the pure equilibria): computer-assisted (Lemma F.1
  `nlem:singleCrossing`, in Lean `Paper.lemma_F_1`; the margins are `Δ_I(ρ_N) ≈ 0.003`,
  `Δ_N(ρ_I) ≈ 0.002`).
* N2, N4, N5, N7: what Proposition 8 needs of them is proved in Lean from kernel-checked
  certificates (`Paper/INDEX.md`; N4 only at the beliefs where it is used, `F234.HN4w`).
* `19/20` in `hN5_hi` is not a numerical fact: revealing beliefs are below `19/20` by the analytic bound
  `reveal_lt_19_20` (`D4ii.lean`).

The trusted base is that of `README.md`. The objects `ΔN`, `ΔI`, `D`, `pS`, `IsNoRevEq`, `IsIREq`,
`IsEqPath` are those of `MainTheorem.lean`.
-/

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

/-! ## 1. Single crossings and threshold sets on `(0, ∞)` (generic) -/

/-- `f` changes sign exactly once on `(0, ∞)`, from negative to positive, at `z > 0`
(`nlem:singleCrossing`-type statement for a function of `ρ`). -/
def CrossesUpAt (f : ℝ → ℝ) (z : ℝ) : Prop :=
  0 < z ∧ ∀ x, 0 < x → (f x < 0 ↔ x < z) ∧ (f x = 0 ↔ x = z) ∧ (0 < f x ↔ z < x)

/-- `f` changes sign exactly once on `(0, ∞)`, from positive to negative, at `z > 0`. -/
def CrossesDownAt (f : ℝ → ℝ) (z : ℝ) : Prop :=
  0 < z ∧ ∀ x, 0 < x → (0 < f x ↔ x < z) ∧ (f x = 0 ↔ x = z) ∧ (f x < 0 ↔ z < x)

theorem crossesDownAt_iff {f : ℝ → ℝ} {z : ℝ} :
    CrossesDownAt f z ↔ CrossesUpAt (fun x => -f x) z := by
  unfold CrossesDownAt CrossesUpAt
  simp only [Left.neg_neg_iff, neg_eq_zero, Left.neg_pos_iff]

/-- The derivative form of the certificates, with abstract endpoints: `f < 0` on `(0, a]`, `f > 0` on
`[b, ∞)`, `f' > 0` on `[a, b]` give a single upward crossing in `(a, b)` (`single_sign_change`). -/
theorem crossesUpAt_of_deriv {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hder : ∀ x ∈ Icc a b, ∃ d, 0 < d ∧ HasDerivAt f d x) :
    ∃ z ∈ Ioo a b, CrossesUpAt f z := by
  obtain ⟨z, hz, h⟩ := single_sign_change ha hab hneg hpos hder
  exact ⟨z, hz, ha.trans hz.1, h⟩

/-- **Monotone rescaling.** If `w > 0` on `(0, ∞)` and `w · f` is continuous and strictly increasing
there, then `f` has the sign pattern of a single upward crossing as soon as it takes a negative and a
positive value. (Numerically `w(ρ) = (1 + ρ)⁶` works for `Δ_N`, although `Δ_N` itself is not
monotone; see the research note.) -/
theorem crossesUpAt_of_rescaling {f w : ℝ → ℝ} (hw : ∀ x, 0 < x → 0 < w x)
    (hmono : StrictMonoOn (fun x => w x * f x) (Ioi 0))
    (hcont : ContinuousOn (fun x => w x * f x) (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hfa : f a < 0) (hb : 0 < b) (hfb : 0 < f b) :
    ∃ z ∈ Ioo a b, CrossesUpAt f z := by
  have hga : w a * f a < 0 := mul_neg_of_pos_of_neg (hw a ha) hfa
  have hgb : 0 < w b * f b := mul_pos (hw b hb) hfb
  have hab : a < b := by
    by_contra h
    push Not at h
    rcases h.lt_or_eq with h | h
    · have : w b * f b < w a * f a := hmono (mem_Ioi.2 hb) (mem_Ioi.2 ha) h
      linarith
    · subst h; linarith
  have hcont' : ContinuousOn (fun x => w x * f x) (Icc a b) :=
    hcont.mono fun x hx => mem_Ioi.2 (ha.trans_le hx.1)
  obtain ⟨z, hz, hgz'⟩ := intermediate_value_Ioo hab.le hcont' ⟨hga, hgb⟩
  have hgz : w z * f z = 0 := hgz'
  have hz0 : 0 < z := ha.trans hz.1
  refine ⟨z, hz, hz0, fun x hx => ?_⟩
  have key1 : w x * f x < w z * f z ↔ x < z := hmono.lt_iff_lt (mem_Ioi.2 hx) (mem_Ioi.2 hz0)
  have key2 : w z * f z < w x * f x ↔ z < x := hmono.lt_iff_lt (mem_Ioi.2 hz0) (mem_Ioi.2 hx)
  rw [hgz] at key1 key2
  have hwx := hw x hx
  refine ⟨?_, ?_, ?_⟩
  · rw [← key1, mul_neg_iff]
    constructor
    · intro h; exact Or.inl ⟨hwx, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.2 hwx.le)
  · constructor
    · intro h0
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have := key1.2 h; rw [h0, mul_zero] at this; exact lt_irrefl _ this
      · have := key2.2 h; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    · intro h
      subst h
      rcases mul_eq_zero.1 hgz with h | h
      · exact absurd h (hw _ hz0).ne'
      · exact h
  · rw [← key2, mul_pos_iff]
    constructor
    · intro h; exact Or.inl ⟨hwx, h⟩
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · exact h
      · exact absurd h (not_lt.2 hwx.le)

/-- **Weak thresholds, without single crossing.** From `f < 0` on `(0, a]` and `f > 0` on `[b, ∞)`
alone: `ρ⁻ := inf {x > 0 | f x ≥ 0}` and `ρ⁺ := sup {x > 0 | f x ≤ 0}` satisfy `a ≤ ρ⁻ ≤ ρ⁺ ≤ b`,
`f < 0` on `(0, ρ⁻)`, `f > 0` on `(ρ⁺, ∞)`, and they are the sharp such numbers. -/
theorem weak_thresholds {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x) :
    ∃ ρlo ρhi : ℝ, a ≤ ρlo ∧ ρlo ≤ ρhi ∧ ρhi ≤ b ∧
      (∀ x, 0 < x → x < ρlo → f x < 0) ∧ (∀ x, 0 < x → 0 ≤ f x → ρlo ≤ x) ∧
      (∀ x, ρhi < x → 0 < f x) ∧ (∀ x, 0 < x → f x ≤ 0 → x ≤ ρhi) := by
  have hlo_ne : ({x : ℝ | 0 < x ∧ 0 ≤ f x}).Nonempty := ⟨b, ha.trans_le hab, (hpos b le_rfl).le⟩
  have hlo_bdd : BddBelow {x : ℝ | 0 < x ∧ 0 ≤ f x} := ⟨a, fun x hx => by
    by_contra h
    push Not at h
    exact absurd hx.2 (not_le.2 (hneg x ⟨hx.1, h.le⟩))⟩
  have hhi_ne : ({x : ℝ | 0 < x ∧ f x ≤ 0}).Nonempty := ⟨a, ha, (hneg a ⟨ha, le_rfl⟩).le⟩
  have hhi_bdd : BddAbove {x : ℝ | 0 < x ∧ f x ≤ 0} := ⟨b, fun x hx => by
    by_contra h
    push Not at h
    exact absurd hx.2 (not_le.2 (hpos x h.le))⟩
  have ha_hi : a ≤ sSup {x : ℝ | 0 < x ∧ f x ≤ 0} :=
    le_csSup hhi_bdd ⟨ha, (hneg a ⟨ha, le_rfl⟩).le⟩
  have hlo_ge : a ≤ sInf {x : ℝ | 0 < x ∧ 0 ≤ f x} := le_csInf hlo_ne fun x hx => by
    by_contra h
    push Not at h
    exact absurd hx.2 (not_le.2 (hneg x ⟨hx.1, h.le⟩))
  refine ⟨sInf {x : ℝ | 0 < x ∧ 0 ≤ f x}, sSup {x : ℝ | 0 < x ∧ f x ≤ 0}, hlo_ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨x, hx1, hx2⟩ := exists_between h
    have hxpos : 0 < x := lt_of_lt_of_le ha (ha_hi.trans hx1.le)
    have h1 : 0 < f x := by
      by_contra h'
      push Not at h'
      have := le_csSup hhi_bdd (⟨hxpos, h'⟩ : x ∈ {x : ℝ | 0 < x ∧ f x ≤ 0})
      linarith
    have h2 : f x < 0 := by
      by_contra h'
      push Not at h'
      have := csInf_le hlo_bdd (⟨hxpos, h'⟩ : x ∈ {x : ℝ | 0 < x ∧ 0 ≤ f x})
      linarith
    linarith
  · exact csSup_le hhi_ne fun x hx => by
      by_contra h
      push Not at h
      exact absurd hx.2 (not_le.2 (hpos x h.le))
  · intro x hx hxlo
    by_contra h'
    push Not at h'
    have := csInf_le hlo_bdd (⟨hx, h'⟩ : x ∈ {x : ℝ | 0 < x ∧ 0 ≤ f x})
    linarith
  · intro x hx hfx
    exact csInf_le hlo_bdd ⟨hx, hfx⟩
  · intro x hxhi
    have hxpos : 0 < x := lt_of_lt_of_le ha (ha_hi.trans hxhi.le)
    by_contra h'
    push Not at h'
    have := le_csSup hhi_bdd (⟨hxpos, h'⟩ : x ∈ {x : ℝ | 0 < x ∧ f x ≤ 0})
    linarith
  · intro x hx hfx
    exact le_csSup hhi_bdd ⟨hx, hfx⟩

/-! ## 2. The paper's objects in sign form: Propositions 10 `prop:NR` (with Lemma F.1
`nlem:singleCrossing`) and 11 `prop:IR` -/

/-- N2 at one `ρ` (the form used by `prop_alleq`'s `hN2`): `D < 0` on
`[p*_{BA}, p*_S]`, and every zero of `D` below `p*_{BA}` is transversal (`D' = slopeS − slopeA < 0`). -/
def N2Shape (ρ : ℝ) : Prop :=
  (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
    ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0

/-- **Proposition 10 (`prop:NR`) with Lemma F.1 (`nlem:singleCrossing`), sign form.** Given `hSM` and N2 at
`ρ` (needed only when `Δ_N(ρ) ≤ 0`), a no-revelation equilibrium exists iff `Δ_N(ρ) ≤ 0`, i.e. iff
`V^{1,A}_A(0) ≤ V^1_S(0)`. The direction `⇒` is the test at `t = 0`; `⇐` is Lemma F.1 `nlem:singleCrossing` (`D_shape`). -/
theorem isNoRevEq_iff_ΔN (hSM : OneDimStableManifoldStatement) {ρ : ℝ} (hρ : 0 < ρ)
    (hN2 : ΔN ρ ≤ 0 → N2Shape ρ) : IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ΔN ρ ≤ 0 := by
  obtain ⟨hc, hmono, h0, hlt, hlim, -⟩ := pS_props hSM hρ
  refine prop_NR_threshold (ρ := ΔN ρ) (ρN := 0) hc hmono h0 hlt hlim ?_ fun h0' q hq => ?_
  · simp only [ΔN, D, sub_nonpos]
  · have hΔ : D ρ 0 ≤ 0 := by simp only [D]; linarith
    have hD := D_shape hρ (hN2 hΔ).1 (hN2 hΔ).2 (Regularity.hRegS_of_SM hSM ρ hρ)
      (Regularity.hRegA_of_SM hSM ρ hρ) (Regularity.hRegC_of_SM hSM ρ hρ)
    have := (hD.1 hΔ).1 q ⟨hq.1, hq.2.le⟩
    simp only [D] at this
    linarith

/-- **Proposition 11 (`prop:IR`), sign form.** Given `hSM`, an instant-revelation equilibrium exists iff
`Δ_I(ρ) ≤ 0` (the right side of `eq:revinstant` at the root `e⁰_I` of `eq:e0bullet`). -/
theorem isIREq_iff_ΔI (hSM : OneDimStableManifoldStatement) {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ e0 v0, IsIREq ρ e0 v0) ↔ ΔI ρ ≤ 0 := by
  obtain ⟨hV1A0, hV1A1, hV1B0, hV1B1, hV0B0⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  refine prop_IR_threshold (ρ := 0) (ρI := ΔI ρ) one_pos one_pos hρ hV1A0 hV1A1 hV1B0.le hV1B1
    hV0B0.le fun e he hq => ?_
  have hee : e = e0I ρ := qIR_pos_root_unique one_pos hρ hV1A0 he he0I hq hqI
  rw [hee]
  exact Iff.rfl

/-- The instant-revelation equilibrium is unique (`prop:IR`). -/
theorem isIREq_unique (hSM : OneDimStableManifoldStatement) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0' := by
  intro e0 v0 e0' v0' h h'
  obtain ⟨hV1A0, -, -, -, -⟩ := V_at_zero hSM hρ
  obtain ⟨a1, b1, c1⟩ := h.e0_root one_pos hρ hV1A0
  obtain ⟨a2, b2, c2⟩ := h'.e0_root one_pos hρ hV1A0
  have := qIR_pos_root_unique one_pos hρ hV1A0 a1 a2 b1 b2
  exact ⟨this, by rw [c1, c2, this]⟩

/-- `ρ_N < ρ_I` is exactly "the two pure equilibria never coexist": with single crossings, the
disjointness `Δ_N ≤ 0 → Δ_I > 0` gives `ρ_N < ρ_I`. -/
theorem ρN_lt_ρI_of_disjoint {ρN ρI : ℝ} (hN : CrossesUpAt ΔN ρN) (hI : CrossesDownAt ΔI ρI)
    (hdisj : ∀ ρ, 0 < ρ → ΔN ρ ≤ 0 → 0 < ΔI ρ) : ρN < ρI := by
  have h0 : ΔN ρN = 0 := (hN.2 ρN hN.1).2.1.2 rfl
  exact (hI.2 ρN hN.1).1.1 (hdisj ρN hN.1 h0.le)

/-! ## 3. Proposition 8 (`nprop:alleq`), qualitative -/

/-- **Proposition 8 `nprop:alleq`, weak qualitative form (pure strategies; no single-crossing input).** From `hSM`, the
signs of `Δ_N`, `Δ_I` for small `ρ` (`(0, a]`) and for large `ρ` (`[b, ∞)`), and N2 on the
no-revelation set: for every `ρ > 0` a no-revelation equilibrium exists iff `Δ_N(ρ) ≤ 0` and an
instant-revelation equilibrium exists iff `Δ_I(ρ) ≤ 0` (and is unique); and there are thresholds
`a ≤ ρ_N⁻ ≤ ρ_N⁺ ≤ b`, `a ≤ ρ_I⁻ ≤ ρ_I⁺ ≤ b` with no revelation for `ρ < ρ_N⁻`, no no-revelation
equilibrium for `ρ > ρ_N⁺`, no instant revelation for `ρ < ρ_I⁻`, instant revelation for `ρ > ρ_I⁺`.
With single crossings `ρ_N⁻ = ρ_N⁺` and `ρ_I⁻ = ρ_I⁺` (`prop_alleq_pure_qual`). -/
theorem prop_alleq_weak (hSM : OneDimStableManifoldStatement) {a b : ℝ} (ha : 0 < a)
    (hlim0 : ∀ ρ ∈ Ioc 0 a, ΔN ρ < 0 ∧ 0 < ΔI ρ)
    (hlimInf : ∀ ρ, b ≤ ρ → 0 < ΔN ρ ∧ ΔI ρ < 0)
    (hN2 : ∀ ρ, 0 < ρ → ΔN ρ ≤ 0 → N2Shape ρ) :
    (∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ΔN ρ ≤ 0) ∧
      ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ΔI ρ ≤ 0) ∧
      (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0')) ∧
    ∃ ρNlo ρNhi ρIlo ρIhi : ℝ, a ≤ ρNlo ∧ ρNlo ≤ ρNhi ∧ ρNhi ≤ b ∧ a ≤ ρIlo ∧ ρIlo ≤ ρIhi ∧ ρIhi ≤ b ∧
      (∀ ρ, 0 < ρ → ρ < ρNlo → IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ)) ∧
      (∀ ρ, ρNhi < ρ → ¬ IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ)) ∧
      (∀ ρ, 0 < ρ → ρ < ρIlo → ¬ ∃ e0 v0, IsIREq ρ e0 v0) ∧
      (∀ ρ, ρIhi < ρ → ∃ e0 v0, IsIREq ρ e0 v0) := by
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    have h1 := (hlim0 a ⟨ha, le_rfl⟩).1
    have h2 := (hlimInf a h.le).1
    linarith
  have hiff : ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ΔN ρ ≤ 0) ∧
      ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ΔI ρ ≤ 0) ∧
      (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') :=
    fun ρ hρ => ⟨isNoRevEq_iff_ΔN hSM hρ (hN2 ρ hρ), isIREq_iff_ΔI hSM hρ, isIREq_unique hSM hρ⟩
  refine ⟨hiff, ?_⟩
  obtain ⟨ρNlo, ρNhi, h1, h2, h3, h4, -, h6, -⟩ := weak_thresholds (f := ΔN) ha hab
    (fun x hx => (hlim0 x hx).1) (fun x hx => (hlimInf x hx).1)
  obtain ⟨ρIlo, ρIhi, g1, g2, g3, g4, -, g6, -⟩ := weak_thresholds (f := fun ρ => -ΔI ρ) ha hab
    (fun x hx => by simp [(hlim0 x hx).2]) (fun x hx => by simp [(hlimInf x hx).2])
  refine ⟨ρNlo, ρNhi, ρIlo, ρIhi, h1, h2, h3, g1, g2, g3, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ hlt
    exact (hiff ρ hρ).1.2 (h4 ρ hρ hlt).le
  · intro ρ hlt hNR
    have hρ : 0 < ρ := by linarith [ha.trans_le (h1.trans h2)]
    exact absurd ((hiff ρ hρ).1.1 hNR) (not_le.2 (h6 ρ hlt))
  · intro ρ hρ hlt hIR
    have h : -ΔI ρ < 0 := g4 ρ hρ hlt
    have h' := (hiff ρ hρ).2.1.1 hIR
    linarith
  · intro ρ hlt
    have hρ : 0 < ρ := by linarith [ha.trans_le (g1.trans g2)]
    refine (hiff ρ hρ).2.1.2 ?_
    have h : 0 < -ΔI ρ := g6 ρ hlt
    linarith

/-- **Proposition 8 `nprop:alleq`, pure-strategy part, qualitative** (`prop_alleq_pure` without numerical values).
Given `hSM`, single crossings of `Δ_N` at `ρ_N` and of `Δ_I` at `ρ_I`, `ρ_N < ρ_I`, and N2 below
`ρ_I`: for every `ρ > 0` a no-revelation equilibrium exists iff `ρ ≤ ρ_N`, an instant-revelation
equilibrium exists iff `ρ ≥ ρ_I`, and the latter is unique. -/
theorem prop_alleq_pure_qual (hSM : OneDimStableManifoldStatement) {ρN ρI : ℝ}
    (hN : CrossesUpAt ΔN ρN) (hI : CrossesDownAt ΔI ρI) (hNI : ρN < ρI)
    (hN2 : ∀ ρ, 0 < ρ → ρ < ρI → N2Shape ρ) :
    ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
      ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
      (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') := by
  intro ρ hρ
  obtain ⟨-, -, hNgt⟩ := hN.2 ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI.2 ρ hρ
  have hΔN : ΔN ρ ≤ 0 ↔ ρ ≤ ρN := by rw [← not_lt, hNgt, not_lt]
  have hΔI : ΔI ρ ≤ 0 ↔ ρI ≤ ρ := by rw [← not_lt, hIgt, not_lt]
  refine ⟨?_, ?_, isIREq_unique hSM hρ⟩
  · rw [← hΔN]
    exact isNoRevEq_iff_ΔN hSM hρ fun h => hN2 ρ hρ (by linarith [hΔN.1 h])
  · rw [← hΔI]
    exact isIREq_iff_ΔI hSM hρ

/-- `prop_alleq_pure_qual` with the thresholds *constructed*: from the derivative form of the single
crossings (abstract endpoints), the disjointness of the two pure regimes, and N2 below `ρ_I`. This
is `prop_alleq_pure` with every number replaced by a hypothesis. -/
theorem prop_alleq_pure_qual' (hSM : OneDimStableManifoldStatement)
    (hN1 : ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ ρ ∈ Ioc 0 a, ΔN ρ < 0) ∧ (∀ ρ, b ≤ ρ → 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc a b, ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN3 : ∃ a b : ℝ, 0 < a ∧ a < b ∧ (∀ ρ ∈ Ioc 0 a, 0 < ΔI ρ) ∧ (∀ ρ, b ≤ ρ → ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc a b, ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hdisj : ∀ ρ, 0 < ρ → ΔN ρ ≤ 0 → 0 < ΔI ρ)
    (hN2 : ∀ ρ, 0 < ρ → 0 < ΔI ρ → N2Shape ρ) :
    ∃ ρN ρI : ℝ, 0 < ρN ∧ ρN < ρI ∧ CrossesUpAt ΔN ρN ∧ CrossesDownAt ΔI ρI ∧
      ∀ ρ, 0 < ρ → (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') := by
  obtain ⟨a, b, ha, hab, hneg, hpos, hder⟩ := hN1
  obtain ⟨ρN, -, hN⟩ := crossesUpAt_of_deriv ha hab hneg hpos hder
  obtain ⟨a', b', ha', hab', hpos', hneg', hder'⟩ := hN3
  obtain ⟨ρI, -, hI'⟩ := crossesUpAt_of_deriv (f := fun ρ => -ΔI ρ) ha' hab'
    (fun x hx => by simp [hpos' x hx]) (fun x hx => by simp [hneg' x hx])
    (fun x hx => by obtain ⟨d, hd, h⟩ := hder' x hx; exact ⟨-d, by linarith, h.neg⟩)
  have hI : CrossesDownAt ΔI ρI := crossesDownAt_iff.2 hI'
  have hNI := ρN_lt_ρI_of_disjoint hN hI hdisj
  exact ⟨ρN, ρI, hN.1, hNI, hN, hI,
    prop_alleq_pure_qual hSM hN hI hNI fun ρ hρ hlt => hN2 ρ hρ ((hI.2 ρ hρ).1.2 hlt)⟩

/-- **Proposition 8 (`nprop:alleq`), qualitative: the full classification without numerical values.**
The conclusion is that of `prop_alleq` for every `ρ > 0`, with `ρ_N`, `ρ_I` given. Hypotheses:
`hSM`; single crossings of `Δ_N` at `ρ_N` and `Δ_I` at `ρ_I` (N1, N3); `ρ_N < ρ_I`; N2 and N5 below
`ρ_I`; N4 and the junction condition (J2) in the mixed region; N7(a), N7(b) exactly as in
`prop_alleq` (they are already free of numerical values). Regularity is discharged from `hSM`
(`Regularity.lean`) and Lemma F.3 (i) `nlem:mixing` from `hSM`, N2(a) and N5 (`D4ii.D4ii_of_N5`). -/
theorem prop_alleq_qual (hSM : OneDimStableManifoldStatement) {ρN ρI : ℝ}
    (hN : CrossesUpAt ΔN ρN) (hI : CrossesDownAt ΔI ρI) (hNI : ρN < ρI)
    -- N2 (shape of `D`) below `ρ_I`
    (hN2 : ∀ ρ, 0 < ρ → ρ < ρI → N2Shape ρ)
    -- N4 (strategic substitutes, lower branch) in the mixed region
    (hN4 : ∀ ρ, ρN < ρ → ρ < ρI → ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5 (no permanent mixing: `Φ_A > 0`) below `ρ_I`, on `(0, p*_S)` and on `[p*_S, 19/20]`
    (hN5 : ∀ ρ, 0 < ρ → ρ < ρI → ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    (hN5_hi : ∀ ρ, 0 < ρ → ρ < ρI → ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p)
    -- N7 junction (J2) in the mixed region
    (hN7_J2 : ∀ ρ, ρN < ρ → ρ < ρI → ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): the backward mixing solution (as in `prop_alleq`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b): no randomizing path above `ρ_I` (as in `prop_alleq`)
    (hN7b : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ p E0 E1 G v0 v1 : ℝ → ℝ,
      MixedEqPath 1 1 ρ (V1A ρ) (V1B ρ) (V0B ρ) p E0 E1 G v0 v1 → ContinuousOn v0 (Ici 0) →
      (∀ t, 0 ≤ t → 0 < v0 t ∧ v0 t < v1 t ∧ v1 t < 1) → PiecewiseCont G → Randomizes p G →
      E0 (p 0) ≤ G (p 0)) :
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
      -- mixed revelation for `ρ_N < ρ < ρ_I`: unique crossing `p̄_M`; an equilibrium exists and is
      -- unique on path
      (ρN < ρ → ρ < ρI →
        (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
        (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
        ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
          IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
          ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) := by
  intro ρ hρ
  obtain ⟨hNR, hIR, hIRu⟩ := prop_alleq_pure_qual hSM hN hI hNI hN2 ρ hρ
  obtain ⟨-, -, hNgt⟩ := hN.2 ρ hρ
  obtain ⟨hIgt, -, -⟩ := hI.2 ρ hρ
  have hRegS := Regularity.hRegS_of_SM hSM
  have hRegA := Regularity.hRegA_of_SM hSM
  have hRegC := Regularity.hRegC_of_SM hSM
  have hRegB := Regularity.hRegB_of_SM hSM
  have hV1Ac : ContinuousOn (V1A ρ) (Icc 0 (pStarS ρ)) := continuousOn_const.sub (hRegC ρ hρ)
  -- below `ρ_I`: the shape of `D` (Lemma F.1 `nlem:singleCrossing`)
  have hN2' : ∀ (hlt : ρ < ρI), _ := fun hlt =>
    D_shape hρ (hN2 ρ hρ hlt).1 (hN2 ρ hρ hlt).2 (hRegS ρ hρ) (hRegA ρ hρ) (hRegC ρ hρ)
  -- Lemma F.3 (i) `nlem:mixing` below `ρ_I`, from N5 and N2(a)
  have hstop : ρ < ρI → ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
      ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0 := fun hlt p E0 E1 G v0 v1 hP =>
    D4ii.D4ii_of_N5 hSM hρ ((hN2 ρ hρ hlt).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
      (hN5 ρ hρ hlt) (hN5_hi ρ hρ hlt) hP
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
    have hrand : Randomizes p G := by
      by_contra hnr; exact absurd (hnotNR p E0 E1 G v0 v1 hP hnr) (not_le.2 h1)
    have hN2ρ := hN2 ρ hρ h2
    obtain ⟨hTpos, hzero, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
      (hstop h2 p E0 E1 G v0 v1 hP) hV1Ac (hN2ρ.1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
    set T := revEnd fun t => G (p t)
    have hpTA : p T < pStarA ρ := by
      by_contra h; push Not at h; linarith [hN2ρ.1 (p T) ⟨h, hpT.le⟩]
    refine ⟨hrand, hTpos, ⟨hpT0, hpTA⟩, hDT, hzero, fun t ht hpos => ?_⟩
    have hB := hP.path.belief
    have hpt : p t ∈ Ico 0 (pStarA ρ) := ⟨hB.nonneg t (mem_Ici.2 ht.1),
      lt_of_le_of_lt (hB.monotoneOn (mem_Ici.2 ht.1) (mem_Ici.2 hTpos.le) ht.2.le) hpTA⟩
    refine charmix_formula hP ht.1 ht.2 hpos (hRegA ρ hρ (p t) hpt) ?_
    have := hN4 ρ h1 h2 (p t) hpt
    simp only [VBar, V1A, V1B]; linarith
  refine ⟨hNR, hIR, hIRu, fun p E0 E1 G v0 v1 hP => ⟨fun hle t ht => ?_,
    fun h1 h2 => hmixpath h1 h2 p E0 E1 G v0 v1 hP,
    fun hge => ?_⟩, fun h1 h2 => ?_⟩
  · -- (a): no randomization, so the path is the private-information path
    have hlt : ρ < ρI := by linarith
    have hD0 : D ρ 0 ≤ 0 := by
      have : ΔN ρ ≤ 0 := by rw [← not_lt, hNgt, not_lt]; exact hle
      exact this
    have hnr : ¬ Randomizes p G := by
      intro hrand
      obtain ⟨-, -, -, -, hDT, hpT0, hpT⟩ := charmix_main hSM hρ hP hrand
        (hstop hlt p E0 E1 G v0 v1 hP) hV1Ac
        ((hN2 ρ hρ hlt).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩)
      linarith [((hN2' hlt).1 hD0).2 _ ⟨hpT0, hpT⟩]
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
    have hΔN : 0 < ΔN ρ := hNgt.2 h1
    have hΔI : 0 < ΔI ρ := hIgt.2 h2
    obtain ⟨hex, huniq⟩ := (hN2' h2).2 hΔN
    obtain ⟨pb, hpb, hDpb⟩ := hex
    have hpbS : pb ∈ Ioo 0 (pStarS ρ) := ⟨hpb.1, hpb.2.trans (pStarA_lt_pStarS hρ)⟩
    obtain ⟨V0M, hterm, hder, hint, h0⟩ := hN7a ρ hρ hΔN hΔI pb hpb hDpb
    -- the junction of N7 at `p̄_M`: (J1) and (J2); the symmetric state at `p̄_M`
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
    have hN4pb : (1 - e) - (1 - pb) * slopeA ρ pb < 1 - E1B ρ pb := by
      have := hN4 ρ h1 h2 pb ⟨hpb.1.le, hpb.2⟩; rw [hEA] at this; linarith
    have hGeq : GM ρ pb (V0M pb) = thetaMix 1 ρ pb e0 e (1 - e)
        ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
      rw [hterm]; simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
    have hsig' : 0 < e0 - pb * e := by
      have : 0 < (1 - pb) * (e0 - pb * e) := hσ
      exact pos_of_mul_pos_right this (by linarith [hpb.2, pStarA_lt_one hρ])
    have hJ1 : 0 < GM ρ pb (V0M pb) := by
      rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
      exact (hN2 ρ hρ h2).2 pb ⟨hpb.1.le, hpb.2⟩ hDpb
    have hJ2 : 0 < slackM ρ pb (V0M pb) := by
      have h := (N7_J2_strict hS hN4pb (by linarith [hpb.2, pStarA_lt_one hρ]) hsig').2
        (by have := hN7_J2 ρ h1 h2 pb ⟨hpb.1.le, hpb.2⟩ hDpb; linarith)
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
          have := hN4 ρ h1 h2 q (hpbA hq); simp only [VBar, V1A, V1B]; linarith
        dA := fun q hq => hRegA ρ hρ q (hpbA hq), cB := (hRegB ρ hρ).1.mono hpbA
        c0B := (hRegB ρ hρ).2.1.mono hpbA, cS := (hRegB ρ hρ).2.2.mono hpbA }
    -- `D ≤ 0` on `[p̄_M, p*_S)` (the option to reveal after the mixing phase)
    have hDle : ∀ q ∈ Ico pb (pStarS ρ), D ρ q ≤ 0 := by
      intro q hq
      by_contra hpos
      push Not at hpos
      have hN2ρ := hN2 ρ hρ h2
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

end RevealingRR.MainTheorem
