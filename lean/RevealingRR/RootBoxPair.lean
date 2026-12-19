import RevealingRR.Qualitative
import RevealingRR.TubeThresholds

/-!
# The `C¹` root boxes of N1, N3 in their weakest (two-point) form

The root boxes `hN1_root : ∀ ρ ∈ [0.1113, 0.1114], ∃ d > 0, HasDerivAt ΔN d ρ` and
`hN3_root : ∀ ρ ∈ [0.1706, 0.1707], ∃ d < 0, HasDerivAt ΔI d ρ` enter Proposition 8 (`nprop:alleq`)
only through `MainTheorem.threshold_N`, `threshold_I` (`single_sign_change`), i.e. through the
thresholds `ρ_N`, `ρ_I` as unique sign changes of `Δ_N`, `Δ_I` on `(0, ∞)` (N1, N3;
`nlem:singleCrossing`, `prop:NR`, `prop:IR`). Inside `single_sign_change` the derivative gives only
`ContinuousOn` and `StrictMonoOn` on the window. Here:

* §1 (generic) `crossesUpAt_of_sign_mono`: a sign change of `f` on `(0, ∞)` from the signs of `f`
  outside `[a, b]` and a continuous strictly increasing `g` with the signs of `f` on `[a, b]`; the
  two-point (secant) bound `TwoPoint` gives continuity and, with `m > 0`, strict monotonicity;
* §2 `Δ_I` through the polynomial `Π` (`Tube.PiI` at the starting efforts, `PiI0`): for `σ > 0`,
  `sign Δ_I = sign Π` (`deltaI_sign_PiI0`, from `PiI_eq` and Lemma N5.2 `N5_sign_at_zero`);
* §3 the two-point hypotheses `HN1Pair`, `HN3Pair` (the replacements of `hN1_root`, `hN3_root`);
* §4 `ThresholdsAt` (the threshold part of Proposition 8 `nprop:alleq`'s conclusion), from the old
  root boxes (`thresholds_of_root`) and from the two-point forms (`thresholds_of_pair`,
  `thresholds_of_certs`).

**Why `Π` and not `Δ_I`.** `Δ_I` contains a square root (`e0Iroot`); its
divided difference is not a polynomial in the pair tube's state. `Π = PiI ρ A B C` is a polynomial
in `ρ` and the starting efforts `(A, B, C) = (E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0))`, so
`Π(ρ₂) − Π(ρ₁) = h · DD(ρ₁, h, x₁, w)` exactly, with `x₁` the clock-1 state and `w` the
difference-quotient state of the pair tube at `u = 0`. The sign transfer is exact and proved here
once; its only side condition `σ > 0` is a cube sign on the clock-1 tube (as in `IPosIneq`).
`CrossesDownAt ΔI` needs nothing about `Δ_I` on the window beyond its sign.
-/

namespace RevealingRR.RootBox

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.Revelation

noncomputable section

/-! ## 1. Two-point bounds and single crossings (generic) -/

/-- **Two-point (secant) bound** on `[a, b]` with slopes in `[m, M]`. -/
def TwoPoint (f : ℝ → ℝ) (a b m M : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → m * (y - x) ≤ f y - f x ∧ f y - f x ≤ M * (y - x)

variable {f g : ℝ → ℝ} {a b m M : ℝ}

/-- A two-point bound makes `f` Lipschitz on `[a, b]` (constant `max |m| |M|`), hence continuous. -/
theorem TwoPoint.continuousOn (h : TwoPoint f a b m M) : ContinuousOn f (Icc a b) := by
  have hlip : LipschitzOnWith (Real.toNNReal (max |m| |M|)) f (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left (abs_nonneg m))]
    have hmM1 : -(max |m| |M|) ≤ m := by
      have := neg_abs_le m; have := le_max_left |m| |M|; linarith
    have hmM2 : M ≤ max |m| |M| := (le_abs_self M).trans (le_max_right _ _)
    rcases lt_trichotomy x y with hxy | hxy | hxy
    · obtain ⟨h1, h2⟩ := h x hx y hy hxy
      rw [abs_sub_comm x y, abs_of_pos (sub_pos.2 hxy), abs_sub_comm]
      exact abs_le.2 ⟨by nlinarith [sub_pos.2 hxy], by nlinarith [sub_pos.2 hxy]⟩
    · subst hxy; simp
    · obtain ⟨h1, h2⟩ := h y hy x hx hxy
      rw [abs_of_pos (sub_pos.2 hxy)]
      exact abs_le.2 ⟨by nlinarith [sub_pos.2 hxy], by nlinarith [sub_pos.2 hxy]⟩
  exact hlip.continuousOn

/-- A two-point bound with `m > 0` makes `f` strictly increasing on `[a, b]`. -/
theorem TwoPoint.strictMonoOn (h : TwoPoint f a b m M) (hm : 0 < m) : StrictMonoOn f (Icc a b) :=
  fun x hx y hy hxy => by
    have := (h x hx y hy hxy).1
    nlinarith [sub_pos.2 hxy]

/-- **Single crossing from a sign-equivalent monotone function** (`nlem:singleCrossing`-type; the
weakest form `single_sign_change` uses): if `f < 0` on `(0, a]`, `f > 0` on
`[b, ∞)`, and on `[a, b]` the function `f` has the signs of a continuous, strictly increasing `g`,
then `f` changes sign exactly once on `(0, ∞)`, at some `z ∈ (a, b)`. -/
theorem crossesUpAt_of_sign_mono (ha : 0 < a) (hab : a < b)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hsign : ∀ x ∈ Icc a b, (f x < 0 ↔ g x < 0) ∧ (0 < f x ↔ 0 < g x))
    (hcont : ContinuousOn g (Icc a b)) (hmono : StrictMonoOn g (Icc a b)) :
    ∃ z ∈ Ioo a b, CrossesUpAt f z := by
  have haI : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have hga : g a < 0 := (hsign a haI).1.1 (hneg a ⟨ha, le_rfl⟩)
  have hgb : 0 < g b := (hsign b hbI).2.1 (hpos b le_rfl)
  obtain ⟨z, hz, hgz⟩ := intermediate_value_Ioo hab.le hcont ⟨hga, hgb⟩
  have hzI : z ∈ Icc a b := Ioo_subset_Icc_self hz
  have hfz : f z = 0 := by
    rcases lt_trichotomy (f z) 0 with h | h | h
    · have := (hsign z hzI).1.1 h; rw [hgz] at this; exact absurd this (lt_irrefl 0)
    · exact h
    · have := (hsign z hzI).2.1 h; rw [hgz] at this; exact absurd this (lt_irrefl 0)
  have key : ∀ x, 0 < x → (x < z → f x < 0) ∧ (z < x → 0 < f x) := by
    intro x hx
    refine ⟨fun hxz => ?_, fun hxz => ?_⟩
    · rcases le_or_gt x a with h | h
      · exact hneg x ⟨hx, h⟩
      · have hxI : x ∈ Icc a b := ⟨h.le, hxz.le.trans hzI.2⟩
        have := hmono hxI hzI hxz
        exact (hsign x hxI).1.2 (by rw [hgz] at this; exact this)
    · rcases le_or_gt b x with h | h
      · exact hpos x h
      · have hxI : x ∈ Icc a b := ⟨hzI.1.trans hxz.le, h.le⟩
        have := hmono hzI hxI hxz
        exact (hsign x hxI).2.2 (by rw [hgz] at this; exact this)
  refine ⟨z, hz, ha.trans hz.1, fun x hx => ⟨⟨fun h => ?_, (key x hx).1⟩,
    ⟨fun h => ?_, fun h => h ▸ hfz⟩, ⟨fun h => ?_, (key x hx).2⟩⟩⟩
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

/-- **The weakest form**: `ContinuousOn` and
`StrictMonoOn` on the window replace the derivative of `crossesUpAt_of_deriv`. -/
theorem crossesUpAt_of_mono (ha : 0 < a) (hab : a < b)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hcont : ContinuousOn f (Icc a b)) (hmono : StrictMonoOn f (Icc a b)) :
    ∃ z ∈ Ioo a b, CrossesUpAt f z :=
  crossesUpAt_of_sign_mono ha hab hneg hpos (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) hcont hmono

/-- **Two-point form of the root box**: a drop-in
replacement of `crossesUpAt_of_deriv` (`Qualitative.lean`; `nlem:singleCrossing`). -/
theorem crossesUpAt_of_two_point (ha : 0 < a) (hab : a < b) (hm : 0 < m)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hpair : TwoPoint f a b m M) : ∃ z ∈ Ioo a b, CrossesUpAt f z :=
  crossesUpAt_of_mono ha hab hneg hpos hpair.continuousOn (hpair.strictMonoOn hm)

/-- **Two-point form through a sign-equivalent function** (the `g`-sign variant):
the two-point bound is on `g`, which has the signs of `f` on the window. -/
theorem crossesUpAt_of_two_point_sign (ha : 0 < a) (hab : a < b) (hm : 0 < m)
    (hneg : ∀ x ∈ Ioc 0 a, f x < 0) (hpos : ∀ x, b ≤ x → 0 < f x)
    (hsign : ∀ x ∈ Icc a b, (f x < 0 ↔ g x < 0) ∧ (0 < f x ↔ 0 < g x))
    (hpair : TwoPoint g a b m M) : ∃ z ∈ Ioo a b, CrossesUpAt f z :=
  crossesUpAt_of_sign_mono ha hab hneg hpos hsign hpair.continuousOn (hpair.strictMonoOn hm)

/-! ## 2. `Δ_I` through the polynomial `Π` -/

/-- `σ = ė^{1,A}` at `p = 0` at the starting efforts: `sigmaI ρ (E^{1,A}_A(0)) (E^{1,B}_A(0))`. -/
def sigmaI0 (ρ : ℝ) : ℝ := sigmaI ρ (E1A ρ 0) (E1B ρ 0)

/-- `Π` at the starting efforts: `PiI ρ (E^{1,A}_A(0)) (E^{1,B}_A(0)) (E^{0,B}_A(0))`
(`Φ(0) (B − A)² = Π`, `PiI_eq`). -/
def PiI0 (ρ : ℝ) : ℝ := PiI ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0)

/-- **`sign Δ_I = sign Π`** (Lemma N5.2 `N5_sign_at_zero` with `PiI_eq`; `prop:IR`,
`eq:revinstant`, `eq:e0bullet`): for `ρ > 0` with `σ > 0` at the starting efforts. The other side
conditions of N5.2 are theorems: `A < B` (`D4ii.xA_bounds`, Proposition 6 `prop:e1Ae1B`), `A < 1`
(`V_at_zero`), `e⁰_I > 0` the root of `eq:e0bullet` (`e0Iroot_spec`). -/
theorem deltaI_sign_PiI0 {ρ : ℝ} (hρ : 0 < ρ) (hσ : 0 < sigmaI0 ρ) :
    (0 < ΔI ρ ↔ 0 < PiI0 ρ) ∧ (ΔI ρ = 0 ↔ PiI0 ρ = 0) ∧ (ΔI ρ < 0 ↔ PiI0 ρ < 0) := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hV1A0, -, -, -, -⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  have hAB := (D4ii.xA_bounds hSM hρ le_rfl zero_lt_one).1
  have hA1 : E1A ρ 0 < 1 := by simp only [V1A] at hV1A0; linarith
  have h := NumericalReductions.N5_sign_at_zero (C := E0B ρ 0) hρ hA1 hAB hσ he0I hqI
  have hΔ : ΔI ρ = revInstant 1 1 ρ (1 - E1A ρ 0) (1 - E1B ρ 0)
      (e0Iroot ρ (V1A ρ 0) (V0B ρ 0)) := rfl
  have hBA : 0 < (E1B ρ 0 - E1A ρ 0) ^ 2 := by have := sub_pos.2 hAB; positivity
  have hP : PiI0 ρ = NumericalReductions.PhiN5 ρ (E1A ρ 0) (E1B ρ 0) (E0B ρ 0) 0 *
      (E1B ρ 0 - E1A ρ 0) ^ 2 := (PiI_eq ρ _ _ _ hAB.ne).symm
  rw [hΔ, hP]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h.1, mul_pos_iff_of_pos_right hBA]
  · rw [← h.2.1, mul_eq_zero, or_iff_left (ne_of_gt hBA)]
  · rw [← h.2.2, mul_neg_iff, or_iff_right (fun hc => absurd hBA (not_lt.2 hc.2.le))]
    exact ⟨fun hc => ⟨hc, hBA⟩, fun hc => hc.1⟩

/-! ## 3. The two-point hypotheses (replacing `hN1_root`, `hN3_root`) -/

/-- **N1 root box, two-point form** (replaces `hN1_root`; N1,
`nlem:singleCrossing`): secant slopes of `Δ_N` on `[0.1113, 0.1114]` lie in `[m, M]`, `m > 0`.
Float values: `[0.0443, 0.0447]` (degree 6), true derivative `0.04448`. This
is `TwoPoint ΔN (1113/10000) (1114/10000) m M` written out. -/
def HN1Pair : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000),
    ∀ ρ₂ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ρ₁ < ρ₂ →
      m * (ρ₂ - ρ₁) ≤ ΔN ρ₂ - ΔN ρ₁ ∧ ΔN ρ₂ - ΔN ρ₁ ≤ M * (ρ₂ - ρ₁)

/-- **N3 root box, two-point form through `Π`** (replaces `hN3_root`; N3,
`prop:IR`): on `[0.1706, 0.1707]`, `σ > 0` at the starting efforts (float `σ ≥ 0.053`) and `Π`
decreases with secant slopes in `[−M, −m]`, `m > 0` (float `[−0.004800, −0.004795]`). This is
`0 < sigmaI0` on the window and `TwoPoint (fun ρ => −PiI0 ρ) (1706/10000) (1707/10000) m M`
written out. -/
def HN3Pair : Prop :=
  (∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), 0 < sigmaI0 ρ) ∧
    ∃ m M : ℝ, 0 < m ∧ ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000),
      ∀ ρ₂ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ρ₁ < ρ₂ →
        m * (ρ₂ - ρ₁) ≤ PiI0 ρ₁ - PiI0 ρ₂ ∧ PiI0 ρ₁ - PiI0 ρ₂ ≤ M * (ρ₂ - ρ₁)

/-! ## 4. The thresholds -/

/-- **The thresholds** (the first four conjuncts of Proposition 8 `nprop:alleq`'s conclusion
`F234.Prop12Conclusion`; N1, N3, `nlem:singleCrossing`, `prop:NR`, `prop:IR`): `Δ_N` crosses zero
once on `(0, ∞)`, upwards, at `ρ_N ∈ (0.1113, 0.1114)`, and `Δ_I` once, downwards, at
`ρ_I ∈ (0.1706, 0.1707)`. This is all that Proposition 8 `nprop:alleq`'s proof takes from N1 and N3
(`MainTheorem.prop_alleq_pure`). -/
def ThresholdsAt : Prop :=
  (∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∀ ρ, 0 < ρ →
      (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
    ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000), ∀ ρ, 0 < ρ →
      (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)

/-- **The old root boxes give the thresholds** (`MainTheorem.threshold_N`, `threshold_I`): the
chain through `ThresholdsAt` contains the existing one. -/
theorem thresholds_of_root
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0) : ThresholdsAt :=
  ⟨threshold_N hN1 hN1_tail, threshold_I hN3 hN3_tail⟩

/-- **The thresholds from the signs and the two-point forms** (N1, N3,
`nlem:singleCrossing`): `crossesUpAt_of_two_point` for `Δ_N`, and `crossesUpAt_of_two_point_sign`
for `−Δ_I` with `g = −Π` (`deltaI_sign_PiI0`). -/
theorem thresholds_of_pair
    (hN1neg : ∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0)
    (hN1pos : ∀ ρ : ℝ, 1114 / 10000 ≤ ρ → 0 < ΔN ρ) (hN1 : HN1Pair)
    (hN3pos : ∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ)
    (hN3neg : ∀ ρ : ℝ, 1707 / 10000 ≤ ρ → ΔI ρ < 0) (hN3 : HN3Pair) : ThresholdsAt := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m, M, hm, hpair⟩ := hN1
    obtain ⟨z, hz, h⟩ := crossesUpAt_of_two_point (M := M) (by norm_num) (by norm_num) hm hN1neg
      hN1pos hpair
    exact ⟨z, hz, h.2⟩
  · obtain ⟨hσ, m, M, hm, hpair⟩ := hN3
    have hsign : ∀ x ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000),
        ((fun ρ => -ΔI ρ) x < 0 ↔ (fun ρ => -PiI0 ρ) x < 0) ∧
          (0 < (fun ρ => -ΔI ρ) x ↔ 0 < (fun ρ => -PiI0 ρ) x) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx.1
      obtain ⟨h1, -, h3⟩ := deltaI_sign_PiI0 hx0 (hσ x hx)
      simp only [Left.neg_neg_iff, Left.neg_pos_iff]
      exact ⟨h1, h3⟩
    have hpair' : TwoPoint (fun ρ => -PiI0 ρ) (1706 / 10000) (1707 / 10000) m M :=
      fun x hx y hy hxy => by
        obtain ⟨h1, h2⟩ := hpair x hx y hy hxy
        constructor <;> linarith
    obtain ⟨z, hz, h⟩ := crossesUpAt_of_two_point_sign (f := fun ρ => -ΔI ρ) (by norm_num)
      (by norm_num) hm (fun x hx => by simp [hN3pos x hx]) (fun x hx => by simp [hN3neg x hx])
      hsign hpair'
    exact ⟨z, hz, (crossesDownAt_iff.2 h).2⟩

/-- **The thresholds from the certified tube data and the two-point forms**: the signs outside the
windows are `Data_thresholds.Certificate.deltaN_neg`, `deltaN_pos`, `deltaI_pos`, `deltaI_neg`
(designs (a) and (d), Theorem S; polynomial certificates), so `hN1_tail`, `hN3_tail` are not
needed. -/
theorem thresholds_of_certs (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hN1 : HN1Pair) (hN3 : HN3Pair) : ThresholdsAt :=
  thresholds_of_pair (hth.deltaN_neg hex) (hth.deltaN_pos hex) hN1 (hth.deltaI_pos hex)
    (hth.deltaI_neg hex) hN3

/-! ### Sign conjuncts recovered from the thresholds -/

/-- `Δ_N < 0` on `(0, 0.1113]` (`hN1.1`), from `ThresholdsAt`. -/
theorem ThresholdsAt.deltaN_neg (h : ThresholdsAt) : ∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0 :=
  fun ρ hρ => by
    obtain ⟨⟨ρN, hρN, hN⟩, -⟩ := h
    exact ((hN ρ hρ.1).1).2 (lt_of_le_of_lt hρ.2 hρN.1)

/-- `Δ_I > 0` on `(0, 0.1706]` (`hN3.1`), from `ThresholdsAt`. -/
theorem ThresholdsAt.deltaI_pos (h : ThresholdsAt) : ∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ :=
  fun ρ hρ => by
    obtain ⟨-, ⟨ρI, hρI, hI⟩⟩ := h
    exact ((hI ρ hρ.1).1).2 (lt_of_le_of_lt hρ.2 hρI.1)

/-- `Δ_I < 0` on `[0.1707, ∞)` (`hN3.2.1` and `hN3_tail`), from `ThresholdsAt`. -/
theorem ThresholdsAt.deltaI_neg (h : ThresholdsAt) : ∀ ρ : ℝ, 1707 / 10000 ≤ ρ → ΔI ρ < 0 :=
  fun ρ hρ => by
    obtain ⟨-, ⟨ρI, hρI, hI⟩⟩ := h
    exact ((hI ρ (lt_of_lt_of_le (by norm_num) hρ)).2.2).2 (lt_of_lt_of_le hρI.2 hρ)

/-! ## 5. Extraction: the two-point forms from the pair tube at `u = 0`

The interface between the pair tube and the headline. The pair tube delivers, at the starting
belief `p = 0`, an enclosure of the divided difference of the starting efforts `eS0`, `eA0`
(`Tube.eS0`, `Tube.eA0`) for every pair `ρ₁ < ρ₂` of the window (`DDAtZero`); the clock-1 tube
delivers `eA0 ρ` itself. The remaining inequalities are polynomial in `(ρ₁, h)` and a cube (`hext`, `hσ`). -/

/-- **The divided difference of a starting state at `p = 0` is enclosed** on `[a, b]`
(the `w` face at `u = 0`): for all `ρ₁ < ρ₂` in `[a, b]`,
`|(x0 ρ₂ − x0 ρ₁)/(ρ₂ − ρ₁) − Zw(ρ₁, ρ₂ − ρ₁)|_i ≤ θ` in every coordinate. -/
def DDAtZero {m : ℕ} (x0 : ℝ → Fin m → ℝ) (a b : ℝ) (Zw : ℝ → ℝ → Fin m → ℝ) (θ : ℝ) : Prop :=
  ∀ ρ₁ ∈ Icc a b, ∀ ρ₂ ∈ Icc a b, ρ₁ < ρ₂ → ∀ i,
    |(x0 ρ₂ i - x0 ρ₁ i) / (ρ₂ - ρ₁) - Zw ρ₁ (ρ₂ - ρ₁) i| ≤ θ

/-- **`HN1Pair` from the two `w` faces at `u = 0`** (N1,
`nlem:singleCrossing`): `Δ_N = E¹_S(0) − E^{1,A}_A(0)` (`Tube.ΔN_eq`), so its divided difference
is the difference of the first coordinates of the two enclosed divided differences; `hext` is a
polynomial inequality in `(ρ₁, h)` on the window. -/
theorem hN1Pair_of_DD {ZS : ℝ → ℝ → Fin 2 → ℝ} {ZA : ℝ → ℝ → Fin 3 → ℝ} {θS θA m M : ℝ}
    (hS : DDAtZero eS0 (1113 / 10000) (1114 / 10000) ZS θS)
    (hA : DDAtZero eA0 (1113 / 10000) (1114 / 10000) ZA θA) (hm : 0 < m)
    (hext : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1114 / 10000 - ρ₁),
      m + θS + θA ≤ ZS ρ₁ h 0 - ZA ρ₁ h 0 ∧ ZS ρ₁ h 0 - ZA ρ₁ h 0 + θS + θA ≤ M) : HN1Pair := by
  refine ⟨m, M, hm, fun ρ₁ h1 ρ₂ h2 hlt => ?_⟩
  have hh : 0 < ρ₂ - ρ₁ := sub_pos.2 hlt
  obtain ⟨e1, e2⟩ := hext ρ₁ h1 (ρ₂ - ρ₁) ⟨hh, by linarith [h2.2]⟩
  have s := abs_le.1 (hS ρ₁ h1 ρ₂ h2 hlt 0)
  have a := abs_le.1 (hA ρ₁ h1 ρ₂ h2 hlt 0)
  have hq : (ΔN ρ₂ - ΔN ρ₁) / (ρ₂ - ρ₁) =
      (eS0 ρ₂ 0 - eS0 ρ₁ 0) / (ρ₂ - ρ₁) - (eA0 ρ₂ 0 - eA0 ρ₁ 0) / (ρ₂ - ρ₁) := by
    rw [ΔN_eq, ΔN_eq]; ring
  have hlo : m ≤ (ΔN ρ₂ - ΔN ρ₁) / (ρ₂ - ρ₁) := by rw [hq]; linarith [s.1, a.2]
  have hhi : (ΔN ρ₂ - ΔN ρ₁) / (ρ₂ - ρ₁) ≤ M := by rw [hq]; linarith [s.2, a.1]
  exact ⟨(le_div_iff₀ hh).1 hlo, (div_le_iff₀ hh).1 hhi⟩

/-- `Π` (`Tube.PiI`) along a pair at `u = 0`, divided by `h`: `(Π(ρ₁ + h, x + h w) − Π(ρ₁, x))/h`
(an exact polynomial in `(ρ₁, h, x, w)` after division). -/
def PiDD (ρ₁ h : ℝ) (x w : Fin 3 → ℝ) : ℝ :=
  (PiI (ρ₁ + h) (x 0 + h * w 0) (x 1 + h * w 1) (x 2 + h * w 2) - PiI ρ₁ (x 0) (x 1) (x 2)) / h

/-- **`HN3Pair` from the clock-1 tube and the `w` face at `u = 0`** (N3,
`prop:IR`): `eA0 ρ` lies in the cube of radius `θ1` around `Z1 ρ` (`h1`, the clock-1
tube at `p = 0`), the divided difference of `eA0` in the cube of radius `θA` around `ZA` (`hA`);
`σ > 0` on the first cube (`hσ`) and `−PiDD ∈ [m, M]` on the product of the cubes (`hext`) are
polynomial inequalities on a box. -/
theorem hN3Pair_of_DD {Z1 : ℝ → Fin 3 → ℝ} {ZA : ℝ → ℝ → Fin 3 → ℝ} {θ1 θA m M : ℝ}
    (h1 : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ i, |eA0 ρ i - Z1 ρ i| ≤ θ1)
    (hA : DDAtZero eA0 (1706 / 10000) (1707 / 10000) ZA θA)
    (hσ : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ1) →
      0 < sigmaI ρ (Z1 ρ 0 + δ 0) (Z1 ρ 1 + δ 1))
    (hm : 0 < m)
    (hext : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1707 / 10000 - ρ₁),
      ∀ δ δw : Fin 3 → ℝ, (∀ i, |δ i| ≤ θ1) → (∀ i, |δw i| ≤ θA) →
        m ≤ -PiDD ρ₁ h (Z1 ρ₁ + δ) (ZA ρ₁ h + δw) ∧ -PiDD ρ₁ h (Z1 ρ₁ + δ) (ZA ρ₁ h + δw) ≤ M) :
    HN3Pair := by
  refine ⟨fun ρ hρ => ?_, m, M, hm, fun ρ₁ hρ₁ ρ₂ hρ₂ hlt => ?_⟩
  · have h := hσ ρ hρ (eA0 ρ - Z1 ρ) fun i => by simpa using h1 ρ hρ i
    simpa [sigmaI0, eA0] using h
  · set h := ρ₂ - ρ₁ with hhdef
    have hh : 0 < h := sub_pos.2 hlt
    have hδ : ∀ i, |(eA0 ρ₁ - Z1 ρ₁) i| ≤ θ1 := fun i => by simpa using h1 ρ₁ hρ₁ i
    have hδw : ∀ i, |((fun j => (eA0 ρ₂ j - eA0 ρ₁ j) / h) - ZA ρ₁ h) i| ≤ θA := fun i => by
      simpa using hA ρ₁ hρ₁ ρ₂ hρ₂ hlt i
    obtain ⟨e1, e2⟩ := hext ρ₁ hρ₁ h ⟨hh, by linarith [hρ₂.2]⟩ _ _ hδ hδw
    have hx : Z1 ρ₁ + (eA0 ρ₁ - Z1 ρ₁) = eA0 ρ₁ := by abel
    have hw : ZA ρ₁ h + ((fun j => (eA0 ρ₂ j - eA0 ρ₁ j) / h) - ZA ρ₁ h) =
        fun j => (eA0 ρ₂ j - eA0 ρ₁ j) / h := by abel
    rw [hx, hw] at e1 e2
    have hk : ∀ j : Fin 3, eA0 ρ₁ j + h * ((eA0 ρ₂ j - eA0 ρ₁ j) / h) = eA0 ρ₂ j := fun j => by
      field_simp; ring
    have hρ : ρ₁ + h = ρ₂ := by rw [hhdef]; ring
    have hD : PiDD ρ₁ h (eA0 ρ₁) (fun j => (eA0 ρ₂ j - eA0 ρ₁ j) / h) =
        (PiI0 ρ₂ - PiI0 ρ₁) / h := by
      simp only [PiDD, hk, hρ]
      simp [PiI0, eA0]
    rw [hD] at e1 e2
    have e1' : m * h ≤ PiI0 ρ₁ - PiI0 ρ₂ := by
      have := (le_div_iff₀ hh).1 (show m ≤ (PiI0 ρ₁ - PiI0 ρ₂) / h by
        rw [show (PiI0 ρ₁ - PiI0 ρ₂) / h = -((PiI0 ρ₂ - PiI0 ρ₁) / h) by ring]; exact e1)
      linarith
    have e2' : PiI0 ρ₁ - PiI0 ρ₂ ≤ M * h := by
      have := (div_le_iff₀ hh).1 (show (PiI0 ρ₁ - PiI0 ρ₂) / h ≤ M by
        rw [show (PiI0 ρ₁ - PiI0 ρ₂) / h = -((PiI0 ρ₂ - PiI0 ρ₁) / h) by ring]; exact e2)
      linarith
    exact ⟨e1', e2'⟩

end

end RevealingRR.RootBox
