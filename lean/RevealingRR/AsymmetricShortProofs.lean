import RevealingRR.AsymmetricDynamicsUpper

/-!
# The three short proofs of the revised supplement, step by step

From the Supplementary Appendix:

* (a) Lemma SE.3 `lem:EAB`, first paragraph of its proof:
  `φ^{1,B}`, `φ^{1,A}` are well defined, continuous and strictly increasing, through the function
  `ϑ(z) = ψ(ψ(z))/z`, and the equivalence `eq:psipsi`; and the next paragraph.
* (b) Lemma SE.9 `lem:gdec`: `g(p) = (1 − p²) φ^{1,B}(p)/p` is strictly decreasing.
* (c) Lemma SE.5 `lem:e0Bdec`, also under closed bounds (`lem_e0Bdec_pointwise`,
  `lem_e0Bdec_weak`).
* (d) Its application at the initial date in the proof of Lemma SE.6 `lem:constraints1p`:
  `e0Bdec_at_initial_date`, which gives the hypothesis `h06` of `lem_constraints1p`.

Each step of the text is one theorem, in the text's order, proved by the text's argument. Existing
results proved by another route (`psipsi_mul_lt`, `lem_EAB_strictMono`, `gH0_strictAntiOn`,
`lem_E1Bconcave`, `lem_e0Bdec_core`) are not used in the proofs here; the only earlier results used
are definitions (`psi`, `psiInv`, `Upsilon`, `IsPhiB`, `phiB`, `phiA`, `bigPsi`, `gH0`, `F0B`,
`IsCrit`), elementary facts about `ψ` (monotonicity, `ψ⁻¹` as inverse), the unpacking
`isPhiB_iff_fixed` and the generic `continuousOn_of_strictMonoOn_of_surj`. Cross-checks against
the earlier results are at the end of the file.

The model is normalized (`v = a = 1`, `r` stands for `ρ`).
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

namespace ShortProofs

/-! ## (a) Lemma `lem:EAB`: `φ^{1,B}` and `φ^{1,A}` through `ϑ(z) = ψ(ψ(z))/z` -/

/-- **Step a1 (identity), `lem:EAB` proof.** On `(0,1)`,
`ψ(y)/y² = 1/(2(1 − y)) − r/y²`. -/
theorem psi_div_sq_eq {r y : ℝ} (hy0 : y ≠ 0) (hy1 : y < 1) :
    psi r y / y ^ 2 = 1 / (2 * (1 - y)) - r / y ^ 2 := by
  unfold psi
  have : (1 - y) ≠ 0 := by linarith
  field_simp

/-- **Step a1 (identity), `lem:EAB` proof.** On `(0,1)`,
`ψ(z)/z = z/(2(1 − z)) − r/z`. -/
theorem psi_div_eq {r z : ℝ} (hz0 : z ≠ 0) (hz1 : z < 1) :
    psi r z / z = z / (2 * (1 - z)) - r / z := by
  unfold psi
  have : (1 - z) ≠ 0 := by linarith
  field_simp

/-- **Step a1 (monotonicity), `lem:EAB` proof.** "On `(0,1)`, the function
`ψ(y)/y² = 1/(2(1−y)) − r/y²` … is strictly increasing." -/
theorem psi_div_sq_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun y => psi r y / y ^ 2) (Ioo 0 1) := by
  intro x hx y hy hxy
  simp only
  rw [psi_div_sq_eq hx.1.ne' hx.2, psi_div_sq_eq hy.1.ne' hy.2]
  have h1 : 1 / (2 * (1 - x)) < 1 / (2 * (1 - y)) :=
    one_div_lt_one_div_of_lt (by linarith [hy.2]) (by linarith)
  have h2 : r / y ^ 2 < r / x ^ 2 :=
    div_lt_div_of_pos_left hr (pow_pos hx.1 2) (by nlinarith [hx.1])
  linarith

/-- **Step a1 (monotonicity), `lem:EAB` proof.** "On `(0,1)`, … `ψ(z)/z = z/(2(1−z)) − r/z`
[is] strictly increasing." -/
theorem psi_div_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun z => psi r z / z) (Ioo 0 1) := by
  intro x hx y hy hxy
  simp only
  rw [psi_div_eq hx.1.ne' hx.2, psi_div_eq hy.1.ne' hy.2]
  have h1 : x / (2 * (1 - x)) < y / (2 * (1 - y)) := by
    rw [div_lt_div_iff₀ (by linarith [hx.2]) (by linarith [hy.2])]
    nlinarith
  have h2 : r / y < r / x := div_lt_div_of_pos_left hr hx.1 hxy
  linarith

/-- The set `Z := [ψ⁻¹(ψ⁻¹(0)), ψ⁻¹(1))` of the proof of `lem:EAB`. -/
def setZ (r : ℝ) : Set ℝ := Ico (psiInv r (psiInv r 0)) (psiInv r 1)

/-- `ϑ(z) := ψ(ψ(z))/z` (proof of `lem:EAB`); the same function as `bigPsi`. -/
def theta (r z : ℝ) : ℝ := psi r (psi r z) / z

/-- Facts about the end points of `Z`: `ψ⁻¹(0) ∈ (0,1)`, `ψ(ψ⁻¹(0)) = 0`,
`z₀ := ψ⁻¹(ψ⁻¹(0)) ∈ (0,1)`
with `ψ(z₀) = ψ⁻¹(0)`, and `z₁ := ψ⁻¹(1) ∈ [0,1)` with `ψ(z₁) = 1`. -/
theorem setZ_ends {r : ℝ} (hr : 0 < r) :
    0 < psiInv r 0 ∧ psiInv r 0 < 1 ∧ psi r (psiInv r 0) = 0 ∧
    0 < psiInv r (psiInv r 0) ∧ psiInv r (psiInv r 0) < 1 ∧
      psi r (psiInv r (psiInv r 0)) = psiInv r 0 ∧
    0 ≤ psiInv r 1 ∧ psiInv r 1 < 1 ∧ psi r (psiInv r 1) = 1 := by
  obtain ⟨-, hu1, hu⟩ := psiInv_spec (r := r) (y := 0) (by linarith)
  have hu0 : 0 < psiInv r 0 := psiInv_pos (by linarith)
  obtain ⟨-, hz1, hz⟩ := psiInv_spec (r := r) (y := psiInv r 0) (by linarith)
  have hz0 : 0 < psiInv r (psiInv r 0) := psiInv_pos (by linarith)
  obtain ⟨hw0, hw1, hw⟩ := psiInv_spec (r := r) (y := 1) (by linarith)
  exact ⟨hu0, hu1, hu, hz0, hz1, hz, hw0, hw1, hw⟩

/-- **Step a2, `lem:EAB` proof.** "On `Z := [ψ⁻¹(ψ⁻¹(0)), ψ⁻¹(1))`, … `ψ(z) > 0`
and
`ψ(ψ(z)) ≥ 0`"; also `Z ⊂ (0,1)` and `ψ(z) < 1` on `Z`, which the next step uses. -/
theorem mem_setZ {r z : ℝ} (hr : 0 < r) (hz : z ∈ setZ r) :
    0 < z ∧ z < 1 ∧ 0 < psi r z ∧ psi r z < 1 ∧ 0 ≤ psi r (psi r z) := by
  obtain ⟨hu0, hu1, hu, hz0, hz1, hzz, hw0, hw1, hw⟩ := setZ_ends hr
  have hzpos : 0 < z := hz0.trans_le hz.1
  have hzlt : z < 1 := hz.2.trans hw1
  have hy0 : psiInv r 0 ≤ psi r z := by rw [← hzz]; exact psi_le_psi hz0.le hz.1 hzlt
  have hy1 : psi r z < 1 := by rw [← hw]; exact psi_lt_psi hzpos.le hz.2 hw1
  have hyy : 0 ≤ psi r (psi r z) := by rw [← hu]; exact psi_le_psi hu0.le hy0 hy1
  exact ⟨hzpos, hzlt, hu0.trans_le hy0, hy1, hyy⟩

/-- **Step a3 (identity), `lem:EAB` proof.**
`ψ(ψ(z))/z² = ψ(ψ(z))/ψ(z)² · (ψ(z)/z)²`. -/
theorem psipsi_div_sq_eq {r z : ℝ} (hz : z ≠ 0) (hy : psi r z ≠ 0) :
    psi r (psi r z) / z ^ 2 = psi r (psi r z) / psi r z ^ 2 * (psi r z / z) ^ 2 := by
  field_simp

/-- **Step a4, `lem:EAB` proof.** "`ψ(ψ(z))/z²` … is therefore strictly increasing" on `Z`:
the product of the nonnegative, strictly increasing `ψ(y)/y²` at `y = ψ(z)` and the square of the
positive, strictly increasing `ψ(z)/z` (step a1, with `ψ` increasing and `ψ(Z) ⊂ (0,1)`,
step a2). -/
theorem psipsi_div_sq_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun z => psi r (psi r z) / z ^ 2) (setZ r) := by
  intro z hz z' hz' hlt
  obtain ⟨hz0, hz1, hy0, hy1, hyy⟩ := mem_setZ hr hz
  obtain ⟨hz0', hz1', hy0', hy1', hyy'⟩ := mem_setZ hr hz'
  simp only
  rw [psipsi_div_sq_eq hz0.ne' hy0.ne', psipsi_div_sq_eq hz0'.ne' hy0'.ne']
  have hyl : psi r z < psi r z' := psi_lt_psi hz0.le hlt hz1'
  -- first factor: nonnegative and strictly increasing
  have f1 : psi r (psi r z) / psi r z ^ 2 < psi r (psi r z') / psi r z' ^ 2 :=
    psi_div_sq_strictMonoOn hr ⟨hy0, hy1⟩ ⟨hy0', hy1'⟩ hyl
  have f10 : 0 ≤ psi r (psi r z) / psi r z ^ 2 := div_nonneg hyy (sq_nonneg _)
  -- second factor: positive and strictly increasing
  have g1 : psi r z / z < psi r z' / z' :=
    psi_div_strictMonoOn hr ⟨hz0, hz1⟩ ⟨hz0', hz1'⟩ hlt
  have g0 : 0 < psi r z / z := div_pos hy0 hz0
  have g2 : (psi r z / z) ^ 2 < (psi r z' / z') ^ 2 := pow_lt_pow_left₀ g1 g0.le two_ne_zero
  have g20 : 0 < (psi r z' / z') ^ 2 := by positivity
  calc psi r (psi r z) / psi r z ^ 2 * (psi r z / z) ^ 2
      ≤ psi r (psi r z) / psi r z ^ 2 * (psi r z' / z') ^ 2 :=
        mul_le_mul_of_nonneg_left g2.le f10
    _ < psi r (psi r z') / psi r z' ^ 2 * (psi r z' / z') ^ 2 :=
        mul_lt_mul_of_pos_right f1 g20

/-- **Step a5, `lem:EAB` proof.** "and so is `ϑ(z) := ψ(ψ(z))/z`": `ϑ(z) = z · ψ(ψ(z))/z²`,
the product of the positive increasing `z` and the nonnegative strictly increasing `ψ(ψ(z))/z²`. -/
theorem theta_strictMonoOn {r : ℝ} (hr : 0 < r) : StrictMonoOn (theta r) (setZ r) := by
  intro z hz z' hz' hlt
  obtain ⟨hz0, -, -, -, hyy⟩ := mem_setZ hr hz
  obtain ⟨hz0', -, -, -, -⟩ := mem_setZ hr hz'
  have k := psipsi_div_sq_strictMonoOn hr hz hz' hlt
  simp only at k
  have e : ∀ w : ℝ, w ≠ 0 → theta r w = w * (psi r (psi r w) / w ^ 2) := by
    intro w hw; unfold theta; field_simp
  rw [e z hz0.ne', e z' hz0'.ne']
  have k0 : 0 ≤ psi r (psi r z) / z ^ 2 := div_nonneg hyy (sq_nonneg _)
  calc z * (psi r (psi r z) / z ^ 2) ≤ z' * (psi r (psi r z) / z ^ 2) :=
        mul_le_mul_of_nonneg_right hlt.le k0
    _ < z' * (psi r (psi r z') / z' ^ 2) := mul_lt_mul_of_pos_left k hz0'

/-- **Step a6 (continuity), `lem:EAB` proof.** `ϑ` "rises continuously": it is
continuous on `Z`. -/
theorem theta_continuousOn {r : ℝ} (hr : 0 < r) : ContinuousOn (theta r) (setZ r) := by
  have hpsi : ContinuousOn (psi r) (setZ r) :=
    (continuousOn_psi r).mono (fun z hz => show z < 1 from (mem_setZ hr hz).2.1)
  have hpp : ContinuousOn (fun z => psi r (psi r z)) (setZ r) :=
    (continuousOn_psi r).comp hpsi (fun z hz => show psi r z < 1 from (mem_setZ hr hz).2.2.2.1)
  exact hpp.div continuousOn_id (fun z hz => (mem_setZ hr hz).1.ne')

/-- **Step a6 (from `0`), `lem:EAB` proof.** `ϑ` rises "from `0`": `ϑ(ψ⁻¹(ψ⁻¹(0))) = 0`,
at the left end of `Z`. -/
theorem theta_left {r : ℝ} (hr : 0 < r) :
    psiInv r (psiInv r 0) ∈ setZ r ∧ theta r (psiInv r (psiInv r 0)) = 0 := by
  obtain ⟨hu0, hu1, hu, hz0, hz1, hzz, hw0, hw1, hw⟩ := setZ_ends hr
  refine ⟨⟨le_rfl, ?_⟩, ?_⟩
  · exact lt_of_psi_lt_psi hw0 hz1 (by rw [hzz, hw]; exact hu1)
  · unfold theta; rw [hzz, hu, zero_div]

/-- **Step a6 (to `+∞`), `lem:EAB` proof.** `ϑ` rises "to `+∞`": it takes values above any
`M ≥ 0` on `Z` (at `z = ψ⁻¹(ψ⁻¹(M))`, `ϑ(z) = M/z ≥ M`). -/
theorem theta_unbounded {r : ℝ} (hr : 0 < r) {M : ℝ} (hM : 0 ≤ M) :
    ∃ z ∈ setZ r, M ≤ theta r z := by
  obtain ⟨hu0, hu1, hu, hz0, hz1, hzz, hw0, hw1, hw⟩ := setZ_ends hr
  obtain ⟨hv0, hv1, hv⟩ := psiInv_spec (r := r) (y := M) (by linarith)
  obtain ⟨hx0, hx1, hx⟩ := psiInv_spec (r := r) (y := psiInv r M) (by linarith)
  set v := psiInv r M
  set x := psiInv r v
  have hxZ : x ∈ setZ r := by
    refine ⟨?_, ?_⟩
    · -- `ψ⁻¹(0) ≤ v` since `ψ(ψ⁻¹(0)) = 0 ≤ M = ψ(v)`
      have h1 : psiInv r 0 ≤ v := le_of_psi_le_psi hv0 hu1 (by rw [hu, hv]; exact hM)
      exact le_of_psi_le_psi hx0 hz1 (by rw [hzz, hx]; exact h1)
    · exact lt_of_psi_lt_psi hw0 hx1 (by rw [hx, hw]; exact hv1)
  obtain ⟨hxpos, hxlt, -, -, -⟩ := mem_setZ hr hxZ
  refine ⟨x, hxZ, ?_⟩
  unfold theta
  rw [hx, hv, le_div_iff₀ hxpos]
  nlinarith

/-- **Step a6 (consequence), `lem:EAB` proof.** As `ϑ` rises continuously from `0` to
`+∞` on `Z`, it takes every value `p ≥ 0` there (intermediate value theorem). -/
theorem theta_surj {r : ℝ} (hr : 0 < r) {p : ℝ} (hp : 0 ≤ p) : ∃ z ∈ setZ r, theta r z = p := by
  obtain ⟨hz0Z, hth0⟩ := theta_left hr
  obtain ⟨zM, hzM, hM⟩ := theta_unbounded hr hp
  have hle : psiInv r (psiInv r 0) ≤ zM := hzM.1
  have hsub : Icc (psiInv r (psiInv r 0)) zM ⊆ setZ r := fun z hz => ⟨hz.1, hz.2.trans_lt hzM.2⟩
  obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc hle ((theta_continuousOn hr).mono hsub)
    ⟨by rw [hth0]; exact hp, hM⟩
  exact ⟨z, hsub hz, hzv⟩

/-- **Step a7, `lem:EAB` proof.** "As `ψ⁻¹ : [−r,∞) → [0,1)` is strictly increasing,
a point `z ∈ [0,1)` satisfies `z > ψ⁻¹(ψ⁻¹(p^B z))` if and only if `ψ(z) ≥ 1`, or `ψ(z) ∈ [0,1)` and
`ψ(ψ(z)) > p^B z`." (For `p^B ≥ 0`.) -/
theorem gt_upsilon_iff {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Upsilon r p z < z ↔
      (1 ≤ psi r z ∨ (0 ≤ psi r z ∧ psi r z < 1 ∧ p * z < psi r (psi r z))) := by
  have hpz : 0 ≤ p * z + r := by have := mul_nonneg hp hz0; linarith
  obtain ⟨hw0, hw1, hw⟩ := psiInv_spec hpz
  set w := psiInv r (p * z)
  obtain ⟨hv0, hv1, hv⟩ := psiInv_spec (r := r) (y := w) (by linarith)
  have hU : Upsilon r p z = psiInv r w := rfl
  rw [hU]
  set v := psiInv r w
  -- `v < z ↔ w < ψ(z)` (`ψ` strictly increasing on `[0,1)`)
  have key : v < z ↔ w < psi r z := by
    constructor
    · intro h; rw [← hv]; exact psi_lt_psi hv0 h hz1
    · intro h; exact lt_of_psi_lt_psi hz0 hv1 (by rw [hv]; exact h)
  rw [key]
  constructor
  · intro h
    by_cases h1 : 1 ≤ psi r z
    · exact Or.inl h1
    · replace h1 := not_le.1 h1
      refine Or.inr ⟨hw0.trans h.le, h1, ?_⟩
      rw [← hw]; exact psi_lt_psi hw0 h h1
  · rintro (h | ⟨h0, h1, h2⟩)
    · linarith
    · exact lt_of_psi_lt_psi h0 hw1 (by rw [hw]; exact h2)

/-- **Step a8, `lem:EAB` proof.** "Hence, for `p^B ∈ [0,1]`, the fixed points of `Υ`
are the points `z ∈ Z` with `ϑ(z) = p^B`." Stated for fixed points in `[0,1]` (`Υ` maps into
`[0,1)`), through the unpacking `IsPhiB` of the fixed-point equation. -/
theorem isPhiB_iff_setZ {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    IsPhiB r p z ↔ (z ∈ setZ r ∧ theta r z = p) := by
  obtain ⟨hu0, hu1, hu, hz0, hz1, hzz, hw0, hw1, hw⟩ := setZ_ends hr
  constructor
  · rintro ⟨h0, h1, hy0, hy1, hyy⟩
    have hge : psiInv r 0 ≤ psi r z :=
      le_of_psi_le_psi hy0 hu1 (by rw [hu, hyy]; exact mul_nonneg hp h0)
    have hzZ : z ∈ setZ r :=
      ⟨le_of_psi_le_psi h0 hz1 (by rw [hzz]; exact hge),
        lt_of_psi_lt_psi hw0 h1 (by rw [hw]; exact hy1)⟩
    have hzpos := (mem_setZ hr hzZ).1
    refine ⟨hzZ, ?_⟩
    unfold theta; rw [hyy]; field_simp
  · rintro ⟨hzZ, hth⟩
    obtain ⟨hzpos, hzlt, hy0, hy1, -⟩ := mem_setZ hr hzZ
    refine ⟨hzpos.le, hzlt, hy0.le, hy1, ?_⟩
    unfold theta at hth
    rw [← hth]; field_simp

/-- Step a8 in terms of `Υ` itself: for `p^B ∈ [0,1]` and `z ∈ [0,1]`, `Υ(z) = z` iff `z ∈ Z` and
`ϑ(z) = p^B`. -/
theorem fixed_iff_setZ {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    (z ∈ Icc (0 : ℝ) 1 ∧ Upsilon r p z = z) ↔ (z ∈ setZ r ∧ theta r z = p) :=
  (isPhiB_iff_fixed hr hp).symm.trans (isPhiB_iff_setZ hr hp)

/-- **Step a9, `lem:EAB` proof.** "there is exactly one": existence from step a6,
uniqueness
from step a5. -/
theorem existsUnique_fixed {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    ∃! z, z ∈ Icc (0 : ℝ) 1 ∧ Upsilon r p z = z := by
  obtain ⟨z, hz, hzv⟩ := theta_surj hr hp
  refine ⟨z, (fixed_iff_setZ hr hp).2 ⟨hz, hzv⟩, ?_⟩
  intro z' hz'
  obtain ⟨hz'Z, hz'v⟩ := (fixed_iff_setZ hr hp).1 hz'
  exact (theta_strictMonoOn hr).injOn hz'Z hz (hz'v.trans hzv.symm)

/-- Step a9 for the Lean function `phiB`: `φ^{1,B}(p^B) = ϑ⁻¹(p^B)`, i.e. `φ^{1,B}(p^B) ∈ Z` and
`ϑ(φ^{1,B}(p^B)) = p^B` (for `p^B ≥ 0`; `phiB` picks a fixed point when one exists). -/
theorem phiB_theta {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    phiB r p ∈ setZ r ∧ theta r (phiB r p) = p := by
  obtain ⟨z, hz, hzv⟩ := theta_surj hr hp
  have hex : ∃ z, IsPhiB r p z := ⟨z, (isPhiB_iff_setZ hr hp).2 ⟨hz, hzv⟩⟩
  have hc : phiB r p = hex.choose := by simp [phiB, hex]
  rw [hc]
  exact (isPhiB_iff_setZ hr hp).1 hex.choose_spec

/-- Uniqueness in step a9, in the form used below: a point of `Z` with `ϑ(z) = p^B` is
`φ^{1,B}(p^B)`. -/
theorem phiB_eq_of_theta {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hz : z ∈ setZ r)
    (hzv : theta r z = p) : phiB r p = z := by
  obtain ⟨h1, h2⟩ := phiB_theta hr hp
  exact (theta_strictMonoOn hr).injOn h1 hz (h2.trans hzv.symm)

/-- **Step a10 (monotonicity), `lem:EAB` proof.** "so `φ^{1,B}` is … strictly increasing"
(the inverse of the strictly increasing `ϑ`). -/
theorem phiB_strictMonoOn {r : ℝ} (hr : 0 < r) : StrictMonoOn (phiB r) (Ici 0) := by
  intro p hp p' hp' hlt
  obtain ⟨hZ, hv⟩ := phiB_theta hr (show (0:ℝ) ≤ p from hp)
  obtain ⟨hZ', hv'⟩ := phiB_theta hr (show (0:ℝ) ≤ p' from hp')
  rw [← (theta_strictMonoOn hr).lt_iff_lt hZ hZ', hv, hv']
  exact hlt

/-- **Step a10 (continuity), `lem:EAB` proof.** "so `φ^{1,B}` is continuous": as the
inverse of the continuous, strictly increasing `ϑ`, `φ^{1,B}` maps `[0,1]` strictly monotonically
onto the interval `[φ^{1,B}(0), φ^{1,B}(1)]` (every `z` there is `φ^{1,B}(ϑ(z))`), hence is
continuous. -/
theorem phiB_continuousOn {r : ℝ} (hr : 0 < r) : ContinuousOn (phiB r) (Icc 0 1) := by
  refine continuousOn_of_strictMonoOn_of_surj
    ((phiB_strictMonoOn hr).mono (fun p hp => show (0:ℝ) ≤ p from hp.1)) ?_
  intro z hz
  obtain ⟨hZ0, hv0⟩ := phiB_theta hr (le_refl (0:ℝ))
  obtain ⟨hZ1, hv1⟩ := phiB_theta hr zero_le_one
  have hzZ : z ∈ setZ r := ⟨hZ0.1.trans hz.1, hz.2.trans_lt hZ1.2⟩
  have hmono := (theta_strictMonoOn hr).monotoneOn
  have hq0 : 0 ≤ theta r z := by rw [← hv0]; exact hmono hZ0 hzZ hz.1
  have hq1 : theta r z ≤ 1 := by rw [← hv1]; exact hmono hzZ hZ1 hz.2
  exact ⟨theta r z, ⟨hq0, hq1⟩, phiB_eq_of_theta hr hq0 hzZ rfl⟩

/-- **Step a11, `lem:EAB` proof.** "and so is `φ^{1,A} = ψ ∘ φ^{1,B}`" (continuous and
strictly increasing; `ψ` is continuous and strictly increasing on `[0,1)` and `φ^{1,B}` takes
values in `Z ⊂ (0,1)`). -/
theorem phiA_strictMonoOn_continuousOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (phiA r) (Ici 0) ∧ ContinuousOn (phiA r) (Icc 0 1) := by
  refine ⟨fun p hp p' hp' hlt => ?_, ?_⟩
  · have hZ := (phiB_theta hr (show (0:ℝ) ≤ p from hp)).1
    have hZ' := (phiB_theta hr (show (0:ℝ) ≤ p' from hp')).1
    exact psi_lt_psi (mem_setZ hr hZ).1.le (phiB_strictMonoOn hr hp hp' hlt)
      (mem_setZ hr hZ').2.1
  · exact (continuousOn_psi r).comp (phiB_continuousOn hr)
      (fun p hp => show phiB r p < 1 from (mem_setZ hr (phiB_theta hr hp.1).1).2.1)

/-- **Step a12, `eq:psipsi`, `lem:EAB` proof.** "By the same characterization, as `ϑ`
is strictly increasing on `Z`, every `z ∈ [0,1)` satisfies `z > ψ⁻¹(ψ⁻¹(p^B z))` if and only if
`z > φ^{1,B}(p^B)`." -/
theorem eq_psipsi {r p z : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Upsilon r p z < z ↔ phiB r p < z := by
  obtain ⟨hφZ, hφv⟩ := phiB_theta hr hp
  obtain ⟨hu0, hu1, hu, hzz0, hzz1, hzz, hw0, hw1, hw⟩ := setZ_ends hr
  rw [gt_upsilon_iff hr hp hz0 hz1]
  constructor
  · rintro (h | ⟨h0, h1, h2⟩)
    · -- `ψ(z) ≥ 1` gives `z ≥ ψ⁻¹(1) > φ^{1,B}(p^B)`
      have : psiInv r 1 ≤ z := le_of_psi_le_psi hz0 hw1 (by rw [hw]; exact h)
      exact hφZ.2.trans_le this
    · -- `z ∈ Z` and `ϑ(z) > p^B = ϑ(φ^{1,B}(p^B))`
      have hge : psiInv r 0 < psi r z :=
        lt_of_psi_lt_psi h0 hu1 (by rw [hu]; exact (mul_nonneg hp hz0).trans_lt h2)
      have hzZ : z ∈ setZ r :=
        ⟨le_of_psi_le_psi hz0 hzz1 (by rw [hzz]; exact hge.le),
          lt_of_psi_lt_psi hw0 hz1 (by rw [hw]; exact h1)⟩
      have hzpos := (mem_setZ hr hzZ).1
      have hth : p < theta r z := by unfold theta; rw [lt_div_iff₀ hzpos]; exact h2
      rw [← hφv] at hth
      exact ((theta_strictMonoOn hr).lt_iff_lt hφZ hzZ).1 hth
  · intro h
    by_cases h1 : 1 ≤ psi r z
    · exact Or.inl h1
    · replace h1 := not_le.1 h1
      right
      have hzZ : z ∈ setZ r :=
        ⟨hφZ.1.trans h.le, lt_of_psi_lt_psi hw0 hz1 (by rw [hw]; exact h1)⟩
      obtain ⟨hzpos, -, hy0, -, -⟩ := mem_setZ hr hzZ
      have hth := (theta_strictMonoOn hr) hφZ hzZ h
      rw [hφv] at hth
      unfold theta at hth
      rw [lt_div_iff₀ hzpos] at hth
      exact ⟨hy0.le, h1, hth⟩

/-- **Step a13, `lem:EAB` proof.** "the values `e^{1,A} = φ^{1,A}(p^B)` and
`e^{1,B} = φ^{1,B}(p^B)` satisfy `p^B e^{1,B} = ψ(e^{1,A})` and `e^{1,A} = ψ(e^{1,B})`",
and these are
the critical-point conditions of `eq:ODE1pe-eq1`, `eq:ODE1pe-eq2`. -/
theorem phi_critical {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (e0B : ℝ) :
    p * phiB r p = psi r (phiA r p) ∧ phiA r p = psi r (phiB r p) ∧
    F1A r (phiA r p) (phiB r p) e0B p = 0 ∧ F1B r (phiA r p) (phiB r p) e0B p = 0 := by
  obtain ⟨hZ, hv⟩ := phiB_theta hr hp
  obtain ⟨hz0, hz1, hy0, hy1, -⟩ := mem_setZ hr hZ
  have e1 : psi r (psi r (phiB r p)) = p * phiB r p := by
    unfold theta at hv; rw [div_eq_iff hz0.ne'] at hv; linarith
  have E1 := psi_mul (r := r) hy1
  have E2 := psi_mul (r := r) hz1
  rw [e1] at E1
  refine ⟨e1.symm, rfl, ?_, ?_⟩
  · simp only [F1A, phiA]; linarith
  · simp only [F1B, phiA]; linarith

/-- **Closing theorem (a): Lemma SE.3 `lem:EAB`, first part, by the text's
route.** For `p^B ∈ [0,1]`, `Υ(z) = ψ⁻¹(ψ⁻¹(p^B z))` has exactly one
fixed point in `[0,1]`, namely `φ^{1,B}(p^B)`; `φ^{1,B}` and `φ^{1,A} = ψ ∘ φ^{1,B}` map `[0,1]`
into
`[0,1]` and are strictly increasing (and continuous, as the proof adds); `eq:psipsi` holds. -/
theorem lem_EAB_text {r : ℝ} (hr : 0 < r) :
    (∀ p ∈ Icc (0 : ℝ) 1, ∃! z, z ∈ Icc (0 : ℝ) 1 ∧ Upsilon r p z = z) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, Upsilon r p (phiB r p) = phiB r p ∧
      phiB r p ∈ Icc (0 : ℝ) 1 ∧ phiA r p ∈ Icc (0 : ℝ) 1) ∧
    StrictMonoOn (phiB r) (Icc 0 1) ∧ StrictMonoOn (phiA r) (Icc 0 1) ∧
    ContinuousOn (phiB r) (Icc 0 1) ∧ ContinuousOn (phiA r) (Icc 0 1) ∧
    (∀ p ∈ Icc (0 : ℝ) 1, ∀ z, 0 ≤ z → z < 1 → (Upsilon r p z < z ↔ phiB r p < z)) := by
  have hsub : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun p hp => hp.1
  refine ⟨fun p hp => existsUnique_fixed hr hp.1, fun p hp => ?_,
    (phiB_strictMonoOn hr).mono hsub, (phiA_strictMonoOn_continuousOn hr).1.mono hsub,
    phiB_continuousOn hr, (phiA_strictMonoOn_continuousOn hr).2,
    fun p hp z hz0 hz1 => eq_psipsi hr hp.1 hz0 hz1⟩
  obtain ⟨hZ, hv⟩ := phiB_theta hr hp.1
  obtain ⟨hz0, hz1, hy0, hy1, -⟩ := mem_setZ hr hZ
  have hfix := ((fixed_iff_setZ hr hp.1).2 ⟨hZ, hv⟩)
  exact ⟨hfix.2, hfix.1, ⟨hy0.le, hy1.le⟩⟩

/-! ## (b) Lemma `lem:gdec`: `g(p) = (1 − p²) φ^{1,B}(p)/p` is strictly decreasing -/

/-- **Step b1, `lem:gdec` proof.** "Let `0 < p₁ < p₂ ≤ 1` and `z_i := φ^{1,B}(p_i)`,
so that
`z₁ < z₂` are in `Z`" (steps a9, a10). -/
theorem gdec_step1 {r p₁ p₂ : ℝ} (hr : 0 < r) (hp₁ : 0 < p₁) (hlt : p₁ < p₂) :
    phiB r p₁ ∈ setZ r ∧ phiB r p₂ ∈ setZ r ∧ phiB r p₁ < phiB r p₂ :=
  ⟨(phiB_theta hr hp₁.le).1, (phiB_theta hr (hp₁.le.trans hlt.le)).1,
    phiB_strictMonoOn hr (Set.mem_Ici.2 hp₁.le) (Set.mem_Ici.2 (hp₁.le.trans hlt.le)) hlt⟩

/-- **Step b2, `lem:gdec` proof.** "`p_i/z_i = ψ(ψ(z_i))/z_i²` (proof of Lemma `lem:EAB`)":
from `ϑ(z_i) = p_i`. -/
theorem gdec_step2 {r p : ℝ} (hr : 0 < r) (hp : 0 ≤ p) :
    p / phiB r p = psi r (psi r (phiB r p)) / phiB r p ^ 2 := by
  obtain ⟨hZ, hv⟩ := phiB_theta hr hp
  have hz := (mem_setZ hr hZ).1
  unfold theta at hv
  rw [div_eq_iff hz.ne'] at hv
  rw [hv]
  field_simp

/-- **Step b3, `lem:gdec` proof.** "As this function is strictly increasing on `Z`
[step a4], `z₂/p₂ < z₁/p₁`." -/
theorem gdec_step3 {r p₁ p₂ : ℝ} (hr : 0 < r) (hp₁ : 0 < p₁) (hlt : p₁ < p₂) :
    phiB r p₂ / p₂ < phiB r p₁ / p₁ := by
  obtain ⟨h1, h2, h12⟩ := gdec_step1 hr hp₁ hlt
  have k := psipsi_div_sq_strictMonoOn hr h1 h2 h12
  simp only at k
  have hp₂ : 0 < p₂ := hp₁.trans hlt
  rw [← gdec_step2 hr hp₁.le, ← gdec_step2 hr hp₂.le] at k
  have hz1 := (mem_setZ hr h1).1
  have hz2 := (mem_setZ hr h2).1
  rw [div_lt_div_iff₀ hz1 hz2] at k
  rw [div_lt_div_iff₀ hp₂ hp₁]
  linarith

/-- **Step b4, `lem:gdec` proof.** "and as `0 ≤ 1 − p₂² < 1 − p₁²`, `g(p₂) < g(p₁)`":
for `x₂ := z₂/p₂ > 0` and `x₂ < x₁ := z₁/p₁`, `(1 − p₂²) x₂ < (1 − p₁²) x₁`. -/
theorem gdec_step4 {p₁ p₂ x₁ x₂ : ℝ} (hq0 : 0 ≤ 1 - p₂ ^ 2) (hq : 1 - p₂ ^ 2 < 1 - p₁ ^ 2)
    (hx₂ : 0 < x₂) (hx : x₂ < x₁) : (1 - p₂ ^ 2) * x₂ < (1 - p₁ ^ 2) * x₁ :=
  calc (1 - p₂ ^ 2) * x₂ ≤ (1 - p₁ ^ 2) * x₂ := mul_le_mul_of_nonneg_right hq.le hx₂.le
    _ < (1 - p₁ ^ 2) * x₁ := mul_lt_mul_of_pos_left hx (hq0.trans_lt hq)

/-- **Closing theorem (b): Lemma SE.9 `lem:gdec`, by the text's route.**
`g(p) := (1 − p²) φ^{1,B}(p)/p` is strictly decreasing on `(0, 1]` (`gH0` is this `g`). -/
theorem lem_gdec_text {r : ℝ} (hr : 0 < r) : StrictAntiOn (gH0 r) (Ioc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have k := gdec_step3 hr hp₁.1 hlt
  have hq0 : 0 ≤ 1 - p₂ ^ 2 := by nlinarith [hp₂.1, hp₂.2]
  have hq : 1 - p₂ ^ 2 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1]
  have e : ∀ p, gH0 r p = (1 - p ^ 2) * (phiB r p / p) := fun p => by unfold gH0; ring
  rw [e, e]
  have hpos : 0 < phiB r p₂ / p₂ :=
    div_pos (mem_setZ hr (phiB_theta hr hp₂.1.le).1).1 hp₂.1
  exact gdec_step4 hq0 hq hpos k

/-! ## (c) Lemma `lem:e0Bdec` -/

/-- `h(p) := (r + e^{1,A}_*) p − ½(1 − p²) φ^{1,B}(p)` (proof of `lem:e0Bdec`), with
`a = e^{1,A}_*`. -/
def hE (r a p : ℝ) : ℝ := (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p

/-- **Step c1, `lem:e0Bdec` proof.** "At the critical point, `σ^{0,B}_A = 0`,
`e^{0,B}_* = p^B_* e^{1,B}_*` and `e^{1,B}_* = φ^{1,B}(p^B_*)`, as the critical point conditions for
`eq:ODE1pe-eq1`–`eq:ODE1pe-eq2` are those that define `φ^{1,A}` and `φ^{1,B}`." (Critical point
`(a, b, c, q) = (e^{1,A}_*, e^{1,B}_*, e^{0,B}_*, p^B_*)`; the last claim through step a8 and the
uniqueness of step a9.) -/
theorem e0Bdec_step1 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) :
    F0B r a b c q = 0 ∧ c = q * b ∧ phiB r q = b := by
  refine ⟨h.f0B, h.e0B_eq, ?_⟩
  have hP : IsPhiB r q b := ⟨h.e1B_pos.le, h.e1B_lt, by rw [h.psi_e1B]; exact h.e1A_pos.le,
    by rw [h.psi_e1B]; exact h.e1A_lt, by rw [h.psi_e1B, h.psi_e1A, h.e0B_eq]⟩
  obtain ⟨hbZ, hbv⟩ := (isPhiB_iff_setZ hr h.p_pos.le).1 hP
  exact phiB_eq_of_theta hr h.p_pos.le hbZ hbv

/-- **Step c2, `lem:e0Bdec` proof.** "Hence
`(r + e^{1,A}_*) p^B_* = ½[1 − (p^B_*)²] φ^{1,B}(p^B_*)`." -/
theorem e0Bdec_step2 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) :
    (r + a) * q = 1 / 2 * (1 - q ^ 2) * phiB r q := by
  obtain ⟨h0, hc, hφ⟩ := e0Bdec_step1 hr h
  rw [hφ]
  unfold F0B at h0
  rw [hc] at h0
  have : b * ((r + a) * q - 1 / 2 * (1 - q ^ 2) * b) = 0 := by linear_combination h0
  have := (mul_eq_zero.1 this).resolve_left h.e1B_pos.ne'
  linarith

/-- **Step c3, `lem:e0Bdec` proof.** "and, with `g` from Lemma `lem:gdec`,
`h(p) = (p/2)[g(p^B_*) − g(p)]` for `p ∈ (0,1]`" (holds for every `p > 0`). -/
theorem e0Bdec_step3 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {p : ℝ} (hp : 0 < p) :
    hE r a p = p / 2 * (gH0 r q - gH0 r p) := by
  have k := e0Bdec_step2 hr h
  have hq := h.p_pos
  have e : (1 - q ^ 2) * phiB r q / q = 2 * (r + a) := by
    rw [div_eq_iff hq.ne']; linarith
  unfold hE gH0
  rw [e]
  field_simp

/-- **Step c4, `lem:e0Bdec` proof.** "By Lemma `lem:gdec`, `h < 0` on `(0, p^B_*)`." -/
theorem e0Bdec_step4 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {p : ℝ} (hp0 : 0 < p)
    (hpq : p < q) : hE r a p < 0 := by
  rw [e0Bdec_step3 hr h hp0]
  have hg := lem_gdec_text hr ⟨hp0, by linarith [h.p_lt]⟩ ⟨h.p_pos, h.p_lt.le⟩ hpq
  exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

/-- **Step c5, `lem:e0Bdec` proof.** "and `h(0) = −½ φ^{1,B}(0) < 0`" (`φ^{1,B}(0) ∈ Z`,
so it is positive, step a2). -/
theorem e0Bdec_step5 {r : ℝ} (hr : 0 < r) (a : ℝ) :
    hE r a 0 = -(1 / 2) * phiB r 0 ∧ hE r a 0 < 0 := by
  have hφ := (mem_setZ hr (phiB_theta hr le_rfl).1).1
  refine ⟨by unfold hE; ring, ?_⟩
  unfold hE; nlinarith

/-- `h` is continuous on `[0,1]` (from the continuity of `φ^{1,B}`, step a10). -/
theorem hE_continuousOn {r : ℝ} (hr : 0 < r) (a : ℝ) : ContinuousOn (hE r a) (Icc 0 1) := by
  have hφ := phiB_continuousOn hr
  change ContinuousOn (fun p => (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p) (Icc 0 1)
  exact (continuousOn_const.mul continuousOn_id).sub
    ((continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.pow 2))).mul hφ)

/-- **Step c6, `lem:e0Bdec` proof.** "As `h` is continuous, there is `m > 0` with
`h ≤ −m` on `[0, p^B_* − δ]`" (the maximum of `h` on this compact interval is negative by steps
c4, c5; if the interval is empty, any `m` works). -/
theorem e0Bdec_step6 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m > 0, ∀ p ∈ Icc 0 (q - δ), hE r a p ≤ -m := by
  by_cases hne : 0 ≤ q - δ
  · have hsub : Icc 0 (q - δ) ⊆ Icc 0 1 := Icc_subset_Icc le_rfl (by linarith [h.p_lt])
    obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hne)
      ((hE_continuousOn hr a).mono hsub)
    have hneg : hE r a x < 0 := by
      rcases hx.1.lt_or_eq with h0 | h0
      · exact e0Bdec_step4 hr h h0 (by linarith [hx.2])
      · rw [← h0]; exact (e0Bdec_step5 hr a).2
    refine ⟨-hE r a x, by linarith, fun p hp => ?_⟩
    have := isMaxOn_iff.1 hmax p hp
    linarith
  · exact ⟨1, one_pos, fun p hp => absurd (hp.1.trans hp.2) hne⟩

/-- **Step c7, `lem:e0Bdec` proof.** "`b ≥ φ^{1,B}(p) ≥ φ^{1,B}(0)`": the first
inequality is the input from Lemma `lem:EAB`(i) (hypothesis `hB`), the second is step a10. -/
theorem e0Bdec_step7 {r p B : ℝ} (hr : 0 < r) (hp : 0 ≤ p) (hB : phiB r p ≤ B) :
    phiB r 0 ≤ B := by
  rcases hp.lt_or_eq with h | h
  · exact (phiB_strictMonoOn hr (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hp) h).le.trans hB
  · subst h; exact hB

/-- `ξ(z) := ½ z² − ½ b² + (r + a) z` (proof of `lem:e0Bdec`). -/
def xi (r a b z : ℝ) : ℝ := 1 / 2 * z ^ 2 - 1 / 2 * b ^ 2 + (r + a) * z

/-- **Step c8, `lem:e0Bdec` proof.** "`ξ` … satisfies `σ^{0,B}_A(p) = ξ(c)`". -/
theorem e0Bdec_step8 (r a b c p : ℝ) : F0B r a b c p = xi r a b c := rfl

/-- **Step c9 (identity), `lem:e0Bdec` proof.** `ξ(pb) = b[(r + a)p − ½(1 − p²)b]`. -/
theorem e0Bdec_step9a (r a b p : ℝ) :
    xi r a b (p * b) = b * ((r + a) * p - 1 / 2 * (1 - p ^ 2) * b) := by
  unfold xi; ring

/-- **Step c9 (first inequality), `lem:e0Bdec` proof.**
`b[(r + a)p − ½(1 − p²)b] ≤ b h(p)`,
from `a ≤ e^{1,A}_*` (input from Lemma `lem:e1ABinc`), `b ≥ φ^{1,B}(p)` (input from Lemma
`lem:EAB`(i)), `b ≥ 0` and `p ∈ [0,1]`. -/
theorem e0Bdec_step9b {r a as b p : ℝ} (hb : 0 ≤ b) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : a ≤ as)
    (hφ : phiB r p ≤ b) : b * ((r + a) * p - 1 / 2 * (1 - p ^ 2) * b) ≤ b * hE r as p := by
  unfold hE
  apply mul_le_mul_of_nonneg_left _ hb
  have h1 : 0 ≤ 1 - p ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hφ h1, mul_le_mul_of_nonneg_right ha hp0]

/-- **Step c9 (second inequality), `lem:e0Bdec` proof.** `b h(p) ≤ −φ^{1,B}(0) m`, from
`h(p) ≤ −m` (step c6) and `b ≥ φ^{1,B}(0) > 0` (step c7). -/
theorem e0Bdec_step9c {r as b p m : ℝ} (hm : 0 < m) (hh : hE r as p ≤ -m)
    (hb0 : phiB r 0 ≤ b) (hφ0 : 0 < phiB r 0) : b * hE r as p ≤ -phiB r 0 * m := by
  have hb : 0 ≤ b := hφ0.le.trans hb0
  nlinarith [mul_le_mul_of_nonneg_left hh hb, mul_le_mul_of_nonneg_right hb0 hm.le]

/-- **Step c10, `lem:e0Bdec` proof.** "`0 < ξ'(z) = z + r + a < r + 2` for `z ∈ [0,1)`"
(needs `0 ≤ a ≤ 1`; `a ≤ 1` from `a ≤ e^{1,A}_* < 1`, `a ≥ 0` from the constraints of Problem
`prob:ODE1pe`, which at the initial date hold only weakly; hence the closed bound on
`a`). -/
theorem e0Bdec_step10 {r a b z : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z < 1) : HasDerivAt (xi r a b) (z + r + a) z ∧ 0 < z + r + a ∧ z + r + a < r + 2 := by
  refine ⟨?_, by linarith, by linarith⟩
  have h1 := (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).sub
    (hasDerivAt_const z (1 / 2 * b ^ 2 : ℝ))).add ((hasDerivAt_id z).const_mul (r + a))
  convert h1 using 1
  · funext x; simp [xi]
  · simp; ring

/-- **Step c10 on the closed interval**: for `a, z ∈ [0,1]`,
`0 < ξ'(z) = z + r + a ≤ r + 2`. This is all that step c11 uses. -/
theorem e0Bdec_step10_closed {r a b z : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z)
    (hz1 : z ≤ 1) : HasDerivAt (xi r a b) (z + r + a) z ∧ 0 < z + r + a ∧ z + r + a ≤ r + 2 := by
  refine ⟨?_, by linarith, by linarith⟩
  have h1 := (((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ)).sub
    (hasDerivAt_const z (1 / 2 * b ^ 2 : ℝ))).add ((hasDerivAt_id z).const_mul (r + a))
  convert h1 using 1
  · funext x; simp [xi]
  · simp; ring

/-- The mean value step behind "it follows": for the quadratic `ξ`,
`ξ(c) − ξ(d) = ξ'((c + d)/2) (c − d)`. -/
theorem xi_sub (r a b c d : ℝ) : xi r a b c - xi r a b d = ((c + d) / 2 + r + a) * (c - d) := by
  unfold xi; ring

/-- **Step c11, `lem:e0Bdec` proof.** "Since `0 < ξ'(z) < r + 2` for `z ∈ [0,1)`, it
follows that `σ^{0,B}_A(p) = ξ(c) < 0` whenever `|c − pb| ≤ ε := φ^{1,B}(0) m/[2(r + 2)]`." With
`d = pb`, `K = φ^{1,B}(0) m` and `ξ(d) ≤ −K` (step c9). Needs only `a, c, pb ∈ [0,1]` (closed:
the segment between `c` and `pb` lies in `[0,1]`, where `0 < ξ' ≤ r + 2`); generalized from
`[0,1)`. -/
theorem e0Bdec_step11 {r a b c d K : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hK : 0 < K)
    (hxi : xi r a b d ≤ -K) (hcd : |c - d| ≤ K / (2 * (r + 2))) : xi r a b c < 0 := by
  obtain ⟨-, hpos, hlt⟩ := e0Bdec_step10_closed (b := b) hr ha0 ha1
    (show 0 ≤ (c + d) / 2 by linarith) (show (c + d) / 2 ≤ 1 by linarith)
  have e := xi_sub r a b c d
  have k1 : ((c + d) / 2 + r + a) * (c - d) ≤ ((c + d) / 2 + r + a) * |c - d| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le
  have k2 : ((c + d) / 2 + r + a) * |c - d| ≤ (r + 2) * (K / (2 * (r + 2))) :=
    mul_le_mul hlt hcd (abs_nonneg _) (by linarith)
  have k3 : (r + 2) * (K / (2 * (r + 2))) = K / 2 := by field_simp
  linarith

/-- **Lemma SE.5 `lem:e0Bdec`, pointwise form, under the weakest bounds the text's argument
uses**. Let `(a, b, c, q)` be the critical point. For any `δ > 0` there is
`ε > 0` (depending on `δ` and the model only) such that for every `p ∈ [0, p^B_* − δ]` and every
`(A, B, C)` with
* `A ≤ e^{1,A}_*` (from Lemma `lem:e1ABinc`) and `B ≥ φ^{1,B}(p)` (from Lemma `lem:EAB`(i)),
* `A ≥ 0`, `B ≤ 1`, `C ∈ [0,1]` (closed bounds; the constraints of Problem `prob:ODE1pe` give them
  for `t > 0`, and by continuity at `t = 0`),

`|C − pB| ≤ ε` implies `σ^{0,B}_A = F^{0,B}(A, B, C, p) < 0`. Steps c6-c11 in the text's order. -/
theorem lem_e0Bdec_pointwise {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) :
    ∀ δ > 0, ∃ ε > 0, ∀ p ∈ Icc 0 (q - δ), ∀ A B C : ℝ,
      A ≤ a → phiB r p ≤ B → 0 ≤ A → B ≤ 1 → 0 ≤ C → C ≤ 1 →
      |C - p * B| ≤ ε → F0B r A B C p < 0 := by
  intro δ hδ
  obtain ⟨m, hm, hhm⟩ := e0Bdec_step6 hr h hδ
  have hφ0 : 0 < phiB r 0 := (mem_setZ hr (phiB_theta hr le_rfl).1).1
  refine ⟨phiB r 0 * m / (2 * (r + 2)), by positivity,
    fun p hp A B C hA hB hA0 hB1 hC0 hC1 hε => ?_⟩
  have hp0 : 0 ≤ p := hp.1
  have hp1 : p ≤ 1 := by linarith [hp.2, h.p_lt]
  have hb0 : phiB r 0 ≤ B := e0Bdec_step7 hr hp0 hB
  have hBnn : 0 ≤ B := hφ0.le.trans hb0
  have hxi : xi r A B (p * B) ≤ -(phiB r 0 * m) := by
    rw [e0Bdec_step9a]
    calc _ ≤ B * hE r a p := e0Bdec_step9b hBnn hp0 hp1 hA hB
      _ ≤ -phiB r 0 * m := e0Bdec_step9c hm (hhm p hp) hb0 hφ0
      _ = _ := by ring
  rw [e0Bdec_step8]
  exact e0Bdec_step11 hr hA0 (hA.trans h.e1A_lt.le) hC0 hC1
    (mul_nonneg hp0 hBnn) ((mul_le_of_le_one_left hBnn hp1).trans hB1)
    (by positivity) hxi hε

/-- **Lemma SE.5 `lem:e0Bdec`, function form, under the weak (closed) bounds**.
As `lem_e0Bdec_text`, with `hA0`, `hB1`, `hC0`, `hC1` weakened to
`E^{1,A} ≥ 0`, `E^{1,B} ≤ 1`, `E^{0,B} ∈ [0,1]`. -/
theorem lem_e0Bdec_weak {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q)
    {pL : ℝ} (hpL : 0 ≤ pL) {E1A E1B E0B : ℝ → ℝ}
    (hA : ∀ p ∈ Ico pL q, E1A p ≤ a) (hB : ∀ p ∈ Ico pL q, phiB r p ≤ E1B p)
    (hA0 : ∀ p ∈ Ico pL q, 0 ≤ E1A p) (hB1 : ∀ p ∈ Ico pL q, E1B p ≤ 1)
    (hC0 : ∀ p ∈ Ico pL q, 0 ≤ E0B p) (hC1 : ∀ p ∈ Ico pL q, E0B p ≤ 1) :
    ∀ δ > 0, ∃ ε > 0, ∀ p ∈ Icc pL (q - δ),
      |E0B p - p * E1B p| ≤ ε → F0B r (E1A p) (E1B p) (E0B p) p < 0 := by
  intro δ hδ
  obtain ⟨ε, hε, hP⟩ := lem_e0Bdec_pointwise hr h δ hδ
  refine ⟨ε, hε, fun p hp hcp => ?_⟩
  have hpI : p ∈ Ico pL q := ⟨hp.1, by linarith [hp.2]⟩
  exact hP p ⟨hpL.trans hp.1, hp.2⟩ _ _ _ (hA p hpI) (hB p hpI) (hA0 p hpI) (hB1 p hpI)
    (hC0 p hpI) (hC1 p hpI) hcp

/-- **Closing theorem (c): Lemma SE.5 `lem:e0Bdec`, by the text's route.** Let
`(a, b, c, q) = (e^{1,A}_*, e^{1,B}_*, e^{0,B}_*, p^B_*)` be the critical
point and `E^{1,A}, E^{1,B}, E^{0,B}` functions on `[p_L, p^B_*)`, `0 ≤ p_L`. For any `δ > 0`
there is
`ε > 0` such that `|E^{0,B}(p) − p E^{1,B}(p)| ≤ ε` implies `σ^{0,B}_A(p) < 0` for all
`p ∈ [p_L, p^B_* − δ]`.

Inputs the text takes from other lemmas, as hypotheses on `[p_L, p^B_*)`:
* `hA`: `E^{1,A}(p) ≤ e^{1,A}_*` ("By Lemma `lem:e1ABinc`");
* `hB`: `E^{1,B}(p) ≥ φ^{1,B}(p)` ("by Lemma `lem:EAB`(i), applied from the date at which the belief
  equals `p`");
* `hA0`, `hB1`, `hC0`, `hC1`: `E^{1,A} ≥ 0`, `E^{1,B} < 1`, `0 ≤ E^{0,B} < 1`, implied by the
  constraints of Problem `prob:ODE1pe` (`e^{1,A}, e^{1,B} ∈ (0,1)`,
  `e^{0,B} ∈ (0, 1 − e^{1,B})`), which the text uses without saying so in steps c10, c11.

This is a corollary of `lem_e0Bdec_weak` (closed bounds
suffice). -/
theorem lem_e0Bdec_text {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q)
    {pL : ℝ} (hpL : 0 ≤ pL) {E1A E1B E0B : ℝ → ℝ}
    (hA : ∀ p ∈ Ico pL q, E1A p ≤ a) (hB : ∀ p ∈ Ico pL q, phiB r p ≤ E1B p)
    (hA0 : ∀ p ∈ Ico pL q, 0 ≤ E1A p) (hB1 : ∀ p ∈ Ico pL q, E1B p < 1)
    (hC0 : ∀ p ∈ Ico pL q, 0 ≤ E0B p) (hC1 : ∀ p ∈ Ico pL q, E0B p < 1) :
    ∀ δ > 0, ∃ ε > 0, ∀ p ∈ Icc pL (q - δ),
      |E0B p - p * E1B p| ≤ ε → F0B r (E1A p) (E1B p) (E0B p) p < 0 :=
  lem_e0Bdec_weak hr h hpL hA hB hA0 (fun p hp => (hB1 p hp).le) hC0 (fun p hp => (hC1 p hp).le)

/-! ## (d) The application of Lemma `lem:e0Bdec` at the initial date (proof of `lem:constraints1p`)

In the proof of Lemma SE.6 `lem:constraints1p`, under "Condition
`ṗ^B_0 > 0`", Lemma `lem:e0Bdec` is applied with `p_L = p^B_0` and `δ = p^B_* − p^B_0` at a point
where the constraints are known only for `t > 0`. The theorem below derives, by the text's route,
the input `h06` of `lem_constraints1p` (`AsymmetricCompare.lean`): if `e^{0,B}_0 = p^B_0 e^{1,B}_0`
then `ė^{0,B}_0 = F^{0,B}(e_0, p_0) < 0`. -/

/-- **Application of Lemma `lem:e0Bdec` at `t = 0` (proof of `lem:constraints1p`).** Inputs:
* the constraints for `t > 0` (`hcons`, as in `lem_constraints1p`) and continuity of the efforts on
  `[0, ∞)`; the ODEs `eq:ODE1pe-eq1`, `eq:ODE1pe-eq2` for `t > 0` (`hdA`, `hdB`, in the form
  `lem_EAB_i` takes; `χ` is `F^{1,A}`, `F^{1,B}`, see `F1A_eq_chi`, `F1B_eq_chi`);
* `0 ≤ p^B_0 < p^B_*` (initial condition and the assumption of the lemma);
* `hpmono`: `p^B_t ≥ p^B_0` for `t ≥ 0` (text: "from `ṗ^B_t > 0` for `t > 0`");
* `hAstar`: `e^{1,A}_t ≤ e^{1,A}_*` for `t > 0` (text: "from Lemma `lem:e1ABinc`", the bound at
  `t = 0` then "by continuity").

Route: the weak bounds `e^{1,A}_0 ≥ 0`, `e^{1,B}_0 ≤ 1`, `e^{0,B}_0 ∈ [0,1]` and
`e^{1,A}_0 ≤ e^{1,A}_*` by continuity from `t > 0`; `e^{1,B}_0 ≥ φ^{1,B}(p^B_0)` from Lemma
`lem:EAB`(i) (`lem_EAB_i`) applied from every date `τ > 0` (where the constraints hold strictly)
with the lower bound `p^B_0`, then `τ → 0`; then `lem_e0Bdec_pointwise` with `δ = p^B_* − p^B_0`
at `p = p^B_0`, where `|e^{0,B}_0 − p^B_0 e^{1,B}_0| = 0 ≤ ε`. -/
theorem e0Bdec_at_initial_date {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q)
    {e1A e1B e0B p : ℝ → ℝ}
    (hcA : ContinuousOn e1A (Ici 0)) (hcB : ContinuousOn e1B (Ici 0))
    (hcC : ContinuousWithinAt e0B (Ici 0) 0)
    (hdA : ∀ t, 0 < t → HasDerivWithinAt e1A (chi r (e1A t) (p t * e1B t)) (Ici t) t)
    (hdB : ∀ t, 0 < t → HasDerivWithinAt e1B (chi r (e1B t) (e1A t)) (Ici t) t)
    (hcons : ∀ t, 0 < t → 0 < e1A t ∧ e1A t < 1 ∧ 0 < e1B t ∧ e1B t < 1 ∧ 0 < e0B t ∧
      e0B t < 1 - e1B t ∧ p t * e1B t < e0B t)
    (hp0 : 0 ≤ p 0) (hpq : p 0 < q)
    (hpmono : ∀ t, 0 ≤ t → p 0 ≤ p t)
    (hAstar : ∀ t, 0 < t → e1A t ≤ a) :
    e0B 0 = p 0 * e1B 0 → F0B r (e1A 0) (e1B 0) (e0B 0) (p 0) < 0 := by
  intro hrest
  have cA : ContinuousWithinAt e1A (Ici 0) 0 := hcA 0 (mem_Ici.2 le_rfl)
  have cB : ContinuousWithinAt e1B (Ici 0) 0 := hcB 0 (mem_Ici.2 le_rfl)
  -- weak bounds at `t = 0`, by continuity
  have hA0 : 0 ≤ e1A 0 := rval_ge cA fun t ht => (hcons t ht).1.le
  have hB1 : e1B 0 ≤ 1 := rval_le cB fun t ht => (hcons t ht).2.2.2.1.le
  have hC0 : 0 ≤ e0B 0 := rval_ge hcC fun t ht => (hcons t ht).2.2.2.2.1.le
  have hC1 : e0B 0 ≤ 1 := rval_le hcC fun t ht => by
    have := hcons t ht; linarith [this.2.2.1, this.2.2.2.2.2.1]
  -- `e^{1,A}_0 ≤ e^{1,A}_*` (Lemma `lem:e1ABinc` by continuity)
  have hA : e1A 0 ≤ a := rval_le cA hAstar
  -- `e^{1,B}_0 ≥ φ^{1,B}(p^B_0)` (Lemma `lem:EAB`(i) from every `τ > 0`, then continuity)
  have hp1 : p 0 ≤ 1 := by linarith [h.p_lt]
  have hBt : ∀ τ, 0 < τ → phiB r (p 0) ≤ e1B τ := by
    intro τ hτ
    have hsub : Ici τ ⊆ Ici (0 : ℝ) := Ici_subset_Ici.2 hτ.le
    have k := lem_EAB_i hr (t₀ := τ) (plo := p 0) hp0 hp1 (hcA.mono hsub) (hcB.mono hsub)
      (fun t ht => hdA t (hτ.trans_le ht)) (fun t ht => hdB t (hτ.trans_le ht))
      (fun t ht => ⟨(hcons t (hτ.trans_le ht)).1.le, (hcons t (hτ.trans_le ht)).2.1⟩)
      (fun t ht => ⟨(hcons t (hτ.trans_le ht)).2.2.1.le, (hcons t (hτ.trans_le ht)).2.2.2.1⟩)
      (fun t ht => hpmono t (hτ.le.trans ht))
    exact (k τ le_rfl).2
  have hB : phiB r (p 0) ≤ e1B 0 := rval_ge cB hBt
  -- Lemma `lem:e0Bdec` with `δ = p^B_* − p^B_0`, at `p = p^B_0`
  obtain ⟨ε, hε, hP⟩ := lem_e0Bdec_pointwise hr h (q - p 0) (by linarith)
  exact hP (p 0) ⟨hp0, by linarith⟩ _ _ _ hA hB hA0 hB1 hC0 hC1
    (by rw [hrest, sub_self, abs_zero]; exact hε.le)

/-! ## Cross-checks against the earlier formalization (not used above) -/

/-- `ϑ` is the earlier `bigPsi`. -/
theorem theta_eq_bigPsi (r z : ℝ) : theta r z = bigPsi r z := rfl

/-- The text-route closing theorem (b) and the earlier `gH0_strictAntiOn` state the same. -/
theorem crosscheck_gdec {r : ℝ} (hr : 0 < r) :
    (StrictAntiOn (gH0 r) (Ioc 0 1)) ∧ (StrictAntiOn (gH0 r) (Ioc 0 1)) :=
  ⟨lem_gdec_text hr, gH0_strictAntiOn hr⟩

/-- Step c3 agrees with the earlier `h0_eq` (same identity, earlier used only above `p^B_*`). -/
theorem crosscheck_h {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {p : ℝ} (hp : 0 < p) :
    hE r a p = (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p ∧
      hE r a p = p / 2 * (gH0 r q - gH0 r p) :=
  ⟨rfl, h0_eq hr h hp⟩

/-- The closing theorem (a) agrees with the earlier `lem_EAB_welldefined`, `lem_EAB_strictMono`. -/
theorem crosscheck_EAB {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (phiB r) (Icc 0 1) ∧ StrictMonoOn (phiA r) (Icc 0 1) :=
  lem_EAB_strictMono hr

end ShortProofs

end

end RevealingRR.Asymmetric
