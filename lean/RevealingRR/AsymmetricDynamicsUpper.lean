import RevealingRR.AsymmetricDynamicsProp4

/-!
# One firm known to have a breakthrough: the upper branch (H0)

H0: the asymmetric equilibrium for initial beliefs above the critical belief `p^B_*`. This file
proves it, conditionally on the same *local* stable-manifold hypothesis as Proposition 4
`prop:uniqeq1p` (`IsAsymStableBranch` with `σ = −1`, the upper half-branch). That hypothesis
follows from the stable-manifold theorem (`Bridge.lean`), which is proved (`SMProof.lean`);
`Unconditional.H0_upper` and `Unconditional.H0_limit` state H0 without it.

* Lemma H0.3:
  `h₀(p) = (r + e^{1,A}_*) p − ½ (1 − p²) φ^{1,B}(p) > 0` for `p ∈ (p^B_*, 1]` (`lem_H0_3`).
  Proof: `ψ` is super-quadratic (`psi_mul_ge`, Step 2), hence
  `ψ∘ψ` is super-quartic (`psipsi_mul_ge`) and `g(p) = (1 − p²) φ^{1,B}(p)/p` is strictly
  decreasing (`gH0_strictAntiOn`, Step 3); with the critical-point identity (Step 1,
  `IsCrit.gH0_eq`) this gives `h₀ > 0`, with a uniform margin away from `p^B_*`
  (`lem_H0_3_bound`).
* The upper-branch replacement of Lemma SE.5 `lem:e0Bdec` (`lem_e0Binc_core`): near `ṗ = 0` and
  away from `p^B_*`, `ė^{0,B} > 0` on the upper branch.
* Case A of the proof of H0 (`H0_caseA`): the branch cannot leave the region
  `ṗ < 0` through `ṗ = 0`.
* H0 itself (`H0_upper`): existence and uniqueness for every `p̂ ∈ (p^B_*, 1)`. The proof does not
  use α-limit sets: as for Proposition 4 `prop:uniqeq1p`, the uniform bound
  `e^{0,B} − p e^{1,B} ≤ −m` (from `lem_e0Binc_core`) makes the belief move at a uniform rate
  while `p ≤ p̂ < 1`.
-/

namespace RevealingRR.Asymmetric

open Set Filter Topology

noncomputable section

/-! ### Lemma H0.3 -/

/-- **Step 2: `ψ` is super-quadratic.** For `z ≥ 0`, `λ ≥ 1` with `λ z < 1`:
`ψ(λ z) ≥ λ² ψ(z)`. -/
theorem psi_mul_ge {r z l : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hl : 1 ≤ l) (hlz : l * z < 1) :
    l ^ 2 * psi r z ≤ psi r (l * z) := by
  have hz1 : z < 1 := by nlinarith
  have h1 : 0 < 1 - l * z := by linarith
  have h2 : 1 - l * z ≤ 1 - z := by nlinarith
  have key : (l * z) ^ 2 / (2 * (1 - z)) ≤ (l * z) ^ 2 / (2 * (1 - l * z)) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have e : (l * z) ^ 2 / (2 * (1 - z)) = l ^ 2 * (z ^ 2 / (2 * (1 - z))) := by ring
  unfold psi
  nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ l ^ 2 by nlinarith) hr.le]

/-- **Step 2 for `K = ψ ∘ ψ`: super-quartic.** If `ψ(z) ≥ 0` and `ψ(λ z) < 1`, then
`ψ(ψ(λ z)) ≥ λ⁴ ψ(ψ(z))`. -/
theorem psipsi_mul_ge {r z l : ℝ} (hr : 0 < r) (hz : 0 ≤ z) (hl : 1 ≤ l) (hlz : l * z < 1)
    (hy : 0 ≤ psi r z) (hy1 : psi r (l * z) < 1) :
    l ^ 4 * psi r (psi r z) ≤ psi r (psi r (l * z)) := by
  have s1 := psi_mul_ge hr hz hl hlz
  have hl2 : 1 ≤ l ^ 2 := by nlinarith
  have s2 := psi_mul_ge hr hy hl2 (s1.trans_lt hy1)
  have s3 := psi_le_psi (r := r) (mul_nonneg (by positivity) hy) s1 hy1
  have : l ^ 4 = (l ^ 2) ^ 2 := by ring
  rw [this]
  exact s2.trans s3

/-- `g(p) = (1 − p²) φ^{1,B}(p) / p` (proof of Lemma H0.3). -/
def gH0 (r p : ℝ) : ℝ := (1 - p ^ 2) * phiB r p / p

/-- **Step 3: `g` is strictly decreasing** on `(0, 1]`. -/
theorem gH0_strictAntiOn {r : ℝ} (hr : 0 < r) : StrictAntiOn (gH0 r) (Ioc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  obtain ⟨h1, -⟩ := phiB_spec hr hp₁.1.le hp₁.2
  obtain ⟨h2, -⟩ := phiB_spec hr hp₂.1.le hp₂.2
  set z₁ := phiB r p₁
  set z₂ := phiB r p₂
  have hz₁ : 0 < z₁ := (h1.pos hr hp₁.1.le).1
  have hz12 : z₁ < z₂ := (lem_EAB_strictMono hr).1 ⟨hp₁.1.le, hp₁.2⟩ ⟨hp₂.1.le, hp₂.2⟩ hlt
  set l := z₂ / z₁
  have hl : 1 < l := (one_lt_div hz₁).2 hz12
  have hlz : l * z₁ = z₂ := by simp only [l]; field_simp
  have K := psipsi_mul_ge hr hz₁.le hl.le (by rw [hlz]; exact h2.2.1) h1.2.2.1
    (by rw [hlz]; exact h2.2.2.2.1)
  rw [hlz, h1.2.2.2.2, h2.2.2.2.2, ← hlz] at K
  -- `λ⁴ p₁ z₁ ≤ p₂ λ z₁`, so `λ³ p₁ ≤ p₂`, so `λ p₁ < p₂`
  have hl3 : l ^ 3 * p₁ ≤ p₂ := by
    have hlz0 : 0 < l * z₁ := by positivity
    nlinarith
  have hlp : l * p₁ < p₂ := by
    have : l < l ^ 3 := by
      have e : l ^ 3 - l = l * (l - 1) * (l + 1) := by ring
      have : 0 < l * (l - 1) * (l + 1) := mul_pos (mul_pos (by linarith) (by linarith))
        (by linarith)
      linarith
    nlinarith [hp₁.1]
  have hzp : z₂ * p₁ < p₂ * z₁ := by rw [← hlz]; nlinarith
  unfold gH0
  rw [div_lt_div_iff₀ hp₂.1 hp₁.1]
  have hp₁1 : p₁ < 1 := hlt.trans_le hp₂.2
  have hq1 : 0 < 1 - p₁ ^ 2 := by nlinarith [hp₁.1]
  have hq : 1 - p₂ ^ 2 ≤ 1 - p₁ ^ 2 := by nlinarith [hp₁.1]
  have hq2 : 0 ≤ 1 - p₂ ^ 2 := by nlinarith [hp₂.1, hp₂.2]
  have hz₂ : 0 < z₂ := hz₁.trans hz12
  calc (1 - p₂ ^ 2) * z₂ * p₁ ≤ (1 - p₁ ^ 2) * z₂ * p₁ := by
        have := mul_le_mul_of_nonneg_right hq (mul_pos hz₂ hp₁.1).le
        nlinarith
    _ < (1 - p₁ ^ 2) * z₁ * p₂ := by nlinarith

/-- **Step 1: the critical-point identity** `(r + e^{1,A}_*) p^B_* = ½ (1 − (p^B_*)²) e^{1,B}_*`,
i.e. `r + e^{1,A}_* = g(p^B_*)/2`. -/
theorem IsCrit.gH0_eq {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) :
    r + a = gH0 r q / 2 := by
  have hid : 1 / 2 * (1 - q ^ 2) * b = q * (r + a) := by
    have := h.f0B; unfold F0B at this; rw [h.e0B_eq] at this
    have : b * (1 / 2 * (1 - q ^ 2) * b - q * (r + a)) = 0 := by linear_combination -this
    have := (mul_eq_zero.1 this).resolve_left h.e1B_pos.ne'
    linarith
  unfold gH0
  rw [(h.phi_eq hr).1]
  have := h.p_pos
  field_simp
  linarith

/-- `h₀(p) = (r + e^{1,A}_*) p − ½ (1 − p²) φ^{1,B}(p) = (p/2)(g(p^B_*) − g(p))`. -/
theorem h0_eq {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {p : ℝ} (hp : 0 < p) :
    (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p = p / 2 * (gH0 r q - gH0 r p) := by
  rw [h.gH0_eq hr]
  unfold gH0
  field_simp

/-- **Lemma H0.3**. For `p ∈ (p^B_*, 1]`,
`h₀(p) = (r + e^{1,A}_*) p − ½ (1 − p²) φ^{1,B}(p) > 0`. -/
theorem lem_H0_3 {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {p : ℝ} (hqp : q < p)
    (hp1 : p ≤ 1) : 0 < (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p := by
  have hq := h.p_pos
  rw [h0_eq hr h (hq.trans hqp)]
  have := gH0_strictAntiOn hr ⟨hq, h.p_lt.le⟩ ⟨hq.trans hqp, hp1⟩ hqp
  have : 0 < p / 2 := by linarith
  nlinarith

/-- **Lemma H0.3 with a uniform margin.** For `δ > 0` there is `η > 0` with `h₀(p) ≥ η` for all
`p ∈ [p^B_* + δ, 1]`. -/
theorem lem_H0_3_bound {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {δ : ℝ} (hδ : 0 < δ)
    (hqδ : q + δ ≤ 1) : ∃ η > 0, ∀ p, q + δ ≤ p → p ≤ 1 →
      η ≤ (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p := by
  have hq := h.p_pos
  have hanti := gH0_strictAntiOn hr
  have hgap : gH0 r (q + δ) < gH0 r q := hanti ⟨hq, h.p_lt.le⟩ ⟨by linarith, hqδ⟩ (by linarith)
  refine ⟨q / 2 * (gH0 r q - gH0 r (q + δ)), by nlinarith, fun p hp hp1 => ?_⟩
  rw [h0_eq hr h (by linarith)]
  have hg : gH0 r p ≤ gH0 r (q + δ) := hanti.antitoneOn ⟨by linarith, hqδ⟩ ⟨by linarith, hp1⟩ hp
  have : q / 2 ≤ p / 2 := by linarith
  nlinarith

/-! ### The upper-branch replacement of Lemma SE.5 `lem:e0Bdec`, and Case A -/

/-- **`ė^{0,B} > 0` near `ṗ = 0` on the upper branch** (replaces Lemma SE.5 `lem:e0Bdec`,
whose inequalities reverse above `p^B_*`). Let `η` be a lower bound for `h₀` on
`[p^B_* + δ, 1]` (`lem_H0_3_bound`) and `ε = e^{1,B}_* η / (2(r + 2))`. If `p ∈ [p^B_* + δ, 1]`,
`E^{1,A} ∈ [e^{1,A}_*, 1]`, `E^{1,B} ∈ [e^{1,B}_*, φ^{1,B}(p)]`, `E^{0,B} ∈ [0, 1]` and
`|E^{0,B} − p E^{1,B}| ≤ ε`, then `σ^{0,B} > 0`. (On the upper branch the first two bounds come
from Lemma SE.4 `lem:e1ABinc` with reversed signs and Lemma SE.3 `lem:EAB` (ii).) -/
theorem lem_e0Binc_core {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {δ η : ℝ}
    (hδ : 0 < δ) (hη0 : 0 < η)
    (hη : ∀ p, q + δ ≤ p → p ≤ 1 → η ≤ (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p)
    {p E1A E1B E0B : ℝ} (hpδ : q + δ ≤ p) (hp1 : p ≤ 1) (hA : a ≤ E1A) (hA1 : E1A ≤ 1)
    (hB0 : b ≤ E1B) (hB : E1B ≤ phiB r p) (hC0 : 0 ≤ E0B) (hC1 : E0B ≤ 1)
    (hε : |E0B - p * E1B| ≤ b * η / (2 * (r + 2))) :
    0 < 1 / 2 * E0B ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * E0B := by
  have hb := h.e1B_pos
  have hq := h.p_pos
  have ha := h.e1A_pos
  have hp0 : 0 ≤ p := by linarith
  have hE1B : 0 < E1B := hb.trans_le hB0
  have hB1 : E1B ≤ 1 := hB.trans (phiB_spec hr hp0 hp1).1.2.1.le
  have hpp : 0 ≤ 1 - p ^ 2 := by nlinarith [mul_le_mul hp1 hp1 hp0 zero_le_one]
  -- `ξ(p E^{1,B}) ≥ E^{1,B} h₀(p) ≥ e^{1,B}_* η`
  have hxi : b * η ≤ 1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B) := by
    have e : 1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B) =
        E1B * ((r + E1A) * p - 1 / 2 * (1 - p ^ 2) * E1B) := by ring
    have h1 : (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p ≤
        (r + E1A) * p - 1 / 2 * (1 - p ^ 2) * E1B := by
      nlinarith [mul_le_mul_of_nonneg_left hB hpp, mul_le_mul_of_nonneg_right hA hp0]
    have h2 := (hη p hpδ hp1).trans h1
    rw [e]
    calc b * η ≤ E1B * η := mul_le_mul_of_nonneg_right hB0 hη0.le
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hE1B.le
  -- Lipschitz step
  have hpE : p * E1B ≤ 1 := by nlinarith
  have hdiff : (1 / 2 * E0B ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * E0B)
      - (1 / 2 * (p * E1B) ^ 2 - 1 / 2 * E1B ^ 2 + (r + E1A) * (p * E1B))
      = (E0B - p * E1B) * (1 / 2 * (E0B + p * E1B) + r + E1A) := by ring
  have hF0 : 0 ≤ 1 / 2 * (E0B + p * E1B) + r + E1A := by nlinarith
  have hF1 : 1 / 2 * (E0B + p * E1B) + r + E1A ≤ r + 2 := by linarith
  have hlow : -(b * η / (2 * (r + 2))) * (r + 2) ≤
      (E0B - p * E1B) * (1 / 2 * (E0B + p * E1B) + r + E1A) := by
    have h1 := neg_abs_le (E0B - p * E1B)
    have h2 : -(b * η / (2 * (r + 2))) ≤ E0B - p * E1B := by linarith
    have hε0 : 0 ≤ b * η / (2 * (r + 2)) := by positivity
    nlinarith
  have e2 : -(b * η / (2 * (r + 2))) * (r + 2) = -(b * η / 2) := by field_simp
  have : 0 < b * η := mul_pos hb hη0
  linarith

/-- **Case A of the proof of H0**: the upper branch cannot leave
the region `ṗ < 0` through `ṗ = 0`. Let `x` solve the system on `[T₀, ∞)` with
`D = e^{0,B} − p e^{1,B} < 0` on `(T₀, ∞)` and `D(T₀) = 0`, and at `T₀`: `p ∈ (p^B_*, 1)`,
`e^{1,A} ≥ e^{1,A}_*` (Lemma SE.3 `lem:EAB` (i)), `0 < e^{1,B} ≤ φ^{1,B}(p)` (Lemma SE.3
`lem:EAB` (ii)) and `ė^{1,B} ≤ 0` (Lemma SE.4 `lem:e1ABinc` reversed, by continuity). Then
`Ḋ(T₀) = σ^{0,B} − p σ^{1,B} ≥ e^{1,B} h₀(p) > 0` (Lemma H0.3), contradicting `D < 0` after `T₀`. -/
theorem H0_caseA {r a b c q : ℝ} (hr : 0 < r) (h : IsCrit r a b c q) {x : ℝ → Fin 4 → ℝ}
    {T₀ : ℝ} (hx : IsSolFrom r x T₀) (hD0 : Dfun (x T₀) = 0)
    (hDneg : ∀ t, T₀ < t → Dfun (x t) < 0) (hqp : q < x T₀ 3) (hp1 : x T₀ 3 < 1)
    (hA : a ≤ x T₀ 0) (hB0 : 0 < x T₀ 1) (hB : x T₀ 1 ≤ phiB r (x T₀ 3))
    (hFB : field r (x T₀) 1 ≤ 0) : False := by
  have hd : HasDerivWithinAt (fun t => Dfun (x t))
      (field r (x T₀) 2 - (field r (x T₀) 3 * x T₀ 1 + x T₀ 3 * field r (x T₀) 1)) (Ici T₀) T₀ :=
    (hx.coord 2 le_rfl).sub ((hx.coord 3 le_rfl).mul (hx.coord 1 le_rfl))
  have hnp := rderiv_nonpos hd (eventually_nhdsWithin_of_forall fun t ht => by
    rw [hD0]; exact (hDneg t ht).le)
  have hFp : field r (x T₀) 3 = 0 := by rw [field_three_eq, hD0, mul_zero]
  have hc : x T₀ 2 = x T₀ 3 * x T₀ 1 := by
    have : Dfun (x T₀) = x T₀ 2 - x T₀ 3 * x T₀ 1 := rfl
    linarith
  set p := x T₀ 3
  set e := x T₀ 1
  have hp0 : 0 < p := h.p_pos.trans hqp
  have hh := lem_H0_3 hr h hqp hp1.le
  have hF0 : field r (x T₀) 2 = e * ((r + x T₀ 0) * p - 1 / 2 * (1 - p ^ 2) * e) := by
    simp only [field_two, F0B, hc, p, e]; ring
  have hpp : 0 ≤ 1 - p ^ 2 := by nlinarith
  have h1 : (r + a) * p - 1 / 2 * (1 - p ^ 2) * phiB r p ≤
      (r + x T₀ 0) * p - 1 / 2 * (1 - p ^ 2) * e := by
    nlinarith [mul_le_mul_of_nonneg_left hB hpp, mul_le_mul_of_nonneg_right hA hp0.le]
  have h2 : 0 < field r (x T₀) 2 := by rw [hF0]; exact mul_pos hB0 (hh.trans_le h1)
  rw [hFp] at hnp
  have := mul_nonpos_of_nonneg_of_nonpos hp0.le hFB
  linarith

/-! ### Backward continuations of the upper branch -/

theorem strictAntiOn_of_rderiv_neg {f f' : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ici a))
    (hd : ∀ t, a ≤ t → HasDerivWithinAt f (f' t) (Ici t) t) (hneg : ∀ t, a ≤ t → f' t < 0) :
    StrictAntiOn f (Ici a) := by
  have := strictMonoOn_of_rderiv_pos (f := fun t => -f t) (f' := fun t => -f' t) hc.neg
    (fun t ht => (hd t ht).neg) (fun t ht => by linarith [hneg t ht])
  intro s hs t ht hst
  have := this hs ht hst
  simp only [neg_lt_neg_iff] at this
  exact this

/-- `y` continues the *upper* branch `γ` backwards to the time `s₀ ≤ 0`: it solves the system on
`[s₀, ∞)`, equals `γ` on `[0, ∞)`, and satisfies the constraints with `ṗ < 0` on `[s₀, ∞)`. -/
structure IsBranchExtU (r : ℝ) (γ y : ℝ → Fin 4 → ℝ) (s₀ : ℝ) : Prop where
  le : s₀ ≤ 0
  sol : IsSolFrom r y s₀
  eq : ∀ t, 0 ≤ t → y t = γ t
  adm : ∀ t, s₀ ≤ t → Admissible (y t)
  pdot : ∀ t, s₀ ≤ t → field r (y t) 3 < 0

namespace IsBranchExtU

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

theorem self (hB : IsAsymStableBranch r (-1) xs γ) : IsBranchExtU r γ γ 0 :=
  ⟨le_rfl, hB.sol, fun _ _ => rfl, hB.adm, fun t ht => by linarith [hB.pdot t ht]⟩

theorem tendsto (hB : IsAsymStableBranch r (-1) xs γ) (h : IsBranchExtU r γ y s₀) :
    Tendsto y atTop (𝓝 xs) :=
  hB.tendsto.congr' (eventually_atTop.2 ⟨0, fun t ht => (h.eq t ht).symm⟩)

/-- **Lemma SE.4 `lem:e1ABinc` with reversed signs** on a continuation of the upper branch:
`ė^{1,A}, ė^{1,B} < 0`, i.e. `E^{1,A}`, `E^{1,B}` are increasing in `p`. -/
theorem e1_neg (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (h : IsBranchExtU r γ y s₀) :
    ∀ t, s₀ ≤ t → field r (y t) 0 < 0 ∧ field r (y t) 1 < 0 := by
  have hev : ∀ᶠ t in atTop, 0 < -1 * field r (y t) 0 ∧ 0 < -1 * field r (y t) 1 := by
    filter_upwards [hB.ev_pos hr, eventually_ge_atTop 0] with t h1 h2
    rw [h.eq t h2]; exact h1
  have := lem_e1ABinc (σ := -1) h.sol (fun t ht => ⟨(h.adm t ht).e1A_lt, (h.adm t ht).e1B_pos,
    (h.adm t ht).e1B_lt, (h.adm t ht).p_nonneg⟩) (fun t ht => by linarith [h.pdot t ht]) hev
  intro t ht
  have := this t ht
  constructor <;> linarith [this.1, this.2]

theorem p_anti (h : IsBranchExtU r γ y s₀) : StrictAntiOn (fun t => y t 3) (Ici s₀) :=
  strictAntiOn_of_rderiv_neg (h.sol.coord_cont 3) (fun _ ht => h.sol.coord 3 ht) h.pdot

theorem e1_ge (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (h : IsBranchExtU r γ y s₀) :
    ∀ t, s₀ ≤ t → xs 0 ≤ y t 0 ∧ xs 1 ≤ y t 1 := by
  have hneg := h.e1_neg hr hB
  have hlim := tendsto_pi_nhds.1 (h.tendsto hB)
  intro t ht
  exact ⟨AntitoneOn.ge_of_tendsto' (strictAntiOn_of_rderiv_neg (h.sol.coord_cont 0)
      (fun u hu => h.sol.coord 0 hu) fun u hu => (hneg u hu).1).antitoneOn (hlim 0) ht,
    AntitoneOn.ge_of_tendsto' (strictAntiOn_of_rderiv_neg (h.sol.coord_cont 1)
      (fun u hu => h.sol.coord 1 hu) fun u hu => (hneg u hu).2).antitoneOn (hlim 1) ht⟩

/-- **Lemma SE.3 `lem:EAB` (ii) on the upper branch:** `E^{1,B}(p) ≤ φ^{1,B}(p)`. -/
theorem le_phiB (hr : 0 < r) (h : IsBranchExtU r γ y s₀) :
    ∀ t, s₀ ≤ t → y t 1 ≤ phiB r (y t 3) := by
  intro t ht
  have hm := h.p_anti
  have := lem_EAB_ii hr (t₀ := t) (p := fun u => y u 3) (h.adm t ht).p_nonneg
    (h.adm t ht).p_lt.le
    ((h.sol.coord_cont 0).mono (Ici_subset_Ici.2 ht))
    ((h.sol.coord_cont 1).mono (Ici_subset_Ici.2 ht))
    (fun u hu => h.sol.chi_A (ht.trans hu)) (fun u hu => h.sol.chi_B (ht.trans hu))
    (fun u hu => ⟨(h.adm u (ht.trans hu)).e1A_pos.le, (h.adm u (ht.trans hu)).e1A_lt⟩)
    (fun u hu => ⟨(h.adm u (ht.trans hu)).e1B_pos.le, (h.adm u (ht.trans hu)).e1B_lt⟩)
    (fun u hu => ⟨(h.adm u (ht.trans hu)).p_nonneg,
      hm.antitoneOn (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu⟩)
  exact (this t le_rfl).2

/-- A continuation agrees with any function that equals it on `[s₀, ∞)`. -/
theorem congr (h : IsBranchExtU r γ y s₀) {Y : ℝ → Fin 4 → ℝ} (hYy : EqOn Y y (Ici s₀)) :
    IsBranchExtU r γ Y s₀ where
  le := h.le
  sol := h.sol.congr hYy
  eq := fun t ht => (hYy (mem_Ici.2 (h.le.trans ht))).trans (h.eq t ht)
  adm := fun t ht => by rw [hYy (mem_Ici.2 ht)]; exact h.adm t ht
  pdot := fun t ht => by rw [hYy (mem_Ici.2 ht)]; exact h.pdot t ht

/-- Two continuations agree where both are defined (ODE uniqueness). -/
theorem eqOn_of (h : IsBranchExtU r γ y s₀) {y' : ℝ → Fin 4 → ℝ} {s₁ : ℝ}
    (h' : IsBranchExtU r γ y' s₁) : EqOn y y' (Ici (max s₀ s₁)) :=
  h.sol.eqOn_max h'.sol (max_le h.le h'.le) (by rw [h.eq 0 le_rfl, h'.eq 0 le_rfl])

end IsBranchExtU

namespace IsAsymStableBranch

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}

/-- The upper branch starts strictly above the critical belief. -/
theorem p0_gt (hB : IsAsymStableBranch r (-1) xs γ) : xs 3 < γ 0 3 := by
  have h := IsBranchExtU.self hB
  have hneg : HasDerivWithinAt (fun t => -γ t 3) (-field r (γ 0) 3) (Ici 0) 0 :=
    (h.sol.coord 3 le_rfl).neg
  obtain ⟨u, hu, hu0⟩ := ((eventually_lt_of_rderiv_pos hneg
    (by linarith [h.pdot 0 le_rfl])).and self_mem_nhdsWithin).exists
  have hge := AntitoneOn.ge_of_tendsto' h.p_anti.antitoneOn
    ((tendsto_pi_nhds.1 hB.tendsto) 3) (le_of_lt hu0)
  simp only [neg_lt_neg_iff] at hu
  exact hge.trans_lt hu

/-- The constants of the uniform bound on the upper branch: `δ = p_γ(0) − p^B_*`, `η` a lower bound
of `h₀` on `[p^B_* + δ, 1]` (Lemma H0.3), `ε = e^{1,B}_* η/(2(r+2))`, `m = min(−D_γ(0), ε)`. -/
theorem exists_mU (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) : ∃ η > 0, ∃ m > 0,
    (∀ p, xs 3 + (γ 0 3 - xs 3) ≤ p → p ≤ 1 →
      η ≤ (r + xs 0) * p - 1 / 2 * (1 - p ^ 2) * phiB r p) ∧
    m ≤ -Dfun (γ 0) ∧ m ≤ xs 1 * η / (2 * (r + 2)) := by
  have hc := (hB.isCrit hr)
  have hδ : 0 < γ 0 3 - xs 3 := by linarith [hB.p0_gt]
  obtain ⟨η, hη, hηb⟩ := lem_H0_3_bound hr hc hδ (by linarith [(hB.adm 0 le_rfl).p_lt])
  have hD : 0 < -Dfun (γ 0) := by
    have hp := hB.pdot 0 le_rfl
    rw [field_three_eq] at hp
    have := (hB.adm 0 le_rfl).p_lt
    nlinarith
  have hε : 0 < xs 1 * η / (2 * (r + 2)) := by have := hc.e1B_pos; positivity
  exact ⟨η, hη, min (-Dfun (γ 0)) (xs 1 * η / (2 * (r + 2))), lt_min hD hε, hηb,
    min_le_left _ _, min_le_right _ _⟩

end IsAsymStableBranch

namespace IsBranchExtU

variable {r : ℝ} {xs : Fin 4 → ℝ} {γ y : ℝ → Fin 4 → ℝ} {s₀ : ℝ}

/-- **Uniform bound on the upper branch** (from `lem_e0Binc_core`, i.e. Lemma H0.3):
`e^{0,B} − p e^{1,B} ≤ −m < 0` on `[s₀, 0]`. -/
theorem D_le (hr : 0 < r) (hB : IsAsymStableBranch r (-1) xs γ) (h : IsBranchExtU r γ y s₀)
    {η m : ℝ} (hη : 0 < η)
    (hηb : ∀ p, xs 3 + (γ 0 3 - xs 3) ≤ p → p ≤ 1 →
      η ≤ (r + xs 0) * p - 1 / 2 * (1 - p ^ 2) * phiB r p)
    (hm1 : m ≤ -Dfun (γ 0)) (hm2 : m ≤ xs 1 * η / (2 * (r + 2))) :
    ∀ t ∈ Icc s₀ 0, Dfun (y t) ≤ -m := by
  have hc := (hB.isCrit hr)
  have hδ : 0 < γ 0 3 - xs 3 := by linarith [hB.p0_gt]
  have hy0 : y 0 = γ 0 := h.eq 0 le_rfl
  have hDcont : ContinuousOn (fun t => Dfun (y t)) (Ici s₀) :=
    (h.sol.coord_cont 2).sub ((h.sol.coord_cont 3).mul (h.sol.coord_cont 1))
  intro t₁ ht₁
  by_contra hlt
  push Not at hlt
  have hm0 : Dfun (y 0) ≤ -m := by rw [hy0]; linarith
  obtain ⟨τ, hτ, hDτ, hlt3⟩ := last_downcrossing ht₁.2
    (hDcont.mono fun u hu => mem_Ici.2 (ht₁.1.trans hu.1)) le_rfl (hm0.trans_lt hlt)
  have hτ0 : s₀ ≤ τ := ht₁.1.trans hτ.1
  have hd : HasDerivWithinAt (fun t => Dfun (y t))
      (field r (y τ) 2 - (field r (y τ) 3 * y τ 1 + y τ 3 * field r (y τ) 1)) (Ici τ) τ :=
    (h.sol.coord 2 hτ0).sub ((h.sol.coord 3 hτ0).mul (h.sol.coord 1 hτ0))
  have hnp := rderiv_nonpos hd (by
    filter_upwards [Ioc_mem_nhdsGT hτ.2] with u hu
    rw [hDτ]; exact (hlt3 u hu).le)
  have ha := h.adm τ hτ0
  have hp_ge : xs 3 + (γ 0 3 - xs 3) ≤ y τ 3 := by
    have := h.p_anti.antitoneOn (mem_Ici.2 hτ0) (mem_Ici.2 h.le) hτ.2.le
    rw [hy0] at this; linarith
  have hDneg : Dfun (y τ) < 0 := by
    have hp := h.pdot τ hτ0
    rw [field_three_eq] at hp
    have := ha.p_lt
    nlinarith
  have hε : |y τ 2 - y τ 3 * y τ 1| ≤ xs 1 * η / (2 * (r + 2)) := by
    rw [show y τ 2 - y τ 3 * y τ 1 = Dfun (y τ) from rfl, abs_of_neg hDneg]
    have : -m < Dfun (y τ) := by rw [hDτ]; exact hlt
    linarith
  have h6 := lem_e0Binc_core hr hc hδ hη hηb hp_ge ha.p_lt.le (h.e1_ge hr hB τ hτ0).1
    ha.e1A_lt.le (h.e1_ge hr hB τ hτ0).2 (h.le_phiB hr τ hτ0) ha.e0B_pos.le
    (by linarith [ha.e0B_lt, ha.e1B_pos]) hε
  have hF := h.e1_neg hr hB τ hτ0
  have hpd := h.pdot τ hτ0
  have : 0 < field r (y τ) 2 - (field r (y τ) 3 * y τ 1 + y τ 3 * field r (y τ) 1) := by
    simp only [field_two, F0B]
    have := mul_neg_of_neg_of_pos hpd ha.e1B_pos
    have := mul_nonpos_of_nonneg_of_nonpos ha.p_nonneg hF.2.le
    linarith
  linarith

/-- One step of backward continuation of the upper branch. -/
theorem extend (h : IsBranchExtU r γ y s₀) (hp : 0 < y s₀ 3) :
    ∃ s' < s₀, ∃ y', IsBranchExtU r γ y' s' := by
  obtain ⟨T, hT, hloc⟩ := uniform_local_solution r
  obtain ⟨α, hα0, hα⟩ := hloc s₀ (y s₀) (h.adm s₀ le_rfl).mem_closedBall
  set w : ℝ → Fin 4 → ℝ := fun t => if t < s₀ then α t else y t with hw_def
  have hw : IsSolFrom r w (s₀ - T) := IsSolFrom.glue hT hα h.sol hα0
  have hwy : ∀ t, s₀ ≤ t → w t = y t := fun t ht => by simp [hw_def, not_lt.2 ht]
  have hwc : ContinuousAt w s₀ := (hw.hasDerivAt (by linarith)).continuousAt
  have hci : ∀ i : Fin 4, ContinuousAt (fun t => w t i) s₀ := fun i =>
    (continuous_apply i).continuousAt.comp hwc
  have hcf : ContinuousAt (fun t => field r (w t) 3) s₀ :=
    ((continuous_apply 3).comp (continuous_field r)).continuousAt.comp hwc
  have ha := h.adm s₀ le_rfl
  have hws : w s₀ = y s₀ := hwy s₀ le_rfl
  have hev : ∀ᶠ t in 𝓝 s₀, Admissible (w t) ∧ field r (w t) 3 < 0 := by
    have e1 := continuousAt_const.eventually_lt (hci 0) (show (0:ℝ) < w s₀ 0 by
      rw [hws]; exact ha.e1A_pos)
    have e2 := (hci 0).eventually_lt continuousAt_const (show w s₀ 0 < 1 by
      rw [hws]; exact ha.e1A_lt)
    have e3 := continuousAt_const.eventually_lt (hci 1) (show (0:ℝ) < w s₀ 1 by
      rw [hws]; exact ha.e1B_pos)
    have e4 := (hci 1).eventually_lt continuousAt_const (show w s₀ 1 < 1 by
      rw [hws]; exact ha.e1B_lt)
    have e5 := continuousAt_const.eventually_lt (hci 2) (show (0:ℝ) < w s₀ 2 by
      rw [hws]; exact ha.e0B_pos)
    have e6 := (hci 2).eventually_lt (continuousAt_const.sub (hci 1))
      (show w s₀ 2 < 1 - w s₀ 1 by rw [hws]; exact ha.e0B_lt)
    have e7 := continuousAt_const.eventually_lt (hci 3) (show (0:ℝ) < w s₀ 3 by rw [hws]; exact hp)
    have e8 := (hci 3).eventually_lt continuousAt_const (show w s₀ 3 < 1 by
      rw [hws]; exact ha.p_lt)
    have e9 := hcf.eventually_lt continuousAt_const (show field r (w s₀) 3 < 0 by
      rw [hws]; exact h.pdot s₀ le_rfl)
    filter_upwards [e1, e2, e3, e4, e5, e6, e7, e8, e9] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7.le, h8⟩, h9⟩
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set s' := max (s₀ - η / 2) (s₀ - T / 2)
  have hs' : s' < s₀ := max_lt (by linarith) (by linarith)
  refine ⟨s', hs', w, hs'.le.trans h.le, hw.mono (le_max_of_le_right (by linarith)),
    fun t ht => by rw [hwy t (h.le.trans ht)]; exact h.eq t ht, fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge t s₀ with h' | h'
    · refine (hball ?_).1
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (s₀ - η / 2) (s₀ - T / 2)]
    · rw [hwy t h']; exact h.adm t h'
  · rcases lt_or_ge t s₀ with h' | h'
    · refine (hball ?_).2
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_left (s₀ - η / 2) (s₀ - T / 2)]
    · rw [hwy t h']; exact h.pdot t h'

/-- A continuation of the upper branch, started at any `σ ≥ s₀`, solves Problem S1
`prob:ODE1pe`. -/
theorem problemSol (h : IsBranchExtU r γ y s₀) {σ : ℝ} (hσ : s₀ ≤ σ) :
    IsProblemSol r (y σ 3) (fun t => y (t + σ)) := by
  have hanti := h.p_anti
  refine ⟨(h.sol.shift σ).mono (by linarith), by simp, fun t ht => h.adm (t + σ) (by linarith),
    markov_of_injOn fun t ht u hu htu => ?_⟩
  have := hanti.injOn (mem_Ici.2 (by linarith [mem_Ici.1 ht] : s₀ ≤ t + σ))
    (mem_Ici.2 (by linarith [mem_Ici.1 hu] : s₀ ≤ u + σ)) htu
  linarith

end IsBranchExtU

/-- **Backward continuation of the upper branch reaches every `p̂ < 1`.** -/
theorem exists_extU_reaching {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r (-1) xs γ) {ph : ℝ} (hph : ph < 1) :
    ∃ s₀ y, IsBranchExtU r γ y s₀ ∧ ph ≤ y s₀ 3 := by
  by_contra H
  push Not at H
  set A : Set ℝ := {s | ∃ y, IsBranchExtU r γ y s} with hA_def
  have h0A : (0 : ℝ) ∈ A := ⟨γ, IsBranchExtU.self hB⟩
  have hne : A.Nonempty := ⟨0, h0A⟩
  obtain ⟨η, hη, m, hm, hηb, hm1, hm2⟩ := hB.exists_mU hr
  have hγq := hB.p0_gt
  have hcr := (hB.isCrit hr)
  set κ := (1 - ph) * m
  have hκ : 0 < κ := mul_pos (by linarith) hm
  have hbdd : BddBelow A := by
    refine ⟨-(ph - γ 0 3) / κ, fun s ⟨y, hy⟩ => ?_⟩
    have hrate : ∀ t ∈ Ico s 0, field r (y t) 3 ≤ -κ := by
      intro t ht
      rw [field_three_eq]
      have hpt : y t 3 < ph := by
        have := hy.p_anti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht.1) ht.1
        exact this.trans_lt (H s y hy)
      have hD := hy.D_le hr hB hη hηb hm1 hm2 t ⟨ht.1, ht.2.le⟩
      have : (1 - ph) * m ≤ (1 - y t 3) * m := mul_le_mul_of_nonneg_right (by linarith) hm.le
      nlinarith [(hy.adm t ht.1).p_lt]
    have key := le_of_rderiv_le (f := fun t => y t 3) (c := -κ) hy.le
      ((hy.sol.coord_cont 3).mono Icc_subset_Ici_self) (fun t ht => hy.sol.coord 3 ht.1) hrate
    have h1 := H s y hy
    simp only [hy.eq 0 le_rfl] at key
    rw [div_le_iff₀ hκ]
    nlinarith
  set sI := sInf A
  have hsI_le : ∀ s ∈ A, sI ≤ s := fun s hs => csInf_le hbdd hs
  have hsI0 : sI ≤ 0 := hsI_le 0 h0A
  have hmem : sI ∈ A := by
    rcases eq_or_lt_of_le hsI0 with h | h
    · rw [h]; exact h0A
    obtain ⟨T, hT, hloc⟩ := uniform_local_solution r
    obtain ⟨s₁, ⟨y₁, hy₁⟩, hs₁⟩ := exists_lt_of_csInf_lt hne (show sI < sI + T / 2 by linarith)
    obtain ⟨α, hα0, hα⟩ := hloc s₁ (y₁ s₁) (hy₁.adm s₁ le_rfl).mem_closedBall
    set w : ℝ → Fin 4 → ℝ := fun t => if t < s₁ then α t else y₁ t with hw_def
    have hw : IsSolFrom r w (s₁ - T) := IsSolFrom.glue hT hα hy₁.sol hα0
    have hwT : s₁ - T < sI := by linarith
    have hwγ : ∀ t, 0 ≤ t → w t = γ t := fun t ht => by
      simp only [hw_def, not_lt.2 (hy₁.le.trans ht), ite_false]; exact hy₁.eq t ht
    have hext : ∀ t, sI < t → t ≤ 0 → IsBranchExtU r γ w t := by
      intro t ht ht0
      obtain ⟨s₂, ⟨y₂, hy₂⟩, hs₂⟩ := exists_lt_of_csInf_lt hne ht
      have hb0 : max (s₁ - T) s₂ ≤ 0 := max_le (by linarith [hy₁.le]) hy₂.le
      have heq := hw.eqOn_max hy₂.sol hb0 (by rw [hwγ 0 le_rfl, hy₂.eq 0 le_rfl])
      have htb : max (s₁ - T) s₂ ≤ t := max_le (by linarith) hs₂.le
      refine ⟨ht0, hw.mono (by linarith), hwγ, fun u hu => ?_, fun u hu => ?_⟩
      · rw [heq (mem_Ici.2 (htb.trans hu))]; exact hy₂.adm u (hs₂.le.trans hu)
      · rw [heq (mem_Ici.2 (htb.trans hu))]; exact hy₂.pdot u (hs₂.le.trans hu)
    have hwc : ContinuousAt w sI := (hw.hasDerivAt hwT).continuousAt
    have hci : ∀ g : (Fin 4 → ℝ) → ℝ, Continuous g →
        ContinuousWithinAt (fun t => g (w t)) (Ioi sI) sI :=
      fun g hg => (hg.continuousAt.comp hwc).continuousWithinAt
    have hfacts : ∀ t ∈ Ioo sI 0, Admissible (w t) ∧ field r (w t) 0 < 0 ∧
        field r (w t) 1 < 0 ∧ xs 0 ≤ w t 0 ∧ xs 1 ≤ w t 1 ∧ Dfun (w t) ≤ -m ∧
        γ 0 3 ≤ w t 3 ∧ w t 3 < ph := by
      intro t ht
      have he := hext t ht.1 ht.2.le
      have hp := he.p_anti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 he.le) ht.2.le
      rw [hwγ 0 le_rfl] at hp
      exact ⟨he.adm t le_rfl, (he.e1_neg hr hB t le_rfl).1, (he.e1_neg hr hB t le_rfl).2,
        (he.e1_ge hr hB t le_rfl).1, (he.e1_ge hr hB t le_rfl).2,
        he.D_le hr hB hη hηb hm1 hm2 t ⟨le_rfl, ht.2.le⟩, hp, H t w he⟩
    have cont_i : ∀ i : Fin 4, Continuous fun z : Fin 4 → ℝ => z i := fun i => continuous_apply i
    have cA := ge_of_right h (hci _ (cont_i 0)) fun t ht => (hfacts t ht).2.2.2.1
    have cB := ge_of_right h (hci _ (cont_i 1)) fun t ht => (hfacts t ht).2.2.2.2.1
    have cA1 := le_of_right h (hci _ (cont_i 0)) fun t ht => (hfacts t ht).1.e1A_lt.le
    have cB1 := le_of_right h (hci _ (cont_i 1)) fun t ht => (hfacts t ht).1.e1B_lt.le
    have cC0 := ge_of_right h (hci _ (cont_i 2)) fun t ht => (hfacts t ht).1.e0B_pos.le
    have cFA : field r (w sI) 0 ≤ 0 := le_of_right (f := fun t => field r (w t) 0) h
      (hci _ ((cont_i 0).comp (continuous_field r))) fun t ht => (hfacts t ht).2.1.le
    have cFB : field r (w sI) 1 ≤ 0 := le_of_right (f := fun t => field r (w t) 1) h
      (hci _ ((cont_i 1).comp (continuous_field r))) fun t ht => (hfacts t ht).2.2.1.le
    have cD := le_of_right h (hci Dfun ((cont_i 2).sub ((cont_i 3).mul (cont_i 1))))
      fun t ht => (hfacts t ht).2.2.2.2.2.1
    have cp0 := ge_of_right h (hci _ (cont_i 3)) fun t ht => (hfacts t ht).2.2.2.2.2.2.1
    have cp1 := le_of_right h (hci _ (cont_i 3)) fun t ht => (hfacts t ht).2.2.2.2.2.2.2.le
    have cS : w sI 2 + w sI 1 ≤ 1 := le_of_right (f := fun t => w t 2 + w t 1) h
      (hci _ ((cont_i 2).add (cont_i 1)))
      fun t ht => (show w t 2 + w t 1 ≤ 1 by linarith [(hfacts t ht).1.e0B_lt])
    have hApos : 0 < w sI 0 := hcr.e1A_pos.trans_le cA
    have hBpos : 0 < w sI 1 := hcr.e1B_pos.trans_le cB
    have hpI : 0 < w sI 3 := hcr.p_pos.trans (hγq.trans_le cp0)
    have hA1 : w sI 0 < 1 := by
      rcases cA1.lt_or_eq with h' | h'
      · exact h'
      · exfalso; simp only [field_zero, F1A, h'] at cFA; norm_num at cFA
    have hB1 : w sI 1 < 1 := by
      rcases cB1.lt_or_eq with h' | h'
      · exact h'
      · exfalso; simp only [field_one, F1B, h'] at cFB; norm_num at cFB
    have hC : 0 < w sI 2 := by
      rcases cC0.lt_or_eq with h' | h'
      · exact h'
      · exfalso
        have hsgn := (lem_constraints1p_signs (r := r) (e1A := w sI 0) (e1B := w sI 1)
          (e0B := w sI 2) (p := w sI 3)).2.2.1 h'.symm hBpos.ne'
        have hd := hw.coord 2 hwT.le
        have := rderiv_nonneg hd (by
          filter_upwards [Ioo_mem_nhdsGT h] with t ht
          rw [← h']; exact (hfacts t ht).1.e0B_pos.le)
        simp only [field_two] at this
        linarith
    have hS : w sI 2 < 1 - w sI 1 := by
      rcases cS.lt_or_eq with h' | h'
      · linarith
      · exfalso
        have hsgn := (lem_constraints1p_signs (r := r) (e1A := w sI 0) (e1B := w sI 1)
          (e0B := w sI 2) (p := w sI 3)).2.2.2 h' hB1.ne
        have hd : HasDerivWithinAt (fun t => w t 2 + w t 1)
            (field r (w sI) 2 + field r (w sI) 1) (Ici sI) sI :=
          (hw.coord 2 hwT.le).add (hw.coord 1 hwT.le)
        have := rderiv_nonpos hd (by
          filter_upwards [Ioo_mem_nhdsGT h] with t ht
          rw [h']; linarith [(hfacts t ht).1.e0B_lt])
        simp only [field_one, field_two] at this
        linarith
    have hadm : Admissible (w sI) :=
      ⟨hApos, hA1, hBpos, hB1, hC, hS, hpI.le, cp1.trans_lt hph⟩
    have hpd : field r (w sI) 3 < 0 := by
      rw [field_three_eq]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    refine ⟨w, hsI0, hw.mono hwT.le, hwγ, fun u hu => ?_, fun u hu => ?_⟩
    · rcases hu.lt_or_eq with h' | h'
      · exact (hext (min u 0) (lt_min h' h) (min_le_right _ _)).adm u (min_le_left _ _)
      · rw [← h']; exact hadm
    · rcases hu.lt_or_eq with h' | h'
      · exact (hext (min u 0) (lt_min h' h) (min_le_right _ _)).pdot u (min_le_left _ _)
      · rw [← h']; exact hpd
  obtain ⟨w, hw⟩ := hmem
  have hp := (hw.adm sI le_rfl)
  have hpos : 0 < w sI 3 := by
    have := hw.p_anti.antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 hw.le) hw.le
    rw [hw.eq 0 le_rfl] at this
    linarith [(hB.isCrit hr).p_pos]
  obtain ⟨s', hs', y', hy'⟩ := hw.extend hpos
  have := hsI_le s' ⟨y', hy'⟩
  linarith

/-! ### H0 -/

/-- The equilibrium path above `p^B_*`: a continuation of the upper branch and a time `σ` with
`p(σ) = p̂`. -/
theorem exists_branch_timeU {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r (-1) xs γ) {ph : ℝ} (hph : xs 3 < ph) (hph1 : ph < 1) :
    ∃ s₀ y σ, IsBranchExtU r γ y s₀ ∧ s₀ ≤ σ ∧ y σ 3 = ph ∧ ph ≤ y s₀ 3 := by
  obtain ⟨s₀, y, hy, hys⟩ := exists_extU_reaching hr hB hph1
  have hlim := (tendsto_pi_nhds.1 (hy.tendsto hB)) 3
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hph))
  set T' := max T s₀
  have hIVT := intermediate_value_Icc' (le_max_right T s₀ : s₀ ≤ T')
    ((hy.sol.coord_cont 3).mono Icc_subset_Ici_self)
  obtain ⟨σ, hσ, hσp⟩ := hIVT ⟨(hT T' (le_max_left _ _)).le, hys⟩
  exact ⟨s₀, y, σ, hy, hσ.1, hσp, hys⟩

/-- Every solution of Problem `prob:ODE1pe` with `p̂ > p^B_*` is the upper branch. -/
theorem eqOn_branchU {r : ℝ} (hr : 0 < r) {xs : Fin 4 → ℝ} {γ : ℝ → Fin 4 → ℝ}
    (hB : IsAsymStableBranch r (-1) xs γ) {ph : ℝ} (hph : xs 3 < ph) {s₀ σ : ℝ}
    {y : ℝ → Fin 4 → ℝ} (hy : IsBranchExtU r γ y s₀) (hσ : s₀ ≤ σ) (hyσ : y σ 3 = ph)
    (hys : ph ≤ y s₀ 3) {x : ℝ → Fin 4 → ℝ} (hx : IsProblemSol r ph x) :
    EqOn x (fun t => y (t + σ)) (Ici 0) := by
  have hcrit := (hB.isCrit hr)
  obtain ⟨hlim, -, hdec⟩ := lem_convSS1p hr hcrit hx
  have hxs : ![xs 0, xs 1, xs 2, xs 3] = xs := by
    funext i; fin_cases i <;> rfl
  rw [hxs] at hlim
  have hanti := hdec hph
  have hpq : ∀ t, 0 ≤ t → -1 * (x t 3 - xs 3) < 0 := by
    intro t ht
    have h1 := hanti (mem_Ici.2 ht) (mem_Ici.2 (by linarith : (0:ℝ) ≤ t + 1)) (by linarith)
    have h2 := AntitoneOn.ge_of_tendsto' hanti.antitoneOn ((tendsto_pi_nhds.1 hlim) 3)
      (by linarith : (0:ℝ) ≤ t + 1)
    simp only at h1 h2
    linarith
  obtain ⟨t₁, ht₁, s, hs, heq⟩ := hB.local_unique x hx.sol hlim hpq
  rw [← hy.eq s hs] at heq
  set c := s - t₁
  have hyc : IsSolFrom r (fun t => y (t + c)) (s₀ - c) := hy.sol.shift c
  have hct : y (t₁ + c) = y s := by simp only [c, add_sub_cancel]
  rcases le_or_gt (s₀ - c) 0 with h | h
  · have hE := hx.sol.eqOn (hyc.mono h) ht₁ (by rw [heq, hct])
    have h0 : y c 3 = ph := by
      have := congrFun (hE (mem_Ici.2 le_rfl)) 3
      simp only [zero_add] at this
      rw [← this, hx.init]
    have hcσ : c = σ := hy.p_anti.injOn (mem_Ici.2 (by linarith)) (mem_Ici.2 hσ)
      (by simp only [h0, hyσ])
    rw [← hcσ]; exact hE
  · exfalso
    have hE' := (hx.sol.mono h.le).eqOn hyc (by linarith [hy.le] : s₀ - c ≤ t₁)
      (by rw [heq, hct])
    have h1 := congrFun (hE' (mem_Ici.2 le_rfl)) 3
    simp only [sub_add_cancel] at h1
    have h2 := hanti (mem_Ici.2 le_rfl) (mem_Ici.2 h.le) h
    simp only [hx.init] at h2
    linarith

/-- **H0**: **the asymmetric equilibrium above the critical belief.**
For every initial belief `p̂ ∈ (p^B_*, 1)`, Problem S1 `prob:ODE1pe` has a solution, and it is
unique on `[0, ∞)`. Along it the belief decreases and `e^{1,A}`, `e^{1,B}` decrease over time (so
`E^{1,A}_A`, `E^{1,B}_A` are increasing in `p`, as on the lower branch).

Hypothesis: `AsymStableBranch r (−1)`, the *upper* half of the same local stable manifold as in
Proposition 4 `prop:uniqeq1p` (`IsAsymStableBranch` with `σ = −1`). The global part is proved as
for Proposition 4, with Lemma H0.3 (`lem_H0_3`) replacing Lemma SE.5 `lem:e0Bdec` and Lemma SE.3
`lem:EAB` (ii) replacing its part (i); no α-limit-set argument is needed: the uniform bound `D ≤ −m`
(`IsBranchExtU.D_le`) makes `p` increase at a uniform rate backwards in time while `p ≤ p̂ < 1`. -/
theorem H0_upper {r : ℝ} (hr : 0 < r) (hSB : AsymStableBranch r (-1)) {a b c q : ℝ}
    (hcrit : IsCrit r a b c q) {ph : ℝ} (hph : q < ph) (hph1 : ph < 1) :
    (∃ x, IsProblemSol r ph x) ∧
      (∀ x x', IsProblemSol r ph x → IsProblemSol r ph x' → EqOn x x' (Ici 0)) ∧
      ∀ x, IsProblemSol r ph x → ∀ t, 0 ≤ t →
        field r (x t) 0 < 0 ∧ field r (x t) 1 < 0 ∧ field r (x t) 3 < 0 := by
  obtain ⟨xs, γ, hB⟩ := hSB
  have hq : xs 3 = q := (IsCrit.unique hr (hB.isCrit hr) hcrit).2.2.2
  rw [← hq] at hph
  obtain ⟨s₀, y, σ, hy, hσ, hyσ, hys⟩ := exists_branch_timeU hr hB hph hph1
  refine ⟨⟨_, hyσ ▸ hy.problemSol hσ⟩, fun x x' hx hx' => ?_, fun x hx t ht => ?_⟩
  · have e1 := eqOn_branchU hr hB hph hy hσ hyσ hys hx
    have e2 := eqOn_branchU hr hB hph hy hσ hyσ hys hx'
    exact fun t ht => (e1 ht).trans (e2 ht).symm
  · have hE := eqOn_branchU hr hB hph hy hσ hyσ hys hx
    rw [hE (mem_Ici.2 ht)]
    exact ⟨(hy.e1_neg hr hB (t + σ) (by linarith)).1, (hy.e1_neg hr hB (t + σ) (by linarith)).2,
      hy.pdot (t + σ) (by linarith)⟩

end

end RevealingRR.Asymmetric
