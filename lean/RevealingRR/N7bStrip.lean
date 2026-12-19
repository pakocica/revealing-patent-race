import RevealingRR.N7bJunction

/-!
# N7(b), analytic part II: the barrier-strip certificate excludes randomizing paths

A certificate establishes, for a
ρ-box above `ρ_I`: `D < 0` on `[p*_{BA}, p*_S]`; every zero `p̄` of `D` on the lower part is
enclosed; the backward mixing solution `V⁰_M` from `p̄` exists down to `p_e > 0` with slack
`s > 0` and N4; and on a strip below `p_e` the time derivative `ds/dt`
of the slack along the planar mixing system satisfies
* (ii) `ds/dt > 0` on the level set `{s = σ}`, `p ∈ [p_lo, p_e]`, with `s(p_e) < σ`;
* (iii) `ds/dt > κ` on `{0 ≤ s ≤ σ}`, `p ∈ [p_lo, p_c2]`, with `κ = σ²/(2 (p_c2 − p_lo))`.
`StripCert` is that statement; `ds/dt` is `sdotS`, the certificate's `sd_tight` (written in the
slack `S`), built from the branch `a = E^{1,A}_A`, `b = E^{1,B}_A`, `c = E^{0,B}_A`, their slopes
and `a″` (`slope2A`).

`no_rand_of_strip` proves that under `StripCert` no equilibrium path randomizes and stops
revealing. Along such a path (junction `p_T = p̄` by `junction`), let `t₁` be the start of the last
mixing phase (`v¹ = V^{1,A}_A(p)` on `[t₁, T]`). On `[t₁, T)` the path solves the planar mixing
system, `ṡ = sdotS(p, s)` (`slack_deriv`), and `s ≥ 0` (Lemma 1 `lem:instantORnever`,
`MarkovBeliefPath.drift_nonneg`). Where `p ≥ p_e` it is `V⁰_M` (backward Grönwall, `follow_V0M`); so `s < σ` when `p = p_e`, and
(ii) keeps `s ≤ σ` on the strip. If the mixing phase starts inside the strip or on `V⁰_M`
(`t₁ > 0`), the hazard restarts from `0` there, which needs `G_M ≤ 0` at that point (`restart`,
the no-restart step). Otherwise the path crosses `[p_lo, p_c2]` while mixing, and (iii) makes
`s² − 2κp` non-decreasing, so `s = σ` at `p = p_c2`, and then (ii) pushes `s` above `σ`.

**`G_M > 0`.** The restart step needs `G_M > 0` along `V⁰_M` on `[p_e, p̄]` and on the strip region
`{p ∈ [p_lo, p_e], 0 ≤ s ≤ σ}` (`StripData.GM_curve`, `GM_strip`; the no-restart step "g cannot
restart from 0"). The certificate checks both.
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-! ## The asymmetric branch: slopes and `a″` -/

/-- Slope of `E^{1,B}_A` along the asymmetric branch, `F^{1,B}/F^p`. -/
def slopeB (ρ q : ℝ) : ℝ :=
  Asymmetric.F1B ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q / Asymmetric.Fp ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q

/-- Slope of `E^{0,B}_A` along the asymmetric branch, `F^{0,B}/F^p`. -/
def slope0B (ρ q : ℝ) : ℝ :=
  Asymmetric.F0B ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q / Asymmetric.Fp ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q

/-- `F^{1,A}` and `F^p` along the branch. -/
def F1Aq (ρ q : ℝ) : ℝ := Asymmetric.F1A ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q
def Fpq (ρ q : ℝ) : ℝ := Asymmetric.Fp ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q

/-- Their derivatives along the branch (`F^{1,A} = a²/2 − (ρ + p b)(1 − a)`,
`F^p = (1 − p)(c − p b)`). -/
def dF1Aq (ρ q : ℝ) : ℝ :=
  E1A ρ q * slopeA ρ q + (ρ + q * E1B ρ q) * slopeA ρ q -
    (E1B ρ q + q * slopeB ρ q) * (1 - E1A ρ q)
def dFpq (ρ q : ℝ) : ℝ :=
  -(E0B ρ q - q * E1B ρ q) + (1 - q) * (slope0B ρ q - (E1B ρ q + q * slopeB ρ q))

/-- `a″ = (F^{1,A}/F^p)′` along the branch (the certificate's `add`, dual numbers on `F_a/F_p`). -/
def slope2A (ρ q : ℝ) : ℝ := (dF1Aq ρ q * Fpq ρ q - F1Aq ρ q * dFpq ρ q) / Fpq ρ q ^ 2

/-- A belief at which the asymmetric branch is regular: `p ∈ [0, 1)`, `p ≠ p*_{BA}` (the lower
branch of Proposition 4 `prop:uniqeq1p` below `p*_{BA}`, the upper branch of H0 above). -/
def RegPt (ρ q : ℝ) : Prop := 0 ≤ q ∧ q < 1 ∧ q ≠ pStarA ρ

theorem RegPt.of_lower {ρ q : ℝ} (hρ : 0 < ρ) (hq : q ∈ Ico 0 (pStarA ρ)) : RegPt ρ q :=
  ⟨hq.1, hq.2.trans (pStarA_lt_one hρ), hq.2.ne⟩

section Branch

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

theorem xA_three {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : xA ρ q 3 = q := by
  by_cases h : q = pStarA ρ
  · simp [xA, h, pStarA]
  · simp only [xA, h, ↓reduceIte]
    exact (solA_spec hSM hρ h0 h1 h).init

theorem field_xA {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Asymmetric.field ρ (xA ρ q) = ![F1Aq ρ q, Asymmetric.F1B ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q,
      Asymmetric.F0B ρ (E1A ρ q) (E1B ρ q) (E0B ρ q) q, Fpq ρ q] := by
  have h3 := xA_three hSM hρ h0 h1
  funext i
  fin_cases i <;> simp [Asymmetric.field, F1Aq, Fpq, E1A, E1B, E0B, h3]

/-- **Regularity of the asymmetric branch at a regular belief**: every coordinate of `xA` has the
right derivative `F_i/F^p` (`E = e ∘ τ` along the path through `q`, as `hRegA_of_SM`), and
`F^p ≠ 0`. Below `p*_{BA}`: the lower path from `0` (Proposition 4 `prop:uniqeq1p`, `ṗ > 0`); above:
the H0 upper path from `(q + 1)/2` (`ṗ < 0`, `H0_upper_of_SM`), read in the variable `−p`. -/
theorem branch_reg {q : ℝ} (hq : RegPt ρ q) :
    (∀ i, HasDerivWithinAt (fun q => xA ρ q i)
      (Asymmetric.field ρ (xA ρ q) i / Asymmetric.field ρ (xA ρ q) 3) (Ici 0) q) ∧
      Asymmetric.field ρ (xA ρ q) 3 ≠ 0 := by
  rcases lt_or_gt_of_ne hq.2.2 with hlo | hup
  · obtain ⟨hx, hP, -⟩ := lower_incPath hSM hρ
    set x := solA ρ 0
    have hpd := lower_pdot_pos hSM hρ le_rfl (pStarA_pos hρ) hx
    have hE : ∀ t, 0 ≤ t → xA ρ (x t 3) = x t := fun t ht =>
      xA_path hSM hρ hx ht (hP.lt_lim ht).ne
    obtain ⟨h0, h1⟩ := hP.tau_spec ⟨hq.1, hlo⟩
    have hd : ∀ i : Fin 4, HasDerivWithinAt (fun q => xA ρ q i)
        (Asymmetric.field ρ (x (Symmetric.IncPath.tau (fun t => x t 3) q)) i /
          Asymmetric.field ρ (x (Symmetric.IncPath.tau (fun t => x t 3) q)) 3) (Ici 0) q :=
      fun i => hP.hasDerivWithinAt_comp_tau (f := fun s => x s i) (F := fun q => xA ρ q i)
        (df := fun t => Asymmetric.field ρ (x t) i) (dp := fun t => Asymmetric.field ρ (x t) 3)
        (fun t ht => coord_deriv hx.sol i ht) (fun t ht => coord_deriv hx.sol 3 ht)
        (fun t ht => (hpd t ht).ne') (fun t ht => by simp only [hE t ht]) ⟨hq.1, hlo⟩
    generalize Symmetric.IncPath.tau (fun t => x t 3) q = t at hd h0 h1
    have hxq : xA ρ q = x t := by rw [← h1]; exact hE t h0
    rw [hxq]
    exact ⟨hd, (hpd t h0).ne'⟩
  · set ph := (q + 1) / 2 with hph
    have hqph : q < ph := by rw [hph]; linarith [hq.2.1]
    have hph1 : ph < 1 := by rw [hph]; linarith [hq.2.1]
    have hAph : pStarA ρ < ph := hup.trans hqph
    have hy := solA_spec hSM hρ (by linarith [pStarA_pos hρ]) hph1 hAph.ne'
    set y := solA ρ ph
    obtain ⟨hlimy, -, hdec⟩ := Asymmetric.lem_convSS1p hρ (critA_spec hρ) hy
    have hpdot : ∀ t, 0 ≤ t → Asymmetric.field ρ (y t) 3 < 0 := fun t ht =>
      ((Asymmetric.H0_upper_of_SM hSM hρ (critA_spec hρ) hAph hph1).2.2 y hy t ht).2.2
    have hPy : Symmetric.IncPath (fun t => -(y t 3)) (-ph) (-pStarA ρ) := by
      refine ⟨(hy.sol.coord_cont 3).neg, fun a ha b hb hab => neg_lt_neg (hdec hAph ha hb hab),
        ?_, ?_⟩
      · rw [hy.init]
      · simpa [pStarA] using ((tendsto_pi_nhds.1 hlimy) 3).neg
    have hE : ∀ t, 0 ≤ t → xA ρ (y t 3) = y t := fun t ht => by
      have h : -(y t 3) < -pStarA ρ := hPy.lt_lim ht
      exact xA_path hSM hρ hy ht (by linarith : pStarA ρ < y t 3).ne'
    have hmem : -q ∈ Ico (-ph) (-pStarA ρ) := ⟨by linarith, by linarith⟩
    obtain ⟨h0, h1⟩ := hPy.tau_spec hmem
    have hd : ∀ i : Fin 4, HasDerivWithinAt (fun z => xA ρ (-z) i)
        (Asymmetric.field ρ (y (Symmetric.IncPath.tau (fun t => -(y t 3)) (-q))) i /
          -Asymmetric.field ρ (y (Symmetric.IncPath.tau (fun t => -(y t 3)) (-q))) 3)
        (Ici (-ph)) (-q) := fun i =>
      hPy.hasDerivWithinAt_comp_tau (f := fun s => y s i) (F := fun z => xA ρ (-z) i)
        (df := fun t => Asymmetric.field ρ (y t) i) (dp := fun t => -Asymmetric.field ρ (y t) 3)
        (fun t ht => coord_deriv hy.sol i ht) (fun t ht => (coord_deriv hy.sol 3 ht).neg)
        (fun t ht => (neg_pos.2 (hpdot t ht)).ne') (fun t ht => by simp only [neg_neg, hE t ht])
        hmem
    generalize Symmetric.IncPath.tau (fun t => -(y t 3)) (-q) = t at hd h0 h1
    have h1' : -(y t 3) = -q := h1
    have hxq : xA ρ q = y t := by rw [← hE t h0]; congr 1; linarith
    rw [hxq]
    refine ⟨fun i => ?_, (hpdot t h0).ne⟩
    have hc := ((hd i).hasDerivAt (Ici_mem_nhds (by linarith))).comp q (hasDerivAt_neg q)
    have hfun : ((fun z => xA ρ (-z) i) ∘ fun x => -x) = fun q => xA ρ q i := by
      funext x; simp
    rw [hfun] at hc
    refine hc.hasDerivWithinAt.congr_deriv ?_
    rw [div_neg]
    ring

theorem Fpq_ne {q : ℝ} (hq : RegPt ρ q) : Fpq ρ q ≠ 0 := by
  have h := (branch_reg hSM hρ hq).2
  rw [field_xA hSM hρ hq.1 hq.2.1] at h
  simpa using h

theorem hasDeriv_E1A {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (E1A ρ) (slopeA ρ q) (Ici 0) q := by
  have h := (branch_reg hSM hρ hq).1 0
  rw [field_xA hSM hρ hq.1 hq.2.1] at h
  exact h.congr_deriv (by simp [slopeA, F1Aq, Fpq])

theorem hasDeriv_E1B {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (E1B ρ) (slopeB ρ q) (Ici 0) q := by
  have h := (branch_reg hSM hρ hq).1 1
  rw [field_xA hSM hρ hq.1 hq.2.1] at h
  exact h.congr_deriv (by simp [slopeB, Fpq])

theorem hasDeriv_E0B {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (E0B ρ) (slope0B ρ q) (Ici 0) q := by
  have h := (branch_reg hSM hρ hq).1 2
  rw [field_xA hSM hρ hq.1 hq.2.1] at h
  exact h.congr_deriv (by simp [slope0B, Fpq])

/-- **`a″`**: at a regular belief, `slopeA = F^{1,A}/F^p` has the right derivative `slope2A`. -/
theorem hasDeriv_slopeA {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (slopeA ρ) (slope2A ρ q) (Ici 0) q := by
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  have hc := hasDeriv_E0B hSM hρ hq
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have hF1 : HasDerivWithinAt (F1Aq ρ) (dF1Aq ρ q) (Ici 0) q := by
    have := ((ha.pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hid.mul hb).const_add ρ).mul (ha.const_sub 1))
    unfold F1Aq Asymmetric.F1A
    refine this.congr_deriv ?_
    simp only [dF1Aq, Pi.mul_apply]
    push_cast
    ring
  have hFp : HasDerivWithinAt (Fpq ρ) (dFpq ρ q) (Ici 0) q := by
    have := (hid.const_sub 1).mul (hc.sub (hid.mul hb))
    unfold Fpq Asymmetric.Fp
    refine this.congr_deriv ?_
    simp only [dFpq, Pi.mul_apply, Pi.sub_apply]
    ring
  exact hF1.div hFp (Fpq_ne hSM hρ hq)

end Branch

/-! ## The slack in the certificate's low-dependency form, and its time derivative -/

/-- `Z = (1 − p) a′ − (b − a)`, the N4 quantity (`Z > 0 ⇔ V̄ < V^{1,B}_A`). -/
def Zq (ρ q : ℝ) : ℝ := (1 - q) * slopeA ρ q - (E1B ρ q - E1A ρ q)

/-- `∂s/∂v⁰ = (b − a)/Z`. -/
def dsdv (ρ q : ℝ) : ℝ := (E1B ρ q - E1A ρ q) / Zq ρ q

/-- Numerator of `e⁰_crit = (a²/2 − ρ(1 − a) − p a (1 − b))/(b − a)` (the effort on `{s = 0}`,
`NumericalReductions.e0crit`). -/
def e0cN (ρ q : ℝ) : ℝ := E1A ρ q ^ 2 / 2 - ρ * (1 - E1A ρ q) - q * E1A ρ q * (1 - E1B ρ q)
def e0c (ρ q : ℝ) : ℝ := e0cN ρ q / (E1B ρ q - E1A ρ q)

/-- `v⁰_s = (1 − a) − e⁰_crit`, the value `v⁰` on `{s = 0}`; `s = dsdv · (v⁰ − v⁰_s)`. -/
def v0s (ρ q : ℝ) : ℝ := (1 - E1A ρ q) - e0c ρ q

/-- Derivatives along the branch (`'` = `d/dp`). -/
def ZqD (ρ q : ℝ) : ℝ := -slopeA ρ q + (1 - q) * slope2A ρ q - (slopeB ρ q - slopeA ρ q)
def dsdvD (ρ q : ℝ) : ℝ :=
  ((slopeB ρ q - slopeA ρ q) * Zq ρ q - (E1B ρ q - E1A ρ q) * ZqD ρ q) / Zq ρ q ^ 2
def e0cND (ρ q : ℝ) : ℝ :=
  E1A ρ q * slopeA ρ q + ρ * slopeA ρ q -
    (E1A ρ q * (1 - E1B ρ q) + q * slopeA ρ q * (1 - E1B ρ q) - q * E1A ρ q * slopeB ρ q)
def e0cD (ρ q : ℝ) : ℝ :=
  (e0cND ρ q * (E1B ρ q - E1A ρ q) - e0cN ρ q * (slopeB ρ q - slopeA ρ q)) /
    (E1B ρ q - E1A ρ q) ^ 2
def v0sD (ρ q : ℝ) : ℝ := -slopeA ρ q - e0cD ρ q

/-- `v̇⁰` of the planar mixing system at slack `S` (`sd_tight`: `e⁰ = e⁰_crit − S/dsdv`,
`g = e⁰ − p a − S`, `v⁰ = v⁰_s + S/dsdv`). -/
def v0dotS (ρ q S : ℝ) : ℝ :=
  -((e0c ρ q - S / dsdv ρ q) ^ 2 / 2 +
      (e0c ρ q - S / dsdv ρ q - q * E1A ρ q - S) * (1 - E1B ρ q - E0B ρ q) -
      (ρ + (e0c ρ q - S / dsdv ρ q - q * E1A ρ q - S) + q * E1A ρ q) * (v0s ρ q + S / dsdv ρ q))

/-- **`ds/dt` of the planar mixing system as a function of the slack `S`** (`mixing.sd_tight`):
`ds/dt = dsdv · v̇⁰ + (1 − p) S ((dsdv′/dsdv) S − dsdv · v⁰_s′)`. -/
def sdotS (ρ q S : ℝ) : ℝ :=
  dsdv ρ q * v0dotS ρ q S + (1 - q) * S * (dsdvD ρ q / dsdv ρ q * S - dsdv ρ q * v0sD ρ q)

theorem Zq_pos_iff {ρ q : ℝ} : 0 < Zq ρ q ↔ VBar ρ q < V1B ρ q := by
  simp only [Zq, VBar, V1A, V1B]; constructor <;> intro h <;> linarith

/-- `s = dsdv · (v⁰ − v⁰_s)` (the certificate's form of the slack). -/
theorem slackM_eq {ρ q v : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    slackM ρ q v = dsdv ρ q * (v - v0s ρ q) := by
  have hden : VBar ρ q - V1B ρ q ≠ 0 := by
    have : VBar ρ q - V1B ρ q = -Zq ρ q := by simp only [VBar, V1A, V1B, Zq]; ring
    rw [this]; exact neg_ne_zero.2 hZ
  simp only [slackM, GM, thetaMix, e0M, dsdv, v0s, e0c, e0cN]
  simp only [VBar, V1A, V1B, Zq] at hden hZ ⊢
  field_simp
  ring

/-- At `S = s(p, v)`, `v0dotS` is the HJB right side of the mixing phase. -/
theorem v0dotS_eq {ρ q v : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    v0dotS ρ q (slackM ρ q v) = -(e0M ρ q v ^ 2 / 2 + GM ρ q v * V0B ρ q -
      (ρ + GM ρ q v + q * E1A ρ q) * v) := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  have hu : slackM ρ q v / dsdv ρ q = v - v0s ρ q := by
    rw [slackM_eq hZ hba]; field_simp
  have he : e0c ρ q - slackM ρ q v / dsdv ρ q = e0M ρ q v := by
    rw [hu]; simp only [v0s, e0M, V1A]; ring
  have hg : e0c ρ q - slackM ρ q v / dsdv ρ q - q * E1A ρ q - slackM ρ q v = GM ρ q v := by
    rw [he]; simp only [slackM]; ring
  unfold v0dotS
  rw [hg, he, hu]
  simp only [V0B]
  ring

section Deriv

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

theorem hasDeriv_Zq {q : ℝ} (hq : RegPt ρ q) :
    HasDerivWithinAt (Zq ρ) (ZqD ρ q) (Ici 0) q := by
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  have hs := hasDeriv_slopeA hSM hρ hq
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have := ((hid.const_sub 1).mul hs).sub (hb.sub ha)
  unfold Zq
  refine this.congr_deriv ?_
  simp only [ZqD]
  ring

theorem hasDeriv_dsdv {q : ℝ} (hq : RegPt ρ q) (hZ : Zq ρ q ≠ 0) :
    HasDerivWithinAt (dsdv ρ) (dsdvD ρ q) (Ici 0) q := by
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  exact (hb.sub ha).div (hasDeriv_Zq hSM hρ hq) hZ

theorem hasDeriv_v0s {q : ℝ} (hq : RegPt ρ q) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    HasDerivWithinAt (v0s ρ) (v0sD ρ q) (Ici 0) q := by
  have ha := hasDeriv_E1A hSM hρ hq
  have hb := hasDeriv_E1B hSM hρ hq
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have hN : HasDerivWithinAt (e0cN ρ) (e0cND ρ q) (Ici 0) q := by
    have := (((ha.pow 2).div_const 2).sub (ha.const_sub 1 |>.const_mul ρ)).sub
      ((hid.mul ha).mul (hb.const_sub 1))
    unfold e0cN
    refine this.congr_deriv ?_
    simp only [e0cND, Pi.mul_apply]
    push_cast
    ring
  have hc := hN.div (hb.sub ha) hba
  have := ha.const_sub 1 |>.sub hc
  unfold v0s e0c
  refine this.congr_deriv ?_
  simp only [v0sD, e0cD, Pi.sub_apply]

/-- **The time derivative of the slack along the mixing phase is `sdotS`.** At a date `t` of a
path with `v¹ = V^{1,A}_A(p)`, `ṗ = (1 − p) s`, `v̇⁰` = the HJB right side with `g = G_M`, belief
`p_t` on the lower branch with N4 (`Z > 0`), and `s = dsdv (v⁰ − v⁰_s)` near `t`, the slack
`s_u = slackM(p_u, v⁰_u)` has right derivative `sdotS(p_t, s_t)`. -/
theorem slack_deriv {p v0 : ℝ → ℝ} {t : ℝ} (hq : RegPt ρ (p t))
    (hZ : 0 < Zq ρ (p t))
    (hev : ∀ᶠ u in 𝓝[Ici t] t, slackM ρ (p u) (v0 u) = dsdv ρ (p u) * (v0 u - v0s ρ (p u)))
    (hpd : HasDerivWithinAt p ((1 - p t) * slackM ρ (p t) (v0 t)) (Ici t) t)
    (hvd : HasDerivWithinAt v0 (-(e0M ρ (p t) (v0 t) ^ 2 / 2 + GM ρ (p t) (v0 t) * V0B ρ (p t) -
      (ρ + GM ρ (p t) (v0 t) + p t * E1A ρ (p t)) * v0 t)) (Ici t) t)
    (hpnn : ∀ u ∈ Ici t, p u ∈ Ici 0) :
    HasDerivWithinAt (fun u => slackM ρ (p u) (v0 u))
      (sdotS ρ (p t) (slackM ρ (p t) (v0 t))) (Ici t) t := by
  have hba : E1B ρ (p t) - E1A ρ (p t) ≠ 0 :=
    (sub_pos.2 (xA_bounds hSM hρ hq.1 hq.2.1).1).ne'
  have hd : dsdv ρ (p t) ≠ 0 := div_ne_zero hba hZ.ne'
  have h1 := (hasDeriv_dsdv hSM hρ hq hZ.ne').comp t hpd hpnn
  have h2 := (hasDeriv_v0s hSM hρ hq hba).comp t hpd hpnn
  have h := h1.mul (hvd.sub h2)
  have h' := h.congr_of_eventuallyEq hev (slackM_eq hZ.ne' hba)
  refine h'.congr_deriv ?_
  rw [sdotS, v0dotS_eq hZ.ne' hba]
  set S := slackM ρ (p t) (v0 t)
  have hS : S = dsdv ρ (p t) * (v0 t - v0s ρ (p t)) := slackM_eq hZ.ne' hba
  simp only [Pi.sub_apply, Function.comp_apply]
  rw [hS]
  field_simp
  ring

end Deriv

/-! ## Along an equilibrium path -/

/-- The right derivative of `Δ = v¹ − V^{1,A}_A(p)` is `Q − g κ` (as in `IsEqPath.follows_mix`). -/
def Qd (ρ q v0 v1 : ℝ) : ℝ := -((1 - v1) ^ 2 / 2 - (ρ + q * (1 - v1)) * v1) +
  slopeA ρ q * ((1 - q) * ((v1 - v0) - q * (1 - v1)))

def κd (ρ q v1 : ℝ) : ℝ := V1B ρ q - v1 + (1 - q) * slopeA ρ q

/-- Continuity of the branch on a set `X` and N4 there (the inputs of `MixSol`'s continuity
lemmas, on a set other than `[0, p̄]`). -/
structure BranchCont (ρ : ℝ) (X : Set ℝ) : Prop where
  cA : ContinuousOn (E1A ρ) X
  cB : ContinuousOn (E1B ρ) X
  c0B : ContinuousOn (E0B ρ) X
  cS : ContinuousOn (slopeA ρ) X
  N4 : ∀ q ∈ X, VBar ρ q < V1B ρ q

namespace BranchCont

variable {ρ : ℝ} {X : Set ℝ} (hM : BranchCont ρ X)
include hM

theorem mono {Y : Set ℝ} (h : Y ⊆ X) : BranchCont ρ Y :=
  ⟨hM.cA.mono h, hM.cB.mono h, hM.c0B.mono h, hM.cS.mono h, fun q hq => hM.N4 q (h hq)⟩

variable {s : Set ℝ} {x y z : ℝ → ℝ} (hx : ContinuousOn x s) (hmaps : ∀ t ∈ s, x t ∈ X)
include hx hmaps

theorem cVA : ContinuousOn (fun t => V1A ρ (x t)) s := continuousOn_const.sub (hM.cA.comp hx hmaps)

theorem cVBar : ContinuousOn (fun t => VBar ρ (x t)) s :=
  (hM.cVA hx hmaps).sub ((continuousOn_const.sub hx).mul (hM.cS.comp hx hmaps))

theorem cV1B : ContinuousOn (fun t => V1B ρ (x t)) s := continuousOn_const.sub (hM.cB.comp hx hmaps)

theorem cV0B : ContinuousOn (fun t => V0B ρ (x t)) s :=
  (continuousOn_const.sub (hM.cB.comp hx hmaps)).sub (hM.c0B.comp hx hmaps)

theorem cden : ContinuousOn (fun t => VBar ρ (x t) - V1B ρ (x t)) s :=
  (hM.cVBar hx hmaps).sub (hM.cV1B hx hmaps)

omit hx in
theorem den_ne {t : ℝ} (ht : t ∈ s) : VBar ρ (x t) - V1B ρ (x t) ≠ 0 :=
  (sub_neg.2 (hM.N4 _ (hmaps t ht))).ne

theorem cg1 : ContinuousOn (fun t => gmSlope ρ (x t)) s :=
  ((hM.cVA hx hmaps).sub (hM.cVBar hx hmaps)).div (hM.cden hx hmaps) fun _ ht =>
    hM.den_ne hmaps ht

theorem cGM (hy : ContinuousOn y s) : ContinuousOn (fun t => GM ρ (x t) (y t)) s := by
  have cA := hM.cA.comp hx hmaps
  have cVA := hM.cVA hx hmaps
  have cVBar := hM.cVBar hx hmaps
  have h : ContinuousOn (fun t => 1 / 2 * E1A ρ (x t) ^ 2 -
      (ρ + (V1A ρ (x t) - y t)) * V1A ρ (x t) +
      ((V1A ρ (x t) - y t) - x t * E1A ρ (x t)) * VBar ρ (x t)) s :=
    ((continuousOn_const.mul (cA.pow 2)).sub ((continuousOn_const.add (cVA.sub hy)).mul cVA)).add
      (((cVA.sub hy).sub (hx.mul cA)).mul cVBar)
  exact h.div (hM.cden hx hmaps) fun _ ht => hM.den_ne hmaps ht

theorem cslack (hy : ContinuousOn y s) : ContinuousOn (fun t => slackM ρ (x t) (y t)) s :=
  (((hM.cVA hx hmaps).sub hy).sub (hx.mul (hM.cA.comp hx hmaps))).sub (hM.cGM hx hmaps hy)

theorem cK (hy : ContinuousOn y s) (hz : ContinuousOn z s)
    (hS : ∀ t ∈ s, slackM ρ (x t) (z t) ≠ 0) :
    ContinuousOn (fun t => Kmix ρ (x t) (y t) (z t)) s := by
  have cA := hM.cA.comp hx hmaps
  have cVA := hM.cVA hx hmaps
  have cV0B := hM.cV0B hx hmaps
  have cg1 := hM.cg1 hx hmaps
  have cGz := hM.cGM hx hmaps hz
  have h1 : ContinuousOn (fun t => -((y t + z t - 2 * V1A ρ (x t)) / 2 +
      gmSlope ρ (x t) * V0B ρ (x t) -
      (ρ + (GM ρ (x t) (z t) - gmSlope ρ (x t) * z t) + x t * E1A ρ (x t)) -
      gmSlope ρ (x t) * (y t + z t))) s :=
    (((((hy.add hz).sub (continuousOn_const.mul cVA)).div_const 2).add (cg1.mul cV0B)).sub
      ((continuousOn_const.add (cGz.sub (cg1.mul hz))).add (hx.mul cA))).sub
      (cg1.mul (hy.add hz)) |>.neg
  have h2 : ContinuousOn (fun t => -((V1A ρ (x t) - z t) ^ 2 / 2 + GM ρ (x t) (z t) * V0B ρ (x t) -
      (ρ + GM ρ (x t) (z t) + x t * E1A ρ (x t)) * z t) * (1 + gmSlope ρ (x t))) s :=
    ((((cVA.sub hz).pow 2).div_const 2).add (cGz.mul cV0B)).sub
      (((continuousOn_const.add cGz).add (hx.mul cA)).mul hz) |>.neg.mul
      (continuousOn_const.add cg1)
  exact h1.add (h2.div (hM.cslack hx hmaps hz) hS)

end BranchCont

section Path

variable {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
  (hP : IsEqPath ρ p E0 E1 G v0 v1)
include hSM hρ hP

theorem delta_deriv {t : ℝ} (ht : 0 ≤ t) (hq : RegPt ρ (p t)) :
    HasDerivWithinAt (fun s => v1 s - V1A ρ (p s))
      (Qd ρ (p t) (v0 t) (v1 t) - G (p t) * κd ρ (p t) (v1 t)) (Ici t) t := by
  have hE := hP.path
  have hB := hE.belief
  have hE1 : E1 (p t) = 1 - v1 t := by have := hE.foc1 t ht; linarith
  have hE0 : E0 (p t) = v1 t - v0 t := by have := hE.foc0 t ht; linarith
  have h1 := hE.v1_deriv t ht
  have h2 := (hasDeriv_E1A hSM hρ hq).comp t (hB.deriv t (mem_Ici.2 ht))
    (fun s hs => mem_Ici.2 (hB.nonneg s (mem_Ici.2 (ht.trans hs))))
  refine (h1.sub (h2.const_sub 1)).congr_deriv ?_
  simp only [Qd, κd, drift, hE1, hE0]
  ring

/-- Where `Δ ≡ 0` on a right neighbourhood of `y` (and N4 at `p_y`), the hazard is
`G_M(p_y, v⁰_y)` (indifference, `eq:revODEthetamix`). -/
theorem G_eq_GM {y z : ℝ} (hy : 0 ≤ y) (hq : RegPt ρ (p y))
    (hN4 : VBar ρ (p y) < V1B ρ (p y)) (hyz : y < z)
    (hz : ∀ x ∈ Icc y z, v1 x - V1A ρ (p x) = 0) : G (p y) = GM ρ (p y) (v0 y) := by
  have h0 : HasDerivWithinAt (fun s => v1 s - V1A ρ (p s)) 0 (Ici y) y :=
    (hasDerivWithinAt_const y _ (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Icc_mem_nhdsGE hyz] with x hx using hz x hx) (hz y ⟨le_rfl, hyz.le⟩)
  have heq := (uniqueDiffWithinAt_Ici y).eq_deriv _ (delta_deriv hSM hρ hP hy hq) h0
  have hv1 : v1 y = V1A ρ (p y) := by linarith [hz y ⟨le_rfl, hyz.le⟩]
  have hQ' : Qd ρ (p y) (v0 y) (v1 y) = GM ρ (p y) (v0 y) * (V1B ρ (p y) - VBar ρ (p y)) := by
    simp only [Qd]; rw [hv1]; exact Q_at_indiff hN4
  have hκ : κd ρ (p y) (v1 y) = V1B ρ (p y) - VBar ρ (p y) := by simp only [κd, VBar, hv1]; ring
  rw [hQ', hκ] at heq
  exact mul_right_cancel₀ (sub_pos.2 hN4).ne' (by linarith)

/-- **The no-restart step.** If `Δ(t₁) = 0` and `Q(t₁) > 0`, then `Δ ≡ 0` on a left
neighbourhood of `t₁`: going back in time `Δ` cannot have been positive, since with `g = 0` it
would grow. (As in `IsEqPath.follows_mix`.) -/
theorem restart {a t₁ : ℝ} (ha : 0 ≤ a) (hat : a < t₁)
    (hqA : ∀ x ∈ Icc a t₁, RegPt ρ (p x))
    (hΔ : v1 t₁ - V1A ρ (p t₁) = 0) (hQ : 0 < Qd ρ (p t₁) (v0 t₁) (v1 t₁)) :
    ∃ ε > 0, ε ≤ t₁ - a ∧ ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
  have hE := hP.path
  have hB := hE.belief
  have hsub : Icc a t₁ ⊆ Ici 0 := fun s hs => mem_Ici.2 (ha.trans hs.1)
  have cp : ContinuousOn p (Icc a t₁) := hB.cont.mono hsub
  have cv0 : ContinuousOn v0 (Icc a t₁) := hP.v0_cont.mono hsub
  have cv1 : ContinuousOn v1 (Icc a t₁) := hE.v1_cont.mono hsub
  have hmapsP : MapsTo p (Icc a t₁) (Ici 0) := fun s hs => hB.nonneg s (hsub hs)
  have cA : ContinuousOn (fun t => E1A ρ (p t)) (Icc a t₁) := fun t ht =>
    (hasDeriv_E1A hSM hρ (hqA t ht)).continuousWithinAt.comp (cp t ht) hmapsP
  have cS : ContinuousOn (fun t => slopeA ρ (p t)) (Icc a t₁) := fun t ht =>
    (hasDeriv_slopeA hSM hρ (hqA t ht)).continuousWithinAt.comp (cp t ht) hmapsP
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc a t₁) :=
    cv1.sub (continuousOn_const.sub cA)
  have cQ : ContinuousOn (fun t => Qd ρ (p t) (v0 t) (v1 t)) (Icc a t₁) :=
    (((continuousOn_const.sub cv1).pow 2).div_const 2 |>.sub
      ((continuousOn_const.add (cp.mul (continuousOn_const.sub cv1))).mul cv1)).neg.add
      (cS.mul ((continuousOn_const.sub cp).mul ((cv1.sub cv0).sub
        (cp.mul (continuousOn_const.sub cv1)))))
  have ht₁m : t₁ ∈ Icc a t₁ := ⟨hat.le, le_rfl⟩
  obtain ⟨δ, hδ, hδQ⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 ((cQ t₁ ht₁m).eventually (lt_mem_nhds hQ)))
  set ε := min (δ / 2) (t₁ - a) with hε_def
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεt : ε ≤ t₁ - a := min_le_right _ _
  have hεδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hI : ∀ x ∈ Icc (t₁ - ε) t₁, x ∈ Icc a t₁ := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hQI : ∀ x ∈ Icc (t₁ - ε) t₁, 0 < Qd ρ (p x) (v0 x) (v1 x) := fun x hx => hδQ (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])
    (hI x hx)
  refine ⟨ε, hε, hεt, fun x hx => ?_⟩
  by_contra hne
  have hx0 := hI x hx
  have hx00 : 0 ≤ x := ha.trans hx0.1
  have hpos : 0 < v1 x - V1A ρ (p x) :=
    lt_of_le_of_ne (by linarith [hE.option x hx00]) (Ne.symm hne)
  have hxt : x < t₁ := lt_of_le_of_ne hx.2 fun h => hne (h ▸ hΔ)
  have hb := image_le_of_deriv_right_lt_deriv_boundary'
    (f := fun s => -(v1 s - V1A ρ (p s)))
    (f' := fun s => -(Qd ρ (p s) (v0 s) (v1 s) - G (p s) * κd ρ (p s) (v1 s)))
    (a := x) (b := t₁) (B := fun _ => -((v1 x - V1A ρ (p x)) / 2)) (B' := fun _ => 0)
    (cΔ.neg.mono (Icc_subset_Icc hx0.1 le_rfl))
    (fun s hs => (delta_deriv hSM hρ hP (hx00.trans hs.1)
      (hqA s ⟨hx0.1.trans hs.1, hs.2.le⟩)).neg)
    (by linarith) continuousOn_const (fun s _ => hasDerivWithinAt_const _ _ _)
    (fun s hs hfs => by
      have hs0 : 0 ≤ s := hx00.trans hs.1
      have hG0 : G (p s) = 0 := by
        rcases (hE.G_nonneg s hs0).lt_or_eq with h | h
        · have := hE.indiff s hs0 h; linarith
        · exact h.symm
      rw [hG0, zero_mul, sub_zero]
      linarith [hQI s ⟨hx.1.trans hs.1, hs.2.le⟩]) ⟨hxt.le, le_rfl⟩
  linarith [hΔ]

end Path

/-- **The path follows `V⁰_M` where `p ≥ p_e`** (backward Grönwall from the junction, as in
`IsEqPath.follows_mix`): on `[t_a, T]` with `p ∈ [p_e, p̄]`, `v¹ = V^{1,A}_A(p)`, `g = G_M` and
`v⁰_T = V⁰_M(p_T)`, `v⁰ = V⁰_M(p)`. -/
theorem follow_V0M {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1)
    {pe pb ta T : ℝ} {V0M : ℝ → ℝ} (hX : BranchCont ρ (Icc pe pb)) (hpb1 : pb < 1)
    (hta : 0 ≤ ta) (hmaps : ∀ x ∈ Icc ta T, p x ∈ Icc pe pb)
    (hderiv : ∀ q ∈ Icc pe pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc pe pb) q)
    (hslack : ∀ q ∈ Icc pe pb, 0 < slackM ρ q (V0M q))
    (hv1 : ∀ x ∈ Icc ta T, v1 x = V1A ρ (p x))
    (hG : ∀ x ∈ Ico ta T, G (p x) = GM ρ (p x) (v0 x))
    (hT : v0 T = V0M (p T)) : ∀ x ∈ Icc ta T, v0 x = V0M (p x) := by
  intro x hx
  have hE := hP.path
  have hB := hE.belief
  have hsub : Icc ta T ⊆ Ici 0 := fun s hs => mem_Ici.2 (hta.trans hs.1)
  have cp : ContinuousOn p (Icc ta T) := hB.cont.mono hsub
  have cv0 : ContinuousOn v0 (Icc ta T) := hP.v0_cont.mono hsub
  have cW : ContinuousOn V0M (Icc pe pb) := fun q hq => (hderiv q hq).continuousWithinAt
  have cWp : ContinuousOn (fun t => V0M (p t)) (Icc ta T) := cW.comp cp hmaps
  have cK : ContinuousOn (fun s => Kmix ρ (p s) (v0 s) (V0M (p s))) (Icc ta T) :=
    hX.cK cp hmaps cv0 cWp fun t ht => (hslack _ (hmaps t ht)).ne'
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn cK
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  have hW := MixedPhase.eq_zero_of_rderiv_linear (W := fun s => v0 s - V0M (p s))
    (K := fun s => Kmix ρ (p s) (v0 s) (V0M (p s))) (M := Mb) (cv0.sub cWp) (fun s hs => ?_)
    (fun s hs => by have := hMb s (Ico_subset_Icc_self hs); rwa [Real.norm_eq_abs] at this)
    (by simp only [hT, sub_self]) hx
  · linarith
  have hs0 : 0 ≤ s := hta.trans hs.1
  have hms := hmaps s (Ico_subset_Icc_self hs)
  have h1 := hE.v0_deriv s hs0
  have h2 : HasDerivWithinAt (fun r => V0M (p r))
      (mixRHS ρ (p s) (V0M (p s)) * drift E0 E1 G (p s)) (Ici s) s :=
    ((hderiv (p s) hms).comp s ((hB.deriv s (mem_Ici.2 hs0)).mono Icc_subset_Ici_self)
      (fun r hr => hmaps r ⟨hs.1.trans hr.1, hr.2⟩)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE hs.2)
  refine (h1.sub h2).congr_deriv ?_
  have hid := W_identity (ρ := ρ) (q := p s) (v := v0 s) (w := V0M (p s)) (hX.N4 _ hms)
    (hslack _ hms).ne' (by linarith [hms.2])
  rw [drift, hE1 s hs0, hE0 s hs0, hG s hs, hv1 s (Ico_subset_Icc_self hs), ← hid]
  simp only [e0M, V1A]
  ring

/-! ## The certificate and the non-existence theorem -/

/-- **The barrier-strip certificate for one junction `p̄`** with exact reals for the
certificate's balls:
* the backward integration from `p̄` down to `p_e`: `V⁰_M(p̄) = V⁰_S(p̄)`, `(V⁰_M)' = mixRHS`,
  slack `> 0` on `[p_e, p̄]`, and `s(p_e) < σ`
  (`σ = fac · sup s(p_e)`, `fac ≥ 1.05`);
* N4 (`Z > 0`) on `[p_lo, p̄]`;
* (ii) `level`: `ds/dt > 0` on `{s = σ}`, `p ∈ [p_lo, p_e]`;
* (iii) `rate`: `ds/dt > κ` on `{0 ≤ s ≤ σ}`, `p ∈ [p_lo, p_c2]`, `κ = σ²/(2 (p_c2 − p_lo))`
  (the certificate takes `p_c2 = k p_e/10`, `p_lo = p_c2/8`);
* `GM_curve` (`G_M > 0` along `V⁰_M` on `[p_e, p̄]`; or, where `p_e = p̄`,
  `D′(p̄) < 0`, which gives `G_M(p̄) > 0` by
  `N7_J1_pos_iff`, `GM_junction_pos`) and `GM_strip` (`G_M > 0` on the strip
  `{p ∈ [p_lo, p_e], 0 ≤ s ≤ σ}`), which exclude a restart of the hazard from `0`.
  For `p_e = p̄`, `deriv` is trivial and `slack_pos` is the closed-form junction slack. -/
structure StripData (ρ pb pe sig plo pc2 κ : ℝ) (V0M : ℝ → ℝ) : Prop where
  plo_pos : 0 < plo
  plo_lt : plo < pc2
  pc2_lt : pc2 < pe
  pe_le : pe ≤ pb
  κ_pos : 0 < κ
  κ_ge : sig ^ 2 ≤ 2 * κ * (pc2 - plo)
  term : V0M pb = V0S ρ pb
  deriv : ∀ q ∈ Icc pe pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc pe pb) q
  slack_pos : ∀ q ∈ Icc pe pb, 0 < slackM ρ q (V0M q)
  slack_pe : slackM ρ pe (V0M pe) < sig
  N4 : ∀ q ∈ Icc plo pb, VBar ρ q < V1B ρ q
  level : ∀ q ∈ Icc plo pe, 0 < sdotS ρ q sig
  rate : ∀ q ∈ Icc plo pc2, ∀ S ∈ Icc 0 sig, κ < sdotS ρ q S
  GM_curve : (∀ q ∈ Icc pe pb, 0 < GM ρ q (V0M q)) ∨
    (pe = pb ∧ slopeS ρ pb - slopeA ρ pb < 0)
  GM_strip : ∀ q ∈ Icc plo pe, ∀ v, 0 ≤ slackM ρ q v → slackM ρ q v ≤ sig → 0 < GM ρ q v

/-- **N7(b) by the barrier strip at `ρ`**:
`D(p*_S) ≠ 0`, and every zero `p̄ ∈ [0, p*_S)` of `D` (junction candidate) lies below `p*_{BA}`
and has the data of `StripData`. A box with no zero of `D` on `[0, p*_S]` satisfies it vacuously.
The stronger form with `D < 0` on `[p*_{BA}, p*_S]` implies it (`StripCert.of_upper`). Junctions
above `p*_{BA}` (`ρ ≳ 0.9`) are not covered here: the strip then contains `p*_{BA}`, where
the branch is only `C¹` in Lean; `N7bStrip3.lean` treats them (`StripCert3`). -/
def StripCert (ρ : ℝ) : Prop :=
  D ρ (pStarS ρ) ≠ 0 ∧
    ∀ pb ∈ Ico 0 (pStarS ρ), D ρ pb = 0 → pb < pStarA ρ ∧
      ∃ pe sig plo pc2 κ : ℝ, ∃ V0M : ℝ → ℝ, StripData ρ pb pe sig plo pc2 κ V0M

/-- The stronger form (`D < 0` on `[p*_{BA}, p*_S]`, data at every zero below `p*_{BA}`) implies
`StripCert`. -/
theorem StripCert.of_upper {ρ : ℝ} (hρ : 0 < ρ) (hup : ∀ q ∈ Icc (pStarA ρ) (pStarS ρ), D ρ q < 0)
    (hz : ∀ pb ∈ Ico 0 (pStarA ρ), D ρ pb = 0 →
      ∃ pe sig plo pc2 κ : ℝ, ∃ V0M : ℝ → ℝ, StripData ρ pb pe sig plo pc2 κ V0M) :
    StripCert ρ := by
  refine ⟨(hup _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩).ne, fun pb hpb hD => ?_⟩
  have hlt : pb < pStarA ρ := by
    by_contra h
    push Not at h
    exact absurd hD (hup pb ⟨h, hpb.2.le⟩).ne
  exact ⟨hlt, hz pb ⟨hpb.1, hlt⟩ hD⟩

/-- **`G_M(p̄) > 0` from `D′(p̄) < 0`** (Lean `NumericalReductions.N7_J1_pos_iff`, (J1)): at a zero
`p̄ ∈ (0, p*_S)` of `D` with N4. -/
theorem GM_junction_pos {ρ pb : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hpb0 : 0 < pb) (hpbS : pb < pStarS ρ) (hD : D ρ pb = 0) (hN4 : VBar ρ pb < V1B ρ pb)
    (hDd : slopeS ρ pb - slopeA ρ pb < 0) : 0 < GM ρ pb (V0S ρ pb) := by
  obtain ⟨hc, he1s, -, -, -, hps0, hps1⟩ := critS_spec hρ
  have hSol := solS_spec hSM hρ ⟨hpb0.le, hpbS⟩
  obtain ⟨-, -, -, -, -, -, hsig⟩ :=
    Symmetric.prop_eincdec hSM hρ hc he1s hps0.le hps1 hpb0.le hpbS hSol
  obtain ⟨hσ, -, -⟩ := hsig 0 le_rfl
  have hE1S : E1S ρ pb = (solS ρ pb).1 0 := by simp [E1S, hpbS.ne]
  have hE0S : E0S ρ pb = (solS ρ pb).2.1 0 := by simp [E0S, hpbS.ne]
  have hpb00 : (solS ρ pb).2.2 0 = pb := hSol.init
  rw [hpb00, ← hE1S, ← hE0S] at hσ
  have hEA : E1A ρ pb = E1S ρ pb := by
    have := hD; simp only [D, V1A, V1S] at this; linarith
  set e := E1S ρ pb
  set e0 := E0S ρ pb
  have hS : slopeS ρ pb * Symmetric.Fp ρ e e0 pb = Symmetric.F1 ρ e e0 pb := by
    simp only [slopeS]; exact div_mul_cancel₀ _ hσ.ne'
  have hN4pb : (1 - e) - (1 - pb) * slopeA ρ pb < 1 - E1B ρ pb := by
    simp only [VBar, V1A, V1B] at hN4; rw [hEA] at hN4; linarith
  have hGeq : GM ρ pb (V0S ρ pb) = thetaMix 1 ρ pb e0 e (1 - e)
      ((1 - e) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
    simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
  rw [hGeq, NumericalReductions.N7_J1_pos_iff hS hN4pb hσ]
  exact hDd

/-- `G_M > 0` along `V⁰_M` on `[p_e, p̄]`, from either form of `StripData.GM_curve`. -/
theorem StripData.gmc {ρ pb pe sig plo pc2 κ : ℝ} {V0M : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hd : StripData ρ pb pe sig plo pc2 κ V0M) (hpbA : pb < pStarA ρ) (hD : D ρ pb = 0) :
    ∀ q ∈ Icc pe pb, 0 < GM ρ q (V0M q) := by
  rcases hd.GM_curve with h | ⟨hpe, hDd⟩
  · exact h
  · intro q hq
    have hq' : q = pb := le_antisymm hq.2 (hpe ▸ hq.1)
    have hpb0 : 0 < pb := hd.plo_pos.trans (hd.plo_lt.trans (hd.pc2_lt.trans_le hd.pe_le))
    rw [hq', hd.term]
    exact GM_junction_pos hSM hρ hpb0 (hpbA.trans (pStarA_lt_pStarS hρ)) hD
      (hd.N4 pb ⟨(hd.plo_lt.trans (hd.pc2_lt.trans_le hd.pe_le)).le, le_rfl⟩) hDd

/-- **The barrier strip excludes randomizing equilibrium paths** (N7(b)):
under `StripCert ρ`, no equilibrium path randomizes and stops revealing. -/
theorem no_rand_of_strip {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (hS : StripCert ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  obtain ⟨hDS, hS⟩ := hS
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t) with hTdef
  set pb := p T with hpbdef
  obtain ⟨hpbA, pe, sig, plo, pc2, κ, V0M, hd⟩ := hS pb ⟨hp0.le, hpTS⟩ hDT
  have hGMc := hd.gmc hSM hρ hpbA hDT
  have hE := hP.path
  have hB := hE.belief
  have hpb1 : pb < 1 := hpbA.trans (pStarA_lt_one hρ)
  have hploe : plo < pe := hd.plo_lt.trans hd.pc2_lt
  have hplob : plo ≤ pb := hploe.le.trans hd.pe_le
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hqA : ∀ t ∈ Icc 0 T, p t ∈ Ico 0 (pStarA ρ) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans_lt hpbA⟩
  have hp00 : p 0 = 0 := hB.init
  -- regularity of the branch on `[p_lo, p̄]`
  have hregB := hRegB_of_SM hSM ρ hρ
  have cA : ContinuousOn (E1A ρ) (Ico 0 (pStarA ρ)) := fun q hq =>
    (hRegA_of_SM hSM ρ hρ q hq).continuousWithinAt.mono Ico_subset_Ici_self
  have hsubX : Icc plo pb ⊆ Ico 0 (pStarA ρ) := fun q hq =>
    ⟨hd.plo_pos.le.trans hq.1, hq.2.trans_lt hpbA⟩
  have hX : BranchCont ρ (Icc plo pb) := ⟨cA.mono hsubX, hregB.1.mono hsubX,
    hregB.2.1.mono hsubX, hregB.2.2.mono hsubX, hd.N4⟩
  have hXe : BranchCont ρ (Icc pe pb) := hX.mono (Icc_subset_Icc hploe.le le_rfl)
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) :=
    (hE.v1_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.sub (cA.comp cp hqA))
  have hΔT : v1 T - V1A ρ (p T) = 0 := by rw [hv1T]; ring
  -- `t₁`: the start of the last mixing phase
  set A := {t | t ∈ Icc 0 T ∧ ∀ x ∈ Icc t T, v1 x - V1A ρ (p x) = 0} with hAdef
  have hTA : T ∈ A :=
    ⟨⟨hTpos.le, le_rfl⟩, fun x hx => by rw [le_antisymm hx.2 hx.1]; exact hΔT⟩
  have hAne : A.Nonempty := ⟨T, hTA⟩
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set t₁ := sInf A with ht₁def
  have ht₁0 : 0 ≤ t₁ := le_csInf hAne fun x hx => hx.1.1
  have ht₁T : t₁ ≤ T := csInf_le hAbdd hTA
  have hgt1 : ∀ x ∈ Ioc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := exists_lt_of_csInf_lt hAne hx.1
    exact ha.2 x ⟨hax.le, hx.2⟩
  have hΔ1 : ∀ x ∈ Icc t₁ T, v1 x - V1A ρ (p x) = 0 := by
    intro x hx
    rcases hx.1.lt_or_eq with h | h
    · exact hgt1 x ⟨h, hx.2⟩
    · rw [← h]
      rcases ht₁T.lt_or_eq with h' | h'
      · exact MixedPhase.eq_of_right_lim (f := fun s => v1 s - V1A ρ (p s)) h'
          ((cΔ t₁ ⟨ht₁0, ht₁T⟩).mono (Icc_subset_Icc ht₁0 le_rfl)) hgt1
      · rw [h']; exact hΔT
  have hv1eq : ∀ x ∈ Icc t₁ T, v1 x = V1A ρ (p x) := fun x hx => by linarith [hΔ1 x hx]
  have hnot : ∀ ε, 0 < ε → ε ≤ t₁ → ¬ ∀ x ∈ Icc (t₁ - ε) t₁, v1 x - V1A ρ (p x) = 0 := by
    intro ε hε hεt h
    have hmem : t₁ - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => by
      rcases le_or_gt x t₁ with h' | h'
      · exact h x ⟨hx.1, h'⟩
      · exact hΔ1 x ⟨h'.le, hx.2⟩⟩
    have := csInf_le hAbdd hmem
    linarith
  have hQeq : ∀ t ∈ Icc t₁ T, VBar ρ (p t) < V1B ρ (p t) →
      Qd ρ (p t) (v0 t) (v1 t) = GM ρ (p t) (v0 t) * (V1B ρ (p t) - VBar ρ (p t)) := by
    intro t ht hN4
    simp only [Qd]; rw [hv1eq t ht]; exact Q_at_indiff hN4
  -- a restart of the hazard at `t₁ > 0` needs `G_M ≤ 0` there
  have hnoRestart : 0 < t₁ → VBar ρ (p t₁) < V1B ρ (p t₁) → GM ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0 hN4
    by_contra h2
    push Not at h2
    have hQ : 0 < Qd ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hQeq t₁ ⟨le_rfl, ht₁T⟩ hN4]; exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restart hSM hρ hP le_rfl h0
      (fun x hx => RegPt.of_lower hρ (hqA x ⟨hx.1, hx.2.trans ht₁T⟩)) (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- the mixing phase is nondegenerate: `t₁ < T` (`G_M(p̄) > 0`, (J1))
  have ht₁T' : t₁ < T := by
    refine lt_of_le_of_ne ht₁T fun h => ?_
    have hpbX : pb ∈ Icc pe pb := ⟨hd.pe_le, le_rfl⟩
    have hN4pb := hd.N4 pb ⟨hplob, le_rfl⟩
    have hQT : 0 < Qd ρ (p T) (v0 T) (v1 T) := by
      rw [hQeq T ⟨ht₁T, le_rfl⟩ hN4pb]
      have : v0 T = V0M pb := by rw [hv0T, hd.term]
      rw [this]
      exact mul_pos (hGMc pb hpbX) (sub_pos.2 hN4pb)
    obtain ⟨ε, hε, hεT, hεΔ⟩ := restart hSM hρ hP le_rfl hTpos
      (fun x hx => RegPt.of_lower hρ (hqA x hx)) hΔT hQT
    have hmem : T - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => hεΔ x hx⟩
    have := csInf_le hAbdd hmem
    linarith
  -- the mixing phase on `[t₁, T)` where `p ≥ p_lo`
  have hN4t : ∀ t ∈ Icc t₁ T, plo ≤ p t → VBar ρ (p t) < V1B ρ (p t) := fun t ht h =>
    hd.N4 _ ⟨h, (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩).2⟩
  have hGM : ∀ t ∈ Ico t₁ T, plo ≤ p t → G (p t) = GM ρ (p t) (v0 t) := fun t ht h =>
    G_eq_GM hSM hρ hP (ht₁0.trans ht.1) (RegPt.of_lower hρ (hqA t ⟨ht₁0.trans ht.1, ht.2.le⟩))
      (hN4t t (Ico_subset_Icc_self ht) h) ht.2 fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackM ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, plo ≤ p t → drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackM, e0M, hE1 t ht0, hE0 t ht0, hGM t ht h,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, plo ≤ p t → HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t :=
    fun t ht h => by
      have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht h] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, plo ≤ p t → 0 ≤ s t := by
    intro t ht h
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht h] at h1
    have h2 : 0 < 1 - p t := by
      linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  have hs_deriv : ∀ t ∈ Ico t₁ T, plo ≤ p t →
      HasDerivWithinAt s (sdotS ρ (p t) (s t)) (Ici t) t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hq := RegPt.of_lower hρ (hqA t ⟨ht0, ht.2.le⟩)
    have hZ : 0 < Zq ρ (p t) := Zq_pos_iff.2 (hN4t t htT h)
    refine slack_deriv hSM hρ hq hZ ?_ (hpd t ht h) ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE ht.2] with u hu
      have hu0 : 0 ≤ u := ht0.trans hu.1
      have hpu : plo ≤ p u := h.trans (hmono t u ht0 hu.1)
      have hqu := hqA u ⟨hu0, hu.2.le⟩
      exact slackM_eq (Zq_pos_iff.2 (hd.N4 _ ⟨hpu, (hmaps u ⟨hu0, hu.2.le⟩).2⟩)).ne'
        (sub_pos.2 (xA_bounds hSM hρ hqu.1 (hqu.2.trans (pStarA_lt_one hρ))).1).ne'
    · have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGM t ht h, hv1eq t htT]
      simp only [e0M, V1A]
      ring
    · intro u hu; exact mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
  have hs_cont : ∀ a b, t₁ ≤ a → b ≤ T → plo ≤ p a → ContinuousOn s (Icc a b) := by
    intro a b ha hb hpa
    have hm : ∀ t ∈ Icc a b, p t ∈ Icc plo pb := fun t ht =>
      ⟨hpa.trans (hmono a t (ht₁0.trans ha) ht.1),
        (hmaps t ⟨ht₁0.trans (ha.trans ht.1), ht.2.trans hb⟩).2⟩
    exact hX.cslack (cp.mono (Icc_subset_Icc (ht₁0.trans ha) hb)) hm
      (hP.v0_cont.mono fun t ht => mem_Ici.2 (ht₁0.trans (ha.trans ht.1)))
  -- where `p ≥ p_e` the path is `V⁰_M`
  have hfollow : ∀ ta ∈ Icc t₁ T, pe ≤ p ta → ∀ x ∈ Icc ta T, v0 x = V0M (p x) := by
    intro ta hta hpe
    have hta0 : 0 ≤ ta := ht₁0.trans hta.1
    refine follow_V0M hP hXe hpb1 hta0
      (fun x hx => ⟨hpe.trans (hmono ta x hta0 hx.1), (hmaps x ⟨hta0.trans hx.1, hx.2⟩).2⟩)
      hd.deriv hd.slack_pos (fun x hx => hv1eq x ⟨hta.1.trans hx.1, hx.2⟩)
      (fun x hx => hGM x ⟨hta.1.trans hx.1, hx.2⟩
        (hploe.le.trans (hpe.trans (hmono ta x hta0 hx.1)))) ?_
    rw [hv0T, hd.term]
  have hsig : 0 < sig := (hd.slack_pos pe ⟨le_rfl, hd.pe_le⟩).trans hd.slack_pe
  have ht₁pos : plo ≤ p t₁ → 0 < t₁ := by
    intro h
    refine lt_of_le_of_ne ht₁0 fun h0 => ?_
    rw [← h0, hp00] at h
    linarith [hd.plo_pos]
  rcases le_or_gt pe (p t₁) with hI | hII
  · -- the mixing phase starts on `V⁰_M`: a restart with `G_M > 0`
    have hpos := ht₁pos (hploe.le.trans hI)
    have hv := hfollow t₁ ⟨le_rfl, ht₁T⟩ hI t₁ ⟨le_rfl, ht₁T⟩
    have hmem : p t₁ ∈ Icc pe pb := ⟨hI, (hmaps t₁ ⟨ht₁0, ht₁T⟩).2⟩
    have h1 := hnoRestart hpos (hN4t t₁ ⟨le_rfl, ht₁T⟩ (hploe.le.trans hI))
    rw [hv] at h1
    linarith [hGMc _ hmem]
  -- the date `t_e` with `p = p_e`
  obtain ⟨te, hte, hpte⟩ : ∃ te ∈ Icc t₁ T, p te = pe :=
    intermediate_value_Icc ht₁T (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨hII.le, hd.pe_le⟩
  have hv0e := hfollow te hte hpte.ge te ⟨le_rfl, hte.2⟩
  have hse : s te < sig := by
    change slackM ρ (p te) (v0 te) < sig
    rw [hv0e, hpte]; exact hd.slack_pe
  -- (ii) the level-set barrier: `s ≤ σ` on `[t₁, t_e]` where `p ≥ p_lo`
  have hbar : ∀ t ∈ Icc t₁ te, plo ≤ p t → s t ≤ sig := by
    intro t ht hpt
    by_contra hgt
    push Not at hgt
    have hsc := hs_cont t te ht.1 hte.2 hpt
    set B := Icc t te ∩ s ⁻¹' Ici sig with hBdef
    have hBcl : IsClosed B := hsc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hgt.le⟩
    have hBbdd : BddAbove B := ⟨te, fun u hu => hu.1.2⟩
    set t' := sSup B with ht'def
    have ht'B : t' ∈ B := hBcl.csSup_mem hBne hBbdd
    have ht'te : t' < te := by
      refine lt_of_le_of_ne ht'B.1.2 fun h => ?_
      have := ht'B.2
      rw [h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 hse)
    have hafter : ∀ u ∈ Ioc t' te, s u < sig := by
      intro u hu
      by_contra hle
      push Not at hle
      have := le_csSup hBbdd ⟨⟨ht'B.1.1.trans hu.1.le, hu.2⟩, hle⟩
      linarith [hu.1]
    have ht't : t ≤ t' := ht'B.1.1
    have ht'1 : t₁ ≤ t' := ht.1.trans ht't
    have hpt' : plo ≤ p t' := hpt.trans (hmono t t' (ht₁0.trans ht.1) ht't)
    have hst' : s t' = sig := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt s (Ioi t') t' :=
        ((hsc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'te.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'te)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'te] with u hu using (hafter u hu).le)
    have hd' := hs_deriv t' ⟨ht'1, ht'te.trans_le hte.2⟩ hpt'
    rw [hst'] at hd'
    have hpe' : p t' ≤ pe := by rw [← hpte]; exact hmono t' te (ht₁0.trans ht'1) ht'te.le
    have hlev := hd.level (p t') ⟨hpt', hpe'⟩
    obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hlev).and
      (Ioc_mem_nhdsGT ht'te)).exists
    have := hafter u hu2
    linarith
  rcases le_or_gt plo (p t₁) with hIIa | hIIb
  · -- the mixing phase starts inside the strip: a restart with `G_M > 0`
    have hpos := ht₁pos hIIa
    have hs0 := hs_nonneg t₁ ⟨le_rfl, ht₁T'⟩ hIIa
    have hs1 := hbar t₁ ⟨le_rfl, hte.1⟩ hIIa
    have hG := hd.GM_strip (p t₁) ⟨hIIa, hII.le⟩ (v0 t₁) hs0 hs1
    linarith [hnoRestart hpos (hN4t t₁ ⟨le_rfl, ht₁T⟩ hIIa)]
  -- the path crosses `[p_lo, p_c2]` while mixing: (iii)
  obtain ⟨tlo, htlo, hptlo⟩ : ∃ tlo ∈ Icc t₁ te, p tlo = plo :=
    intermediate_value_Icc hte.1 (cp.mono (Icc_subset_Icc ht₁0 hte.2))
      ⟨hIIb.le, by rw [hpte]; exact hploe.le⟩
  obtain ⟨tc, htc, hptc⟩ : ∃ tc ∈ Icc tlo te, p tc = pc2 :=
    intermediate_value_Icc htlo.2 (cp.mono (Icc_subset_Icc (ht₁0.trans htlo.1) hte.2))
      ⟨by rw [hptlo]; exact hd.plo_lt.le, by rw [hpte]; exact hd.pc2_lt.le⟩
  have htcte : tc < te := lt_of_le_of_ne htc.2 fun h => by
    rw [h, hpte] at hptc; linarith [hd.pc2_lt]
  have htlo0 : 0 ≤ tlo := ht₁0.trans htlo.1
  have hin : ∀ t ∈ Icc tlo tc, t ∈ Ico t₁ T ∧ plo ≤ p t ∧ p t ≤ pc2 := fun t ht =>
    ⟨⟨htlo.1.trans ht.1, (ht.2.trans_lt htcte).trans_le hte.2⟩,
      hptlo ▸ hmono tlo t htlo0 ht.1, hptc ▸ hmono t tc (htlo0.trans ht.1) ht.2⟩
  have hsS : ∀ t ∈ Icc tlo tc, 0 ≤ s t ∧ s t ≤ sig := fun t ht =>
    ⟨hs_nonneg t (hin t ht).1 (hin t ht).2.1,
      hbar t ⟨(hin t ht).1.1, ht.2.trans htcte.le⟩ (hin t ht).2.1⟩
  have hf := ge_of_rderiv_ge (f := fun t => s t ^ 2 - 2 * κ * p t)
    (f' := fun t => 2 * s t * sdotS ρ (p t) (s t) - 2 * κ * ((1 - p t) * s t)) (c := 0) htc.1
    (((hs_cont tlo tc htlo.1 (htcte.le.trans hte.2) hptlo.ge).pow 2).sub
      (continuousOn_const.mul (cp.mono (Icc_subset_Icc htlo0 (htcte.le.trans hte.2)))))
    (fun t ht => by
      have hti := hin t (Ico_subset_Icc_self ht)
      refine (((hs_deriv t hti.1 hti.2.1).pow 2).sub
        ((hpd t hti.1 hti.2.1).const_mul (2 * κ))).congr_deriv ?_
      push_cast
      ring)
    (fun t ht => by
      have hti := hin t (Ico_subset_Icc_self ht)
      obtain ⟨hs0, hs1⟩ := hsS t (Ico_subset_Icc_self ht)
      have hr := hd.rate (p t) ⟨hti.2.1, hti.2.2⟩ (s t) ⟨hs0, hs1⟩
      have hp0' : 0 ≤ p t := hd.plo_pos.le.trans hti.2.1
      have h1 : κ * (1 - p t) ≤ κ := by nlinarith [hd.κ_pos]
      have h2 : 0 ≤ s t * (sdotS ρ (p t) (s t) - κ * (1 - p t)) :=
        mul_nonneg hs0 (by linarith)
      linarith)
  simp only [hptlo, hptc, zero_mul, add_zero] at hf
  have htc' := hsS tc ⟨htc.1, le_rfl⟩
  have htlo' := hsS tlo ⟨le_rfl, htc.1⟩
  have hstc : s tc = sig := by
    refine le_antisymm htc'.2 ?_
    nlinarith [hd.κ_ge, sq_nonneg (s tlo)]
  -- (ii) at `p = p_c2`: `s` exceeds `σ` right after `t_c2`
  have htcT : tc ∈ Ico t₁ T := (hin tc ⟨htc.1, le_rfl⟩).1
  have hd' := hs_deriv tc htcT (by rw [hptc]; exact hd.plo_lt.le)
  rw [hstc, hptc] at hd'
  have hlev := hd.level pc2 ⟨hd.plo_lt.le, hd.pc2_lt.le⟩
  obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hlev).and
    (Ioc_mem_nhdsGT htcte)).exists
  have hpu : plo ≤ p u := by
    rw [← hptlo]; exact hmono tlo u htlo0 (htc.1.trans hu2.1.le)
  have := hbar u ⟨htcT.1.trans hu2.1.le, hu2.2⟩ hpu
  linarith

end

end RevealingRR.N7b
