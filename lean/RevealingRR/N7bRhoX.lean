import RevealingRR.N7bStrip3
import RevealingRR.N7bCone

/-!
# N7(b), analytic part VII: the window around `ρ_x` (the zero of `D` reaches `p*_S`)

N7(b) on a ρ-window around
`ρ_x ≈ 1.4548`, where the junction `p̄` reaches `p*_S`, from the certificate `RhoXData`, by a case split on `δ = D(p*_S)`:
* `δ > 0`: `D` has no zero on `[0, p*_S]` (`no_rand_of_noZero`);
* `δ < 0`: the polygon barrier `K = {0 ≤ s ≤ ε h, s ≤ ℓ (p − p_L)}` in the coordinates scaled by
  `ε = −δ` (`no_rand_of_poly`, the barrier argument; `RhoXData.poly`, the scaled bounds);
* `δ = 0` (only at `ρ_x`): proved in `N7bX0.lean` (`RhoXData.no_rand_x0`) from facts at `p*_S`
  that `RhoXData` already carries, so `prop_alleq_SM'` needs no extra hypothesis for it.
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-! ## The symmetric branch up to `p*_S` -/

/-- Slope of `E⁰_S` along the symmetric branch, `F⁰/F^p`. -/
def slope0S (ρ q : ℝ) : ℝ :=
  Symmetric.F0 ρ (E1S ρ q) (E0S ρ q) q / Symmetric.Fp ρ (E1S ρ q) (E0S ρ q) q

/-- `σ_S = E⁰_S − p E¹_S` (`F^p_S/(1 − p)`), zero at `p*_S`. -/
def sigS (ρ q : ℝ) : ℝ := E0S ρ q - q * E1S ρ q
def sigSD (ρ q : ℝ) : ℝ := slope0S ρ q - E1S ρ q - q * slopeS ρ q

/-- `G_crit` along the asymmetric branch, `e⁰_c − p a`, and its derivative. -/
def Gc (ρ q : ℝ) : ℝ := e0c ρ q - q * E1A ρ q
def GcD (ρ q : ℝ) : ℝ := e0cD ρ q - E1A ρ q - q * slopeA ρ q

section Sym

variable {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
include hSM hρ

/-- The symmetric branch on `[0, p*_S)` (`E⁰_S′ = F⁰/F^p`, as `hRegS_of_SM`) and its limits at
`p*_S` (the critical point, Lemma D.3 `lem:SalltoSS`). -/
theorem sym_branch :
    (∀ q ∈ Ico 0 (pStarS ρ), HasDerivWithinAt (E0S ρ) (slope0S ρ q) (Ici 0) q) ∧
      Tendsto (E1S ρ) (𝓝[<] pStarS ρ) (𝓝 (critS ρ).1) ∧
      Tendsto (E0S ρ) (𝓝[<] pStarS ρ) (𝓝 (critS ρ).2.1) := by
  obtain ⟨hc, he1, -, -, -, -, hps1⟩ := critS_spec hρ
  have hps0 := pStarS_pos hρ
  set e1 := (solS ρ 0).1
  set e0 := (solS ρ 0).2.1
  set p := (solS ρ 0).2.2
  have hs : Symmetric.Prob1Sol ρ 0 e1 e0 p := solS_spec hSM hρ ⟨le_rfl, hps0⟩
  obtain ⟨-, -, -, -, -, -, hpd⟩ :=
    Symmetric.prop_eincdec hSM hρ hc he1 hps0.le hps1 le_rfl hps0 hs
  have hpdot : ∀ t, 0 ≤ t → 0 < Symmetric.Fp ρ (e1 t) (e0 t) (p t) := fun t ht => (hpd t ht).1
  have hP : Symmetric.IncPath p 0 (pStarS ρ) := hs.incPath hρ hc he1 hps0.le hps1 hpdot
  have hE : ∀ t, 0 ≤ t → E1S ρ (p t) = e1 t ∧ E0S ρ (p t) = e0 t := by
    intro t ht
    have hpt : p t ∈ Ico 0 (pStarS ρ) := ⟨(hs.cons t ht).2.2.2.2.1, hP.lt_lim ht⟩
    obtain ⟨a, b, -⟩ := solS_unique hSM hρ hpt (hs.shift ht) le_rfl
    simp only [zero_add] at a b
    simp only [E1S, E0S, hpt.2.ne, ↓reduceIte]
    exact ⟨a.symm, b.symm⟩
  obtain ⟨hl1, hl0, -, -⟩ := Symmetric.lem_SalltoSS hρ hs hc he1 hps0.le hps1
  refine ⟨fun q hq => ?_, hP.tendsto_left_of_comp hl1 fun t ht => (hE t ht).1,
    hP.tendsto_left_of_comp hl0 fun t ht => (hE t ht).2⟩
  have hd := hP.hasDerivWithinAt_comp_tau (F := E0S ρ)
    (df := fun t => Symmetric.F0 ρ (e1 t) (e0 t) (p t))
    (dp := fun t => Symmetric.Fp ρ (e1 t) (e0 t) (p t)) hs.d0 hs.dp
    (fun t ht => (hpdot t ht).ne') (fun t ht => (hE t ht).2) hq
  obtain ⟨h0, h1⟩ := hP.tau_spec hq
  generalize Symmetric.IncPath.tau p q = t at hd h0 h1
  subst h1
  refine hd.congr_deriv ?_
  simp only [slope0S, (hE t h0).1, (hE t h0).2]

omit hSM in
theorem sigS_pS : sigS ρ (pStarS ρ) = 0 := by
  obtain ⟨hc, -, -, -, -, -, hps1⟩ := critS_spec hρ
  have h := (hc.eqs hps1).1
  simp only [sigS, E1S, E0S, ↓reduceIte, pStarS]
  rw [h]; ring

/-- `E¹_S` and `σ_S` are continuous on `[a, p*_S]` (`0 < a`), with right derivatives `slopeS`
and `sigSD` on `[a, p*_S)`. -/
theorem sym_regular {a : ℝ} (ha : 0 < a) :
    ContinuousOn (E1S ρ) (Icc a (pStarS ρ)) ∧ ContinuousOn (sigS ρ) (Icc a (pStarS ρ)) ∧
      ∀ q ∈ Ico a (pStarS ρ), HasDerivWithinAt (sigS ρ) (sigSD ρ q) (Ici q) q := by
  obtain ⟨hd0, hl1, hl0⟩ := sym_branch hSM hρ
  have hd1 := hRegS_of_SM hSM ρ hρ
  have hval1 : E1S ρ (pStarS ρ) = (critS ρ).1 := by simp [E1S]
  have hval0 : E0S ρ (pStarS ρ) = (critS ρ).2.1 := by simp [E0S]
  have c1 : ContinuousOn (E1S ρ) (Icc a (pStarS ρ)) := by
    intro q hq
    rcases hq.2.lt_or_eq with h | h
    · exact ((hd1 q ⟨ha.le.trans hq.1, h⟩).hasDerivAt (Ici_mem_nhds (ha.trans_le hq.1))
        ).continuousAt.continuousWithinAt
    · rw [h]
      refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono fun y hy => hy.2
      unfold ContinuousWithinAt; rw [hval1]; exact hl1
  have c0 : ContinuousOn (E0S ρ) (Icc a (pStarS ρ)) := by
    intro q hq
    rcases hq.2.lt_or_eq with h | h
    · exact ((hd0 q ⟨ha.le.trans hq.1, h⟩).hasDerivAt (Ici_mem_nhds (ha.trans_le hq.1))
        ).continuousAt.continuousWithinAt
    · rw [h]
      refine (continuousWithinAt_Iio_iff_Iic.1 ?_).mono fun y hy => hy.2
      unfold ContinuousWithinAt; rw [hval0]; exact hl0
  refine ⟨c1, c0.sub (continuousOn_id.mul c1), fun q hq => ?_⟩
  have hq0 : q ∈ Ico 0 (pStarS ρ) := ⟨ha.le.trans hq.1, hq.2⟩
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have := ((hd0 q hq0).sub (hid.mul (hd1 q hq0))).mono (Ici_subset_Ici.2 hq0.1)
  unfold sigS
  refine this.congr_deriv ?_
  simp only [sigSD]; ring

/-- `D = E¹_S − E^{1,A}_A` is continuous on `[a, p*_S]` (`0 < a`) with right derivative
`slopeS − tslopeA` on `[a, p*_S)`. -/
theorem D_regular {a : ℝ} (ha : 0 < a) :
    ContinuousOn (D ρ) (Icc a (pStarS ρ)) ∧
      ∀ q ∈ Ico a (pStarS ρ), HasDerivWithinAt (D ρ) (slopeS ρ q - tslopeA ρ q) (Ici q) q := by
  have hS1 := pStarS_lt_one hρ
  have hDf : D ρ = fun p => E1S ρ p - E1A ρ p := by funext q; simp only [D, V1A, V1S]; ring
  have cA : ContinuousOn (E1A ρ) (Icc a (pStarS ρ)) := fun q hq =>
    (hasDerivAt_E1A_true hSM hρ (ha.trans_le hq.1) (hq.2.trans_lt hS1)).continuousAt
      |>.continuousWithinAt
  refine ⟨by rw [hDf]; exact (sym_regular hSM hρ ha).1.sub cA, fun q hq => ?_⟩
  rw [hDf]
  exact (((hRegS_of_SM hSM ρ hρ q ⟨ha.le.trans hq.1, hq.2⟩).mono
    (Ici_subset_Ici.2 (ha.le.trans hq.1))).sub
    ((hasDerivAt_E1A_true hSM hρ (ha.trans_le hq.1) (hq.2.trans hS1)).hasDerivWithinAt))

/-- **The junction slack in closed form**: at a zero `p̄ ∈ (0, p*_S)` of `D`,
`s(p̄, V⁰_S(p̄)) = σ_S(p̄) [(1 − p̄) E¹_S′ − (b − e)]/Z`. -/
theorem junction_slack_eq {pb : ℝ} (hpb0 : 0 < pb) (hpbS : pb < pStarS ρ) (hD : D ρ pb = 0)
    (hZ : Zq ρ pb ≠ 0) :
    slackM ρ pb (V0S ρ pb) = sigS ρ pb *
      ((1 - pb) * slopeS ρ pb - (E1B ρ pb - E1S ρ pb)) / Zq ρ pb := by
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
  have hS : slopeS ρ pb * Symmetric.Fp ρ (E1S ρ pb) (E0S ρ pb) pb =
      Symmetric.F1 ρ (E1S ρ pb) (E0S ρ pb) pb := by
    simp only [slopeS]; exact div_mul_cancel₀ _ hσ.ne'
  have hGeq : GM ρ pb (V0S ρ pb) = thetaMix 1 ρ pb (E0S ρ pb) (E1S ρ pb) (1 - E1S ρ pb)
      ((1 - E1S ρ pb) - (1 - pb) * slopeA ρ pb) (1 - E1B ρ pb) := by
    simp only [GM, e0M, V1A, V0S, VBar, V1B, hEA]; congr 1; ring
  have hJ1 := NumericalReductions.N7_J1 (b := E1B ρ pb) (dA := slopeA ρ pb) hS
  have hden : (1 - E1S ρ pb - (1 - pb) * slopeA ρ pb) - (1 - E1B ρ pb) ≠ 0 := by
    have : (1 - E1S ρ pb - (1 - pb) * slopeA ρ pb) - (1 - E1B ρ pb) = -Zq ρ pb := by
      simp only [Zq, hEA]; ring
    rw [this]; exact neg_ne_zero.2 hZ
  simp only [slackM]
  rw [hGeq, hJ1]
  simp only [e0M, V1A, V0S, sigS, hEA, Zq, Symmetric.Fp] at hZ hden ⊢
  field_simp
  ring

/-- `G_crit` (as `Gc`) has the right derivative `GcD` at a regular belief. -/
theorem hasDeriv_Gc {q : ℝ} (hq : RegPt ρ q) : HasDerivWithinAt (Gc ρ) (GcD ρ q) (Ici 0) q := by
  have hba : E1B ρ q - E1A ρ q ≠ 0 := (sub_pos.2 (xA_bounds hSM hρ hq.1 hq.2.1).1).ne'
  have he := hasDeriv_e0c hSM hρ hq hba
  have ha := hasDeriv_E1A hSM hρ hq
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  have := he.sub (hid.mul ha)
  unfold Gc
  refine this.congr_deriv ?_
  simp only [GcD]; ring

end Sym

/-! ## The polygon barrier (case `δ < 0`, unscaled) -/

/-- **The polygon barrier** (case `δ < 0`, in unscaled coordinates): the polygon
`K = {0 ≤ s ≤ h_s, s ≤ ℓ (p − p_L)}` (with `h_s = ℓ (p_tl − p_L)`) on the upper branch
(`p ≥ p_K > p*_{BA}`, N4) contains every junction state in its interior, the forward flow leaves
it through the top (`ṡ > 0` at `s = h_s`, `p ∈ [p_tl, p_R]`) and the left side
(`ṡ − ℓ ṗ > 0` at `s = ℓ (p − p_L)`, `p ∈ [p_L, p_tl]`), and `G_M > 0` on it. Then no equilibrium
path randomizes and stops revealing. -/
theorem no_rand_of_poly {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) (hDS : D ρ (pStarS ρ) ≠ 0)
    {pK pL ptl pR hs ℓ : ℝ} (hK : pStarA ρ < pK) (hKL : pK ≤ pL) (hLtl : pL < ptl)
    (hℓ : 0 < ℓ) (htl : hs = ℓ * (ptl - pL))
    (hN4 : ∀ q ∈ Icc pK (pStarS ρ), 0 < Zq ρ q)
    (hJ : ∀ pb ∈ Ico 0 (pStarS ρ), D ρ pb = 0 →
      ptl < pb ∧ pb < pR ∧ 0 < slackM ρ pb (V0S ρ pb) ∧ slackM ρ pb (V0S ρ pb) < hs)
    (htop : ∀ q ∈ Icc ptl pR, 0 < sdotS ρ q hs)
    (hleft : ∀ q ∈ Icc pL ptl, ℓ * ((1 - q) * (ℓ * (q - pL))) < sdotS ρ q (ℓ * (q - pL)))
    (hGM : ∀ q ∈ Icc pL pR, ∀ S, 0 ≤ S → S ≤ hs → S ≤ ℓ * (q - pL) →
      0 < e0c ρ q - q * E1A ρ q - S * (1 + 1 / dsdv ρ q)) : False := by
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t) with hTdef
  set pb := p T with hpbdef
  obtain ⟨hJtl, hJR, hs0pos, hs0lt⟩ := hJ pb ⟨hp0.le, hpTS⟩ hDT
  set PA := pStarA ρ with hPA
  have hE := hP.path
  have hB := hE.belief
  have hS19 := pStarS_lt_19_20 hρ
  have hpb1 : pb < 1 := by linarith
  have hA0 := pStarA_pos hρ
  have hL0 : 0 < pL := hA0.trans (hK.trans_le hKL)
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hppos : ∀ t, 0 < t → 0 < p t := fun t ht => hB.pos_of_G_lt hP.notIR ht
  have hp00 : p 0 = 0 := hB.init
  -- the region `[p_K, p̄]`: regular, N4
  have hreg : ∀ q ∈ Icc pK pb, RegPt ρ q ∧ 0 < Zq ρ q ∧ 0 < E1B ρ q - E1A ρ q := fun q hq =>
    ⟨⟨(hA0.trans (hK.trans_le hq.1)).le, hq.2.trans_lt hpb1, (hK.trans_le hq.1).ne'⟩,
      hN4 q ⟨hq.1, hq.2.trans hpTS.le⟩,
      sub_pos.2 (xA_bounds hSM hρ (hA0.trans (hK.trans_le hq.1)).le (hq.2.trans_lt hpb1)).1⟩
  have hsub0 : Icc pK pb ⊆ Ici 0 := fun y hy => mem_Ici.2 (hA0.trans (hK.trans_le hy.1)).le
  have hX : BranchCont ρ (Icc pK pb) :=
    ⟨fun q hq => (hasDeriv_E1A hSM hρ (hreg q hq).1).continuousWithinAt.mono hsub0,
      fun q hq => (hasDeriv_E1B hSM hρ (hreg q hq).1).continuousWithinAt.mono hsub0,
      fun q hq => (hasDeriv_E0B hSM hρ (hreg q hq).1).continuousWithinAt.mono hsub0,
      fun q hq => (hasDeriv_slopeA hSM hρ (hreg q hq).1).continuousWithinAt.mono hsub0,
      fun q hq => Zq_pos_iff.1 (hreg q hq).2.1⟩
  have hX19 : (19 / 20 : ℝ) < 1 := by norm_num
  have cE1A : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX19
  have hmaps19 : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 (19 / 20) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans (hpTS.trans hS19).le⟩
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) :=
    (hE.v1_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.sub (cE1A.comp cp hmaps19))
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
  have hreg01 : ∀ x, 0 < x → x ≤ T → 0 < p x ∧ p x < 1 := fun x hx hxT =>
    ⟨hppos x hx, (hmaps x ⟨hx.le, hxT⟩).2.trans_lt hpb1⟩
  have hinR : ∀ t ∈ Icc t₁ T, pK ≤ p t → p t ∈ Icc pK pb := fun t ht h =>
    ⟨h, (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩).2⟩
  -- a restart of the hazard at `t₁ > 0` with `p ≥ p_K` needs `G_M ≤ 0` there
  have hnoRestart : 0 < t₁ → pK ≤ p t₁ → GM ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0 hpl
    have hR1 := hreg _ (hinR t₁ ⟨le_rfl, ht₁T⟩ hpl)
    by_contra h2
    push Not at h2
    have hN4 : VBarT ρ (p t₁) < V1B ρ (p t₁) := by
      rw [← ZqT_pos_iff, ZqT_eq hR1.1.2.2]; exact hR1.2.1
    have hQ : 0 < QdT ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hv1eq t₁ ⟨le_rfl, ht₁T⟩, Q_at_indiffT hN4, GMT_eq hR1.1.2.2]
      exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restartT hSM hρ hP (a := t₁ / 2) (by positivity)
      (by linarith) (fun x hx => hreg01 x (by linarith [hx.1]) (hx.2.trans ht₁T))
      (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- `G_M > 0` on `K`, in the `(p, v⁰)` form
  have hGMK : ∀ q ∈ Icc pL pR, q ≤ pb → ∀ v, 0 ≤ slackM ρ q v → slackM ρ q v ≤ hs →
      slackM ρ q v ≤ ℓ * (q - pL) → 0 < GM ρ q v := by
    intro q hq hqb v h0 h1 h2
    have hr := hreg q ⟨hKL.trans hq.1, hqb⟩
    rw [GM_eq_cone hr.2.1.ne' hr.2.2.ne']
    exact hGM q hq _ h0 h1 h2
  -- the mixing phase is nondegenerate: `t₁ < T`
  have hpbK : pb ∈ Icc pK pb := ⟨hKL.trans (hLtl.trans hJtl).le, le_rfl⟩
  have ht₁T' : t₁ < T := by
    refine lt_of_le_of_ne ht₁T fun h => ?_
    have hR1 := hreg pb hpbK
    have hN4 : VBarT ρ (p T) < V1B ρ (p T) := by
      rw [← ZqT_pos_iff, ZqT_eq hR1.1.2.2]; exact hR1.2.1
    have hGpb : 0 < GM ρ pb (V0S ρ pb) := hGMK pb ⟨(hLtl.trans hJtl).le, hJR.le⟩ le_rfl _
      hs0pos.le hs0lt.le (by rw [htl] at hs0lt; nlinarith)
    have hQT : 0 < QdT ρ (p T) (v0 T) (v1 T) := by
      rw [hv1T, Q_at_indiffT hN4, hv0T, GMT_eq hR1.1.2.2]
      exact mul_pos hGpb (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεT, hεΔ⟩ := restartT hSM hρ hP (a := T / 2) (by positivity) (by linarith)
      (fun x hx => hreg01 x (by linarith [hx.1]) hx.2) hΔT hQT
    have hmem : T - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => hεΔ x ⟨by linarith [hx.1],
      hx.2⟩⟩
    have := csInf_le hAbdd hmem
    linarith
  -- the mixing phase where `p ≥ p_K`
  have hGMt : ∀ t ∈ Ico t₁ T, pK ≤ p t → G (p t) = GM ρ (p t) (v0 t) := fun t ht h =>
    G_eq_GM hSM hρ hP (ht₁0.trans ht.1) (hreg _ (hinR t (Ico_subset_Icc_self ht) h)).1
      (Zq_pos_iff.1 (hreg _ (hinR t (Ico_subset_Icc_self ht) h)).2.1) ht.2
      fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackM ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, pK ≤ p t → drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackM, e0M, hE1 t ht0, hE0 t ht0, hGMt t ht h,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, pK ≤ p t → HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t :=
    fun t ht h => by
      have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht h] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, pK ≤ p t → 0 ≤ s t := by
    intro t ht h
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht h] at h1
    have h2 : 0 < 1 - p t := by linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  have hs_deriv : ∀ t ∈ Ico t₁ T, pK ≤ p t →
      HasDerivWithinAt s (sdotS ρ (p t) (s t)) (Ici t) t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hr := hreg _ (hinR t htT h)
    refine slack_deriv hSM hρ hr.1 hr.2.1 ?_ (hpd t ht h) ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE ht.2] with u hu
      have hu0 : 0 ≤ u := ht0.trans hu.1
      have hru := hreg _ (hinR u ⟨ht.1.trans hu.1, hu.2.le⟩ (h.trans (hmono t u ht0 hu.1)))
      exact slackM_eq hru.2.1.ne' hru.2.2.ne'
    · have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGMt t ht h, hv1eq t htT]
      simp only [e0M, V1A]
      ring
    · intro u hu; exact mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
  have hs_cont : ∀ a b, t₁ ≤ a → b ≤ T → pK ≤ p a → ContinuousOn s (Icc a b) := by
    intro a b ha hb hpa
    have hm : ∀ t ∈ Icc a b, p t ∈ Icc pK pb := fun t ht =>
      ⟨hpa.trans (hmono a t (ht₁0.trans ha) ht.1),
        (hmaps t ⟨ht₁0.trans (ha.trans ht.1), ht.2.trans hb⟩).2⟩
    exact hX.cslack (cp.mono (Icc_subset_Icc (ht₁0.trans ha) hb)) hm
      (hP.v0_cont.mono fun t ht => mem_Ici.2 (ht₁0.trans (ha.trans ht.1)))
  -- the first date `t_a ≥ t₁` with `p ≥ p_L`
  obtain ⟨ta, hta, hpta, htacase⟩ : ∃ ta ∈ Icc t₁ T, pL ≤ p ta ∧ (ta = t₁ ∨ p ta = pL) := by
    rcases le_or_gt pL (p t₁) with h | h
    · exact ⟨t₁, ⟨le_rfl, ht₁T⟩, h, Or.inl rfl⟩
    · obtain ⟨tL, htL, hptL⟩ := intermediate_value_Icc ht₁T
        (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨h.le, (hLtl.trans hJtl).le⟩
      exact ⟨tL, htL, hptL.ge, Or.inr hptL⟩
  -- the barrier: the path is in the interior of `K` on `[t_a, T]`
  have hsT : s T = slackM ρ pb (V0S ρ pb) := by change slackM ρ (p T) (v0 T) = _; rw [hv0T]
  have hbar : ∀ t ∈ Icc ta T, s t < hs ∧ s t < ℓ * (p t - pL) := by
    intro t ht
    have ht1 : t₁ ≤ t := hta.1.trans ht.1
    have hpt : pL ≤ p t := hpta.trans (hmono ta t (ht₁0.trans hta.1) ht.1)
    set ψ : ℝ → ℝ := fun u => max (s u - hs) (s u - ℓ * (p u - pL)) with hψ
    have hc1 : ContinuousOn (fun u => s u - hs) (Icc t T) :=
      (hs_cont t T ht1 le_rfl (hKL.trans hpt)).sub continuousOn_const
    have hc2 : ContinuousOn (fun u => s u - ℓ * (p u - pL)) (Icc t T) :=
      (hs_cont t T ht1 le_rfl (hKL.trans hpt)).sub (continuousOn_const.mul
        ((cp.mono (Icc_subset_Icc (ht₁0.trans ht1) le_rfl)).sub continuousOn_const))
    have hψc : ContinuousOn ψ (Icc t T) := hc1.sup hc2
    have hψT : ψ T < 0 := by
      simp only [hψ, max_lt_iff]
      rw [hsT]
      refine ⟨by linarith, ?_⟩
      have : hs < ℓ * (pb - pL) := by rw [htl]; nlinarith
      linarith
    by_contra hge
    have hge' : 0 ≤ ψ t := by
      by_contra hlt
      push Not at hlt
      apply hge
      simp only [hψ, max_lt_iff] at hlt
      exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
    set B := Icc t T ∩ ψ ⁻¹' Ici 0 with hBdef
    have hBcl : IsClosed B := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hge'⟩
    have hBbdd : BddAbove B := ⟨T, fun u hu => hu.1.2⟩
    set t' := sSup B with ht'def
    have ht'B : t' ∈ B := hBcl.csSup_mem hBne hBbdd
    have ht'T : t' < T := by
      refine lt_of_le_of_ne ht'B.1.2 fun h => ?_
      have := ht'B.2
      rw [h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 hψT)
    have hafter : ∀ u ∈ Ioc t' T, ψ u < 0 := by
      intro u hu
      by_contra hle
      push Not at hle
      have := le_csSup hBbdd ⟨⟨ht'B.1.1.trans hu.1.le, hu.2⟩, hle⟩
      linarith [hu.1]
    have ht't : t ≤ t' := ht'B.1.1
    have ht'1 : t₁ ≤ t' := ht1.trans ht't
    have ht'0 : 0 ≤ t' := ht₁0.trans ht'1
    have hpt' : pL ≤ p t' := hpt.trans (hmono t t' (ht₁0.trans ht1) ht't)
    have hψt' : ψ t' = 0 := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt ψ (Ioi t') t' :=
        ((hψc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'T.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'T)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'T] with u hu using (hafter u hu).le)
    have hI : t' ∈ Ico t₁ T := ⟨ht'1, ht'T⟩
    have hpK' : pK ≤ p t' := hKL.trans hpt'
    have hpb' : p t' ≤ pb := hmono t' T ht'0 ht'T.le
    have h1 : s t' - hs ≤ 0 := hψt' ▸ le_max_left _ _
    have h2 : s t' - ℓ * (p t' - pL) ≤ 0 := hψt' ▸ le_max_right _ _
    rcases (max_eq_iff.1 hψt').elim (fun h => Or.inl h.1) (fun h => Or.inr h.1) with htop' | hl'
    · -- on the top: `ṡ > 0`
      have hst : s t' = hs := by linarith
      have hptl : ptl ≤ p t' := by
        have : ℓ * (ptl - pL) ≤ ℓ * (p t' - pL) := by rw [← htl]; linarith
        nlinarith
      have hd' := hs_deriv t' hI hpK'
      rw [hst] at hd'
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd'
        (htop (p t') ⟨hptl, hpb'.trans hJR.le⟩)).and (Ioc_mem_nhdsGT ht'T)).exists
      have := hafter u hu2
      have : s u - hs ≤ ψ u := le_max_left _ _
      linarith
    · -- on the left side: `ṡ − ℓ ṗ > 0`
      have hst : s t' = ℓ * (p t' - pL) := by linarith
      have hpl : p t' ≤ ptl := by
        have : ℓ * (p t' - pL) ≤ ℓ * (ptl - pL) := by rw [← htl, ← hst]; linarith
        nlinarith
      have hd' : HasDerivWithinAt (fun u => s u - ℓ * (p u - pL))
          (sdotS ρ (p t') (s t') - ℓ * ((1 - p t') * s t')) (Ici t') t' :=
        ((hs_deriv t' hI hpK').sub (((hpd t' hI hpK').sub_const pL).const_mul ℓ))
      have hpos : 0 < sdotS ρ (p t') (s t') - ℓ * ((1 - p t') * s t') := by
        rw [hst]; linarith [hleft (p t') ⟨hpt', hpl⟩]
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hpos).and
        (Ioc_mem_nhdsGT ht'T)).exists
      have := hafter u hu2
      have : s u - ℓ * (p u - pL) ≤ ψ u := le_max_right _ _
      have hu1' : s t' - ℓ * (p t' - pL) < s u - ℓ * (p u - pL) := hu1
      linarith
  rcases htacase with heq | hpL
  · -- the mixing phase starts inside `K`: a restart with `G_M > 0`
    rw [heq] at hpta
    have ht₁pos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁0 fun h0 => ?_
      rw [← h0, hp00] at hpta; linarith
    obtain ⟨hb1, hb2⟩ := hbar t₁ ⟨heq ▸ le_rfl, ht₁T⟩
    have hs0 := hs_nonneg t₁ ⟨le_rfl, ht₁T'⟩ (hKL.trans hpta)
    have hpb' : p t₁ ≤ pb := (hmaps t₁ ⟨ht₁0, ht₁T⟩).2
    have hG := hGMK (p t₁) ⟨hpta, hpb'.trans hJR.le⟩ hpb' (v0 t₁) hs0 hb1.le hb2.le
    linarith [hnoRestart ht₁pos (hKL.trans hpta)]
  · -- the path enters `[p_L, ·)` at `t_a` with `s ≥ 0 = ℓ (p − p_L)`: outside `K`
    have htaT : ta < T := lt_of_le_of_ne hta.2 fun h => by
      rw [h] at hpL; linarith [hLtl.trans hJtl]
    have hs0 := hs_nonneg ta ⟨hta.1, htaT⟩ (hKL.trans hpta)
    have := (hbar ta ⟨le_rfl, hta.2⟩).2
    rw [hpL, sub_self, mul_zero] at this
    linarith

/-! ## The certificate `RhoXData` -/

/-- The junction factor `Q_J = [(1 − p) E¹_S′ − (b − e_S)]/Z`. -/
def QJ (ρ q : ℝ) : ℝ := ((1 - q) * slopeS ρ q - (E1B ρ q - E1S ρ q)) / Zq ρ q

/-- **The ρ_x certificate**, with exact reals for its balls. Zero
structure (Z1, Z2, `D(u) > 0`), the constants (C1) on `[u, p*_S]` and at `p*_S` (with
`ε = E^{1,A}_A(p*_S) − e¹_*`), the coefficients (C2) on `[p_K, p*_S]`, and the polygon
inequalities (K) in the scaled coordinates `X = (p − p*_S)/ε`, `Y = s/ε`. True slopes
(`tslopeA`) where the certificate's cells could contain `p*_{BA}` (none do: `p_K > p*_{BA}`, asserted by
the certificate). `φ_bd`, `γ_bd` are stated as `Φ(p*_S) = c ε` with `c ∈ [φl, φh]` (resp. `G_crit`),
which holds for either sign of `ε`: the certificate encloses `∂_a PhiN5` (resp. `N_a/(b − a)`) at every
`a` between `e¹_*` and `a(p*_S)`, and by identity (X2) and the mean value theorem in `a` the
quotient `Φ(p*_S)/ε` is one of these values (any `c` works when `ε = 0`). -/
structure RhoXData (ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh
    Ql Qh : ℝ) : Prop where
  u0_pos : 0 < u0
  u0_lt : u0 < u
  u_lt : u < pStarS ρ
  D_ne : ∀ q ∈ Icc 0 u0, D ρ q ≠ 0
  D_neg_deriv : ∀ q ∈ Ico u0 (pStarS ρ), slopeS ρ q - tslopeA ρ q < 0
  D_u_pos : 0 < D ρ u
  pK_gt : pStarA ρ < pK
  pK_le : pK ≤ u
  pK_ok : ∀ ε, 0 < ε → ε ≤ (pStarS ρ - u) * (-dl) → pK ≤ pStarS ρ + ε * XL
  N4 : ∀ q ∈ Icc pK (pStarS ρ), 0 < Zq ρ q
  kl_pos : 0 < kl
  k_bd : ∀ q ∈ Icc pK (pStarS ρ), kl ≤ dsdv ρ q ∧ dsdv ρ q ≤ kh
  fl_pos : 0 < fl
  f_bd : ∀ q ∈ Icc pK (pStarS ρ), fl ≤ PhiD ρ q ∧ PhiD ρ q ≤ fh
  g_bd : ∀ q ∈ Icc pK (pStarS ρ), gl ≤ GcD ρ q ∧ GcD ρ q ≤ gh
  H_bd : ∀ q ∈ Icc pK (pStarS ρ), ∀ S ∈ Icc 0 ((pStarS ρ - u) * (-dl) * h),
    Hl ≤ Hc ρ q S ∧ Hc ρ q S ≤ Hh
  φ_bd : ∃ c ∈ Icc φl φh, PhiA ρ (pStarS ρ) = c * (E1A ρ (pStarS ρ) - (critS ρ).1)
  γ_bd : ∃ c ∈ Icc γl γh, Gc ρ (pStarS ρ) = c * (E1A ρ (pStarS ρ) - (critS ρ).1)
  dD_bd : ∀ q ∈ Ico u (pStarS ρ), dl ≤ slopeS ρ q - tslopeA ρ q ∧ slopeS ρ q - tslopeA ρ q ≤ dh
  dh_neg : dh < 0
  σ_bd : ∀ q ∈ Ico u (pStarS ρ), σl ≤ sigSD ρ q ∧ sigSD ρ q ≤ σh
  Q_bd : ∀ q ∈ Ico u (pStarS ρ), Ql ≤ QJ ρ q ∧ QJ ρ q ≤ Qh
  XL_lt : XL < Xtl
  Xtl_lt : Xtl < XR
  XR_neg : XR < 0
  h_pos : 0 < h
  ℓ_pos : 0 < ℓ
  Xtl_eq : Xtl = XL + h / ℓ
  top : ∀ k ∈ Icc kl kh, ∀ φ ∈ Icc φl φh, ∀ f ∈ Icc fl fh, ∀ X ∈ Icc Xtl XR, ∀ H ∈ Icc Hl Hh,
    0 < -k * (φ + f * X) + H * h
  left1 : ∀ φ ∈ Icc φl φh, ∀ f ∈ Icc fl fh, φ + f * Xtl < 0
  left2 : ∀ q ∈ Icc pK (pStarS ρ), ∀ H ∈ Icc Hl Hh, 0 < H - ℓ * (1 - q)
  right : ∀ φ ∈ Icc φl φh, ∀ f ∈ Icc fl fh, 0 < φ + f * XR
  GMc : ∀ γ ∈ Icc γl γh, ∀ g ∈ Icc gl gh, ∀ X ∈ Icc XL XR, ∀ k ∈ Icc kl kh,
    0 < γ + g * X - h * (1 + 1 / k)
  J : ∀ d ∈ Icc dl dh, ∀ σ ∈ Icc σl σh, ∀ Q ∈ Icc Ql Qh,
    Xtl < 1 / d ∧ 1 / d < XR ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < h

/-- `ρ` carries a ρ_x certificate. -/
def RhoXCert (ρ : ℝ) : Prop :=
  ∃ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh : ℝ,
    RhoXData ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh

/-- The average slope of `f` over `[a, b]` lies in the range of its right derivative. -/
theorem avg_slope {f f' : ℝ → ℝ} {a b m M : ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ico a b, HasDerivWithinAt f (f' x) (Ici x) x)
    (hm : ∀ x ∈ Ico a b, m ≤ f' x ∧ f' x ≤ M) : ∃ c ∈ Icc m M, f b - f a = c * (b - a) := by
  have h1 := ge_of_rderiv_ge hab.le hf hd fun x hx => (hm x hx).1
  have h2 := le_of_rderiv_le hab.le hf hd fun x hx => (hm x hx).2
  have hba : 0 < b - a := by linarith
  refine ⟨(f b - f a) / (b - a), ⟨?_, ?_⟩, by field_simp⟩
  · rw [le_div_iff₀ hba]; linarith
  · rw [div_le_iff₀ hba]; linarith

theorem RhoXData.no_rand {ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh
    Ql Qh : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hd : RhoXData ρ u0 u pK XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh)
    (hδ : D ρ (pStarS ρ) ≠ 0) (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  set pS := pStarS ρ with hpSdef
  have hS1 : pS < 1 := pStarS_lt_one hρ
  have hu0 := hd.u0_pos
  obtain ⟨cD, dD⟩ := D_regular hSM hρ hu0
  -- `D` is decreasing on `[u0, p*_S]`
  have hDdec : ∀ a b, u0 ≤ a → a ≤ b → b ≤ pS → D ρ b ≤ D ρ a := by
    intro a b ha hab hb
    have := le_of_rderiv_le (c := 0) hab (cD.mono (Icc_subset_Icc ha hb))
      (fun x hx => dD x ⟨ha.trans hx.1, hx.2.trans_le hb⟩)
      fun x hx => (hd.D_neg_deriv x ⟨ha.trans hx.1, hx.2.trans_le hb⟩).le
    linarith
  -- zeros of `D` on `[0, p*_S]` lie in `(u, p*_S]`
  have hzero : ∀ q ∈ Icc 0 pS, D ρ q = 0 → u < q := by
    intro q hq hD
    by_contra hle
    push Not at hle
    rcases le_or_gt q u0 with h1 | h1
    · exact hd.D_ne q ⟨hq.1, h1⟩ hD
    · have := hDdec q u h1.le hle hd.u_lt.le
      linarith [hd.D_u_pos]
  rcases lt_or_gt_of_ne hδ with hneg | hpos
  swap
  · -- `δ > 0`: no zero of `D`
    refine no_rand_of_noZero hSM hρ (fun q hq hD => ?_) hP hrand hstop
    have hu := hzero q hq hD
    have := hDdec q pS (hd.u0_lt.le.trans hu.le) hq.2 le_rfl
    linarith
  -- `δ < 0`: the polygon in the coordinates scaled by `ε = −δ`
  have hE1SpS : E1S ρ pS = (critS ρ).1 := by simp [E1S, hpSdef]
  have hDpS : D ρ pS = (critS ρ).1 - E1A ρ pS := by
    simp only [D, V1A, V1S, hE1SpS]; ring
  set ε := E1A ρ pS - (critS ρ).1 with hε
  have hεpos : 0 < ε := by linarith
  have hεD : D ρ pS = -ε := by rw [hDpS]; ring
  have hPA := hd.pK_gt
  have hA0 := pStarA_pos hρ
  have hKu := hd.pK_le
  -- `ε ≤ (p*_S − u) |d_l|`, hence `p_K ≤ p_L`
  have hεle : ε ≤ (pS - u) * (-dl) := by
    obtain ⟨c, hc, hceq⟩ := avg_slope hd.u_lt (cD.mono (Icc_subset_Icc hd.u0_lt.le le_rfl))
      (fun x hx => dD x ⟨hd.u0_lt.le.trans hx.1, hx.2⟩) fun x hx => hd.dD_bd x hx
    have : -ε - D ρ u = c * (pS - u) := by rw [← hεD]; exact hceq
    nlinarith [hd.D_u_pos, hc.1, hd.u_lt]
  set pL := pS + ε * XL with hpL
  set ptl := pS + ε * Xtl with hptl
  set pR := pS + ε * XR with hpR
  set hs := ε * h with hhs
  have hKL : pK ≤ pL := hd.pK_ok ε hεpos hεle
  have hLtl : pL < ptl := by simp only [hpL, hptl]; nlinarith [hd.XL_lt]
  have htl : hs = ℓ * (ptl - pL) := by
    have hℓ0 : ℓ ≠ 0 := hd.ℓ_pos.ne'
    simp only [hhs, hptl, hpL, hd.Xtl_eq]; field_simp; ring
  have hpLS : pL < pS := by simp only [hpL]; nlinarith [hd.XL_lt, hd.Xtl_lt, hd.XR_neg]
  have hptlS : ptl < pS := by simp only [hptl]; nlinarith [hd.Xtl_lt, hd.XR_neg]
  have hpRS : pR < pS := by simp only [hpR]; nlinarith [hd.XR_neg]
  have hregK : ∀ y ∈ Icc pK pS, RegPt ρ y := fun y hy =>
    ⟨(hA0.trans (hPA.trans_le hy.1)).le, hy.2.trans_lt hS1, (hPA.trans_le hy.1).ne'⟩
  have hsubK : ∀ q, pK ≤ q → Icc q pS ⊆ Ici 0 := fun q hq y hy =>
    mem_Ici.2 (hA0.trans (hPA.trans_le (hq.trans hy.1))).le
  have hbaK : ∀ y ∈ Icc pK pS, E1B ρ y - E1A ρ y ≠ 0 := fun y hy =>
    (sub_pos.2 (xA_bounds hSM hρ (hregK y hy).1 (hregK y hy).2.1).1).ne'
  -- average slopes of `Φ` and `G_crit` towards `p*_S`
  have hPhi_avg : ∀ q, pK ≤ q → q < pS → ∃ f ∈ Icc fl fh, PhiA ρ pS - PhiA ρ q = f * (pS - q) :=
    fun q hq hqS => avg_slope hqS
      (fun y hy => (hasDeriv_PhiA hSM hρ (hregK y ⟨hq.trans hy.1, hy.2⟩)).continuousWithinAt.mono
        (hsubK q hq))
      (fun y hy => (hasDeriv_PhiA hSM hρ (hregK y ⟨hq.trans hy.1, hy.2.le⟩)).mono
        (Ici_subset_Ici.2 (hsubK q hq ⟨hy.1, hy.2.le⟩)))
      fun y hy => hd.f_bd y ⟨hq.trans hy.1, hy.2.le⟩
  have hGc_avg : ∀ q, pK ≤ q → q < pS → ∃ g ∈ Icc gl gh, Gc ρ pS - Gc ρ q = g * (pS - q) :=
    fun q hq hqS => avg_slope hqS
      (fun y hy => (hasDeriv_Gc hSM hρ (hregK y ⟨hq.trans hy.1, hy.2⟩)).continuousWithinAt.mono
        (hsubK q hq))
      (fun y hy => (hasDeriv_Gc hSM hρ (hregK y ⟨hq.trans hy.1, hy.2.le⟩)).mono
        (Ici_subset_Ici.2 (hsubK q hq ⟨hy.1, hy.2.le⟩)))
      fun y hy => hd.g_bd y ⟨hq.trans hy.1, hy.2.le⟩
  set φ0 := PhiA ρ pS / ε with hφ0
  set γ0 := Gc ρ pS / ε with hγ0
  have hεne : ε ≠ 0 := hεpos.ne'
  have hφ0b : φ0 ∈ Icc φl φh := by
    obtain ⟨c, hc, hceq⟩ := hd.φ_bd
    have hceq' : PhiA ρ pS = c * ε := hceq
    have : φ0 = c := by rw [hφ0, hceq', mul_div_assoc, div_self hεne, mul_one]
    rwa [this]
  have hγ0b : γ0 ∈ Icc γl γh := by
    obtain ⟨c, hc, hceq⟩ := hd.γ_bd
    have hceq' : Gc ρ pS = c * ε := hceq
    have : γ0 = c := by rw [hγ0, hceq', mul_div_assoc, div_self hεne, mul_one]
    rwa [this]
  have hHrange : ∀ S, 0 ≤ S → S ≤ hs → S ∈ Icc 0 ((pS - u) * (-dl) * h) := fun S h0 h1 =>
    ⟨h0, h1.trans (by simp only [hhs]; exact mul_le_mul_of_nonneg_right hεle hd.h_pos.le)⟩
  -- `Φ(q) = ε (φ₀ + f X)` and `G_crit(q) = ε (γ₀ + g X)`, `X = (q − p*_S)/ε`
  have hPhiX : ∀ q f, PhiA ρ pS - PhiA ρ q = f * (pS - q) →
      PhiA ρ q = ε * (φ0 + f * ((q - pS) / ε)) := by
    intro q f hf; simp only [hφ0]; field_simp; linarith
  have hGcX : ∀ q g, Gc ρ pS - Gc ρ q = g * (pS - q) →
      Gc ρ q = ε * (γ0 + g * ((q - pS) / ε)) := by
    intro q g hg; simp only [hγ0]; field_simp; linarith
  refine no_rand_of_poly hSM hρ hP hrand hstop hδ (pR := pR)
    hPA hKL hLtl hd.ℓ_pos htl hd.N4 ?_ ?_ ?_ ?_
  · -- the junction lies inside `K`
    intro pb hpb hD
    have hu := hzero pb ⟨hpb.1, hpb.2.le⟩ hD
    have hpbK : pb ∈ Icc pK pS := ⟨hKu.trans hu.le, hpb.2.le⟩
    obtain ⟨d, hdb, hdeq⟩ := avg_slope hpb.2
      (cD.mono (Icc_subset_Icc (hd.u0_lt.le.trans hu.le) le_rfl))
      (fun x hx => dD x ⟨hd.u0_lt.le.trans (hu.le.trans hx.1), hx.2⟩)
      fun x hx => hd.dD_bd x ⟨hu.le.trans hx.1, hx.2⟩
    obtain ⟨-, hc1, -⟩ := sym_regular hSM hρ hu0
    obtain ⟨-, hsc, hsd⟩ := sym_regular hSM hρ hu0
    obtain ⟨σ, hσb, hσeq⟩ := avg_slope hpb.2
      (hsc.mono (Icc_subset_Icc (hd.u0_lt.le.trans hu.le) le_rfl))
      (fun x hx => hsd x ⟨hd.u0_lt.le.trans (hu.le.trans hx.1), hx.2⟩)
      fun x hx => hd.σ_bd x ⟨hu.le.trans hx.1, hx.2⟩
    have hQb := hd.Q_bd pb ⟨hu.le, hpb.2⟩
    obtain ⟨hJ1, hJ2, hJ3, hJ4⟩ := hd.J d hdb σ hσb (QJ ρ pb) hQb
    have hd0 : d < 0 := hdb.2.trans_lt hd.dh_neg
    have hgap : 0 < pS - pb := by linarith [hpb.2]
    have hXJ : (pb - pS) / ε = 1 / d := by
      rw [hD, hεD] at hdeq
      rw [div_eq_div_iff hεne hd0.ne]
      linear_combination hdeq
    have hsig : sigS ρ pb = ε * (1 / d) * σ := by
      have h0 := sigS_pS (ρ := ρ) hρ
      have hc : ε * ((pb - pS) / ε) = pb - pS := by field_simp
      rw [← hXJ, hc]
      linear_combination h0 - hσeq
    have hZ := hd.N4 pb hpbK
    have hs0 : slackM ρ pb (V0S ρ pb) = ε * (1 / d * σ * QJ ρ pb) := by
      rw [junction_slack_eq hSM hρ (hA0.trans (hPA.trans_le hpbK.1)) hpb.2 hD hZ.ne', hsig]
      simp only [QJ]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have : Xtl < (pb - pS) / ε := hXJ ▸ hJ1
      rw [lt_div_iff₀ hεpos] at this
      simp only [hptl]; linarith
    · have : (pb - pS) / ε < XR := hXJ ▸ hJ2
      rw [div_lt_iff₀ hεpos] at this
      simp only [hpR]; linarith
    · rw [hs0]; exact mul_pos hεpos hJ3
    · rw [hs0, hhs]; exact mul_lt_mul_of_pos_left hJ4 hεpos
  · -- the top: `ṡ > 0` at `s = ε h`
    intro q hq
    have hqK : q ∈ Icc pK pS := ⟨hKL.trans (hLtl.le.trans hq.1), (hq.2.trans hpRS.le)⟩
    have hqS : q < pS := hq.2.trans_lt hpRS
    obtain ⟨f, hfb, hfeq⟩ := hPhi_avg q hqK.1 hqS
    have hX : (q - pS) / ε ∈ Icc Xtl XR := by
      refine ⟨(le_div_iff₀ hεpos).2 ?_, (div_le_iff₀ hεpos).2 ?_⟩
      · have := hq.1; simp only [hptl] at this; linarith
      · have := hq.2; simp only [hpR] at this; linarith
    have hk := hd.k_bd q hqK
    have hH := hd.H_bd q hqK hs (hHrange hs (mul_pos hεpos hd.h_pos).le le_rfl)
    have htop := hd.top (dsdv ρ q) hk φ0 hφ0b f hfb _ hX (Hc ρ q hs) hH
    rw [sdotS_eq_H (hd.N4 q hqK).ne' (hbaK q hqK), hPhiX q f hfeq]
    have : -(dsdv ρ q * (ε * (φ0 + f * ((q - pS) / ε)))) + hs * Hc ρ q hs =
        ε * (-dsdv ρ q * (φ0 + f * ((q - pS) / ε)) + Hc ρ q hs * h) := by
      simp only [hhs]; ring
    rw [this]
    exact mul_pos hεpos htop
  · -- the left side: `ṡ − ℓ ṗ > 0` at `s = ℓ (p − p_L)`
    intro q hq
    have hqK : q ∈ Icc pK pS := ⟨hKL.trans hq.1, hq.2.trans hptlS.le⟩
    have hqS : q < pS := hq.2.trans_lt hptlS
    obtain ⟨f, hfb, hfeq⟩ := hPhi_avg q hqK.1 hqS
    set S := ℓ * (q - pL) with hSdef
    have hS0 : 0 ≤ S := mul_nonneg hd.ℓ_pos.le (by linarith [hq.1])
    have hS1 : S ≤ hs := by
      rw [htl]; exact mul_le_mul_of_nonneg_left (by linarith [hq.2]) hd.ℓ_pos.le
    have hXle : (q - pS) / ε ≤ Xtl := by
      rw [div_le_iff₀ hεpos]; have := hq.2; simp only [hptl] at this; linarith
    have hf0 : 0 < f := hd.fl_pos.trans_le hfb.1
    have hneg : φ0 + f * ((q - pS) / ε) < 0 := by
      have := hd.left1 φ0 hφ0b f hfb
      have := mul_le_mul_of_nonneg_left hXle hf0.le
      linarith
    have hPhineg : PhiA ρ q < 0 := by
      rw [hPhiX q f hfeq]; exact mul_neg_of_pos_of_neg hεpos hneg
    have hk := hd.k_bd q hqK
    have hkpos : 0 < dsdv ρ q := hd.kl_pos.trans_le hk.1
    have hH := hd.H_bd q hqK S (hHrange S hS0 hS1)
    have hl2 := hd.left2 q hqK (Hc ρ q S) hH
    rw [sdotS_eq_H (hd.N4 q hqK).ne' (hbaK q hqK)]
    have h1 : 0 < -(dsdv ρ q * PhiA ρ q) := neg_pos.2 (mul_neg_of_pos_of_neg hkpos hPhineg)
    have h2 : 0 ≤ S * (Hc ρ q S - ℓ * (1 - q)) := mul_nonneg hS0 hl2.le
    have h3 : S * (Hc ρ q S - ℓ * (1 - q)) = S * Hc ρ q S - ℓ * ((1 - q) * S) := by ring
    linarith
  · -- `G_M > 0` on `K`
    intro q hq S hS0 hS1 hS2
    have hqK : q ∈ Icc pK pS := ⟨hKL.trans hq.1, hq.2.trans hpRS.le⟩
    have hqS : q < pS := hq.2.trans_lt hpRS
    obtain ⟨g, hgb, hgeq⟩ := hGc_avg q hqK.1 hqS
    have hX : (q - pS) / ε ∈ Icc XL XR := by
      refine ⟨(le_div_iff₀ hεpos).2 ?_, (div_le_iff₀ hεpos).2 ?_⟩
      · have := hq.1; simp only [hpL] at this; linarith
      · have := hq.2; simp only [hpR] at this; linarith
    have hk := hd.k_bd q hqK
    have hkpos : 0 < dsdv ρ q := hd.kl_pos.trans_le hk.1
    have hG := hd.GMc γ0 hγ0b g hgb _ hX (dsdv ρ q) hk
    have hGc := hGcX q g hgeq
    have h1k : 0 < 1 + 1 / dsdv ρ q := by positivity
    have hle : S * (1 + 1 / dsdv ρ q) ≤ hs * (1 + 1 / dsdv ρ q) :=
      mul_le_mul_of_nonneg_right hS1 h1k.le
    have : e0c ρ q - q * E1A ρ q = Gc ρ q := rfl
    rw [this, hGc]
    have h4 : ε * (γ0 + g * ((q - pS) / ε)) - hs * (1 + 1 / dsdv ρ q) =
        ε * (γ0 + g * ((q - pS) / ε) - h * (1 + 1 / dsdv ρ q)) := by simp only [hhs]; ring
    have h5 := mul_pos hεpos hG
    linarith

end

end RevealingRR.N7b
