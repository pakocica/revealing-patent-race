import RevealingRR.N7bTubeInterface

/-!
# N7(b) by the v0-barrier, stage 1

Proves `N7bT.NoRandVConeRegStatement`: for `ρ > 0`, the stage-1 v0-barrier certificate
`VConeCertReg ρ` excludes equilibrium paths that randomize and then stop revealing. This is N7(b)
in the proof of Proposition 8 `nprop:alleq`; the junction is Proposition 12 (i) `prop:charmix`
(`N7b.junction`), the no-restart step is the argument of the proof of Lemma F.2 (ii)
`lem:postponeRcor` (`N7b.restartT`).

The argument mirrors `N7b.no_rand_of_cone`, without a curve `V⁰_M` (the junction is `p_e = p̄`).
On the last mixing phase `[t₁, T]` take the barrier
`ψ = v⁰ − v⁰_s(p) − m (p − p_v)` (`v⁰_s ∘ p` is continuous on `[0, T]` since `E^{1,A}_A`,
`E^{1,B}_A` are continuous through `p*_{BA}` and `b > a`):
* `ψ(T) < 0` (`entry`, with `v⁰_T = V⁰_S(p̄)` from `junction_lt`);
* at a last zero `t′ < T` of `ψ` with `p(t′) ≥ p_v`:
  - if `p(t′) > 0`, the right derivative of `ψ` is `crossVT > 0` (`v̇⁰ = −F_v` from
    `IsEqPath.v0_deriv` with `G = G_M` (`G_eq_GM`), `d/dt v⁰_s(p) = (v⁰_s)′ ṗ` (`hasDeriv_v0s`,
    the region is off `p*_{BA}`), `ṗ = (1 − p) s`); at `p = p_v > 0` this is the vertex case;
  - if `p(t′) = 0` (so `p_v = 0`), the slack `s = k ψ = 0` contradicts `s = E⁰(0) − G(0) > 0`
    (`IsEqPath.notIR`);
  so `ψ < 0` wherever `p ≥ p_v` on `[t₁, T]` (`hbar` below). Then:
* if `p(t₁) < p_v`, at the date where `p = p_v` the slack `s = k ψ` is `< 0`, but `ṗ ≥ 0`;
* if `p(t₁) ≥ p_v` and `t₁ = 0`, then `p_v = 0` and `s(0) = k ψ(0) < 0`, against `notIR`;
* if `p(t₁) ≥ p_v` and `t₁ > 0`, a restart of the hazard needs `G_M ≤ 0` (`restartT`), but
  `G_M = e⁰_c − q a − s (1 + 1/k)` is decreasing in `v⁰` and positive at the barrier's top
  (`GMtop`), so `G_M > 0` below it.

Fields of `VConeData` used: `pv_nonneg`, `pv_lt`, `entry`, `N4`, `cross`, `GMtop` (and the
regularity `p*_{BA} ∉ [p_v, p̄]` of `VConeCertReg`). Not needed by this argument: `m_pos`,
`slack_pos`, `GM_junction` (implied by `entry` and `GMtop` at `q = p̄`) and `G0` (`G_M` is
decreasing in the slack, so its top end suffices).
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.D4ii
  RevealingRR.N7b

noncomputable section

namespace VCone

/-- `tslopeB = F^{1,B}/F^p` off `p*_{BA}` (the true slope of `N7bTubeInterface.lean`). -/
theorem tslopeB_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : tslopeB ρ q = N7b.slopeB ρ q := by
  simp [tslopeB, hq]

/-- `(v⁰_s)′` with the true slopes (`v0sDT`, `N7bTubeInterface.lean`) is Lean's `v0sD` off
`p*_{BA}` (`d/dt v⁰_s(p)` by `hasDeriv_v0s`). -/
theorem v0sDT_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : v0sDT ρ q = v0sD ρ q := by
  simp only [v0sDT, v0sD, e0cDT, e0cD, e0cNDT, e0cND, tslopeA_eq hq, tslopeB_eq hq]

end VCone

open VCone in
/-- **The v0-barrier excludes randomizing equilibrium paths, stage 1** (N7(b) in the proof of
Proposition 8 `nprop:alleq`). For `ρ > 0`, `VConeCertReg ρ` (`D(p*_S) ≠ 0`, and every zero
`p̄ ∈ [0, p*_S)` of `D` has a v0-barrier `VConeData ρ p̄ p_v m` whose region `[p_v, p̄]` avoids
`p*_{BA}`) gives
`NoRandStop ρ`. Premises consumed: `N7b.junction`, `N7b.junction_lt` (both use `hstop`),
`G_eq_GM`, `restartT`, `slackM_eq`, `GM_eq_cone`, `hasDeriv_v0s`, `IsEqPath.v0_deriv`,
`IsEqPath.notIR`, the stable-manifold theorem `oneDimStableManifoldStatement`. -/
theorem noRandVConeReg : NoRandVConeRegStatement := by
  intro ρ hρ hC p E0 E1 G v0 v1 hP hrand hstop
  have hSM : OneDimStableManifoldStatement := oneDimStableManifoldStatement
  obtain ⟨hDS, hC⟩ := hC
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t)
  set pb := p T
  obtain ⟨pv, m, hd, hreg⟩ := hC pb ⟨hp0.le, hpTS⟩ hDT
  have hE := hP.path
  have hB := hE.belief
  have hpb19 : pb < 19 / 20 := hpTS.trans (pStarS_lt_19_20 hρ)
  have hpb1 : pb < 1 := by linarith
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hppos : ∀ t, 0 < t → 0 < p t := fun t ht => hB.pos_of_G_lt hP.notIR ht
  have hp00 : p 0 = 0 := hB.init
  -- the region `[p_v, p̄]`: regular (off `p*_{BA}`), `b > a`, N4, `k > 0`
  have hne : ∀ q ∈ Icc pv pb, q ≠ pStarA ρ := fun q hq h => hreg (h ▸ hq)
  have hR0 : ∀ q ∈ Icc pv pb, q ∈ Icc 0 pb := fun q hq => ⟨hd.pv_nonneg.trans hq.1, hq.2⟩
  have hRP : ∀ q ∈ Icc pv pb, RegPt ρ q := fun q hq =>
    ⟨(hR0 q hq).1, hq.2.trans_lt hpb1, hne q hq⟩
  have hba : ∀ q ∈ Icc 0 pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (xA_bounds hSM hρ hq.1 (hq.2.trans_lt hpb1)).1
  have hZ : ∀ q ∈ Icc pv pb, 0 < Zq ρ q := fun q hq => by
    have := hd.N4 q hq; rwa [ZqT_eq (hne q hq)] at this
  have hk : ∀ q ∈ Icc pv pb, 0 < dsdv ρ q := fun q hq => div_pos (hba q (hR0 q hq)) (hZ q hq)
  have hsl : ∀ q ∈ Icc pv pb, ∀ v, slackM ρ q v = dsdv ρ q * (v - v0s ρ q) := fun q hq _ =>
    slackM_eq (hZ q hq).ne' (hba q (hR0 q hq)).ne'
  -- `G_M > 0` below the barrier's top (`G_M` is decreasing in `v⁰`; `GMtop`)
  have hGMreg : ∀ q ∈ Icc pv pb, ∀ v, v ≤ vTop ρ m pv q → 0 < GM ρ q v := by
    intro q hq v hv
    have hkq := hk q hq
    have hk0 : dsdv ρ q ≠ 0 := hkq.ne'
    have hv' : v - v0s ρ q ≤ m * (q - pv) := by simp only [vTop] at hv; linarith
    have h1 : slackM ρ q v * (1 + 1 / dsdv ρ q) ≤ m * (q - pv) * (dsdv ρ q + 1) := by
      rw [hsl q hq v]
      have : dsdv ρ q * (v - v0s ρ q) * (1 + 1 / dsdv ρ q) = (v - v0s ρ q) * (dsdv ρ q + 1) := by
        field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hv' (by linarith)
    have h2 := hd.GMtop q hq
    rw [dsdvT_eq (hne q hq)] at h2
    rw [GM_eq_cone (hZ q hq).ne' (hba q (hR0 q hq)).ne']
    linarith
  -- continuity on `[0, T]` (the branch is continuous through `p*_{BA}`)
  have hX : (19 / 20 : ℝ) < 1 := by norm_num
  have cE1A : ContinuousOn (E1A ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 0 hX
  have cE1B : ContinuousOn (E1B ρ) (Icc 0 (19 / 20)) := xA_coord_contOn hSM hρ 1 hX
  have hmaps19 : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 (19 / 20) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans hpb19.le⟩
  have cp : ContinuousOn p (Icc 0 T) := hB.cont.mono Icc_subset_Ici_self
  have cA : ContinuousOn (fun t => E1A ρ (p t)) (Icc 0 T) := cE1A.comp cp hmaps19
  have cBt : ContinuousOn (fun t => E1B ρ (p t)) (Icc 0 T) := cE1B.comp cp hmaps19
  have cv0 : ContinuousOn v0 (Icc 0 T) := hP.v0_cont.mono Icc_subset_Ici_self
  have cv0s : ContinuousOn (fun t => v0s ρ (p t)) (Icc 0 T) := by
    have cN : ContinuousOn (fun t => e0cN ρ (p t)) (Icc 0 T) :=
      (((cA.pow 2).div_const 2).sub (continuousOn_const.mul (continuousOn_const.sub cA))).sub
        ((cp.mul cA).mul (continuousOn_const.sub cBt))
    exact (continuousOn_const.sub cA).sub
      (cN.div (cBt.sub cA) fun t ht => (hba _ (hmaps t ht)).ne')
  set ψ : ℝ → ℝ := fun t => v0 t - v0s ρ (p t) - m * (p t - pv) with hψdef
  have cψ : ContinuousOn ψ (Icc 0 T) :=
    (cv0.sub cv0s).sub (continuousOn_const.mul (cp.sub continuousOn_const))
  have cΔ : ContinuousOn (fun s => v1 s - V1A ρ (p s)) (Icc 0 T) :=
    (hE.v1_cont.mono Icc_subset_Ici_self).sub (continuousOn_const.sub cA)
  have hΔT : v1 T - V1A ρ (p T) = 0 := by rw [hv1T]; ring
  -- `t₁`: the start of the last mixing phase
  set A := {t | t ∈ Icc 0 T ∧ ∀ x ∈ Icc t T, v1 x - V1A ρ (p x) = 0}
  have hTA : T ∈ A :=
    ⟨⟨hTpos.le, le_rfl⟩, fun x hx => by rw [le_antisymm hx.2 hx.1]; exact hΔT⟩
  have hAne : A.Nonempty := ⟨T, hTA⟩
  have hAbdd : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set t₁ := sInf A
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
  have hpin : ∀ t ∈ Icc t₁ T, pv ≤ p t → p t ∈ Icc pv pb := fun t ht h =>
    ⟨h, (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩).2⟩
  -- a restart of the hazard at `t₁ > 0` needs `G_M ≤ 0` there (`restartT`)
  have hnoRestart : 0 < t₁ → pv ≤ p t₁ → GM ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0 hpl
    have hq := hpin t₁ ⟨le_rfl, ht₁T⟩ hpl
    rw [← GMT_eq (hne _ hq)]
    by_contra h2
    push Not at h2
    have hN4 : VBarT ρ (p t₁) < V1B ρ (p t₁) := ZqT_pos_iff.1 (hd.N4 _ hq)
    have hQ : 0 < QdT ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hv1eq t₁ ⟨le_rfl, ht₁T⟩, Q_at_indiffT hN4]; exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restartT hSM hρ hP (a := t₁ / 2) (by positivity)
      (by linarith) (fun x hx => hreg01 x (by linarith [hx.1]) (hx.2.trans ht₁T))
      (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- the mixing phase on `[t₁, T)` where `p ≥ p_v`
  have hGM : ∀ t ∈ Ico t₁ T, pv ≤ p t → G (p t) = GM ρ (p t) (v0 t) := fun t ht h =>
    G_eq_GM hSM hρ hP (ht₁0.trans ht.1) (hRP _ (hpin t (Ico_subset_Icc_self ht) h))
      (Zq_pos_iff.1 (hZ _ (hpin t (Ico_subset_Icc_self ht) h))) ht.2
      fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackM ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, pv ≤ p t → drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackM, e0M, hE1 t ht0, hE0 t ht0, hGM t ht h,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, pv ≤ p t → HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t :=
    fun t ht h => by
      have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht h] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, pv ≤ p t → 0 ≤ s t := by
    intro t ht h
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht h] at h1
    have h2 : 0 < 1 - p t := by linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  -- at `p = 0` the slack is `E⁰(0) − G(0) > 0` (`IsEqPath.notIR`)
  have hs_zero : ∀ t ∈ Ico t₁ T, pv ≤ p t → p t = 0 → 0 < s t := by
    intro t ht h h0
    have hdr := hdrift t ht h
    simp only [drift, h0, sub_zero, one_mul, zero_mul] at hdr
    have := hP.notIR
    linarith
  -- the slack in terms of the barrier: `s = k (v⁰ − v⁰_s) = k (ψ + m (p − p_v))`
  have hsψ : ∀ t ∈ Icc t₁ T, pv ≤ p t → s t = dsdv ρ (p t) * (ψ t + m * (p t - pv)) := by
    intro t ht h
    change slackM ρ (p t) (v0 t) =
      dsdv ρ (p t) * ((v0 t - v0s ρ (p t) - m * (p t - pv)) + m * (p t - pv))
    rw [hsl _ (hpin t ht h)]
    ring
  -- the right derivative of the barrier function `ψ`
  have hψd : ∀ t ∈ Ico t₁ T, pv ≤ p t → HasDerivWithinAt ψ
      (-FvT ρ (p t) (v0 t) - (v0sD ρ (p t) + m) * ((1 - p t) * s t)) (Ici t) t := by
    intro t ht h
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hq := hpin t htT h
    have hv0d : HasDerivWithinAt v0 (-FvT ρ (p t) (v0 t)) (Ici t) t := by
      have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGM t ht h, hv1eq t htT, ← GMT_eq (hne _ hq)]
      simp only [FvT, e0M, V1A]
      ring
    have hpnn : MapsTo p (Ici t) (Ici 0) := fun u hu =>
      mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
    have hv0s := (hasDeriv_v0s hSM hρ (hRP _ hq) (hba _ (hR0 _ hq)).ne').comp t (hpd t ht h) hpnn
    exact ((hv0d.sub hv0s).sub (((hpd t ht h).sub_const pv).const_mul m)).congr_deriv (by ring)
  have hψT : ψ T < 0 := by
    change v0 T - v0s ρ pb - m * (pb - pv) < 0
    rw [hv0T]
    linarith [hd.entry]
  -- the barrier: `ψ < 0` on `[t₁, T]` wherever `p ≥ p_v`
  have hbar : ∀ t ∈ Icc t₁ T, pv ≤ p t → ψ t < 0 := by
    intro t ht hpt
    by_contra hge
    push Not at hge
    have ht0 : 0 ≤ t := ht₁0.trans ht.1
    have hψc : ContinuousOn ψ (Icc t T) := cψ.mono (Icc_subset_Icc ht0 le_rfl)
    set B := Icc t T ∩ ψ ⁻¹' Ici 0
    have hBcl : IsClosed B := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hge⟩
    have hBbdd : BddAbove B := ⟨T, fun u hu => hu.1.2⟩
    set t' := sSup B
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
    have ht'I : t' ∈ Ico t₁ T := ⟨ht.1.trans ht't, ht'T⟩
    have hψt' : ψ t' = 0 := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt ψ (Ioi t') t' :=
        ((hψc.mono (Icc_subset_Icc ht't le_rfl)) t' ⟨le_rfl, ht'T.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'T)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'T] with u hu using (hafter u hu).le)
    have hpt' : pv ≤ p t' := hpt.trans (hmono t t' ht0 ht't)
    have hq' := hpin t' (Ico_subset_Icc_self ht'I) hpt'
    rcases (hB.nonneg t' (mem_Ici.2 (ht0.trans ht't))).lt_or_eq with hp' | hp'
    · -- `p > 0`: the barrier is crossed upwards (`cross`; at `p = p_v` the vertex)
      have hv0t' : v0 t' = vTop ρ m pv (p t') := by
        have : v0 t' - v0s ρ (p t') - m * (p t' - pv) = 0 := hψt'
        simp only [vTop]
        linarith
      have hval : -FvT ρ (p t') (v0 t') - (v0sD ρ (p t') + m) * ((1 - p t') * s t') =
          crossVT ρ m pv (p t') := by
        change -FvT ρ (p t') (v0 t') -
            (v0sD ρ (p t') + m) * ((1 - p t') * slackM ρ (p t') (v0 t')) = _
        rw [hv0t', ← slackMT_eq (hne _ hq'), ← v0sDT_eq (hne _ hq')]
        rfl
      have hd' := (hψd t' ht'I hpt').congr_deriv hval
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' (hd.cross _ hq' hp')).and
        (Ioc_mem_nhdsGT ht'T)).exists
      have := hafter u hu2
      linarith
    · -- `p = 0` (so `p_v = 0`): the slack `k ψ = 0` contradicts `notIR`
      have hpv0 : pv = 0 := le_antisymm (by linarith) hd.pv_nonneg
      have h1 := hs_zero t' ht'I hpt' hp'.symm
      have h2 : s t' = 0 := by
        rw [hsψ t' (Ico_subset_Icc_self ht'I) hpt', hψt', ← hp', hpv0]
        ring
      linarith
  rcases le_or_gt pv (p t₁) with hI | hII
  · have hψ1 := hbar t₁ ⟨le_rfl, ht₁T⟩ hI
    have hq := hpin t₁ ⟨le_rfl, ht₁T⟩ hI
    rcases ht₁0.lt_or_eq with hpos | h0
    · -- the mixing phase starts below the barrier's top: a restart with `G_M > 0`
      have hv : v0 t₁ ≤ vTop ρ m pv (p t₁) := by
        have : v0 t₁ - v0s ρ (p t₁) - m * (p t₁ - pv) < 0 := hψ1
        simp only [vTop]
        linarith
      linarith [hnoRestart hpos hI, hGMreg _ hq _ hv]
    · -- `t₁ = 0`: `p = 0 = p_v`, and the slack `k ψ < 0` contradicts `notIR`
      have hp1 : p t₁ = 0 := by rw [← h0]; exact hp00
      have hpv0 : pv = 0 := le_antisymm (by linarith) hd.pv_nonneg
      have ht₁I : t₁ ∈ Ico t₁ T := ⟨le_rfl, by rw [← h0]; exact hTpos⟩
      have h1 := hs_zero t₁ ht₁I hI hp1
      have h2 := hsψ t₁ ⟨le_rfl, ht₁T⟩ hI
      have hz : p t₁ - pv = 0 := by rw [hp1, hpv0]; ring
      rw [hz, mul_zero, add_zero] at h2
      have h3 : s t₁ < 0 := by rw [h2]; exact mul_neg_of_pos_of_neg (hk _ hq) hψ1
      linarith
  · -- the path enters the region from below, at `p = p_v > 0`: there `s = k ψ < 0`
    obtain ⟨tv, htv, hptv⟩ : ∃ tv ∈ Icc t₁ T, p tv = pv :=
      intermediate_value_Icc ht₁T (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨hII.le, hd.pv_lt.le⟩
    have htvT : tv < T := lt_of_le_of_ne htv.2 fun h => by
      rw [h] at hptv
      exact hd.pv_lt.ne' hptv
    have htvI : tv ∈ Ico t₁ T := ⟨htv.1, htvT⟩
    have hψv := hbar tv htv hptv.ge
    have hs0 := hs_nonneg tv htvI hptv.ge
    have h2 := hsψ tv htv hptv.ge
    rw [hptv, sub_self, mul_zero, add_zero] at h2
    have h3 : s tv < 0 := by
      rw [h2]; exact mul_neg_of_pos_of_neg (hk pv ⟨le_rfl, hd.pv_lt.le⟩) hψv
    linarith

end

end RevealingRR.N7bT
