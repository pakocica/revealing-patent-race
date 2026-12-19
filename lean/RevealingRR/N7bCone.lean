import RevealingRR.N7bSource

/-!
# N7(b), analytic part IV: the cone certificate just above `ρ_I`

The cone certificate certifies N7(b) on
`[0.1706, 0.1827] ∩ {Δ_I ≤ 0}`, where the barrier strip fails (the critical point of the mixing
system tends to `p = 0` as `ρ ↓ ρ_I`). It uses the cone `{0 ≤ s ≤ m p, p ≤ p₁}` in the coordinates
`(p, s)`: on the ray `s = m p`,
`d/dt (s − m p) = sdotS(p, m p) − m (1 − p)(m p) = −k(p) Φ(0) + p W(p)` (`ray_identity`), with
`k = dsdv > 0` (N4), `Φ(0) ≤ 0` (`N5_sign_at_zero`, since `Δ_I ≤ 0`) and `W > 0` (certified), so
paths cross the ray only upwards.

`ConeCert` lists exactly what the certificate checks, with `W` (`Wc`) and `H` (`Hc`), and `G_M`
on the cone in the form `e⁰_c − p a − S (1 + 1/k)`. Not taken as fields,
because they are Lean theorems: `b > a` and `a < 1` at `p = 0` (`xA_bounds`), and `k > 0` (from
`Z > 0`, `b > a`). `ray_identity` checks `H` against `sdotS` (it is
`sdotS(p, S) = −k Φ(p) + S·H(p, S)`, a field identity).

`no_rand_of_cone`: along the last mixing phase `[t₁, T]` of a randomizing path, `ψ = s − m p` is
`< 0` when `p = p₁` (`entry`, path on `V⁰_M` by `follow_V0M`), and cannot return to `0` going back
in time: at a last zero with `p > 0`, `ψ̇ > 0` (`cone`); with `p = 0`, the slack is
`E⁰(0) − G(0) > 0` (`IsEqPath.notIR`), so `ψ > 0` there. Hence `0 ≤ s(t₁) < m p(t₁)`: impossible
at `t₁ = 0`; at `t₁ > 0` a restart of the hazard needs `G_M ≤ 0` (`restart`), but `G_M > 0` on the
cone (`GM_cone`) and on `V⁰_M` (`GM_curve`). (The vertex case at `ρ = ρ_I` thus needs no
ODE uniqueness.)
-/

namespace RevealingRR.N7b

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation RevealingRR.Regularity
  RevealingRR.D4ii

noncomputable section

/-- `H(p, S)` of the cone certificate:
`2e⁰_c + ρ − u/2 + (1 + k)(V0B − v⁰_s − u) + (1 − p)[(k′/k) S − k (v⁰_s)′]`, `u = S/k`. -/
def Hc (ρ q S : ℝ) : ℝ :=
  2 * e0c ρ q + ρ - S / dsdv ρ q / 2 +
    (1 + dsdv ρ q) * ((1 - E1B ρ q - E0B ρ q) - v0s ρ q - S / dsdv ρ q) +
    (1 - q) * (dsdvD ρ q / dsdv ρ q * S - dsdv ρ q * v0sD ρ q)

/-- `W(p) = −k(p) Φ̃(p) + m [H(p, m p) − m (1 − p)]`, `Φ̃(p) = (Φ(p) − Φ(0))/p`. -/
def Wc (ρ m q : ℝ) : ℝ :=
  -(dsdv ρ q * ((PhiA ρ q - PhiA ρ 0) / q)) + m * (Hc ρ q (m * q) - m * (1 - q))

/-- `sdotS(p, S) = −k Φ(p) + S·H(p, S)`. -/
theorem sdotS_eq_H {ρ q S : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    sdotS ρ q S = -(dsdv ρ q * PhiA ρ q) + S * Hc ρ q S := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  rw [sdotS_expand hZ hba]
  unfold trJ sdotC Hc
  field_simp
  ring

/-- **The ray identity**: on `s = m p`, `p > 0`,
`sdotS(p, m p) − m (1 − p)(m p) = −k(p) Φ(0) + p W(p)`. -/
theorem ray_identity {ρ m q : ℝ} (hq : q ≠ 0) (hZ : Zq ρ q ≠ 0)
    (hba : E1B ρ q - E1A ρ q ≠ 0) :
    sdotS ρ q (m * q) - m * ((1 - q) * (m * q)) = -(dsdv ρ q * PhiA ρ 0) + q * Wc ρ m q := by
  rw [sdotS_eq_H hZ hba]
  unfold Wc
  field_simp
  ring

/-- `G_M = e⁰_c − p a − s (1 + 1/k)`. -/
theorem GM_eq_cone {ρ q v : ℝ} (hZ : Zq ρ q ≠ 0) (hba : E1B ρ q - E1A ρ q ≠ 0) :
    GM ρ q v = e0c ρ q - q * E1A ρ q - slackM ρ q v * (1 + 1 / dsdv ρ q) := by
  have hd : dsdv ρ q ≠ 0 := div_ne_zero hba hZ
  have hs := slackM_eq (v := v) hZ hba
  have hG : GM ρ q v = e0M ρ q v - q * E1A ρ q - slackM ρ q v := by simp only [slackM]; ring
  rw [hG, hs]
  simp only [e0M, V1A, v0s]
  field_simp
  ring

/-- **The cone certificate for one junction `p̄`**, with exact reals for the certificate's balls:
* the backward integration from `p̄` down to `p₁` (`MixField` guard: `s > 0`, N4, `G_M > 0`);
* `entry`: `s(p₁) < m p₁`;
* `N4` (`Z > 0`) on `[0, p₁]`, `cone` (`W > 0` on `(0, p₁]`) and `GM_cone`
  (`e⁰_c − p a − S (1 + 1/k) > 0` for `0 ≤ S ≤ m p`, `p ∈ [0, p₁]`), from `cone_barrier`. -/
structure ConeData (ρ pb p1 m : ℝ) (V0M : ℝ → ℝ) : Prop where
  p1_pos : 0 < p1
  p1_le : p1 ≤ pb
  m_pos : 0 < m
  term : V0M pb = V0S ρ pb
  deriv : ∀ q ∈ Icc p1 pb, HasDerivWithinAt V0M (mixRHS ρ q (V0M q)) (Icc p1 pb) q
  slack_pos : ∀ q ∈ Icc p1 pb, 0 < slackM ρ q (V0M q)
  N4_curve : ∀ q ∈ Icc p1 pb, VBar ρ q < V1B ρ q
  GM_curve : ∀ q ∈ Icc p1 pb, 0 < GM ρ q (V0M q)
  entry : slackM ρ p1 (V0M p1) < m * p1
  N4 : ∀ q ∈ Icc 0 p1, 0 < Zq ρ q
  cone : ∀ q ∈ Ioc 0 p1, 0 < Wc ρ m q
  GM_cone : ∀ q ∈ Icc 0 p1, ∀ S ∈ Icc 0 (m * q),
    0 < e0c ρ q - q * E1A ρ q - S * (1 + 1 / dsdv ρ q)

/-- **N7(b) by the cone at `ρ`**: `D < 0` on `[p*_{BA}, p*_S]`,
`σ^{1A}(0) = a(0)²/2 − ρ (1 − a(0)) > 0` (a hypothesis of `N5_sign_at_zero`), and every
zero `p̄ ∈ [0, p*_{BA})` of `D` has the data of `ConeData`. -/
def ConeCert (ρ : ℝ) : Prop :=
  (∀ q ∈ Icc (pStarA ρ) (pStarS ρ), D ρ q < 0) ∧
    0 < E1A ρ 0 ^ 2 / 2 - ρ * (1 - E1A ρ 0) ∧
    ∀ pb ∈ Ico 0 (pStarA ρ), D ρ pb = 0 →
      ∃ p1 m : ℝ, ∃ V0M : ℝ → ℝ, ConeData ρ pb p1 m V0M

/-- `Φ(0) ≤ 0` when `Δ_I ≤ 0` (`N5_sign_at_zero`). -/
theorem PhiA_zero_nonpos {ρ : ℝ} (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ)
    (hI : ΔI ρ ≤ 0) (hσ : 0 < E1A ρ 0 ^ 2 / 2 - ρ * (1 - E1A ρ 0)) : PhiA ρ 0 ≤ 0 := by
  obtain ⟨hV1A0, -, -, -, -⟩ := V_at_zero hSM hρ
  obtain ⟨he0I, hqI⟩ := e0Iroot_spec (V0B := V0B ρ 0) hρ hV1A0
  have hAB := (xA_bounds hSM hρ le_rfl zero_lt_one).1
  have hA1 : E1A ρ 0 < 1 := by simp only [V1A] at hV1A0; linarith
  have hF : 0 < Asymmetric.F1A ρ (E1A ρ 0) (E1B ρ 0) 0 0 := by
    unfold Asymmetric.F1A; linarith
  have h := NumericalReductions.N5_sign_at_zero (C := E0B ρ 0) hρ hA1 hAB hF he0I hqI
  have hΔ : ΔI ρ = revInstant 1 1 ρ (1 - E1A ρ 0) (1 - E1B ρ 0) (e0I ρ) := rfl
  rcases hI.lt_or_eq with hlt | heq
  · exact (h.2.2.2 (hΔ ▸ hlt)).le
  · exact (h.2.1.2 (hΔ ▸ heq)).le

/-- **The cone certificate excludes randomizing equilibrium paths** (N7(b) on `[ρ_I, 0.1827]`):
if `Δ_I(ρ) ≤ 0` and `ConeCert ρ`, no equilibrium path randomizes and stops revealing. -/
theorem no_rand_of_cone {ρ : ℝ} {p E0 E1 G v0 v1 : ℝ → ℝ}
    (hSM : OneDimStableManifoldStatement) (hρ : 0 < ρ) (hI : ΔI ρ ≤ 0) (hC : ConeCert ρ)
    (hP : IsEqPath ρ p E0 E1 G v0 v1) (hrand : Randomizes p G)
    (hstop : ∃ T₀, 0 ≤ T₀ ∧ ∀ t, T₀ ≤ t → G (p t) = 0) : False := by
  obtain ⟨hDup, hσ0, hC⟩ := hC
  have hΦ0 := PhiA_zero_nonpos hSM hρ hI hσ0
  have hDS : D ρ (pStarS ρ) ≠ 0 := (hDup _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩).ne
  obtain ⟨hTpos, -, -, hv1T, hDT, hp0, -⟩ := junction hSM hρ hP hrand hstop
  obtain ⟨⟨-, hpTS⟩, hv0T⟩ := junction_lt hSM hρ hP hrand hstop hDS
  set T := revEnd fun t => G (p t) with hTdef
  set pb := p T with hpbdef
  have hpbA : pb < pStarA ρ := by
    by_contra h
    push Not at h
    exact absurd hDT (hDup pb ⟨h, hpTS.le⟩).ne
  obtain ⟨p1, m, V0M, hd⟩ := hC pb ⟨hp0.le, hpbA⟩ hDT
  have hE := hP.path
  have hB := hE.belief
  have hpb1 : pb < 1 := hpbA.trans (pStarA_lt_one hρ)
  have hmono : ∀ a b, 0 ≤ a → a ≤ b → p a ≤ p b := fun a b ha hab =>
    hB.monotoneOn (mem_Ici.2 ha) (mem_Ici.2 (ha.trans hab)) hab
  have hmaps : ∀ t ∈ Icc 0 T, p t ∈ Icc 0 pb := fun t ht =>
    ⟨hB.nonneg t (mem_Ici.2 ht.1), hmono t T ht.1 ht.2⟩
  have hqA : ∀ t ∈ Icc 0 T, p t ∈ Ico 0 (pStarA ρ) := fun t ht =>
    ⟨(hmaps t ht).1, (hmaps t ht).2.trans_lt hpbA⟩
  have hp00 : p 0 = 0 := hB.init
  -- N4 on `[0, p̄]`, `b > a`, `k > 0`
  have hN4all : ∀ q ∈ Icc 0 pb, VBar ρ q < V1B ρ q := fun q hq => by
    rcases le_or_gt q p1 with h | h
    · exact Zq_pos_iff.1 (hd.N4 q ⟨hq.1, h⟩)
    · exact hd.N4_curve q ⟨h.le, hq.2⟩
  have hba : ∀ q ∈ Icc 0 pb, 0 < E1B ρ q - E1A ρ q := fun q hq =>
    sub_pos.2 (xA_bounds hSM hρ hq.1 (hq.2.trans_lt hpb1)).1
  -- the cone facts
  have hcone : ∀ q ∈ Ioc 0 p1, m * ((1 - q) * (m * q)) < sdotS ρ q (m * q) := by
    intro q hq
    have hqb : q ∈ Icc 0 pb := ⟨hq.1.le, hq.2.trans hd.p1_le⟩
    have hZ := hd.N4 q ⟨hq.1.le, hq.2⟩
    have hk : 0 < dsdv ρ q := div_pos (hba q hqb) hZ
    have h := ray_identity (m := m) hq.1.ne' hZ.ne' (hba q hqb).ne'
    have h1 : 0 ≤ -(dsdv ρ q * PhiA ρ 0) := by nlinarith
    have h2 : 0 < q * Wc ρ m q := mul_pos hq.1 (hd.cone q hq)
    linarith
  have hGMcone : ∀ q ∈ Icc 0 p1, ∀ v, 0 ≤ slackM ρ q v → slackM ρ q v ≤ m * q →
      0 < GM ρ q v := by
    intro q hq v h0 h1
    have hqb : q ∈ Icc 0 pb := ⟨hq.1, hq.2.trans hd.p1_le⟩
    rw [GM_eq_cone (hd.N4 q hq).ne' (hba q hqb).ne']
    exact hd.GM_cone q hq _ ⟨h0, h1⟩
  -- regularity of the branch on `[0, p̄]`
  have hregB := hRegB_of_SM hSM ρ hρ
  have cA : ContinuousOn (E1A ρ) (Ico 0 (pStarA ρ)) := fun q hq =>
    (hRegA_of_SM hSM ρ hρ q hq).continuousWithinAt.mono Ico_subset_Ici_self
  have hsubX : Icc 0 pb ⊆ Ico 0 (pStarA ρ) := fun q hq => ⟨hq.1, hq.2.trans_lt hpbA⟩
  have hX : BranchCont ρ (Icc 0 pb) := ⟨cA.mono hsubX, hregB.1.mono hsubX,
    hregB.2.1.mono hsubX, hregB.2.2.mono hsubX, hN4all⟩
  have hXe : BranchCont ρ (Icc p1 pb) := hX.mono (Icc_subset_Icc hd.p1_pos.le le_rfl)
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
  have hN4t : ∀ t ∈ Icc t₁ T, VBar ρ (p t) < V1B ρ (p t) := fun t ht =>
    hN4all _ (hmaps t ⟨ht₁0.trans ht.1, ht.2⟩)
  -- a restart of the hazard at `t₁ > 0` needs `G_M ≤ 0` there
  have hnoRestart : 0 < t₁ → GM ρ (p t₁) (v0 t₁) ≤ 0 := by
    intro h0
    by_contra h2
    push Not at h2
    have hN4 := hN4t t₁ ⟨le_rfl, ht₁T⟩
    have hQ : 0 < Qd ρ (p t₁) (v0 t₁) (v1 t₁) := by
      rw [hQeq t₁ ⟨le_rfl, ht₁T⟩ hN4]; exact mul_pos h2 (sub_pos.2 hN4)
    obtain ⟨ε, hε, hεt, hεΔ⟩ := restart hSM hρ hP le_rfl h0
      (fun x hx => RegPt.of_lower hρ (hqA x ⟨hx.1, hx.2.trans ht₁T⟩)) (hΔ1 t₁ ⟨le_rfl, ht₁T⟩) hQ
    exact hnot ε hε (by linarith) hεΔ
  -- the mixing phase is nondegenerate: `t₁ < T`
  have ht₁T' : t₁ < T := by
    refine lt_of_le_of_ne ht₁T fun h => ?_
    have hpbX : pb ∈ Icc p1 pb := ⟨hd.p1_le, le_rfl⟩
    have hN4pb := hd.N4_curve pb hpbX
    have hQT : 0 < Qd ρ (p T) (v0 T) (v1 T) := by
      rw [hQeq T ⟨ht₁T, le_rfl⟩ hN4pb]
      have : v0 T = V0M pb := by rw [hv0T, hd.term]
      rw [this]
      exact mul_pos (hd.GM_curve pb hpbX) (sub_pos.2 hN4pb)
    obtain ⟨ε, hε, hεT, hεΔ⟩ := restart hSM hρ hP le_rfl hTpos
      (fun x hx => RegPt.of_lower hρ (hqA x hx)) hΔT hQT
    have hmem : T - ε ∈ A := ⟨⟨by linarith, by linarith⟩, fun x hx => hεΔ x hx⟩
    have := csInf_le hAbdd hmem
    linarith
  -- the mixing phase on `[t₁, T)`
  have hGM : ∀ t ∈ Ico t₁ T, G (p t) = GM ρ (p t) (v0 t) := fun t ht =>
    G_eq_GM hSM hρ hP (ht₁0.trans ht.1) (RegPt.of_lower hρ (hqA t ⟨ht₁0.trans ht.1, ht.2.le⟩))
      (hN4t t (Ico_subset_Icc_self ht)) ht.2 fun x hx => hΔ1 x ⟨ht.1.trans hx.1, hx.2⟩
  have hE1 : ∀ t, 0 ≤ t → E1 (p t) = 1 - v1 t := fun t ht => by have := hE.foc1 t ht; linarith
  have hE0 : ∀ t, 0 ≤ t → E0 (p t) = v1 t - v0 t := fun t ht => by have := hE.foc0 t ht; linarith
  set s : ℝ → ℝ := fun t => slackM ρ (p t) (v0 t) with hsdef
  have hdrift : ∀ t ∈ Ico t₁ T, drift E0 E1 G (p t) = (1 - p t) * s t := by
    intro t ht
    have ht0 := ht₁0.trans ht.1
    simp only [drift, hsdef, slackM, e0M, hE1 t ht0, hE0 t ht0, hGM t ht,
      hv1eq t (Ico_subset_Icc_self ht), V1A]
    ring
  have hpd : ∀ t ∈ Ico t₁ T, HasDerivWithinAt p ((1 - p t) * s t) (Ici t) t := fun t ht => by
    have := hB.deriv t (mem_Ici.2 (ht₁0.trans ht.1)); rwa [hdrift t ht] at this
  have hs_nonneg : ∀ t ∈ Ico t₁ T, 0 ≤ s t := by
    intro t ht
    have h1 := hB.drift_nonneg (ht₁0.trans ht.1)
    rw [hdrift t ht] at h1
    have h2 : 0 < 1 - p t := by linarith [(hmaps t ⟨ht₁0.trans ht.1, ht.2.le⟩).2]
    exact (mul_nonneg_iff_of_pos_left h2).1 h1
  -- at `p = 0` the slack is `E⁰(0) − G(0) > 0` (`IsEqPath.notIR`)
  have hs_zero : ∀ t ∈ Ico t₁ T, p t = 0 → 0 < s t := by
    intro t ht h0
    have h := hdrift t ht
    simp only [drift, h0, sub_zero, one_mul, zero_mul] at h
    have := hP.notIR
    linarith
  have hs_deriv : ∀ t ∈ Ico t₁ T, HasDerivWithinAt s (sdotS ρ (p t) (s t)) (Ici t) t := by
    intro t ht
    have ht0 := ht₁0.trans ht.1
    have htT := Ico_subset_Icc_self ht
    have hq := RegPt.of_lower hρ (hqA t ⟨ht0, ht.2.le⟩)
    have hZ : 0 < Zq ρ (p t) := Zq_pos_iff.2 (hN4t t htT)
    refine slack_deriv hSM hρ hq hZ ?_ (hpd t ht) ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE ht.2] with u hu
      have hu0 : 0 ≤ u := ht0.trans hu.1
      have hub := hmaps u ⟨hu0, hu.2.le⟩
      exact slackM_eq (Zq_pos_iff.2 (hN4all _ hub)).ne' (hba _ hub).ne'
    · have := hE.v0_deriv t ht0
      convert this using 1
      rw [hE0 t ht0, hE1 t ht0, hGM t ht, hv1eq t htT]
      simp only [e0M, V1A]
      ring
    · intro u hu; exact mem_Ici.2 (hB.nonneg u (mem_Ici.2 (ht0.trans hu)))
  have hs_cont : ∀ a b, t₁ ≤ a → b ≤ T → ContinuousOn s (Icc a b) := by
    intro a b ha hb
    have hm : ∀ t ∈ Icc a b, p t ∈ Icc 0 pb := fun t ht =>
      hmaps t ⟨ht₁0.trans (ha.trans ht.1), ht.2.trans hb⟩
    exact hX.cslack (cp.mono (Icc_subset_Icc (ht₁0.trans ha) hb)) hm
      (hP.v0_cont.mono fun t ht => mem_Ici.2 (ht₁0.trans (ha.trans ht.1)))
  -- where `p ≥ p₁` the path is `V⁰_M`
  have hfollow : ∀ ta ∈ Icc t₁ T, p1 ≤ p ta → ∀ x ∈ Icc ta T, v0 x = V0M (p x) := by
    intro ta hta hpe
    have hta0 : 0 ≤ ta := ht₁0.trans hta.1
    refine follow_V0M hP hXe hpb1 hta0
      (fun x hx => ⟨hpe.trans (hmono ta x hta0 hx.1), (hmaps x ⟨hta0.trans hx.1, hx.2⟩).2⟩)
      hd.deriv hd.slack_pos (fun x hx => hv1eq x ⟨hta.1.trans hx.1, hx.2⟩)
      (fun x hx => hGM x ⟨hta.1.trans hx.1, hx.2⟩) ?_
    rw [hv0T, hd.term]
  rcases le_or_gt p1 (p t₁) with hI1 | hII
  · -- the mixing phase starts on `V⁰_M`: a restart with `G_M > 0`
    have hpos : 0 < t₁ := by
      refine lt_of_le_of_ne ht₁0 fun h0 => ?_
      rw [← h0, hp00] at hI1
      linarith [hd.p1_pos]
    have hv := hfollow t₁ ⟨le_rfl, ht₁T⟩ hI1 t₁ ⟨le_rfl, ht₁T⟩
    have h1 := hnoRestart hpos
    rw [hv] at h1
    linarith [hd.GM_curve _ ⟨hI1, (hmaps t₁ ⟨ht₁0, ht₁T⟩).2⟩]
  -- the date `t_e` with `p = p₁`
  obtain ⟨te, hte, hpte⟩ : ∃ te ∈ Icc t₁ T, p te = p1 :=
    intermediate_value_Icc ht₁T (cp.mono (Icc_subset_Icc ht₁0 le_rfl)) ⟨hII.le, hd.p1_le⟩
  have hv0e := hfollow te hte hpte.ge te ⟨le_rfl, hte.2⟩
  set ψ : ℝ → ℝ := fun t => s t - m * p t with hψdef
  have hψe : ψ te < 0 := by
    change slackM ρ (p te) (v0 te) - m * p te < 0
    rw [hv0e, hpte]; linarith [hd.entry]
  -- the cone barrier: `ψ < 0` on `[t₁, t_e]`
  have hbar : ∀ t ∈ Icc t₁ te, ψ t < 0 := by
    intro t ht
    by_contra hge
    push Not at hge
    have hψc : ContinuousOn ψ (Icc t te) :=
      (hs_cont t te ht.1 hte.2).sub (continuousOn_const.mul
        (cp.mono (Icc_subset_Icc (ht₁0.trans ht.1) hte.2)))
    set B := Icc t te ∩ ψ ⁻¹' Ici 0 with hBdef
    have hBcl : IsClosed B := hψc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hBne : B.Nonempty := ⟨t, ⟨le_rfl, ht.2⟩, hge⟩
    have hBbdd : BddAbove B := ⟨te, fun u hu => hu.1.2⟩
    set t' := sSup B with ht'def
    have ht'B : t' ∈ B := hBcl.csSup_mem hBne hBbdd
    have ht'te : t' < te := by
      refine lt_of_le_of_ne ht'B.1.2 fun h => ?_
      have := ht'B.2
      rw [h] at this
      exact absurd (mem_Ici.1 this) (not_le.2 hψe)
    have hafter : ∀ u ∈ Ioc t' te, ψ u < 0 := by
      intro u hu
      by_contra hle
      push Not at hle
      have := le_csSup hBbdd ⟨⟨ht'B.1.1.trans hu.1.le, hu.2⟩, hle⟩
      linarith [hu.1]
    have ht'1 : t₁ ≤ t' := ht.1.trans ht'B.1.1
    have ht'T : t' ∈ Ico t₁ T := ⟨ht'1, ht'te.trans_le hte.2⟩
    have hψt' : ψ t' = 0 := by
      refine le_antisymm ?_ ht'B.2
      have hcw : ContinuousWithinAt ψ (Ioi t') t' :=
        ((hψc.mono (Icc_subset_Icc ht'B.1.1 le_rfl)) t' ⟨le_rfl, ht'te.le⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsGT ht'te)
      exact le_of_tendsto hcw (by
        filter_upwards [Ioc_mem_nhdsGT ht'te] with u hu using (hafter u hu).le)
    have hst' : s t' = m * p t' := by
      have : s t' - m * p t' = 0 := hψt'
      linarith
    rcases (hB.nonneg t' (mem_Ici.2 (ht₁0.trans ht'1))).lt_or_eq with hp' | hp'
    · -- `p > 0`: the ray is crossed upwards (`cone`)
      have hpt'1 : p t' ≤ p1 := by
        rw [← hpte]; exact hmono t' te (ht₁0.trans ht'1) ht'te.le
      have hd' : HasDerivWithinAt ψ (sdotS ρ (p t') (s t') - m * ((1 - p t') * s t'))
          (Ici t') t' := (hs_deriv t' ht'T).sub ((hpd t' ht'T).const_mul m)
      have hpos : 0 < sdotS ρ (p t') (s t') - m * ((1 - p t') * s t') := by
        rw [hst']; linarith [hcone (p t') ⟨hp', hpt'1⟩]
      obtain ⟨u, hu1, hu2⟩ := ((eventually_lt_of_rderiv_pos hd' hpos).and
        (Ioc_mem_nhdsGT ht'te)).exists
      have := hafter u hu2
      linarith
    · -- `p = 0`: the slack is positive there
      have h1 := hs_zero t' ht'T hp'.symm
      rw [hst', ← hp', mul_zero] at h1
      exact lt_irrefl 0 h1
  have hψ1 := hbar t₁ ⟨le_rfl, hte.1⟩
  have hs1 : s t₁ < m * p t₁ := by
    have : s t₁ - m * p t₁ < 0 := hψ1
    linarith
  have hs0 := hs_nonneg t₁ ⟨le_rfl, ht₁T'⟩
  rcases ht₁0.lt_or_eq with hpos | h0
  · -- the mixing phase starts inside the cone: a restart with `G_M > 0`
    have hG := hGMcone (p t₁) ⟨(hmaps t₁ ⟨ht₁0, ht₁T⟩).1, hII.le⟩ (v0 t₁) hs0 hs1.le
    linarith [hnoRestart hpos]
  · -- the mixing phase starts at `p = 0` with `s < m p = 0`
    have h := hs1
    rw [← h0, hp00, mul_zero] at h
    rw [← h0] at hs0
    linarith

end

end RevealingRR.N7b
