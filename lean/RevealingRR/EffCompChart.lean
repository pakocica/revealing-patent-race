import RevealingRR.CertCheckFamChart
import RevealingRR.EffCompInterface

/-!
# Effort comparison (Section 7.1, after Proposition 9 `prop:NRS`; `fig:effcomp`): the unbounded piece

Glue for the ρ-piece `[291/200, ∞)` of `EffCompInterface.lean`, where the tubes `T7S`, `T7A`
(`N7bT.Data_srcnc`) use the chart `s = 1/(1 + ρ)` on the **closed** box `s ∈ [0, s_K]` (so `ρ = ∞`
is the face `s = 0`, where both sides of each inequality vanish). As for `FamChart.dPos_chart_of`:
the centre difference is divided by `s^j` **exactly** (kernel identity `polyIdChk`, `j = 2` here),
and the quotient `Q` is bounded below by the affine checker on the box. Since the radii are
`θ_z s^{k+1}` with `j ≤ k + 1` and `s ≤ 1`, `Q > θ_{S,z} + θ_{A,z}` suffices.
-/

set_option autoImplicit false

namespace RevealingRR.EffComp

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
  RevealingRR.CertCheck.FamChart RevealingRR.N7bT

/-- **A linear centre inequality on an unbounded range** (`K ⊆ Ici a`), for two rows `X`, `Y` of
`centerChart` centres with the same `q_max`, `s_a`, `s_b` and chart radii `θ_z s^{k+1}`: from the
exact division `X − Y = (d₀ + d₁ v)^j Q` (`hQ`, kernel) with `s = d₀ + d₁ v` (`hd`), `j ≤ k + 1`,
and `Q(2t − 1, v) > θ_{S,z} + θ_{A,z} ≥ 0` on `s ∈ [0, s_K]`, `t ∈ [0, 1]` (`H`, kernel),
`θ_S + θ_A < X − Y` at every `ρ ∈ K` and `p ∈ [0, q_max s]`. -/
theorem lin_chart_of {K : Set ℝ} {a sK qmax sa sb θSz θAz : ℝ} {k j : ℕ} {d0 d1 : ℚ}
    (hK : ∀ ρ ∈ K, a ≤ ρ) (ha : -1 < a) (hsK : sChart a ≤ sK) (hsK1 : sK ≤ 1) (hq : 0 < qmax)
    (hj : j ≤ k + 1) (hθ : 0 ≤ θSz + θAz) (X Y : List (List ℚ)) (Q : P2)
    (hd : ∀ s : ℝ, (d0 : ℝ) + d1 * ((2 * s - sa - sb) / (sb - sa)) = s)
    (hQ : polyIdChk (.sub (.hz X (.var 0) (.var 1)) (.hz Y (.var 0) (.var 1))) [X2, Y2]
      (Dpoly d0 d1) j Q = true)
    (H : ∀ s t : ℝ, s ∈ Icc 0 sK → t ∈ Icc (0 : ℝ) 1 →
      0 < ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) - (θSz + θAz)) :
    ∀ ρ ∈ K, ∀ p ∈ Icc 0 (chartPmax qmax ρ),
      chartθ' θSz k ρ + chartθ' θAz k ρ <
        ev2 X (p * (2 * (1 + ρ) / qmax) + -1) ((2 * sChart ρ - sa - sb) / (sb - sa)) -
          ev2 Y (p * (2 * (1 + ρ) / qmax) + -1) ((2 * sChart ρ - sa - sb) / (sb - sa)) := by
  intro ρ hρ p hp
  obtain ⟨hsI, hs, hρs⟩ := chart_s hK ha hsK hρ
  set s := sChart ρ with hs_def
  obtain ⟨ht, hpt⟩ := chart_t hq hs hp
  set t := p / (qmax * s) with ht_def
  have hu : p * (2 * (1 + ρ) / qmax) + -1 = 2 * t - 1 := by
    rw [hpt]; exact centerChart_u hq hρs
  have hid := polyIdChk_sound2 hQ (2 * t - 1) ((2 * s - sa - sb) / (sb - sa))
  rw [ev2_Dpoly, Dval, hd s] at hid
  have hZ : ev2 X (p * (2 * (1 + ρ) / qmax) + -1) ((2 * s - sa - sb) / (sb - sa)) -
      ev2 Y (p * (2 * (1 + ρ) / qmax) + -1) ((2 * s - sa - sb) / (sb - sa)) =
        s ^ j * ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) := by
    rw [hu, ← hid]; rfl
  rw [hZ]
  unfold chartθ'
  rw [← hs_def]
  have hQp := H s t hsI ht
  have hsj : 0 < s ^ j := pow_pos hs _
  have hs1 : s ≤ 1 := hsI.2.trans hsK1
  have hpow : s ^ (k + 1) ≤ s ^ j := pow_le_pow_of_le_one hs.le hs1 hj
  have h1 : θSz * s ^ (k + 1) + θAz * s ^ (k + 1) ≤ (θSz + θAz) * s ^ j := by
    rw [← add_mul]; exact mul_le_mul_of_nonneg_left hpow hθ
  have h2 : (θSz + θAz) * s ^ j < ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) * s ^ j :=
    mul_lt_mul_of_pos_right (by linarith) hsj
  linarith [mul_comm (s ^ j) (ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)))]

end RevealingRR.EffComp
