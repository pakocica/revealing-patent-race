import RevealingRR.CertCheckFam
import RevealingRR.CertCheckPolyD

/-!
# CertCheckFamChart: glue for unbounded `ρ` ranges (the chart `s = 1/(1 + ρ)`)

This closes the gap left by `CertCheckFam.lean` for unbounded ranges.

On `ρ ∈ Ici a` the certificate works in the chart `s = sChart ρ = 1/(1 + ρ) ∈ (0, s_K]`, on the
**closed** box `s ∈ [0, s_K]` (so `ρ = ∞` is the face `s = 0`). The interface statements are in
`ρ`; the certificate rescales by powers of `s` after an **exact polynomial division** (for
instance `Z_S,0 − Z_A,0 = s⁵ Q` for `DPosIneq` on `Ici (291/200)`). Here:

* §1 the chart: `chart_s` (the point `s` of `ρ ∈ K ⊆ Ici a`), `chart_t` (a belief
  `p ∈ [0, q_max s]` as `p = t q_max s`), `chart_eta` (a cube coordinate
  `|δ| ≤ θ_z s^{k+1}` as `δ = θ_z s^{k+1} η`), `centerChart_u` (`u = 2t − 1`);
* §2 **kernel-checked polynomial identities** `polyIdChk E env D m Q = true` (by
  `decide +kernel`): the exact polynomial of the `Ex` `E` (`Ex.toPoly`, `CertCheckPoly.lean`) equals
  `D^m · Q`; `polyIdChk_sound` turns it into the real identity
  `E.eval [u, v] = (ev2 D u v)^m · ev2 Q u v` for all `u, v`. The quotient `Q` is a literal of the
  generated data; a wrong `Q` makes `decide` fail. `Q` then enters the bounded goal as `Ex.hz Q U V`,
  whose real value is `ev2 Q U V` by `rfl`;
* §3 the families on `Ici`/`Ioi`: `dPos_chart_of` (`N7bT.DPosIneq`, region (D1) as the vacuity
  disjunct), `nPos_chart_of` (`Tube.NPosIneq`). The bounded hypothesis `H` of each is, by `rfl`, the
  `Goal.holds` of the goal that the generator emits, so the per-field proof is
  `…_chart_of … (by decide +kernel) (fun s t hs ht => checkGA_sound … chk [s, t] henv)`.

Other unbounded families (`INegIneq` on `Ici (19/100)`, `SourceDecIneq` on `Ici 10`, the
faces `QU`, `QW` of the footnote to Proposition 5 `prop:1peff`) use the same three pieces: §1 for
the change of variables, `polyIdChk` for the data-dependent divisions (`Z_e − e₀ = s A Z_z` per
coordinate, `N/s³`, …), and a `field_simp; ring` identity with the Horner values as atoms for the
rest.

No kernel computation here.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.FamChart

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.N7bT

/-! ## 1. The chart `s = 1/(1 + ρ)` -/

theorem sChart_pos {ρ : ℝ} (h : -1 < ρ) : 0 < sChart ρ := by
  unfold sChart
  have : 0 < 1 + ρ := by linarith
  positivity

theorem one_add_mul_sChart {ρ : ℝ} (h : -1 < ρ) : (1 + ρ) * sChart ρ = 1 := by
  unfold sChart
  have : (1 + ρ) ≠ 0 := by linarith
  field_simp

theorem sChart_anti {a ρ : ℝ} (ha : -1 < a) (h : a ≤ ρ) : sChart ρ ≤ sChart a := by
  unfold sChart
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- **The chart point** of `ρ ∈ K ⊆ Ici a` (`a > −1`): `s = sChart ρ ∈ (0, s_K]`. -/
theorem chart_s {K : Set ℝ} {a sK : ℝ} (hK : ∀ ρ ∈ K, a ≤ ρ) (ha : -1 < a)
    (hsK : sChart a ≤ sK) {ρ : ℝ} (hρ : ρ ∈ K) :
    sChart ρ ∈ Icc 0 sK ∧ 0 < sChart ρ ∧ (1 + ρ) * sChart ρ = 1 := by
  have h1 : -1 < ρ := lt_of_lt_of_le ha (hK ρ hρ)
  exact ⟨⟨(sChart_pos h1).le, (sChart_anti ha (hK ρ hρ)).trans hsK⟩, sChart_pos h1,
    one_add_mul_sChart h1⟩

/-- **A chart belief**: `p ∈ [0, q_max s]` is `t q_max s` with `t ∈ [0, 1]`. -/
theorem chart_t {qmax s p : ℝ} (hq : 0 < qmax) (hs : 0 < s) (hp : p ∈ Icc 0 (qmax * s)) :
    p / (qmax * s) ∈ Icc (0 : ℝ) 1 ∧ p = p / (qmax * s) * (qmax * s) := by
  have h0 : 0 < qmax * s := mul_pos hq hs
  refine ⟨⟨div_nonneg hp.1 h0.le, (div_le_one h0).2 hp.2⟩, ?_⟩
  field_simp

/-- **A chart cube coordinate**: `|δ| ≤ θ_z s^{k+1}` is `θ_z s^{k+1} η` with `η ∈ [−1, 1]`. -/
theorem chart_eta {θz s d : ℝ} {k : ℕ} (h : |d| ≤ θz * s ^ (k + 1)) :
    d / (θz * s ^ (k + 1)) ∈ Icc (-1 : ℝ) 1 ∧ θz * s ^ (k + 1) * (d / (θz * s ^ (k + 1))) = d :=
  Fam.cube_eta h

/-- The `u` coordinate of `centerChart` at `p = t q_max s`: `2t − 1`. -/
theorem centerChart_u {qmax ρ t : ℝ} (hq : 0 < qmax) (hρs : (1 + ρ) * sChart ρ = 1) :
    t * (qmax * sChart ρ) * (2 * (1 + ρ) / qmax) + -1 = 2 * t - 1 := by
  have hq' : qmax ≠ 0 := hq.ne'
  calc t * (qmax * sChart ρ) * (2 * (1 + ρ) / qmax) + -1 = 2 * t * ((1 + ρ) * sChart ρ) - 1 := by
        field_simp; ring
    _ = 2 * t - 1 := by rw [hρs]; ring

/-- `centerChart` coordinates are the double Horner forms `ev2` (by `rfl`). -/
theorem centerChart_Z {m : ℕ} (rows : Fin m → List (List ℚ)) (qmax sa sb p ρ : ℝ) (i : Fin m) :
    (centerChart rows qmax sa sb).Z p ρ i =
      ev2 (rows i) (p * (2 * (1 + ρ) / qmax) + -1) ((2 * sChart ρ - sa - sb) / (sb - sa)) := rfl

/-- `ofPoly2` coordinates are the double Horner forms `ev2` (by `rfl`). -/
theorem ofPoly2_Z {m : ℕ} (rows : Fin m → List (List ℚ)) (w u0 vOf : ℝ → ℝ) (p ρ : ℝ) (i : Fin m) :
    (TubeCenter.ofPoly2 rows w u0 vOf).Z p ρ i = ev2 (rows i) (p * w ρ + u0 ρ) (vOf ρ) := rfl

/-! ## 2. Kernel-checked exact polynomial identities -/

/-- The polynomial `u` (outer variable). -/
def X2 : P2 := [[0], [1]]
/-- The polynomial `v` (inner variable). -/
def Y2 : P2 := [[0, 1]]

theorem ev2_X2 (u v : ℝ) : ev2 X2 u v = u := by
  simp [X2, ev2, ev1, evL, horner]

theorem ev2_Y2 (u v : ℝ) : ev2 Y2 u v = v := by
  simp [Y2, ev2, ev1, evL, horner]

/-- **The identity test** (kernel): `E` has an exact polynomial (`Ex.polyOK`) and
`toPoly E env − D^m · Q` is the zero polynomial. -/
noncomputable def polyIdChk (E : Ex) (env : List P2) (D : P2) (m : ℕ) (Q : P2) : Bool :=
  E.polyOK && allZero2 (add2 (E.toPoly env) (smul2 (-1) (mul2 (pow2 D m) Q)))

/-- **Soundness of the identity test.** -/
theorem polyIdChk_sound {E : Ex} {env : List P2} {D : P2} {m : ℕ} {Q : P2}
    (h : polyIdChk E env D m Q = true) (u v : ℝ) :
    E.eval (env.map fun P => ev2 P u v) = ev2 D u v ^ m * ev2 Q u v := by
  simp only [polyIdChk, Bool.and_eq_true] at h
  have h0 := allZero2_sound (u := u) (v := v) _ h.2
  rw [ev2_add2, ev2_smul2, ev2_mul2, ev2_pow2] at h0
  rw [← Ex.toPoly_sound u v E env h.1]
  push_cast at h0
  linarith

/-- The two-variable case `env = [X2, Y2]`: `E.eval [u, v] = (ev2 D u v)^m · ev2 Q u v`. -/
theorem polyIdChk_sound2 {E : Ex} {D : P2} {m : ℕ} {Q : P2}
    (h : polyIdChk E [X2, Y2] D m Q = true) (u v : ℝ) :
    E.eval [u, v] = ev2 D u v ^ m * ev2 Q u v := by
  have := polyIdChk_sound h u v
  simpa only [List.map_cons, List.map_nil, ev2_X2, ev2_Y2] using this

/-- **The z-form of a chart coordinate** (`Z_e = e₀ + s A Z_z`), from
the kernel identity `rows − e₀ = D^j · Q`: `ev2 rows u v = e₀ + (d₀ + d₁ v)^j · ev2 Q u v`. With
`d₀ + d₁ v = s` this exposes the powers of `s` of every coordinate; the remaining rescaling of a
field (`s · QU`, `QW / s`, `s² Π`, `B − A = s² m̂`, …) is then a `ring` identity in the atoms
`ev2 Q u v`, `s`, `η`. -/
theorem zform_of {rows : List (List ℚ)} {e0 d0 d1 : ℚ} {j : ℕ} {Q : P2}
    (h : polyIdChk (.sub (.hz rows (.var 0) (.var 1)) (.rat e0)) [X2, Y2] (Dpoly d0 d1) j Q = true)
    (u v : ℝ) : ev2 rows u v = e0 + ((d0 : ℝ) + d1 * v) ^ j * ev2 Q u v := by
  have := polyIdChk_sound2 h u v
  rw [ev2_Dpoly, Dval] at this
  change ev2 rows u v - (e0 : ℝ) = _ at this
  linarith

/-! ## 3. Families on unbounded ranges -/

/-- The region polynomial of `DPosIneq` in the chart (identity (D1)): at `ρ = 1/s − 1`, `p = s q`,
`(rhoSq p − ρ) · 2p(1 + p − p²) = gD1 q s`. -/
noncomputable def gD1 (q s : ℝ) : ℝ :=
  (1 - s ^ 2 * q ^ 2) * (1 - 3 * s ^ 2 * q ^ 2) - 2 * (1 - s) * q * (1 + s * q - s ^ 2 * q ^ 2)

/-- (D1): `gD1 q s < 0` puts `ρ` above `ρ_S(p)` at `p = s q ∈ (0, 1]`. -/
theorem rhoSq_lt_of_gD1 {ρ s q : ℝ} (hs : 0 < s) (hρ : (1 + ρ) * s = 1) (hq : 0 < q)
    (hp1 : s * q ≤ 1) (hg : 0 < -gD1 q s) : Tube.rhoSq (s * q) < ρ := by
  have hp : 0 < s * q := mul_pos hs hq
  have hden : 0 < 2 * (s * q) * (1 + s * q - (s * q) ^ 2) := by
    have h3 : 0 < 1 + s * q - (s * q) ^ 2 := by nlinarith
    exact mul_pos (by positivity) h3
  unfold Tube.rhoSq
  rw [div_lt_iff₀ hden]
  have e : (1 - (s * q) ^ 2) * (1 - 3 * (s * q) ^ 2) - ρ * (2 * (s * q) * (1 + s * q - (s * q) ^ 2))
      = gD1 q s := by
    unfold gD1
    linear_combination (-2 * q * (1 + s * q - s ^ 2 * q ^ 2)) * hρ
  linarith

/-- **`DPosIneq` on an unbounded range** (`K ⊆ Ici a`) for two `centerChart` centres with the same
`q_max`, `s_a`, `s_b` and chart radii `θ = θ_z s^{k+1}`, `p_max = q_max s`. Inputs:
* `hd`: `s = d₀ + d₁ v` on the chart line `v = (2s − s_a − s_b)/(s_b − s_a)`;
* `hQ` (kernel, `decide +kernel`): `Z_S,0 − Z_A,0 = (d₀ + d₁ v)^{k+1} Q(u, v)` as polynomials;
* `H` (kernel, `checkGA_sound`): on the closed box `s ∈ [0, s_K]`, `t ∈ [0, 1]`, either the
  point is outside the region (`t > 0` and `gD1 (q_max t) s < 0`, i.e. `ρ > ρ_S(p)`), or
  `Q(2t − 1, v) > θ_S,z + θ_A,z`. -/
theorem dPos_chart_of {K : Set ℝ} {a sK qmax sa sb θSz θAz : ℝ} {k : ℕ} {d0 d1 : ℚ}
    (hK : ∀ ρ ∈ K, a ≤ ρ) (ha : -1 < a) (hsK : sChart a ≤ sK) (hq : 0 < qmax)
    (hqs : qmax * sK ≤ 1) (rowsS : Fin 2 → List (List ℚ)) (rowsA : Fin 3 → List (List ℚ))
    (Q : P2) (hd : ∀ s : ℝ, (d0 : ℝ) + d1 * ((2 * s - sa - sb) / (sb - sa)) = s)
    (hQ : polyIdChk (.sub (.hz (rowsS 0) (.var 0) (.var 1)) (.hz (rowsA 0) (.var 0) (.var 1)))
      [X2, Y2] (Dpoly d0 d1) (k + 1) Q = true)
    (H : ∀ s t : ℝ, s ∈ Icc 0 sK → t ∈ Icc (0 : ℝ) 1 →
      (0 < t ∧ 0 < -gD1 (qmax * t) s) ∨
        0 < ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) - (θSz + θAz)) :
    DPosIneq K (centerChart rowsS qmax sa sb) (centerChart rowsA qmax sa sb)
      (chartθ' θSz k) (chartθ' θAz k) (chartPmax qmax) := by
  intro ρ hρ p hp hpre
  obtain ⟨hsI, hs, hρs⟩ := chart_s hK ha hsK hρ
  set s := sChart ρ with hs_def
  obtain ⟨ht, hpt⟩ := chart_t hq hs hp
  set t := p / (qmax * s) with ht_def
  rcases H s t hsI ht with ⟨ht0, hg⟩ | hpos
  · exfalso
    have hqt : 0 < qmax * t := mul_pos hq ht0
    have hp1 : s * (qmax * t) ≤ 1 := by
      have hqt1 : qmax * t ≤ qmax := mul_le_of_le_one_right hq.le ht.2
      have h1 : s * (qmax * t) ≤ sK * qmax :=
        mul_le_mul hsI.2 hqt1 hqt.le (hsI.1.trans hsI.2)
      linarith [mul_comm qmax sK]
    have key := rhoSq_lt_of_gD1 hs hρs hqt hp1 hg
    have hpe : s * (qmax * t) = p := by rw [hpt]; ring
    rw [hpe] at key
    have hp0 : 0 < p := by rw [← hpe]; positivity
    rcases hpre with h0 | hle
    · exact absurd h0 hp0.ne'
    · exact absurd hle (not_le.2 key)
  · have hu : p * (2 * (1 + ρ) / qmax) + -1 = 2 * t - 1 := by
      rw [hpt]; exact centerChart_u hq hρs
    have hid := polyIdChk_sound2 hQ (2 * t - 1) ((2 * s - sa - sb) / (sb - sa))
    rw [ev2_Dpoly, Dval, hd s] at hid
    have hZ : (centerChart rowsS qmax sa sb).Z p ρ 0 - (centerChart rowsA qmax sa sb).Z p ρ 0 =
        s ^ (k + 1) * ev2 Q (2 * t - 1) ((2 * s - sa - sb) / (sb - sa)) := by
      rw [centerChart_Z, centerChart_Z, hu, ← hs_def, ← hid]; rfl
    rw [hZ]
    unfold chartθ'
    rw [← hs_def]
    have hsk : 0 < s ^ (k + 1) := pow_pos hs _
    nlinarith

/-- **`NPosIneq` on an unbounded range** for two `ofPoly2` centres at `p = 0` (`u = −1`) whose
`v`-maps are affine in `s` (`hvS`, `hvA`: `v = α s + β` for `ρ > −1`), chart radii
`θ = θ_z s^{k+1}`. `hQ` (kernel): `Z_S,0(−1, α_S s + β_S) − Z_A,0(−1, α_A s + β_A)` equals
`s^{k+1} Q(·, s)` as polynomials in `s` (the outer variable is unused); `H` (kernel):
`Q(0, s) > θ_S,z + θ_A,z` on `s ∈ [0, s_K]`. -/
theorem nPos_chart_of {K : Set ℝ} {a sK θSz θAz : ℝ} {k : ℕ} {αS βS αA βA : ℚ}
    (hK : ∀ ρ ∈ K, a ≤ ρ) (ha : -1 < a) (hsK : sChart a ≤ sK)
    (rowsS : Fin 2 → List (List ℚ)) (rowsA : Fin 3 → List (List ℚ)) (wS wA vS vA : ℝ → ℝ)
    (Q : P2) (hvS : ∀ ρ : ℝ, -1 < ρ → vS ρ = αS * sChart ρ + βS)
    (hvA : ∀ ρ : ℝ, -1 < ρ → vA ρ = αA * sChart ρ + βA)
    (hQ : polyIdChk (.sub (.hz (rowsS 0) (.rat (-1)) (.add (.mul (.rat αS) (.var 1)) (.rat βS)))
      (.hz (rowsA 0) (.rat (-1)) (.add (.mul (.rat αA) (.var 1)) (.rat βA))))
      [X2, Y2] (Dpoly 0 1) (k + 1) Q = true)
    (H : ∀ s : ℝ, s ∈ Icc 0 sK → 0 < ev2 Q 0 s - (θSz + θAz)) :
    NPosIneq K (TubeCenter.ofPoly2 rowsS wS (fun _ => -1) vS)
      (TubeCenter.ofPoly2 rowsA wA (fun _ => -1) vA) (chartθ' θSz k) (chartθ' θAz k) := by
  intro ρ hρ
  obtain ⟨hsI, hs, -⟩ := chart_s hK ha hsK hρ
  have h1 : -1 < ρ := lt_of_lt_of_le ha (hK ρ hρ)
  have hid := polyIdChk_sound2 hQ 0 (sChart ρ)
  rw [ev2_Dpoly, Dval] at hid
  have hZ : (TubeCenter.ofPoly2 rowsS wS (fun _ => -1) vS).Z 0 ρ 0 -
      (TubeCenter.ofPoly2 rowsA wA (fun _ => -1) vA).Z 0 ρ 0 =
        sChart ρ ^ (k + 1) * ev2 Q 0 (sChart ρ) := by
    rw [ofPoly2_Z, ofPoly2_Z, zero_mul, zero_add, zero_mul, zero_add, hvS ρ h1, hvA ρ h1]
    have e : ((0 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) * sChart ρ = sChart ρ := by push_cast; ring
    rw [e] at hid
    rw [← hid]
    simp only [Ex.eval, lookupR]
    push_cast
    rfl
  rw [hZ]
  unfold chartθ'
  have hsk : 0 < sChart ρ ^ (k + 1) := pow_pos hs _
  have := H _ hsI
  nlinarith

end RevealingRR.CertCheck.FamChart
