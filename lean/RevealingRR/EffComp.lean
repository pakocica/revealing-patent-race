import RevealingRR.CertCheckEffCompP1
import RevealingRR.CertCheckEffCompP2
import RevealingRR.CertCheckEffCompP3
import RevealingRR.CertCheckEffCompP4
import RevealingRR.CertCheckEffCompP5
import RevealingRR.CertCheckEffCompP6

/-!
# Effort comparison after a revelation, for every `ρ > 0` (Section 7.1; `fig:effcomp`)

The sentence of the paper (Section 7.1, the paragraph after Proposition 9 `prop:NRS`, illustrated
by the figure `fig:effcomp`): for all `p ∈ [0, p*_S)`,

    E^{0,B}_A(p) < E^0_S(p)   and   E^{1,B}_A(p) > E^1_S(p).

`EffComp.effcomp_of_certs` proves both for every `ρ > 0` and every `p ∈ [0, p*_S]` (the closed
interval) from the six tube certificates of the project that it uses (`Data_exclusive`,
`Data_thresholds`, `Data_F234`, `Data_orbit`, `Data_stage2`, `Data_srcnc`, all kernel-checked
theorems in `CertInLeanAll`); `EffCompInLean.lean` plugs them in (`Unconditional.effcomp_inLean`).

## The proof

Both branches lie in certified repelling tubes at every belief (`F234.priorInTubeS` on
`[0, p*_S]`; `F234.priorInTubeA` on `[0, p_max]`, lower branch, critical point **and** the upper
branch of H0; for `TE`, `Data_stage2.c1PriorTE`). So at every `p ∈ [0, p*_S]`

    E¹_S(p) ≤ Z_{S,0}(p) + θ_S < Z_{A,1}(p) − θ_A ≤ E^{1,B}_A(p),
    E^{0,B}_A(p) ≤ Z_{A,2}(p) + θ_A < Z_{S,1}(p) − θ_S ≤ E⁰_S(p),

where the middle inequalities are the fields `EncIneq`, `DisIneq`: linear inequalities between two
polynomial tube centres, checked by the kernel with affine arithmetic on six ρ-pieces
(`CertCheckEffCompP1` … `P6`; one to three boxes each; on `[291/200, ∞)` after an exact division by
`s² = (1 + ρ)^{-2}`):

| piece | `ρ` | S tube | A tube |
|---|---|---|---|
| P1 | `(0, 1/7]` | `Sn` (`Data_thresholds`) | `T5` (`Data_F234`) |
| P2 | `[1/7, 0.1707]` | design (a) `S` (`Data_exclusive`) | `T5` |
| P3 | `[0.1707, 0.86]` | design (a) `S` | `T6A_lo` (`Data_orbit`) |
| P4 | `[0.86, 0.91]` | design (a) `S` | `TE` (C¹, `Data_stage2`) |
| P5 | `[0.91, 1.455]` | design (a) `S` | `W3` (`Data_srcnc`) |
| P6 | `[1.455, ∞)` | `T7S` (`Data_srcnc`) | `T7A` (`Data_srcnc`) |

No ODE is integrated in Lean and no new tube is needed: all tubes are the project's certified ones.
The margins are wide (smallest certified lower bound `2.8·10⁻³` against radii below `10⁻³`).
-/

set_option autoImplicit false

namespace RevealingRR.EffComp

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.MainTheorem

theorem EncIneq.mono {K K' : Set ℝ} {cS : TubeCenter 2} {cA : TubeCenter 3} {θS θA phi : ℝ → ℝ}
    (h : EncIneq K' cS cA θS θA phi) (hK : K ⊆ K') : EncIneq K cS cA θS θA phi :=
  fun ρ hρ => h ρ (hK hρ)

theorem DisIneq.mono {K K' : Set ℝ} {cS : TubeCenter 2} {cA : TubeCenter 3} {θS θA phi : ℝ → ℝ}
    (h : DisIneq K' cS cA θS θA phi) (hK : K ⊆ K') : DisIneq K cS cA θS θA phi :=
  fun ρ hρ => h ρ (hK hρ)

/-- The certified tube `T5` (`F234`, whole manifold, `ρ ∈ (0, 0.1707]`). -/
noncomputable abbrev T5 : CTube 3 :=
  tubeT5 Data_F234.rowsT5 Data_F234.θ₀T5 Data_F234.μT5 Data_F234.θ'T5 Data_F234.RT5

/-- **The effort comparison from the six tube certificates** (Section 7.1, after Proposition 9
`prop:NRS`; figure `fig:effcomp`): for every `ρ > 0` and every `p ∈ [0, p*_S]`,
`E¹_S(p) < E^{1,B}_A(p)` and `E^{0,B}_A(p) < E⁰_S(p)`. -/
theorem effcomp_of_certs (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hF : Data_F234.Certificate) (horb : Data_orbit.Certificate) (hst : Data_stage2.Certificate)
    (hsrc : Data_srcnc.Certificate) {ρ : ℝ} (hρ : 0 < ρ) : EffCompAt ρ := by
  have hT5 : T5.Valid symA := tubeT5_valid hF
  have hT5p : ∀ ρ : ℝ, 0 ≤ ρ → chartPmax (3 / 5) ρ ≤ T5.pmax ρ := fun ρ h => chartPmax_le h
  rcases le_or_gt ρ (1 / 7) with h1 | h1
  · -- P1: `Sn` × `T5` on `(0, 1/7]`
    refine effcomp_of_piece (K := Ioc 0 (1 / 7)) (tubeSn_valid hth) hT5 (fun _ h => h)
      (fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩) (fun _ _ => rfl) (fun ρ h => hT5p ρ h.1.le)
      (CertCheck.EffCompP1.enc_field.mono fun _ h => ⟨h.1.le, h.2⟩)
      (CertCheck.EffCompP1.dis_field.mono fun _ h => ⟨h.1.le, h.2⟩) ρ ⟨hρ, h1⟩ hρ
  rcases le_or_gt ρ (1707 / 10000) with h2 | h2
  · -- P2: design (a) `S` × `T5` on `[1/7, 0.1707]`
    exact effcomp_of_piece (K := Icc (1 / 7) (1707 / 10000)) (tubeSex_valid hex) hT5
      (fun _ h => h.1) (fun _ h => ⟨lt_of_lt_of_le (by norm_num) h.1, h.2⟩) (fun _ _ => rfl)
      (fun ρ h => hT5p ρ (le_trans (by norm_num) h.1))
      CertCheck.EffCompP2.enc_field CertCheck.EffCompP2.dis_field ρ ⟨h1.le, h2⟩ hρ
  rcases le_or_gt ρ (43 / 50) with h3 | h3
  · -- P3: design (a) `S` × `T6A_lo` on `[0.1707, 0.86]`
    exact effcomp_of_piece (K := Icc (1707 / 10000) (43 / 50)) (tubeSex_valid hex)
      (Data_orbit.validT6A_lo horb) (fun _ h => le_trans (by norm_num) h.1)
      (fun _ h => ⟨le_trans (by norm_num [Data_orbit.ρaT6A_lo]) h.1,
        h.2.trans (by norm_num [Data_orbit.ρbT6A_lo])⟩) (fun _ _ => rfl)
      (fun _ _ => by simp [Data_orbit.tubeT6A_lo, Data_orbit.qmaxT6A_lo])
      CertCheck.EffCompP3.enc_field CertCheck.EffCompP3.dis_field ρ ⟨h2.le, h3⟩ hρ
  rcases le_or_gt ρ (91 / 100) with h4 | h4
  · -- P4: design (a) `S` × `TE` on `[0.86, 0.91]`
    exact effcomp_of_pieceTE (K := Icc (43 / 50) (91 / 100)) (tubeSex_valid hex)
      (fun _ h => le_trans (by norm_num) h.1)
      (fun _ h => ⟨le_trans (by norm_num [Data_stage2.ρaTE]) h.1,
        h.2.trans (by norm_num [Data_stage2.ρbTE])⟩)
      (Data_stage2.c1PriorTE hst) (fun _ _ => rfl)
      CertCheck.EffCompP4.enc_field CertCheck.EffCompP4.dis_field ρ ⟨h3.le, h4⟩ hρ
  rcases le_or_gt ρ (291 / 200) with h5 | h5
  · -- P5: design (a) `S` × `W3` on `[0.91, 1.455]`
    exact effcomp_of_piece (K := Icc (91 / 100) (291 / 200)) (tubeSex_valid hex)
      (Data_srcnc.validW3 hsrc) (fun _ h => le_trans (by norm_num) h.1)
      (fun _ h => ⟨h.1, h.2.trans (by norm_num)⟩) (fun _ _ => rfl)
      (fun ρ h => by
        simp only [Data_srcnc.tubeW3]
        exact chartPmax_le (le_trans (by norm_num) h.1))
      CertCheck.EffCompP5.enc_field CertCheck.EffCompP5.dis_field ρ ⟨h4.le, h5⟩ hρ
  · -- P6: `T7S` × `T7A` on `[1.455, ∞)`
    exact effcomp_of_piece (K := Ici (291 / 200)) (Data_srcnc.validT7S hsrc)
      (Data_srcnc.validT7A hsrc) (fun _ h => h) (fun _ h => h) (fun _ _ => rfl)
      (fun _ _ => le_rfl) CertCheck.EffCompP6.enc_field CertCheck.EffCompP6.dis_field ρ
      (mem_Ici.2 h5.le) hρ

/-- **The paper's statement, from the certificates** (Section 7.1, after Proposition 9
`prop:NRS`; figure `fig:effcomp`): for every `ρ > 0` and every `p ∈ [0, p*_S)`,
`E^{0,B}_A(p) < E⁰_S(p)` and `E^{1,B}_A(p) > E¹_S(p)`. -/
theorem effcomp_of_certs' (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hF : Data_F234.Certificate) (horb : Data_orbit.Certificate) (hst : Data_stage2.Certificate)
    (hsrc : Data_srcnc.Certificate) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ p ∈ Ico 0 (pStarS ρ), E0B ρ p < E0S ρ p ∧ E1S ρ p < E1B ρ p := fun p hp =>
  (effcomp_of_certs hex hth hF horb hst hsrc hρ p ⟨hp.1, hp.2.le⟩).symm

end RevealingRR.EffComp
