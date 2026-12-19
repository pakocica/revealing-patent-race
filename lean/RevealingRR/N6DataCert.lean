import RevealingRR.TubeDataN6
import RevealingRR.N6Wiring

/-!
# "`g` decreasing" (Proposition 12 (ii), Lemma F.3 (iii)) from the N6 certificate

The statements of the N6 certificate for the data of `TubeDataN6.lean`, and their use in the wiring
of N6 (`N6Wiring.lean`, `N6Hazard.lean`). Paper: Proposition 12 (ii) `prop:charmix` ("a positive,
decreasing hazard rate `g_t`") and Lemma F.3 (iii) `nlem:mixing`.

* `Data_n6.Certificate`: the four inequalities of the certificate (fields `haz`, `j3lo`,
  `dposhi`, `j3hi`): (i_θ), (ii_θ) on `[0.1113, 0.1707] × [0, 1/8]` for the T5 cube;
  (J3′_θ) on `[0.1113, 1/7] × [0, 1/8]` for `Sn` × T5; `D > 0` on `[0, P_lo)` for `S` × T5
  centres; (J3′_θ) on `[1/7, 0.1707] × [P_lo, 1/8]` for `S` × T5 (all `θ = 3`).
* Proved here, not a field: `plo` (`Data_n6.plo_field`, `TubeDataN6.lean`).
* `Data_n6.toN6Data : Certificate → N6Data Plo`.
* `Unconditional.gdec_mixed_cert` (`gdec_mixed_data` with `hN6` discharged by the certificate) and
  `Unconditional.prop11ii_cert` (`prop11ii_mixed` likewise).
-/

namespace RevealingRR.N6.Data_n6

open Set RevealingRR.MainTheorem RevealingRR.N7b RevealingRR.N7a RevealingRR.F234 RevealingRR.Tube
  RevealingRR.N6

/-- **The certified hypotheses** (N6, "`g` decreasing"; Proposition 12 (ii) `prop:charmix`, Lemma
F.3
(iii) `nlem:mixing`): the four cube inequalities for `θ = 3` of the certificate (the fifth field of
`N6Data Plo`, `plo`, is proved in `TubeDataN6.lean`). -/
structure Certificate : Prop where
  /-- (i_θ), (ii_θ) on `[0.1113, 0.1707] × [0, 1/8]`, T5 cube (log line `haz`). -/
  haz : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Icc (0 : ℝ) (1 / 8), ∀ δ : Fin 3 → ℝ,
    (∀ i, |δ i| ≤ Data_F234.θ'T5) →
      let y := (centerT5 Data_F234.rowsT5).Z p ρ + δ
      0 < hzIS ρ 3 p (y 0) (y 1) (y 2) ∧ 0 < hzIIS ρ 3 p (y 0) (y 1) (y 2)
  /-- (J3′_θ) on `[0.1113, 1/7] × [0, 1/8]`, `Sn` × T5 cube (log line `j3lo`). -/
  j3lo : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1 / 7), ∀ p ∈ Icc (0 : ℝ) (1 / 8),
    ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ chartθ' (91 / 100000000) 0 ρ) → (∀ i, |δA i| ≤ Data_F234.θ'T5) →
      let x := Data_thresholds.centerSn.Z p ρ + δS
      let y := (centerT5 Data_F234.rowsT5).Z p ρ + δA
      0 < J3JS ρ 3 p (x 1) (y 0) (y 1) (y 2)
  /-- `D > 0` on `[0, P_lo)`, `S` × T5 centres, `ρ ∈ [1/7, 0.1707]` (log line `dposhi`). -/
  dposhi : ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), ∀ p ∈ Ico (0 : ℝ) (Plo ρ),
    chartθ' (9 / 10000) 4 ρ + Data_F234.θ'T5 <
      Data_exclusive.centerS.Z p ρ 0 - (centerT5 Data_F234.rowsT5).Z p ρ 0
  /-- (J3′_θ) on `[1/7, 0.1707] × [P_lo, 1/8]`, `S` × T5 cube (log line `j3hi`). -/
  j3hi : ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), ∀ p ∈ Icc (Plo ρ) (1 / 8),
    ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ chartθ' (9 / 10000) 4 ρ) → (∀ i, |δA i| ≤ Data_F234.θ'T5) →
      let x := Data_exclusive.centerS.Z p ρ + δS
      let y := (centerT5 Data_F234.rowsT5).Z p ρ + δA
      0 < J3JS ρ 3 p (x 1) (y 0) (y 1) (y 2)

/-- **The N6 data from the certificate** (`N6Data Plo`, `N6Interface.lean` §7): the four
certified fields and the Lean-proved `plo_field`. -/
theorem toN6Data (h : Certificate) : N6Data Plo :=
  { haz := h.haz, j3lo := h.j3lo, plo := plo_field, dposhi := h.dposhi, j3hi := h.j3hi }

end RevealingRR.N6.Data_n6

namespace RevealingRR.Unconditional

open Set RevealingRR.MainTheorem RevealingRR.F234 RevealingRR.Tube RevealingRR.N6
  RevealingRR.Revelation

/-- **Proposition 12 (ii) `prop:charmix` and Lemma F.3 (iii) `nlem:mixing` in the mixed region,
certified**: `N6.gdec_mixed_data` with `hN6 : N6Data Plo` discharged by the N6 certificate `hc`
(`Data_n6.toN6Data`). For `ρ` with `Δ_N(ρ) > 0` and `Δ_I(ρ) > 0` (so `ρ` in the mixed region), every
equilibrium path randomizes, and its hazard `g_t` is positive and strictly decreasing on the mixing
phase `[0, T)`, `T > 0`, and `0` after `T`. Inputs: the polynomial certificates `hex`, `hth`,
`hf234` (as the headlines) and `hc`. -/
theorem gdec_mixed_cert (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : Data_F234.Certificate) (hc : Data_n6.Certificate)
    {ρ : ℝ} (hρ : 0 < ρ) (hN : 0 < ΔN ρ) (hI : 0 < ΔI ρ)
    {p E0 E1 G v0 v1 : ℝ → ℝ} (hP : IsEqPath ρ p E0 E1 G v0 v1) :
    Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
      (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
      StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
      (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) :=
  gdec_mixed_data hex hth hf234 (Data_n6.toN6Data hc) hρ hN hI hP

/-- **Proposition 12 (ii) `prop:charmix` / Lemma F.3 (iii) `nlem:mixing`, headline form,
certified**:
`N6.prop11ii_mixed` with `hN6` discharged by the N6 certificate `hc`. With the thresholds `hthr`
of `RootBox.ThresholdsAt`, there are `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)` with the
characterizations of `F234.Prop12Conclusion` such that for every `ρ ∈ (ρ_N, ρ_I)` every
equilibrium path randomizes and its hazard is positive and strictly decreasing on the mixing phase
`[0, T)`, `T = revEnd g > 0`, and `0` after `T`. Inputs: `hex`, `hth`, `hf234`, `hthr` and `hc`. -/
theorem prop11ii_cert (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    (hf234 : Data_F234.Certificate) (hthr : RootBox.ThresholdsAt) (hc : Data_n6.Certificate) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ ∈ Ioo ρN ρI, ∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
        Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
          (∀ t ∈ Ico 0 (revEnd fun t => G (p t)), 0 < G (p t)) ∧
          StrictAntiOn (fun t => G (p t)) (Ico 0 (revEnd fun t => G (p t))) ∧
          (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) :=
  prop11ii_mixed hex hth hf234 hthr (Data_n6.toN6Data hc)

end RevealingRR.Unconditional
