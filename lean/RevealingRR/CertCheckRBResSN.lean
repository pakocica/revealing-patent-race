import RevealingRR.CertCheckRBResLib
import RevealingRR.TubeDataRootBox

set_option linter.style.longLine false

/-!
# Tube SN: field `SN_pair_residual` of `RootBox.Data_rootbox.Certificate`, by the kernel

The pair residual `Σᵢ hwᵢ² ≤ θ₀wSN²` (`RootBoxDataCert.lean`; the `residual` field of
`RootBox.PairIneqsS`; Proposition 8 `nprop:alleq`, N1 (`nlem:singleCrossing`, `prop:NR`)) on `ρ₁ ∈ [1113 / 10000, 1114 / 10000]`,
`h ∈ (0, 1/10000]`, `P₁ ∈ [qloSN, qhiSN]`, `π ∈ [πloSN, πhiSN]`, `v ∈ [0, 1]`, by
`CertCheckRBResLib.pairResidual_of` (identity (R1), mean value theorem, exact Chebyshev sums): the
kernel composes the exact polynomials of the clock-1 residual `r`, the belief field `φ` and the
slope gaps `Z_p − Z_W` of the centre `cSN` in `(u, τ) = (2p/pmaxSN − 1, 2(ρ − ρaSN)/(ρbSN − ρaSN) − 1)`
(`Ex.toPoly`), their formal partial derivatives (`dU`, `dV`), and bounds them by the sums of the
absolute values of their Chebyshev coefficients (`resDD`, `phiDD`, `chebC`, one declaration each).
Exact parts (component `0`: dd 4.574e-08, r 2.36e-12, gap 9.41e-12; `1`: dd 1.203e-08, r 8.56e-13, gap 3.85e-12; `dd φ` 6.689e-01);
`√Σ boundᵢ² = 2.4479e-08` against `θ₀wSN = 3.10e-08`.
Generated file.
-/

namespace RevealingRR.CertCheck.RBRes.SN

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT RevealingRR.CertCheck.RBRes

/-- The clock-1 residual `r 0 = F 0 − Z_p 0 · F^p` at the centre `cSN` (environment `[ρ, p]`). -/
def R0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (rowsSN 0) (.var 3) (.var 2)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.sub .one (.var 3)))) (.mul (.var 1) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- The clock-1 residual `r 1 = F 1 − Z_p 1 · F^p` at the centre `cSN` (environment `[ρ, p]`). -/
def R1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (rowsSN 0) (.var 3) (.var 2)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 3) 2))) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.var 2))) (.mul (.var 0) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- The belief field `φ = F^p(ρ, Z_e, p)` at the centre (environment `[ρ, p]`). -/
def Phi : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (rowsSN 0) (.var 3) (.var 2)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))

/-- The slope gap `Z_p 0 − Z_W 0` of the centre (environment `[ρ, p]`). -/
def G0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (rowsSN 0) (.var 3) (.var 2)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.var 1) (.hz (rowsSN 2) (.var 5) (.var 4)))))))))

/-- The slope gap `Z_p 1 − Z_W 1` of the centre (environment `[ρ, p]`). -/
def G1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (rowsSN 0) (.var 3) (.var 2)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.var 0) (.hz (rowsSN 3) (.var 5) (.var 4)))))))))

/-- The variable polynomials: `ρ = 557/5000 + 1/10000 τ`, `p = (pmaxSN/2)(1 + u)`. -/
def envP : List P2 := [[[557 / 5000, 1 / 10000]], [[5174917 / 20000000], [5174917 / 20000000]]]

/-- `r 0`: exact polynomial; Chebyshev sums of `r 0`, `∂_u r 0`, `∂_τ r 0` (one kernel declaration). -/
theorem chkR0 : resDD R0 envP (117827473 / 50000000000000000000 : ℚ) (105034451 / 1000000000000000000 : ℚ) (56934811 / 12500000000000000000 : ℚ) = true := by
  decide +kernel

/-- `r 1`: exact polynomial; Chebyshev sums of `r 1`, `∂_u r 1`, `∂_τ r 1` (one kernel declaration). -/
theorem chkR1 : resDD R1 envP (106942163 / 125000000000000000000 : ℚ) (9910941 / 250000000000000000 : ℚ) (23916731 / 20000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `φ`: Chebyshev sums of `∂_u φ`, `∂_τ φ` (one kernel declaration). -/
theorem chkPhi : phiDD Phi envP (240694879 / 1000000000 : ℚ) (46299679 / 2000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 0: its Chebyshev sum (one kernel declaration). -/
theorem chkG0 : chebC G0 envP (941071253 / 100000000000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 1: its Chebyshev sum (one kernel declaration). -/
theorem chkG1 : chebC G1 envP (192377081 / 50000000000000000000 : ℚ) = true := by
  decide +kernel

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1)) = [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  unfold pmaxSN ρaSN ρbSN
  push_cast
  constructor <;> ring

theorem ev_eq {e : Ex} (h : e.polyOK = true) (ρ p : ℝ) :
    ev2 (e.toPoly envP) (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) = e.eval [ρ, p] := by
  rw [Ex.toPoly_sound _ _ e envP h, envP_eval]

/-- The residual polynomials. -/
noncomputable def RP : Fin 2 → P2 := ![R0.toPoly envP, R1.toPoly envP]
/-- The slope-gap polynomials. -/
noncomputable def GP : Fin 2 → P2 := ![G0.toPoly envP, G1.toPoly envP]
/-- The belief-field polynomial. -/
noncomputable def ΦP : P2 := Phi.toPoly envP

/-- The certified bounds (`chkR*`, `chkPhi`, `chkG*`). -/
noncomputable def bS : Fin 2 → ℝ := fun i => ((![(117827473 / 50000000000000000000 : ℚ), (106942163 / 125000000000000000000 : ℚ)] : Fin 2 → ℚ) i : ℝ)
noncomputable def bU : Fin 2 → ℝ := fun i => ((![(105034451 / 1000000000000000000 : ℚ), (9910941 / 250000000000000000 : ℚ)] : Fin 2 → ℚ) i : ℝ)
noncomputable def bV : Fin 2 → ℝ := fun i => ((![(56934811 / 12500000000000000000 : ℚ), (23916731 / 20000000000000000000 : ℚ)] : Fin 2 → ℚ) i : ℝ)
noncomputable def bC : Fin 2 → ℝ := fun i => ((![(941071253 / 100000000000000000000 : ℚ), (192377081 / 50000000000000000000 : ℚ)] : Fin 2 → ℚ) i : ℝ)
noncomputable def bΦU : ℝ := ((240694879 / 1000000000 : ℚ) : ℝ)
noncomputable def bΦV : ℝ := ((46299679 / 2000000000000 : ℚ) : ℝ)

theorem hR0 (p ρ : ℝ) : resG FS FpS (ES cSN) (ZqS cSN) p ρ 0 = ev2 (RP 0) (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) :=
  (ev_eq (resDD_sound chkR0).1 ρ p).symm

theorem hR1 (p ρ : ℝ) : resG FS FpS (ES cSN) (ZqS cSN) p ρ 1 = ev2 (RP 1) (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) :=
  (ev_eq (resDD_sound chkR1).1 ρ p).symm

theorem hΦ (p ρ : ℝ) : FpS ρ (ES cSN p ρ) p = ev2 ΦP (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) :=
  (ev_eq (phiDD_sound chkPhi).1 ρ p).symm

theorem hG0 (p ρ : ℝ) : ZqS cSN p ρ 0 - WS cSN p ρ 0 = ev2 (GP 0) (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) :=
  (ev_eq (chebC_sound chkG0).1 ρ p).symm

theorem hG1 (p ρ : ℝ) : ZqS cSN p ρ 1 - WS cSN p ρ 1 = ev2 (GP 1) (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) :=
  (ev_eq (chebC_sound chkG1).1 ρ p).symm

theorem hθ : ∑ i, (qhiSN * (2 / pmaxSN * -πloSN * bU i + 2 / (ρbSN - ρaSN) * bV i) + -πloSN * bS i +
    qhiSN * bC i * (2 / pmaxSN * -πloSN * bΦU + 2 / (ρbSN - ρaSN) * bΦV)) ^ 2 ≤ θ₀wSN ^ 2 := by
  simp only [Fin.sum_univ_two, bS, bU, bV, bC, bΦU, bΦV, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [qhiSN, pmaxSN, πloSN, ρaSN, ρbSN, θ₀wSN]

end RevealingRR.CertCheck.RBRes.SN

namespace RevealingRR.CertCheck.RBRes

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT

/-- **`SN_pair_residual` of `RootBox.Data_rootbox.Certificate`, proved in Lean** (no external
certificate; Proposition 8 `nprop:alleq`, N1 (`nlem:singleCrossing`, `prop:NR`)): the `w`-face residual of the pair tube SN,
by `pairResidual_of` at the kernel checks of `RBRes.SN`. -/
theorem residualSN : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloSN qhiSN, ∀ π ∈ Icc πloSN πhiSN, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwS ρ₁ h P₁ π v
    (ZeS cSN ρ₁ P₁ v) (ZWS cSN ρ₁ P₁ v) (ZwQS cSN ρ₁ h P₁ π v) (ZwQS' cSN ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wSN ^ 2 := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv
  rw [hwS_form]
  refine pairResidual_of FS FpS (ES cSN) (WS cSN) (ZqS cSN) (pmax := pmaxSN) (ρa := ρaSN) (ρb := ρbSN)
    SN.RP SN.GP SN.ΦP SN.bS SN.bU SN.bV SN.bC SN.bΦU SN.bΦV ?_ SN.hΦ ?_ ?_ ?_ ?_ ?_
    (phiDD_sound SN.chkPhi).2.1 (phiDD_sound SN.chkPhi).2.2 (by norm_num [pmaxSN])
    (by norm_num [ρaSN, ρbSN]) (by norm_num [ρaSN]) (by norm_num [ρbSN]) (by norm_num [qhiSN, pmaxSN])
    (by norm_num [qloSN, πloSN]) (by norm_num [πhiSN]) SN.hθ ρ₁ hρ h hh P₁ hP π hπ v hv
  · intro p ρ i; fin_cases i
    exacts [SN.hR0 p ρ, SN.hR1 p ρ]
  · intro p ρ i; fin_cases i
    exacts [SN.hG0 p ρ, SN.hG1 p ρ]
  · intro i; fin_cases i
    exacts [(resDD_sound SN.chkR0).2.1, (resDD_sound SN.chkR1).2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound SN.chkR0).2.2.1, (resDD_sound SN.chkR1).2.2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound SN.chkR0).2.2.2, (resDD_sound SN.chkR1).2.2.2]
  · intro i; fin_cases i
    exacts [(chebC_sound SN.chkG0).2, (chebC_sound SN.chkG1).2]

end RevealingRR.CertCheck.RBRes
