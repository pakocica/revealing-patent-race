import RevealingRR.CertCheckRBResLib
import RevealingRR.TubeDataRootBox

set_option linter.style.longLine false

/-!
# Tube AN: field `AN_pair_residual` of `RootBox.Data_rootbox.Certificate`, by the kernel

The pair residual `Σᵢ hwᵢ² ≤ θ₀wAN²` (`RootBoxDataCert.lean`; the `residual` field of
`RootBox.PairIneqsA`; Proposition 8 `nprop:alleq`, N1 (`nlem:singleCrossing`, `prop:NR`)) on `ρ₁ ∈ [1113 / 10000, 1114 / 10000]`,
`h ∈ (0, 1/10000]`, `P₁ ∈ [qloAN, qhiAN]`, `π ∈ [πloAN, πhiAN]`, `v ∈ [0, 1]`, by
`CertCheckRBResLib.pairResidual_of` (identity (R1), mean value theorem, exact Chebyshev sums): the
kernel composes the exact polynomials of the clock-1 residual `r`, the belief field `φ` and the
slope gaps `Z_p − Z_W` of the centre `cAN` in `(u, τ) = (2p/pmaxAN − 1, 2(ρ − ρaAN)/(ρbAN − ρaAN) − 1)`
(`Ex.toPoly`), their formal partial derivatives (`dU`, `dV`), and bounds them by the sums of the
absolute values of their Chebyshev coefficients (`resDD`, `phiDD`, `chebC`, one declaration each).
Exact parts (component `0`: dd 2.936e-08, r 3.34e-13, gap 1.10e-13; `1`: dd 3.941e-08, r 4.59e-13, gap 1.52e-13; `2`: dd 1.421e-08, r 1.71e-13, gap 1.07e-13; `dd φ` 6.353e-01);
`√Σ boundᵢ² = 2.0890e-08` against `θ₀wAN = 2.70e-08`.
Generated file.
-/

namespace RevealingRR.CertCheck.RBRes.AN

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT RevealingRR.CertCheck.RBRes

/-- The clock-1 residual `r 0 = F 0 − Z_p 0 · F^p` at the centre `cAN` (environment `[ρ, p]`). -/
def R0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The clock-1 residual `r 1 = F 1 − Z_p 1 · F^p` at the centre `cAN` (environment `[ρ, p]`). -/
def R1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The clock-1 residual `r 2 = F 2 − Z_p 2 · F^p` at the centre `cAN` (environment `[ρ, p]`). -/
def R2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The belief field `φ = F^p(ρ, Z_e, p)` at the centre (environment `[ρ, p]`). -/
def Phi : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))

/-- The slope gap `Z_p 0 − Z_W 0` of the centre (environment `[ρ, p]`). -/
def G0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.var 2) (.hz (rowsAN 3) (.var 7) (.var 6)))))))))))

/-- The slope gap `Z_p 1 − Z_W 1` of the centre (environment `[ρ, p]`). -/
def G1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.var 1) (.hz (rowsAN 4) (.var 7) (.var 6)))))))))))

/-- The slope gap `Z_p 2 − Z_W 2` of the centre (environment `[ρ, p]`). -/
def G2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAN 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.var 0) (.hz (rowsAN 5) (.var 7) (.var 6)))))))))))

/-- The variable polynomials: `ρ = 557/5000 + 1/10000 τ`, `p = (pmaxAN/2)(1 + u)`. -/
def envP : List P2 := [[[557 / 5000, 1 / 10000]], [[4083547 / 20000000], [4083547 / 20000000]]]

/-- `r 0`: exact polynomial; Chebyshev sums of `r 0`, `∂_u r 0`, `∂_τ r 0` (one kernel declaration). -/
theorem chkR0 : resDD R0 envP (166967861 / 500000000000000000000 : ℚ) (216950971 / 500000000000000000000 : ℚ) (146809193 / 50000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `r 1`: exact polynomial; Chebyshev sums of `r 1`, `∂_u r 1`, `∂_τ r 1` (one kernel declaration). -/
theorem chkR1 : resDD R1 envP (14355311 / 31250000000000000000 : ℚ) (61288707 / 50000000000000000000 : ℚ) (197015267 / 50000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `r 2`: exact polynomial; Chebyshev sums of `r 2`, `∂_u r 2`, `∂_τ r 2` (one kernel declaration). -/
theorem chkR2 : resDD R2 envP (6850599 / 40000000000000000000 : ℚ) (98064039 / 125000000000000000000 : ℚ) (142083843 / 100000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `φ`: Chebyshev sums of `∂_u φ`, `∂_τ φ` (one kernel declaration). -/
theorem chkPhi : phiDD Phi envP (19701273 / 100000000 : ℚ) (210348937 / 10000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 0: its Chebyshev sum (one kernel declaration). -/
theorem chkG0 : chebC G0 envP (110021623 / 1000000000000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 1: its Chebyshev sum (one kernel declaration). -/
theorem chkG1 : chebC G1 envP (151701511 / 1000000000000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 2: its Chebyshev sum (one kernel declaration). -/
theorem chkG2 : chebC G2 envP (26747109 / 250000000000000000000 : ℚ) = true := by
  decide +kernel

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1)) = [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  unfold pmaxAN ρaAN ρbAN
  push_cast
  constructor <;> ring

theorem ev_eq {e : Ex} (h : e.polyOK = true) (ρ p : ℝ) :
    ev2 (e.toPoly envP) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) = e.eval [ρ, p] := by
  rw [Ex.toPoly_sound _ _ e envP h, envP_eval]

/-- The residual polynomials. -/
noncomputable def RP : Fin 3 → P2 := ![R0.toPoly envP, R1.toPoly envP, R2.toPoly envP]
/-- The slope-gap polynomials. -/
noncomputable def GP : Fin 3 → P2 := ![G0.toPoly envP, G1.toPoly envP, G2.toPoly envP]
/-- The belief-field polynomial. -/
noncomputable def ΦP : P2 := Phi.toPoly envP

/-- The certified bounds (`chkR*`, `chkPhi`, `chkG*`). -/
noncomputable def bS : Fin 3 → ℝ := fun i => ((![(166967861 / 500000000000000000000 : ℚ), (14355311 / 31250000000000000000 : ℚ), (6850599 / 40000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bU : Fin 3 → ℝ := fun i => ((![(216950971 / 500000000000000000000 : ℚ), (61288707 / 50000000000000000000 : ℚ), (98064039 / 125000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bV : Fin 3 → ℝ := fun i => ((![(146809193 / 50000000000000000000 : ℚ), (197015267 / 50000000000000000000 : ℚ), (142083843 / 100000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bC : Fin 3 → ℝ := fun i => ((![(110021623 / 1000000000000000000000 : ℚ), (151701511 / 1000000000000000000000 : ℚ), (26747109 / 250000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bΦU : ℝ := ((19701273 / 100000000 : ℚ) : ℝ)
noncomputable def bΦV : ℝ := ((210348937 / 10000000000000 : ℚ) : ℝ)

theorem hR0 (p ρ : ℝ) : resG FA FpA (EA cAN) (ZqA cAN) p ρ 0 = ev2 (RP 0) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (resDD_sound chkR0).1 ρ p).symm

theorem hR1 (p ρ : ℝ) : resG FA FpA (EA cAN) (ZqA cAN) p ρ 1 = ev2 (RP 1) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (resDD_sound chkR1).1 ρ p).symm

theorem hR2 (p ρ : ℝ) : resG FA FpA (EA cAN) (ZqA cAN) p ρ 2 = ev2 (RP 2) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (resDD_sound chkR2).1 ρ p).symm

theorem hΦ (p ρ : ℝ) : FpA ρ (EA cAN p ρ) p = ev2 ΦP (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (phiDD_sound chkPhi).1 ρ p).symm

theorem hG0 (p ρ : ℝ) : ZqA cAN p ρ 0 - WA cAN p ρ 0 = ev2 (GP 0) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (chebC_sound chkG0).1 ρ p).symm

theorem hG1 (p ρ : ℝ) : ZqA cAN p ρ 1 - WA cAN p ρ 1 = ev2 (GP 1) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (chebC_sound chkG1).1 ρ p).symm

theorem hG2 (p ρ : ℝ) : ZqA cAN p ρ 2 - WA cAN p ρ 2 = ev2 (GP 2) (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) :=
  (ev_eq (chebC_sound chkG2).1 ρ p).symm

theorem hθ : ∑ i, (qhiAN * (2 / pmaxAN * -πloAN * bU i + 2 / (ρbAN - ρaAN) * bV i) + -πloAN * bS i +
    qhiAN * bC i * (2 / pmaxAN * -πloAN * bΦU + 2 / (ρbAN - ρaAN) * bΦV)) ^ 2 ≤ θ₀wAN ^ 2 := by
  simp only [Fin.sum_univ_three, bS, bU, bV, bC, bΦU, bΦV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num [qhiAN, pmaxAN, πloAN, ρaAN, ρbAN, θ₀wAN]

end RevealingRR.CertCheck.RBRes.AN

namespace RevealingRR.CertCheck.RBRes

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT

/-- **`AN_pair_residual` of `RootBox.Data_rootbox.Certificate`, proved in Lean** (no external
certificate; Proposition 8 `nprop:alleq`, N1 (`nlem:singleCrossing`, `prop:NR`)): the `w`-face residual of the pair tube AN,
by `pairResidual_of` at the kernel checks of `RBRes.AN`. -/
theorem residualAN : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAN qhiAN, ∀ π ∈ Icc πloAN πhiAN, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwA ρ₁ h P₁ π v
    (ZeA cAN ρ₁ P₁ v) (ZWA cAN ρ₁ P₁ v) (ZwQA cAN ρ₁ h P₁ π v) (ZwQA' cAN ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wAN ^ 2 := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv
  rw [hwA_form]
  refine pairResidual_of FA FpA (EA cAN) (WA cAN) (ZqA cAN) (pmax := pmaxAN) (ρa := ρaAN) (ρb := ρbAN)
    AN.RP AN.GP AN.ΦP AN.bS AN.bU AN.bV AN.bC AN.bΦU AN.bΦV ?_ AN.hΦ ?_ ?_ ?_ ?_ ?_
    (phiDD_sound AN.chkPhi).2.1 (phiDD_sound AN.chkPhi).2.2 (by norm_num [pmaxAN])
    (by norm_num [ρaAN, ρbAN]) (by norm_num [ρaAN]) (by norm_num [ρbAN]) (by norm_num [qhiAN, pmaxAN])
    (by norm_num [qloAN, πloAN]) (by norm_num [πhiAN]) AN.hθ ρ₁ hρ h hh P₁ hP π hπ v hv
  · intro p ρ i; fin_cases i
    exacts [AN.hR0 p ρ, AN.hR1 p ρ, AN.hR2 p ρ]
  · intro p ρ i; fin_cases i
    exacts [AN.hG0 p ρ, AN.hG1 p ρ, AN.hG2 p ρ]
  · intro i; fin_cases i
    exacts [(resDD_sound AN.chkR0).2.1, (resDD_sound AN.chkR1).2.1, (resDD_sound AN.chkR2).2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound AN.chkR0).2.2.1, (resDD_sound AN.chkR1).2.2.1, (resDD_sound AN.chkR2).2.2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound AN.chkR0).2.2.2, (resDD_sound AN.chkR1).2.2.2, (resDD_sound AN.chkR2).2.2.2]
  · intro i; fin_cases i
    exacts [(chebC_sound AN.chkG0).2, (chebC_sound AN.chkG1).2, (chebC_sound AN.chkG2).2]

end RevealingRR.CertCheck.RBRes
