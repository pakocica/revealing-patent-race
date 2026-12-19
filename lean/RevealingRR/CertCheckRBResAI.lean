import RevealingRR.CertCheckRBResLib
import RevealingRR.TubeDataRootBox

set_option linter.style.longLine false

/-!
# Tube AI: field `AI_pair_residual` of `RootBox.Data_rootbox.Certificate`, by the kernel

The pair residual `Σᵢ hwᵢ² ≤ θ₀wAI²` (`RootBoxDataCert.lean`; the `residual` field of
`RootBox.PairIneqsA`; Proposition 8 `nprop:alleq`, N3 (`nlem:singleCrossing`, `prop:IR`)) on `ρ₁ ∈ [1706 / 10000, 1707 / 10000]`,
`h ∈ (0, 1/10000]`, `P₁ ∈ [qloAI, qhiAI]`, `π ∈ [πloAI, πhiAI]`, `v ∈ [0, 1]`, by
`CertCheckRBResLib.pairResidual_of` (identity (R1), mean value theorem, exact Chebyshev sums): the
kernel composes the exact polynomials of the clock-1 residual `r`, the belief field `φ` and the
slope gaps `Z_p − Z_W` of the centre `cAI` in `(u, τ) = (2p/pmaxAI − 1, 2(ρ − ρaAI)/(ρbAI − ρaAI) − 1)`
(`Ex.toPoly`), their formal partial derivatives (`dU`, `dV`), and bounds them by the sums of the
absolute values of their Chebyshev coefficients (`resDD`, `phiDD`, `chebC`, one declaration each).
Exact parts (component `0`: dd 2.063e-08, r 2.45e-13, gap 9.41e-14; `1`: dd 2.525e-08, r 2.96e-13, gap 1.58e-13; `2`: dd 9.957e-09, r 1.18e-13, gap 6.57e-14; `dd φ` 5.594e-01);
`√Σ boundᵢ² = 1.3097e-08` against `θ₀wAI = 1.70e-08`.
Generated file.
-/

namespace RevealingRR.CertCheck.RBRes.AI

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT RevealingRR.CertCheck.RBRes

/-- The clock-1 residual `r 0 = F 0 − Z_p 0 · F^p` at the centre `cAI` (environment `[ρ, p]`). -/
def R0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 5) 2)) (.mul (.add (.var 8) (.mul (.var 9) (.var 4))) (.sub .one (.var 5)))) (.mul (.var 2) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The clock-1 residual `r 1 = F 1 − Z_p 1 · F^p` at the centre `cAI` (environment `[ρ, p]`). -/
def R1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 8) (.var 5)) (.sub .one (.var 4)))) (.mul (.var 1) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The clock-1 residual `r 2 = F 2 − Z_p 2 · F^p` at the centre `cAI` (environment `[ρ, p]`). -/
def R2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 4) 2))) (.mul (.add (.var 8) (.var 5)) (.var 3))) (.mul (.var 0) (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))))

/-- The belief field `φ = F^p(ρ, Z_e, p)` at the centre (environment `[ρ, p]`). -/
def Phi : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.mul (.sub .one (.var 9)) (.sub (.var 3) (.mul (.var 9) (.var 4))))))))))))

/-- The slope gap `Z_p 0 − Z_W 0` of the centre (environment `[ρ, p]`). -/
def G0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.var 2) (.hz (rowsAI 3) (.var 7) (.var 6)))))))))))

/-- The slope gap `Z_p 1 − Z_W 1` of the centre (environment `[ρ, p]`). -/
def G1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.var 1) (.hz (rowsAI 4) (.var 7) (.var 6)))))))))))

/-- The slope gap `Z_p 2 − Z_W 2` of the centre (environment `[ρ, p]`). -/
def G2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.mul (.hzD (rowsAI 0) (.var 4) (.var 3)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.var 0) (.hz (rowsAI 5) (.var 7) (.var 6)))))))))))

/-- The variable polynomials: `ρ = 1707/10000 + 1/10000 τ`, `p = (pmaxAI/2)(1 + u)`. -/
def envP : List P2 := [[[1707 / 10000, 1 / 10000]], [[960293 / 5000000], [960293 / 5000000]]]

/-- `r 0`: exact polynomial; Chebyshev sums of `r 0`, `∂_u r 0`, `∂_τ r 0` (one kernel declaration). -/
theorem chkR0 : resDD R0 envP (122738703 / 500000000000000000000 : ℚ) (198478759 / 250000000000000000000 : ℚ) (103139391 / 50000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `r 1`: exact polynomial; Chebyshev sums of `r 1`, `∂_u r 1`, `∂_τ r 1` (one kernel declaration). -/
theorem chkR1 : resDD R1 envP (295526681 / 1000000000000000000000 : ℚ) (658757679 / 1000000000000000000000 : ℚ) (63132309 / 25000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `r 2`: exact polynomial; Chebyshev sums of `r 2`, `∂_u r 2`, `∂_τ r 2` (one kernel declaration). -/
theorem chkR2 : resDD R2 envP (14762447 / 125000000000000000000 : ℚ) (26550287 / 62500000000000000000 : ℚ) (124450209 / 125000000000000000000 : ℚ) = true := by
  decide +kernel

/-- `φ`: Chebyshev sums of `∂_u φ`, `∂_τ φ` (one kernel declaration). -/
theorem chkPhi : phiDD Phi envP (37318051 / 200000000 : ℚ) (190538191 / 10000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 0: its Chebyshev sum (one kernel declaration). -/
theorem chkG0 : chebC G0 envP (940867163 / 10000000000000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 1: its Chebyshev sum (one kernel declaration). -/
theorem chkG1 : chebC G1 envP (15823377 / 100000000000000000000 : ℚ) = true := by
  decide +kernel

/-- The slope gap 2: its Chebyshev sum (one kernel declaration). -/
theorem chkG2 : chebC G2 envP (328681683 / 5000000000000000000000 : ℚ) = true := by
  decide +kernel

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1)) = [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  unfold pmaxAI ρaAI ρbAI
  push_cast
  constructor <;> ring

theorem ev_eq {e : Ex} (h : e.polyOK = true) (ρ p : ℝ) :
    ev2 (e.toPoly envP) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) = e.eval [ρ, p] := by
  rw [Ex.toPoly_sound _ _ e envP h, envP_eval]

/-- The residual polynomials. -/
noncomputable def RP : Fin 3 → P2 := ![R0.toPoly envP, R1.toPoly envP, R2.toPoly envP]
/-- The slope-gap polynomials. -/
noncomputable def GP : Fin 3 → P2 := ![G0.toPoly envP, G1.toPoly envP, G2.toPoly envP]
/-- The belief-field polynomial. -/
noncomputable def ΦP : P2 := Phi.toPoly envP

/-- The certified bounds (`chkR*`, `chkPhi`, `chkG*`). -/
noncomputable def bS : Fin 3 → ℝ := fun i => ((![(122738703 / 500000000000000000000 : ℚ), (295526681 / 1000000000000000000000 : ℚ), (14762447 / 125000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bU : Fin 3 → ℝ := fun i => ((![(198478759 / 250000000000000000000 : ℚ), (658757679 / 1000000000000000000000 : ℚ), (26550287 / 62500000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bV : Fin 3 → ℝ := fun i => ((![(103139391 / 50000000000000000000 : ℚ), (63132309 / 25000000000000000000 : ℚ), (124450209 / 125000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bC : Fin 3 → ℝ := fun i => ((![(940867163 / 10000000000000000000000 : ℚ), (15823377 / 100000000000000000000 : ℚ), (328681683 / 5000000000000000000000 : ℚ)] : Fin 3 → ℚ) i : ℝ)
noncomputable def bΦU : ℝ := ((37318051 / 200000000 : ℚ) : ℝ)
noncomputable def bΦV : ℝ := ((190538191 / 10000000000000 : ℚ) : ℝ)

theorem hR0 (p ρ : ℝ) : resG FA FpA (EA cAI) (ZqA cAI) p ρ 0 = ev2 (RP 0) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (resDD_sound chkR0).1 ρ p).symm

theorem hR1 (p ρ : ℝ) : resG FA FpA (EA cAI) (ZqA cAI) p ρ 1 = ev2 (RP 1) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (resDD_sound chkR1).1 ρ p).symm

theorem hR2 (p ρ : ℝ) : resG FA FpA (EA cAI) (ZqA cAI) p ρ 2 = ev2 (RP 2) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (resDD_sound chkR2).1 ρ p).symm

theorem hΦ (p ρ : ℝ) : FpA ρ (EA cAI p ρ) p = ev2 ΦP (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (phiDD_sound chkPhi).1 ρ p).symm

theorem hG0 (p ρ : ℝ) : ZqA cAI p ρ 0 - WA cAI p ρ 0 = ev2 (GP 0) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (chebC_sound chkG0).1 ρ p).symm

theorem hG1 (p ρ : ℝ) : ZqA cAI p ρ 1 - WA cAI p ρ 1 = ev2 (GP 1) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (chebC_sound chkG1).1 ρ p).symm

theorem hG2 (p ρ : ℝ) : ZqA cAI p ρ 2 - WA cAI p ρ 2 = ev2 (GP 2) (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) :=
  (ev_eq (chebC_sound chkG2).1 ρ p).symm

theorem hθ : ∑ i, (qhiAI * (2 / pmaxAI * -πloAI * bU i + 2 / (ρbAI - ρaAI) * bV i) + -πloAI * bS i +
    qhiAI * bC i * (2 / pmaxAI * -πloAI * bΦU + 2 / (ρbAI - ρaAI) * bΦV)) ^ 2 ≤ θ₀wAI ^ 2 := by
  simp only [Fin.sum_univ_three, bS, bU, bV, bC, bΦU, bΦV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  norm_num [qhiAI, pmaxAI, πloAI, ρaAI, ρbAI, θ₀wAI]

end RevealingRR.CertCheck.RBRes.AI

namespace RevealingRR.CertCheck.RBRes

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.RootBox
open RevealingRR.RootBox.Data_rootbox RevealingRR.N7bT

/-- **`AI_pair_residual` of `RootBox.Data_rootbox.Certificate`, proved in Lean** (no external
certificate; Proposition 8 `nprop:alleq`, N3 (`nlem:singleCrossing`, `prop:IR`)): the `w`-face residual of the pair tube AI,
by `pairResidual_of` at the kernel checks of `RBRes.AI`. -/
theorem residualAI : ∀ ρ₁ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1 / 10000),
    ∀ P₁ ∈ Icc qloAI qhiAI, ∀ π ∈ Icc πloAI πhiAI, ∀ v ∈ Icc (0 : ℝ) 1, ∑ i, hwA ρ₁ h P₁ π v
    (ZeA cAI ρ₁ P₁ v) (ZWA cAI ρ₁ P₁ v) (ZwQA cAI ρ₁ h P₁ π v) (ZwQA' cAI ρ₁ h P₁ π v) i ^ 2 ≤
    θ₀wAI ^ 2 := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv
  rw [hwA_form]
  refine pairResidual_of FA FpA (EA cAI) (WA cAI) (ZqA cAI) (pmax := pmaxAI) (ρa := ρaAI) (ρb := ρbAI)
    AI.RP AI.GP AI.ΦP AI.bS AI.bU AI.bV AI.bC AI.bΦU AI.bΦV ?_ AI.hΦ ?_ ?_ ?_ ?_ ?_
    (phiDD_sound AI.chkPhi).2.1 (phiDD_sound AI.chkPhi).2.2 (by norm_num [pmaxAI])
    (by norm_num [ρaAI, ρbAI]) (by norm_num [ρaAI]) (by norm_num [ρbAI]) (by norm_num [qhiAI, pmaxAI])
    (by norm_num [qloAI, πloAI]) (by norm_num [πhiAI]) AI.hθ ρ₁ hρ h hh P₁ hP π hπ v hv
  · intro p ρ i; fin_cases i
    exacts [AI.hR0 p ρ, AI.hR1 p ρ, AI.hR2 p ρ]
  · intro p ρ i; fin_cases i
    exacts [AI.hG0 p ρ, AI.hG1 p ρ, AI.hG2 p ρ]
  · intro i; fin_cases i
    exacts [(resDD_sound AI.chkR0).2.1, (resDD_sound AI.chkR1).2.1, (resDD_sound AI.chkR2).2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound AI.chkR0).2.2.1, (resDD_sound AI.chkR1).2.2.1, (resDD_sound AI.chkR2).2.2.1]
  · intro i; fin_cases i
    exacts [(resDD_sound AI.chkR0).2.2.2, (resDD_sound AI.chkR1).2.2.2, (resDD_sound AI.chkR2).2.2.2]
  · intro i; fin_cases i
    exacts [(chebC_sound AI.chkG0).2, (chebC_sound AI.chkG1).2, (chebC_sound AI.chkG2).2]

end RevealingRR.CertCheck.RBRes
