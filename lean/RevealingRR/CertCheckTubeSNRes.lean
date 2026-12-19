import RevealingRR.CertCheckTubeC1Box
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# SN, field `.residual` of `RootBox.Data_rootbox.Certificate.SN_tube_box`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `p ∈ [0, p_max]`, `ρ ∈ J = Icc (1113 / 10000 : ℝ) (1114 / 10000)`, `h = (N7bT.symSEw dSN).h ρ (Z p ρ) p (Z_p p ρ)`,
`Z = cSN` (`centerPlain`, `u = 2p/p_max − 1`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`, `ρ_a = 1113/10000`, `ρ_b = 223/2000`):
the kernel composes the exact residual polynomials in `(u, v)` (`Ex.toPoly`), converts them to the
Chebyshev basis and bounds them on `[−1, 1]²` (`resCheck`, one declaration per component,
`TubeCert.residual_of_resChecks`). Component sums: 2.3565e-12, 8.5554e-13, 2.8754e-11, 1.2451e-11;
`Σ bᵢ / θ₀² = 0.61755`. Generated file.
-/

namespace RevealingRR.CertCheck.TubeSNRes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `(N7bT.symSEw dSN).h ρ (Z p ρ) p (Z_p p ρ) 0` of SN (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSN 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSN 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 3) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 7) 2)) (.mul (.add (.var 10) (.mul (.var 11) (.var 7))) (.sub .one (.var 7)))) (.mul (.var 3) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(N7bT.symSEw dSN).h ρ (Z p ρ) p (Z_p p ρ) 1` of SN (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSN 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSN 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 3) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 6) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 7) 2))) (.mul (.add (.var 10) (.mul (.var 11) (.var 7))) (.var 6))) (.mul (.var 2) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(N7bT.symSEw dSN).h ρ (Z p ρ) p (Z_p p ρ) 2` of SN (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSN 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSN 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 3) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.sub (.sub (.mul (.add (.sub (.add (.var 7) (.var 10)) (.var 11)) (.mul (.mul (.nat 2) (.var 11)) (.var 7))) (.var 5)) (.mul (.var 7) (.sub .one (.var 7)))) (.mul (.var 5) (.sub (.sub (.add (.mul (.mul (.neg (.var 11)) (.sub .one (.var 11))) (.var 5)) (.mul (.sub .one (.var 11)) (.var 4))) (.sub (.var 6) (.mul (.var 11) (.var 7)))) (.mul (.sub .one (.var 11)) (.var 7))))) (.mul (.var 1) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(N7bT.symSEw dSN).h ρ (Z p ρ) p (Z_p p ρ) 3` of SN (environment `[ρ, p]`). -/
def h3 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsSN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSN 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSN 0) (.var 5) (.var 4)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 1) (.var 6) (.var 5)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 2) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsSN 3) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 5174917) (.nat 10000000))))
  (.sub (.sub (.add (.add (.mul (.add (.neg (.var 7)) (.mul (.var 11) (.var 6))) (.var 5)) (.mul (.add (.add (.var 6) (.var 10)) (.mul (.var 11) (.var 7))) (.var 4))) (.mul (.var 7) (.var 6))) (.mul (.var 4) (.sub (.sub (.add (.mul (.mul (.neg (.var 11)) (.sub .one (.var 11))) (.var 5)) (.mul (.sub .one (.var 11)) (.var 4))) (.sub (.var 6) (.mul (.var 11) (.var 7)))) (.mul (.sub .one (.var 11)) (.var 7))))) (.mul (.var 0) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- The variable polynomials: `ρ = 557/5000 + 1/10000 v`, `p = (p_max/2)(1 + u)`. -/
def envP : List P2 := [[[557 / 5000, 1 / 10000]], [[5174917 / 20000000], [5174917 / 20000000]]]

/-- Component 0: `h0² ≤ b0` on `[−1, 1]²` (one kernel declaration). -/
theorem chk0 : resCheck [h0] envP (8116194071256958104729783 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1` on `[−1, 1]²` (one kernel declaration). -/
theorem chk1 : resCheck [h1] envP (1069737467955951048093575 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2` on `[−1, 1]²` (one kernel declaration). -/
theorem chk2 : resCheck [h2] envP (18880148932008429698441553 / 22835963083295358096932575511191922182123945984) = true := by
  decide +kernel

/-- Component 3: `h3² ≤ b3` on `[−1, 1]²` (one kernel declaration). -/
theorem chk3 : resCheck [h3] envP (113285244392695806457403611 / 730750818665451459101842416358141509827966271488) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheck [e] envP b = true) [h0, h1, h2, h3] [8116194071256958104729783 / 1461501637330902918203684832716283019655932542976, 1069737467955951048093575 / 1461501637330902918203684832716283019655932542976, 18880148932008429698441553 / 22835963083295358096932575511191922182123945984, 113285244392695806457403611 / 730750818665451459101842416358141509827966271488] :=
  (.cons chk0 (.cons chk1 (.cons chk2 (.cons chk3 .nil))))

theorem reify (ρ p : ℝ) :
    ∑ i, (N7bT.symSEw dSN).h ρ ((cSN).Z p ρ) p ((cSN).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2, h3] [ρ, p] :=
  sum_four_eq_sqSum _ h0 h1 h2 h3 [ρ, p] rfl rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxSN) + -1) (2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1)) = [ρ, p] := by
  unfold pmaxSN ρaSN ρbSN
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`RootBox.Data_rootbox.Certificate.SN_tube_box.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ p ∈ Icc 0 ((fun _ => pmaxSN) ρ),
    ∑ i, (N7bT.symSEw dSN).h ρ ((cSN).Z p ρ) p ((cSN).Zp p ρ) i ^ 2 ≤ (fun _ => θ₀SN) ρ ^ 2 :=
  residual_of_resChecks [h0, h1, h2, h3] envP _ chks (fun _ p => p * (2 / pmaxSN) + -1)
    (fun ρ _ => 2 * (ρ - ρaSN) / (ρbSN - ρaSN) - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num [pmaxSN]) (by norm_num [pmaxSN]) hp)
    (fun _ hρ _ _ => abs_vPlain_le (by norm_num [ρaSN, ρbSN])
      ⟨by unfold ρaSN; linarith [hρ.1], by unfold ρbSN; linarith [hρ.2]⟩)
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [θ₀SN])

end RevealingRR.CertCheck.TubeSNRes
