import RevealingRR.CertCheckTubeC1Box
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# AN, field `.residual` of `RootBox.Data_rootbox.Certificate.AN_tube_box`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `p ∈ [0, p_max]`, `ρ ∈ J = Icc (1113 / 10000 : ℝ) (1114 / 10000)`, `h = (N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ)`,
`Z = cAN` (`centerPlain`, `u = 2p/p_max − 1`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`, `ρ_a = 1113/10000`, `ρ_b = 223/2000`):
the kernel composes the exact residual polynomials in `(u, v)` (`Ex.toPoly`), converts them to the
Chebyshev basis and bounds them on `[−1, 1]²` (`resCheck`, one declaration per component,
`TubeCert.residual_of_resChecks`). Component sums: 3.3394e-13, 4.5937e-13, 1.7126e-13, 3.8197e-13, 7.8085e-13, 5.2618e-13;
`Σ bᵢ / θ₀² = 0.61527`. Generated file.
-/

namespace RevealingRR.CertCheck.TubeANRes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 0` of AN (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 11) 2)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.sub .one (.var 11)))) (.mul (.var 5) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 1` of AN (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.mul (.add (.var 14) (.var 11)) (.sub .one (.var 10)))) (.mul (.var 4) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 2` of AN (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 9) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 10) 2))) (.mul (.add (.var 14) (.var 11)) (.var 9))) (.mul (.var 3) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 3` of AN (environment `[ρ, p]`). -/
def h3 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.sub (.add (.mul (.var 11) (.var 8)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.var 8))) (.mul (.add (.var 10) (.mul (.var 15) (.var 7))) (.sub .one (.var 11)))) (.mul (.var 8) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 2) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 4` of AN (environment `[ρ, p]`). -/
def h4 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.add (.mul (.neg (.sub .one (.var 10))) (.var 8)) (.mul (.add (.add (.var 10) (.var 14)) (.var 11)) (.var 7))) (.mul (.var 7) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 1) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAN).h ρ (Z p ρ) p (Z_p p ρ) 5` of AN (environment `[ρ, p]`). -/
def h5 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 1113) (.nat 10000)))) (.sub (.div (.nat 223) (.nat 2000)) (.div (.nat 1113) (.nat 10000)))) .one)
  (.lett (.hz (rowsAN 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAN 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAN 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAN 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAN 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAN 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAN 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.lett (.mul (.hzD (rowsAN 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 4083547) (.nat 10000000))))
  (.sub (.sub (.add (.sub (.mul (.var 9) (.var 8)) (.mul (.var 10) (.var 7))) (.mul (.add (.add (.var 9) (.var 14)) (.var 11)) (.var 6))) (.mul (.var 6) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 0) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- The variable polynomials: `ρ = 557/5000 + 1/10000 v`, `p = (p_max/2)(1 + u)`. -/
def envP : List P2 := [[[557 / 5000, 1 / 10000]], [[4083547 / 20000000], [4083547 / 20000000]]]

/-- Component 0: `h0² ≤ b0` on `[−1, 1]²` (one kernel declaration). -/
theorem chk0 : resCheck [h0] envP (81488264172833809289763 / 730750818665451459101842416358141509827966271488) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1` on `[−1, 1]²` (one kernel declaration). -/
theorem chk1 : resCheck [h1] envP (308407174770138990671027 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2` on `[−1, 1]²` (one kernel declaration). -/
theorem chk2 : resCheck [h2] envP (42868315106397784662023 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 3: `h3² ≤ b3` on `[−1, 1]²` (one kernel declaration). -/
theorem chk3 : resCheck [h3] envP (53307817394394689812063 / 365375409332725729550921208179070754913983135744) = true := by
  decide +kernel

/-- Component 4: `h4² ≤ b4` on `[−1, 1]²` (one kernel declaration). -/
theorem chk4 : resCheck [h4] envP (891115848356298954290547 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 5: `h5² ≤ b5` on `[−1, 1]²` (one kernel declaration). -/
theorem chk5 : resCheck [h5] envP (404645786650221049268377 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheck [e] envP b = true) [h0, h1, h2, h3, h4, h5] [81488264172833809289763 / 730750818665451459101842416358141509827966271488, 308407174770138990671027 / 1461501637330902918203684832716283019655932542976, 42868315106397784662023 / 1461501637330902918203684832716283019655932542976, 53307817394394689812063 / 365375409332725729550921208179070754913983135744, 891115848356298954290547 / 1461501637330902918203684832716283019655932542976, 404645786650221049268377 / 1461501637330902918203684832716283019655932542976] :=
  (.cons chk0 (.cons chk1 (.cons chk2 (.cons chk3 (.cons chk4 (.cons chk5 .nil))))))

theorem reify (ρ p : ℝ) :
    ∑ i, (N7bT.symAEw dAN).h ρ ((cAN).Z p ρ) p ((cAN).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2, h3, h4, h5] [ρ, p] :=
  sum_six_eq_sqSum _ h0 h1 h2 h3 h4 h5 [ρ, p] rfl rfl rfl rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxAN) + -1) (2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1)) = [ρ, p] := by
  unfold pmaxAN ρaAN ρbAN
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`RootBox.Data_rootbox.Certificate.AN_tube_box.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ p ∈ Icc 0 ((fun _ => pmaxAN) ρ),
    ∑ i, (N7bT.symAEw dAN).h ρ ((cAN).Z p ρ) p ((cAN).Zp p ρ) i ^ 2 ≤ (fun _ => θ₀AN) ρ ^ 2 :=
  residual_of_resChecks [h0, h1, h2, h3, h4, h5] envP _ chks (fun _ p => p * (2 / pmaxAN) + -1)
    (fun ρ _ => 2 * (ρ - ρaAN) / (ρbAN - ρaAN) - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num [pmaxAN]) (by norm_num [pmaxAN]) hp)
    (fun _ hρ _ _ => abs_vPlain_le (by norm_num [ρaAN, ρbAN])
      ⟨by unfold ρaAN; linarith [hρ.1], by unfold ρbAN; linarith [hρ.2]⟩)
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [θ₀AN])

end RevealingRR.CertCheck.TubeANRes
