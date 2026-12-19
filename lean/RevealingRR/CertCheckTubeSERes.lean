import RevealingRR.CertCheckTubeC1Box
import RevealingRR.N7bTubeDataRhoX

set_option linter.style.longLine false

/-!
# SE, field `.residual` of `N7bT.Data_rhox.Certificate.boxSE`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `p ∈ [0, p_max]`, `ρ ∈ J = Icc (7 / 5 : ℝ) (3 / 2)`, `h = (symSE).h ρ (Z p ρ) p (Z_p p ρ)`,
`Z = centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)` (`centerPlain`, `u = 2p/p_max − 1`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`, `ρ_a = 7/5`, `ρ_b = 3/2`):
the kernel composes the exact residual polynomials in `(u, v)` (`Ex.toPoly`), converts them to the
Chebyshev basis and bounds them on `[−1, 1]²` (`resCheck`, one declaration per component,
`TubeCert.residual_of_resChecks`). Component sums: 6.6370e-12, 3.3644e-12, 7.4023e-12, 8.0734e-12;
`Σ bᵢ / θ₀² = 0.89461`. Generated file.
-/

namespace RevealingRR.CertCheck.TubeSERes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_rhox RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `(symSE).h ρ (Z p ρ) p (Z_p p ρ) 0` of SE (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.hz (rowsSE 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSE 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSE 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSE 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSE 0) (.var 5) (.var 4)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 1) (.var 6) (.var 5)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 2) (.var 7) (.var 6)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 3) (.var 8) (.var 7)) (.div (.nat 2) (.div .one (.nat 4))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 7) 2)) (.mul (.add (.var 10) (.mul (.var 11) (.var 7))) (.sub .one (.var 7)))) (.mul (.var 3) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(symSE).h ρ (Z p ρ) p (Z_p p ρ) 1` of SE (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.hz (rowsSE 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSE 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSE 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSE 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSE 0) (.var 5) (.var 4)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 1) (.var 6) (.var 5)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 2) (.var 7) (.var 6)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 3) (.var 8) (.var 7)) (.div (.nat 2) (.div .one (.nat 4))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 6) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 7) 2))) (.mul (.add (.var 10) (.mul (.var 11) (.var 7))) (.var 6))) (.mul (.var 2) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(symSE).h ρ (Z p ρ) p (Z_p p ρ) 2` of SE (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.hz (rowsSE 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSE 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSE 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSE 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSE 0) (.var 5) (.var 4)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 1) (.var 6) (.var 5)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 2) (.var 7) (.var 6)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 3) (.var 8) (.var 7)) (.div (.nat 2) (.div .one (.nat 4))))
  (.sub (.sub (.sub (.mul (.add (.sub (.add (.var 7) (.var 10)) (.var 11)) (.mul (.mul (.nat 2) (.var 11)) (.var 7))) (.var 5)) (.mul (.var 7) (.sub .one (.var 7)))) (.mul (.var 5) (.sub (.sub (.add (.mul (.mul (.neg (.var 11)) (.sub .one (.var 11))) (.var 5)) (.mul (.sub .one (.var 11)) (.var 4))) (.sub (.var 6) (.mul (.var 11) (.var 7)))) (.mul (.sub .one (.var 11)) (.var 7))))) (.mul (.var 1) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- `(symSE).h ρ (Z p ρ) p (Z_p p ρ) 3` of SE (environment `[ρ, p]`). -/
def h3 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div .one (.nat 4)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 7) (.nat 5)))) (.sub (.div (.nat 3) (.nat 2)) (.div (.nat 7) (.nat 5)))) .one)
  (.lett (.hz (rowsSE 0) (.var 1) (.var 0))
  (.lett (.hz (rowsSE 1) (.var 2) (.var 1))
  (.lett (.hz (rowsSE 2) (.var 3) (.var 2))
  (.lett (.hz (rowsSE 3) (.var 4) (.var 3))
  (.lett (.mul (.hzD (rowsSE 0) (.var 5) (.var 4)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 1) (.var 6) (.var 5)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 2) (.var 7) (.var 6)) (.div (.nat 2) (.div .one (.nat 4))))
  (.lett (.mul (.hzD (rowsSE 3) (.var 8) (.var 7)) (.div (.nat 2) (.div .one (.nat 4))))
  (.sub (.sub (.add (.add (.mul (.add (.neg (.var 7)) (.mul (.var 11) (.var 6))) (.var 5)) (.mul (.add (.add (.var 6) (.var 10)) (.mul (.var 11) (.var 7))) (.var 4))) (.mul (.var 7) (.var 6))) (.mul (.var 4) (.sub (.sub (.add (.mul (.mul (.neg (.var 11)) (.sub .one (.var 11))) (.var 5)) (.mul (.sub .one (.var 11)) (.var 4))) (.sub (.var 6) (.mul (.var 11) (.var 7)))) (.mul (.sub .one (.var 11)) (.var 7))))) (.mul (.var 0) (.mul (.sub .one (.var 11)) (.sub (.var 6) (.mul (.var 11) (.var 7))))))))))))))))

/-- The variable polynomials: `ρ = 29/20 + 1/20 v`, `p = (p_max/2)(1 + u)`. -/
def envP : List P2 := [[[29 / 20, 1 / 20]], [[1 / 8], [1 / 8]]]

/-- Component 0: `h0² ≤ b0` on `[−1, 1]²` (one kernel declaration). -/
theorem chk0 : resCheck [h0] envP (32189161581989948902012341 / 730750818665451459101842416358141509827966271488) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1` on `[−1, 1]²` (one kernel declaration). -/
theorem chk1 : resCheck [h1] envP (16542989085237837517557347 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2` on `[−1, 1]²` (one kernel declaration). -/
theorem chk2 : resCheck [h2] envP (20020428395268210839876893 / 365375409332725729550921208179070754913983135744) = true := by
  decide +kernel

/-- Component 3: `h3² ≤ b3` on `[−1, 1]²` (one kernel declaration). -/
theorem chk3 : resCheck [h3] envP (5953813382568260333947543 / 91343852333181432387730302044767688728495783936) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheck [e] envP b = true) [h0, h1, h2, h3] [32189161581989948902012341 / 730750818665451459101842416358141509827966271488, 16542989085237837517557347 / 1461501637330902918203684832716283019655932542976, 20020428395268210839876893 / 365375409332725729550921208179070754913983135744, 5953813382568260333947543 / 91343852333181432387730302044767688728495783936] :=
  (.cons chk0 (.cons chk1 (.cons chk2 (.cons chk3 .nil))))

theorem reify (ρ p : ℝ) :
    ∑ i, (symSE).h ρ ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Z p ρ) p ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2, h3] [ρ, p] :=
  sum_four_eq_sqSum _ h0 h1 h2 h3 [ρ, p] rfl rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / (1 / 4)) + -1) (2 * (ρ - (7 / 5)) / ((3 / 2) - (7 / 5)) - 1)) = [ρ, p] := by
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`N7bT.Data_rhox.Certificate.boxSE.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (7 / 5 : ℝ) (3 / 2), ∀ p ∈ Icc 0 ((fun _ => 1 / 4) ρ),
    ∑ i, (symSE).h ρ ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Z p ρ) p ((centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)).Zp p ρ) i ^ 2 ≤ (fun _ => θ₀SE) ρ ^ 2 :=
  residual_of_resChecks [h0, h1, h2, h3] envP _ chks (fun _ p => p * (2 / (1 / 4)) + -1)
    (fun ρ _ => 2 * (ρ - (7 / 5)) / ((3 / 2) - (7 / 5)) - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num) (by norm_num) hp)
    (fun _ hρ _ _ => abs_vPlain_le (by norm_num) hρ)
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [θ₀SE])

end RevealingRR.CertCheck.TubeSERes
