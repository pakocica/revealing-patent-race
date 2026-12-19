import RevealingRR.CertCheckTubeC1Box
import RevealingRR.RootBoxDataCert

set_option linter.style.longLine false

/-!
# AI, field `.residual` of `RootBox.Data_rootbox.Certificate.AI_tube_box`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` on `p ∈ [0, p_max]`, `ρ ∈ J = Icc (1706 / 10000 : ℝ) (1707 / 10000)`, `h = (N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ)`,
`Z = cAI` (`centerPlain`, `u = 2p/p_max − 1`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`, `ρ_a = 853/5000`, `ρ_b = 427/2500`):
the kernel composes the exact residual polynomials in `(u, v)` (`Ex.toPoly`), converts them to the
Chebyshev basis and bounds them on `[−1, 1]²` (`resCheck`, one declaration per component,
`TubeCert.residual_of_resChecks`). Component sums: 2.4548e-13, 2.9553e-13, 1.1810e-13, 2.3096e-13, 3.6092e-13, 2.4420e-13;
`Σ bᵢ / θ₀² = 0.63247`. Generated file.
-/

namespace RevealingRR.CertCheck.TubeAIRes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.RootBox RevealingRR.CertCheck
open RevealingRR.RootBox.Data_rootbox
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeCert

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 0` of AI (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 11) 2)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.sub .one (.var 11)))) (.mul (.var 5) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 1` of AI (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 10) 2)) (.mul (.add (.var 14) (.var 11)) (.sub .one (.var 10)))) (.mul (.var 4) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 2` of AI (environment `[ρ, p]`). -/
def h2 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 9) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 10) 2))) (.mul (.add (.var 14) (.var 11)) (.var 9))) (.mul (.var 3) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 3` of AI (environment `[ρ, p]`). -/
def h3 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.sub (.add (.mul (.var 11) (.var 8)) (.mul (.add (.var 14) (.mul (.var 15) (.var 10))) (.var 8))) (.mul (.add (.var 10) (.mul (.var 15) (.var 7))) (.sub .one (.var 11)))) (.mul (.var 8) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 2) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 4` of AI (environment `[ρ, p]`). -/
def h4 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.add (.mul (.neg (.sub .one (.var 10))) (.var 8)) (.mul (.add (.add (.var 10) (.var 14)) (.var 11)) (.var 7))) (.mul (.var 7) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 1) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- `(N7bT.symAEw dAI).h ρ (Z p ρ) p (Z_p p ρ) 5` of AI (environment `[ρ, p]`). -/
def h5 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 1) (.div (.nat 853) (.nat 5000)))) (.sub (.div (.nat 427) (.nat 2500)) (.div (.nat 853) (.nat 5000)))) .one)
  (.lett (.hz (rowsAI 0) (.var 1) (.var 0))
  (.lett (.hz (rowsAI 1) (.var 2) (.var 1))
  (.lett (.hz (rowsAI 2) (.var 3) (.var 2))
  (.lett (.hz (rowsAI 3) (.var 4) (.var 3))
  (.lett (.hz (rowsAI 4) (.var 5) (.var 4))
  (.lett (.hz (rowsAI 5) (.var 6) (.var 5))
  (.lett (.mul (.hzD (rowsAI 0) (.var 7) (.var 6)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 1) (.var 8) (.var 7)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 2) (.var 9) (.var 8)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 3) (.var 10) (.var 9)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 4) (.var 11) (.var 10)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.lett (.mul (.hzD (rowsAI 5) (.var 12) (.var 11)) (.div (.nat 2) (.div (.nat 960293) (.nat 2500000))))
  (.sub (.sub (.add (.sub (.mul (.var 9) (.var 8)) (.mul (.var 10) (.var 7))) (.mul (.add (.add (.var 9) (.var 14)) (.var 11)) (.var 6))) (.mul (.var 6) (.add (.neg (.sub (.var 9) (.mul (.var 15) (.var 10)))) (.mul (.sub .one (.var 15)) (.sub (.var 6) (.add (.var 10) (.mul (.var 15) (.var 7)))))))) (.mul (.var 0) (.mul (.sub .one (.var 15)) (.sub (.var 9) (.mul (.var 15) (.var 10))))))))))))))))))))

/-- The variable polynomials: `ρ = 1707/10000 + 1/10000 v`, `p = (p_max/2)(1 + u)`. -/
def envP : List P2 := [[[1707 / 10000, 1 / 10000]], [[960293 / 5000000], [960293 / 5000000]]]

/-- Component 0: `h0² ≤ b0` on `[−1, 1]²` (one kernel declaration). -/
theorem chk0 : resCheck [h0] envP (88068856051528550566553 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 1: `h1² ≤ b1` on `[−1, 1]²` (one kernel declaration). -/
theorem chk1 : resCheck [h1] envP (127641734364342863657437 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 2: `h2² ≤ b2` on `[−1, 1]²` (one kernel declaration). -/
theorem chk2 : resCheck [h2] envP (5096077045197315192237 / 365375409332725729550921208179070754913983135744) = true := by
  decide +kernel

/-- Component 3: `h3² ≤ b3` on `[−1, 1]²` (one kernel declaration). -/
theorem chk3 : resCheck [h3] envP (77958854712811182772519 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 4: `h4² ≤ b4` on `[−1, 1]²` (one kernel declaration). -/
theorem chk4 : resCheck [h4] envP (190379206796980472692245 / 1461501637330902918203684832716283019655932542976) = true := by
  decide +kernel

/-- Component 5: `h5² ≤ b5` on `[−1, 1]²` (one kernel declaration). -/
theorem chk5 : resCheck [h5] envP (43575795400828621308329 / 730750818665451459101842416358141509827966271488) = true := by
  decide +kernel

theorem chks : List.Forall₂ (fun e b => resCheck [e] envP b = true) [h0, h1, h2, h3, h4, h5] [88068856051528550566553 / 1461501637330902918203684832716283019655932542976, 127641734364342863657437 / 1461501637330902918203684832716283019655932542976, 5096077045197315192237 / 365375409332725729550921208179070754913983135744, 77958854712811182772519 / 1461501637330902918203684832716283019655932542976, 190379206796980472692245 / 1461501637330902918203684832716283019655932542976, 43575795400828621308329 / 730750818665451459101842416358141509827966271488] :=
  (.cons chk0 (.cons chk1 (.cons chk2 (.cons chk3 (.cons chk4 (.cons chk5 .nil))))))

theorem reify (ρ p : ℝ) :
    ∑ i, (N7bT.symAEw dAI).h ρ ((cAI).Z p ρ) p ((cAI).Zp p ρ) i ^ 2 = sqSum [h0, h1, h2, h3, h4, h5] [ρ, p] :=
  sum_six_eq_sqSum _ h0 h1 h2 h3 h4 h5 [ρ, p] rfl rfl rfl rfl rfl rfl

theorem envP_eval (ρ p : ℝ) :
    envP.map (fun P => ev2 P (p * (2 / pmaxAI) + -1) (2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1)) = [ρ, p] := by
  unfold pmaxAI ρaAI ρbAI
  simp only [envP, List.map_cons, List.map_nil, ev2_def, horner, List.cons.injEq, and_true]
  push_cast
  constructor <;> ring

/-- **`RootBox.Data_rootbox.Certificate.AI_tube_box.residual`, proved in Lean** (no external certificate). -/
theorem residual_field : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Icc 0 ((fun _ => pmaxAI) ρ),
    ∑ i, (N7bT.symAEw dAI).h ρ ((cAI).Z p ρ) p ((cAI).Zp p ρ) i ^ 2 ≤ (fun _ => θ₀AI) ρ ^ 2 :=
  residual_of_resChecks [h0, h1, h2, h3, h4, h5] envP _ chks (fun _ p => p * (2 / pmaxAI) + -1)
    (fun ρ _ => 2 * (ρ - ρaAI) / (ρbAI - ρaAI) - 1) (fun ρ p => [ρ, p])
    (fun _ _ _ hp => abs_u_le (by norm_num [pmaxAI]) (by norm_num [pmaxAI]) hp)
    (fun _ hρ _ _ => abs_vPlain_le (by norm_num [ρaAI, ρbAI])
      ⟨by unfold ρaAI; linarith [hρ.1], by unfold ρbAI; linarith [hρ.2]⟩)
    (fun ρ _ p _ => envP_eval ρ p)
    (fun ρ _ p _ => (reify ρ p).le)
    (fun _ _ => by norm_num [θ₀AI])

end RevealingRR.CertCheck.TubeAIRes
