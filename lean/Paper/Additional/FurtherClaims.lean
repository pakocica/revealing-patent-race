import RevealingRR.MainTheoremInLean
import RevealingRR.EffCompInLean
import RevealingRR.WelfareEffInLean

/-!
# Further claims from computation, proved in Lean

The paper makes a few claims outside its numbered statements on the basis of numerical
computation, and says that a computer-assisted proof certified in Lean shows them. Each theorem
below states such a claim and is proved completely in Lean. None of them is used in the proof of a
numbered result. Claims that belong to a numbered statement (for example the thresholds, which are
part of Lemma F.1) are stated with that statement, not here.

Lean works at a = v = 1 with r = ρ (the change of units of Lemma A.3); the claims are comparisons
of efforts, which scale by the same factor v/a, so they hold at all parameters.
-/

set_option linter.style.longLine false

namespace Paper.Claims

open RevealingRR RevealingRR.MainTheorem

/-- **Proposition 5, footnote** (Section 6). Claim from computation; proved in Lean.

Statement: Firm B's effort before its first breakthrough decreases over time, as in the symmetric game, and B's effort jumps up when its first breakthrough arrives: e0B_t < e1B_t. The Supplementary Appendix (proof of Proposition 4, Section SE) refers to the same fact, that (E0B)' < 0 globally, as shown by numerical computation and a computer-assisted proof.
In Lean: At a = v = 1, for every ρ > 0. Two parts. (1) Along the path: for every prior in [0, p*_BA) and every solution x of the problem of Section 6 (`Asymmetric.IsProblemSol`; x t 2 is e0B_t, x t 1 is e1B_t), the drift of e0B is negative and e0B_t < e1B_t at every t ≥ 0, and e0B_t is strictly decreasing. (2) For the strategy functions: E0B is strictly decreasing on [0, p*_BA) and E0B < E1B there. Part (2) is strict monotonicity, not a negative derivative at every belief.
Proof in the paper: none; the footnote cites the computation and the Lean proof.
Proof in Lean: `Unconditional.prop_1peff_footnote_path_inLean`, `Unconditional.prop_1peff_footnote_inLean`.
-/
theorem proposition_5_footnote {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ (ph : ℝ) (x : ℝ → Fin 4 → ℝ), 0 ≤ ph → ph < pStarA ρ → Asymmetric.IsProblemSol ρ ph x →
      (∀ (t : ℝ), 0 ≤ t → Asymmetric.field ρ (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
        StrictAntiOn (fun (t : ℝ) => x t 2) (Set.Ici 0)) ∧
    (StrictAntiOn (E0B ρ) (Set.Ico 0 (pStarA ρ)) ∧ ∀ q ∈ Set.Ico 0 (pStarA ρ), E0B ρ q < E1B ρ q) :=
  ⟨fun _ _ hph0 hph hx => Unconditional.prop_1peff_footnote_path_inLean hρ hph0 hph hx,
    Unconditional.prop_1peff_footnote_inLean hρ⟩

/-- **Efforts after a revelation, Figure 2** (Section 7). Claim from computation; proved in Lean.

Statement: For all parameter values, E0B(p) < E0S(p) and E1B(p) > E1S(p) for all p in [0, p*_S): firm A's revelation discourages the rival while the rival has no breakthrough, and spurs it once it has one.
In Lean: The same, at a = v = 1, for every ρ > 0 (E0B, E1B are the efforts of Section 6, E0S, E1S those of Section 5, as functions of the belief). `Unconditional.effcomp_closed_inLean` also covers p = p*_S.
Proof in the paper: none; the text cites numerical computation and the Lean proof.
Proof in Lean: `Unconditional.effcomp_inLean`.
-/
theorem efforts_after_revelation {ρ : ℝ} (hρ : 0 < ρ) (p : ℝ) :
    p ∈ Set.Ico 0 (pStarS ρ) → E0B ρ p < E0S ρ p ∧ E1S ρ p < E1B ρ p :=
  Unconditional.effcomp_inLean hρ p

/-- **Welfare paragraph, the four effort comparisons** (Section 7.4). Claim from computation; proved in Lean.

Statement: Under complete information a firm known to be behind is discouraged and the firm ahead slackens, while the higher effort under complete information applies when neither or both firms have a breakthrough: e01_C < E0S(p), e10_C < E1S(p), E0S(p) < e00_C and E1S(p) < e11_C at the beliefs of the private-information race.
In Lean: For 0 < ρ ≤ 10 and every p in [0, p*_S], with the complete-information efforts of the equilibrium of Section 3 (`Model.pubProfile ρ`, at a = v = 1). Not proved for ρ > 10. The welfare criteria themselves (expected time to patent, joint profits) and the comparison "faster for ρ below about 0.19" are numerical only. For ρ ≤ 1/2 the comparison holds for every solution of the effort system of Section 3 (`Unconditional.welfare_efforts_system_inLean`).
Proof in the paper: none; the paragraph rests on computation.
Proof in Lean: `Unconditional.welfare_efforts10_inLean`.
-/
theorem welfare_effort_comparisons {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 10) (p : ℝ) :
    p ∈ Set.Icc 0 (pStarS ρ) →
      (Model.pubProfile ρ).e 1 0 < E1S ρ p ∧
        (Model.pubProfile ρ).e 0 1 < E0S ρ p ∧
          E0S ρ p < (Model.pubProfile ρ).e 0 0 ∧ E1S ρ p < (Model.pubProfile ρ).e 1 1 :=
  Unconditional.welfare_efforts10_inLean hρ hρ1 p

end Paper.Claims
