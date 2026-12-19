import RevealingRR.Common
import RevealingRR.Belief
import RevealingRR.CompleteInfo
import RevealingRR.CompleteInfoOnlySymmetric
import RevealingRR.CompleteInfoScale
import RevealingRR.Symmetric
import RevealingRR.SymmetricLinear
import RevealingRR.SymmetricDynamics
import RevealingRR.SymmetricDynamicsEq
import RevealingRR.SymmetricIsocline
import RevealingRR.Asymmetric
import RevealingRR.AsymmetricDynamics
import RevealingRR.AsymmetricInformed
import RevealingRR.AsymmetricCompare
import RevealingRR.AsymmetricShortProofs
import RevealingRR.Unconditional
import RevealingRR.SMProof
import RevealingRR.Revelation
import RevealingRR.InstantRevelation
import RevealingRR.MainTheorem
import RevealingRR.D4iii
import RevealingRR.N7bJunction
import RevealingRR.ModelPayoff
import RevealingRR.ModelNecessity
import RevealingRR.ModelVerification
import RevealingRR.ModelBelief
import RevealingRR.ModelScaling
import RevealingRR.ModelScalingAsym
import RevealingRR.ModelAsymCrit
import RevealingRR.ModelAtomsScale
import RevealingRR.ModelAtomsPost
import RevealingRR.ModelV11
import RevealingRR.ModelMain

/-!
# Additional: verification of results proved in the paper

Each theorem below is a result of the paper whose proof is written out in full in the paper, its
Appendix or its Supplementary Appendix. The Lean theorem states the same result (the docstring
lists every difference) and Lean checks a proof of it. That proof is the formalization's own and
need not follow the argument of the paper: Lean verifies the statement, not the written proof.
The paper does not rely on these theorems; what it relies on is in `Paper/Essential.lean`.

Each theorem restates its formal statement in full and is proved in a line or a few lines from
theorems of the library `RevealingRR`, named in the docstring under "Proof in Lean". The index of
all results is `Paper/INDEX.md`.

Conventions. In the paper the parameters are the prize `v`, the effort cost `a e^2/2` and the
interest rate `r`; after the change of units of Lemma A.3 only `ρ = a r / v` matters, and many
Lean statements are at `a = v = 1` with `r = ρ`. Uniqueness of an equilibrium means uniqueness
of what happens along the equilibrium path (beliefs, efforts and values at every date).
-/

set_option linter.style.longLine false

namespace Paper

open RevealingRR

/-! ## Main text -/

/-- **Proposition 1** (Section 3). Proved in the paper; verified in Lean.

Label: `prop:pub`.
Statement: In a patent race with complete information, there is a unique Markov perfect equilibrium, and it is symmetric. In equilibrium a rival's breakthrough (i) discourages a firm that has no breakthrough of its own (e01 < e00) and (ii) spurs a firm that already has one (e10 < e11).
In Lean: For all a, v, r > 0. An equilibrium is a pair of profiles, one per firm (an effort and a value in each state (k,l)), that satisfy the Bellman equations of the paper with prize v and cost a e^2/2 (`CompleteInfo.IsMPEG`); no symmetry is assumed. Lean proves that exactly one such pair exists, that its two profiles are equal and form a symmetric equilibrium (`CompleteInfo.IsSymMPEG`), and that it has e01 < e00 and e10 < e11. The second half states the same for equilibria in stationary Markov strategies, where a deviation is any other stationary Markov strategy (`CompleteInfo.IsMarkovEqG`). Deviations to arbitrary effort paths are covered in state (1,1) only (`Model.existsUnique_isMPE11`).
Proof in the paper: Appendix B, with Lemma B.1.
Proof in Lean: `CompleteInfo.only_symmetric_mpe_general`, `CompleteInfo.prop_pub_general`, `CompleteInfo.only_symmetric_markov_general`.
-/
theorem proposition_1 {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) :
    ((∃! q : CompleteInfo.Profile × CompleteInfo.Profile, CompleteInfo.IsMPEG a v r q.1 q.2) ∧
      ∀ (pA pB : CompleteInfo.Profile), CompleteInfo.IsMPEG a v r pA pB →
        pA = pB ∧ CompleteInfo.IsSymMPEG a v r pA ∧
          pA.e 0 1 < pA.e 0 0 ∧ pA.e 1 0 < pA.e 1 1) ∧
    ((∃! q : CompleteInfo.Strategy × CompleteInfo.Strategy, CompleteInfo.IsMarkovEqG a v r q.1 q.2) ∧
      ∀ (σA σB : CompleteInfo.Strategy),
        CompleteInfo.IsMarkovEqG a v r σA σB → σA = σB ∧ CompleteInfo.IsSymMarkovEqG a v r σA) := by
  obtain ⟨hex, hsym⟩ := CompleteInfo.only_symmetric_mpe_general ha hv hr
  obtain ⟨-, hineq⟩ := CompleteInfo.prop_pub_general ha hv hr
  refine ⟨⟨hex, fun pA pB h => ?_⟩, CompleteInfo.only_symmetric_markov_general ha hv hr⟩
  obtain ⟨heq, hs⟩ := hsym pA pB h
  exact ⟨heq, hs, hineq pA hs⟩

/-- **Proposition 2** (Section 5). Proved in the paper; verified in Lean.

Label: `prop:uniqeq`.
Statement: The patent race with private information has a unique symmetric Markov perfect Bayesian equilibrium.
In Lean: At a = v = 1 and r = ρ > 0, with prior belief 0. A symmetric Markov perfect Bayesian equilibrium is `Model.IsSymMPBE`: a Markov strategy in the belief, the belief path it induces by Bayes' rule, and the values, such that no deviation to any admissible effort path (measurable, non-negative, bounded, right-continuous) pays. Lean proves that one exists and that any two have the same belief, the same efforts along the path and the same values at every date t ≥ 0. Efforts at beliefs that are never reached are not pinned down. Other a, v follow by the change of units `Model.Scale.isSymMPBE_scale` (Lemma A.3).
Proof in the paper: Appendix D, with Lemmas D.1 to D.6.
Proof in Lean: `Unconditional.prop_uniqeq_zero` (Problem 1 has a solution, unique for t ≥ 0), `Model.Main.symNec` (every equilibrium solves Problem 1), `Model.Main.symSuf` (every solution of Problem 1 is an equilibrium path).
-/
theorem proposition_2 {ρ : ℝ} (hρ : 0 < ρ) :
    (∃ (σ : Model.SymStrategy) (p v1 v0 : ℝ → ℝ), Model.IsSymMPBE 1 1 ρ 0 σ p v1 v0) ∧
    ∀ (σ σ' : Model.SymStrategy) (p v1 v0 p' v1' v0' : ℝ → ℝ),
      Model.IsSymMPBE 1 1 ρ 0 σ p v1 v0 → Model.IsSymMPBE 1 1 ρ 0 σ' p' v1' v0' →
        ∀ t : ℝ, 0 ≤ t → p t = p' t ∧ σ.E1 (p t) = σ'.E1 (p' t) ∧ σ.E0 (p t) = σ'.E0 (p' t) ∧
          v1 t = v1' t ∧ v0 t = v0' t := by
  obtain ⟨e1, e0, q, hsol, huniq⟩ := Unconditional.prop_uniqeq_zero hρ
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, v1, v0, hσ, -⟩ := Model.Main.symSuf ρ 0 e1 e0 q hρ hsol
    exact ⟨σ, q, v1, v0, hσ⟩
  · intro σ σ' p v1 v0 p' v1' v0' h h' t ht
    obtain ⟨hs, hv⟩ := Model.Main.symNec ρ 0 σ p v1 v0 hρ le_rfl zero_lt_one h
    obtain ⟨hs', hv'⟩ := Model.Main.symNec ρ 0 σ' p' v1' v0' hρ le_rfl zero_lt_one h'
    obtain ⟨a1, a0, ap⟩ := huniq _ _ _ hs t ht
    obtain ⟨b1, b0, bp⟩ := huniq _ _ _ hs' t ht
    simp only [Function.comp] at a1 a0 b1 b0
    obtain ⟨c1, c0⟩ := hv t ht
    obtain ⟨d1, d0⟩ := hv' t ht
    refine ⟨ap.trans bp.symm, a1.trans b1.symm, a0.trans b0.symm, ?_, ?_⟩
    · rw [c1, d1, a1, b1]
    · rw [c0, d0, a1, b1, a0, b0]

/-- **Proposition 3** (Section 5). Proved in the paper; verified in Lean.

Label: `prop:eincdec`.
Statement: In the equilibrium, the belief increases over time and converges to the belief at the critical point p*_S < 1. Each firm's effort decreases over time until the firm makes its first breakthrough; then it jumps up and continues to rise.
In Lean: At a = v = 1 and r = ρ > 0, prior 0. There is a critical point (e1*, e0*, p*) of the system of Section 5 with 0 < e0* < e1* < 1 and 0 < p* < 1 (Lemma D.1: it is the only one with these bounds), and in every symmetric equilibrium (`Model.IsSymMPBE`) the belief is strictly increasing and tends to p*, the effort before a breakthrough E0(p_t) is strictly decreasing, the effort after it E1(p_t) is strictly increasing, and E0(p_t) < E1(p_t) at every date. Lean has more: monotonicity is strict, and the underlying theorem `Unconditional.prop_eincdec` holds for every prior below p*.
Proof in the paper: Appendix D, with Lemmas D.1 to D.6.
Proof in Lean: `Symmetric.lem_uniqueSSpp`, `Model.Main.symNec`, `Unconditional.prop_eincdec`.
-/
theorem proposition_3 {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ e1s e0s ps : ℝ, Symmetric.IsCritical ρ e1s e0s ps ∧ 0 < e1s ∧ e1s < 1 ∧ 0 < e0s ∧ e0s < e1s ∧
      0 < ps ∧ ps < 1 ∧
      ∀ (σ : Model.SymStrategy) (p v1 v0 : ℝ → ℝ), Model.IsSymMPBE 1 1 ρ 0 σ p v1 v0 →
        StrictMonoOn p (Set.Ici 0) ∧ Filter.Tendsto p Filter.atTop (nhds ps) ∧
          StrictAntiOn (fun t => σ.E0 (p t)) (Set.Ici 0) ∧
          StrictMonoOn (fun t => σ.E1 (p t)) (Set.Ici 0) ∧
          ∀ t : ℝ, 0 ≤ t → σ.E0 (p t) < σ.E1 (p t) := by
  obtain ⟨⟨e1s, e0s, ps⟩, ⟨hc, h1, h2, h3, h4, h5, h6⟩, -⟩ := Symmetric.lem_uniqueSSpp hρ
  refine ⟨e1s, e0s, ps, hc, h1, h2, h3, h4, h5, h6, ?_⟩
  intro σ p v1 v0 h
  obtain ⟨hs, -⟩ := Model.Main.symNec ρ 0 σ p v1 v0 hρ le_rfl zero_lt_one h
  obtain ⟨m1, m2, -, m4, m5, m6, -⟩ := Unconditional.prop_eincdec hρ hc h1 h5.le h6 le_rfl h5 hs
  exact ⟨m1, m2, m4, m5, m6⟩

/-- **Proposition 4** (Section 6). Proved in the paper; verified in Lean.

Label: `prop:uniqeq1p`.
Statement: In a patent race in which firm A's breakthrough is publicly known and firm B's state remains private, there exists a unique Markov perfect Bayesian equilibrium.
In Lean: For all a, v, r > 0 and every prior belief in [0, 1). An equilibrium is `Model.IsAsymMPBE` (Markov strategies in the belief, no symmetry assumed, deviations to any admissible effort path). Lean proves that one exists and that in every equilibrium the belief, the efforts along the path and the values are given at every date t ≥ 0 by the solution `MainTheorem.solA` of the system of Section 6 at ρ = a r / v, rescaled. Efforts at beliefs that are never reached are not pinned down.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Model.prop_uniqeq1p_general` (from `Model.asymNormalization_iff`, `Model.AsymCrit.solA_spec_all`, `Model.AsymCrit.solA_unique_all`, `Model.Main.asymNec`, `Model.Main.asymSuf`).
-/
theorem proposition_4 {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hph0 : 0 ≤ ph)
    (hph1 : ph < 1) :
    (∃ (τ : Model.AsymStrategy) (p : ℝ → ℝ) (v1A : ℝ → ℝ) (v1B : ℝ → ℝ) (v0B : ℝ → ℝ),
        Model.IsAsymMPBE a v r ph τ p v1A v1B v0B) ∧
      ∀ (τ : Model.AsymStrategy) (p v1A v1B v0B : ℝ → ℝ),
        Model.IsAsymMPBE a v r ph τ p v1A v1B v0B →
          ∀ (t : ℝ),
            0 ≤ t →
              p t = MainTheorem.solA (a * r / v) ph (v / a * t) 3 ∧
                τ.E1A (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 0 ∧
                  τ.E1B (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 1 ∧
                    τ.E0B (p t) = v / a * MainTheorem.solA (a * r / v) ph (v / a * t) 2 ∧
                      v1A t = v * (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 0) ∧
                        v1B t = v * (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 1) ∧
                          v0B t =
                            v *
                              (1 - MainTheorem.solA (a * r / v) ph (v / a * t) 1 -
                                MainTheorem.solA (a * r / v) ph (v / a * t) 2) :=
  Model.prop_uniqeq1p_general ha hv hr hph0 hph1

/-- **Proposition 5** (Section 6). Proved in the paper; verified in Lean.

Label: `prop:1peff`.
Statement: If the initial belief lies strictly below the critical-point belief p*_BA, then over time the belief increases toward p*_BA, and both firm A's effort and a successful firm B's effort increase.
In Lean: For all a, v, r > 0, every prior in [0, p*_BA) and every equilibrium of the game of Section 6 (`Model.IsAsymMPBE`): the belief is strictly increasing and tends to p*_BA, the efforts E1A(p_t) and E1B(p_t) are strictly increasing, and the three efforts tend to v/a times their critical-point values at ρ = a r / v. The critical point is `MainTheorem.critA` at ρ = a r / v. The footnote of the proposition is `Paper.Claims.proposition_5_footnote`.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Model.prop_1peff_general` (from `Unconditional.prop_1peff` and `Asymmetric.lem_convSS1p`).
-/
theorem proposition_5 {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hph0 : 0 ≤ ph)
    (hph : ph < MainTheorem.pStarA (a * r / v)) {τ : Model.AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (H : Model.IsAsymMPBE a v r ph τ p v1A v1B v0B) :
    StrictMonoOn (fun (t : ℝ) => τ.E1A (p t)) (Set.Ici 0) ∧
      StrictMonoOn (fun (t : ℝ) => τ.E1B (p t)) (Set.Ici 0) ∧
        StrictMonoOn p (Set.Ici 0) ∧
          Filter.Tendsto p Filter.atTop (nhds (MainTheorem.pStarA (a * r / v))) ∧
            Filter.Tendsto (fun (t : ℝ) => τ.E1A (p t)) Filter.atTop
                (nhds (v / a * (MainTheorem.critA (a * r / v)).1)) ∧
              Filter.Tendsto (fun (t : ℝ) => τ.E1B (p t)) Filter.atTop
                  (nhds (v / a * (MainTheorem.critA (a * r / v)).2.1)) ∧
                Filter.Tendsto (fun (t : ℝ) => τ.E0B (p t)) Filter.atTop
                  (nhds (v / a * (MainTheorem.critA (a * r / v)).2.2.1)) :=
  Model.prop_1peff_general ha hv hr hph0 hph H

/-- **Proposition 6** (Section 6). Proved in the paper; verified in Lean.

Label: `prop:e1Ae1B`.
Statement: Suppose both firms have a breakthrough but only firm A's state is publicly known. The informed firm B exerts higher effort but has a lower continuation value than the uninformed firm A; from the perspective of a fully informed third party (equivalently, from B's own perspective), B is better off than A.
In Lean: For all a, v, r > 0, every prior in [0, 1), every equilibrium of the game of Section 6 (`Model.IsAsymMPBE`) and every date t ≥ 0: E1A(p_t) < E1B(p_t), v1B_t < v1A_t, and A's value as seen by an informed observer (`Model.informedValue`, the value of A given that B is known to be successful) is below v1B_t.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Model.prop_e1Ae1B_general` (from `Asymmetric.prop_e1Ae1B_sol`, `Asymmetric.prop_e1Ae1B_exists`, `Model.Main.informedODE`, `Model.Main.asymNec`).
-/
theorem proposition_6 {a v r ph : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hph0 : 0 ≤ ph)
    (hph1 : ph < 1) {τ : Model.AsymStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (H : Model.IsAsymMPBE a v r ph τ p v1A v1B v0B) (t : ℝ) :
    0 ≤ t → τ.E1A (p t) < τ.E1B (p t) ∧ v1B t < v1A t ∧ Model.informedValue a v r τ p t < v1B t :=
  Model.prop_e1Ae1B_general ha hv hr hph0 hph1 H t

/-- **Proposition 7** (Section 6). Proved in the paper; verified in Lean.

Label: `prop:compSS`.
Statement: Relative to the symmetric private-information race, public knowledge of firm A's breakthrough changes the critical point as follows: (i) a successful B exerts more effort and an unsuccessful B less; (ii) firm A exerts less effort; (iii) the long-run belief that B has a breakthrough is lower.
In Lean: At a = v = 1 and r > 0. For a critical point (e1A, e1B, e0B, pB) of the system of Section 6 (`Asymmetric.IsCrit`, which includes the bounds of Lemma E.1) and a critical point (e1, e0, pS) of the system of Section 5 with e1 > 0 and pS in [0, 1): e1A < e1 < e1B, e0B < e0 and pB < pS. Lemmas D.1 and E.1 show that these critical points are unique. At other a, v the efforts scale by v/a and the beliefs do not change; no theorem states the comparison at general parameters.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.prop_compSS`.
-/
theorem proposition_7 {r e1A e1B e0B pB e1 e0 pS : ℝ} (hr : 0 < r)
    (hA : Asymmetric.IsCrit r e1A e1B e0B pB) (hS : Symmetric.IsCritical r e1 e0 pS) (he1 : 0 < e1)
    (hpS0 : 0 ≤ pS) (hpS1 : pS < 1) : e1A < e1 ∧ e1 < e1B ∧ e0B < e0 ∧ pB < pS :=
  Asymmetric.prop_compSS hr hA hS he1 hpS0 hpS1

/-- **Proposition 9** (Section 7.1). Proved in the paper; verified in Lean.

Label: `prop:NRS`.
Statement: In any Markov perfect Bayesian equilibrium, a firm never reveals its breakthrough after the rival's revelation.
In Lean: For all a, v, r > 0, every prior in [0, 1) and every equilibrium of the subgame after one firm has revealed (`Model.IsPostRevMPBE`, no symmetry assumed, with the complete-information values in state (1,1) given by `Model.CompleteInfo11`): firm B's revelation hazard is 0 at every date, B's value stays above its value v11 after revealing, and the equilibrium is an equilibrium of the game of Section 6. The sentence after the proposition (V1B above the value in state (1,1)) is `Model.v11C_lt_V1B`, proved on [0, 1).
Proof in the paper: Appendix F.1.
Proof in Lean: `Model.Main.nrsNec`.
-/
theorem proposition_9 {a v r ph e11 v11 : ℝ} {τ : Model.PostRevStrategy} {p v1A v1B v0B : ℝ → ℝ}
    (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hph0 : 0 ≤ ph) (hph1 : ph < 1)
    (hCI : Model.CompleteInfo11 a v r e11 v11) (H : Model.IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    (∀ (t : ℝ), 0 ≤ t → τ.GB (p t) = 0 ∧ v11 < v1B t) ∧
      Model.IsAsymMPBE a v r ph τ.toAsym p v1A v1B v0B :=
  Model.Main.nrsNec a v r ph e11 v11 τ p v1A v1B v0B ha hv hr hph0 hph1 hCI H

/-- **Proposition 10** (Section 7.2). Proved in the paper; verified in Lean.

Label: `prop:NR`.
Statement: A no-revelation equilibrium exists if and only if V1A(p) ≤ V1S(p) for all p in [0, p*_S): at every belief reached along the symmetric private-information path, a successful firm's value from revealing does not exceed its value from withholding. Whenever this holds, the equilibrium path coincides with that of the symmetric private-information race.
In Lean: At a = v = 1 and r = ρ > 0, for equilibrium paths of the game with optional revelation (`MainTheorem.IsEqPath`: the path conditions of a symmetric equilibrium other than instant revelation). A path with zero revelation hazard exists if and only if `MainTheorem.V1A ρ q ≤ MainTheorem.V1S ρ q` for all q in [0, p*_S); every such path has the belief `MainTheorem.pS ρ` and the values of the symmetric race. The link from equilibria of the game to these paths is `Model.Main.revNec` (see Proposition 8); other a, v follow by the change of units `Model.Scale.isRevGameMPBE_scale`.
Proof in the paper: Appendix F.2.
Proof in Lean: `Revelation.prop_NR`, `MainTheorem.pS_props`, `MainTheorem.isNoRevEq_iff`, `MainTheorem.IsEqPath.nr_path`, `oneDimStableManifoldStatement`.
-/
theorem proposition_10 {ρ : ℝ} (hρ : 0 < ρ) :
    ((∃ (p E0 E1 G v0 v1 : ℝ → ℝ), MainTheorem.IsEqPath ρ p E0 E1 G v0 v1 ∧
        ∀ t : ℝ, 0 ≤ t → G (p t) = 0) ↔
      ∀ q ∈ Set.Ico 0 (MainTheorem.pStarS ρ), MainTheorem.V1A ρ q ≤ MainTheorem.V1S ρ q) ∧
    ∀ (p E0 E1 G v0 v1 : ℝ → ℝ), MainTheorem.IsEqPath ρ p E0 E1 G v0 v1 →
      (∀ t : ℝ, 0 ≤ t → G (p t) = 0) →
        ∀ t : ℝ, 0 ≤ t → p t = MainTheorem.pS ρ t ∧ v1 t = 1 - (MainTheorem.solS ρ 0).1 t ∧
          v0 t = 1 - (MainTheorem.solS ρ 0).1 t - (MainTheorem.solS ρ 0).2.1 t := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hc, hm, h0, hlt, hlim, -⟩ := MainTheorem.pS_props hSM hρ
  refine ⟨(MainTheorem.isNoRevEq_iff hSM hρ).symm.trans (Revelation.prop_NR hc hm h0 hlt hlim), ?_⟩
  intro p E0 E1 G v0 v1 hP hG t ht
  exact MainTheorem.IsEqPath.nr_path hSM hρ hP hG ht

/-- **Proposition 11** (Section 7.2). Proved in the paper; verified in Lean.

Label: `prop:IR`.
Statement: An instant-revelation equilibrium exists if and only if a successful firm cannot gain from briefly delaying disclosure, condition (13), where the pre-revelation effort e0_I in (0, V1A(0)/a) is the unique positive solution of the quadratic equation (14).
In Lean: Two parts. The first is the proposition at all a, v, r > 0 with the values of the subgame after a revelation at belief 0 as inputs (numbers V1A in (0, v), V1B in [0, v), V0B ≥ 0): the quadratic (14), `qIR`, has exactly one root in (0, V1A/a), and an instant-revelation equilibrium (`Revelation.IsInstantRevEq`) exists if and only if condition (13), `Revelation.revInstant ≤ 0`, holds at the positive roots of (14). The second is the same at a = v = 1 with the actual subgame values: an instant-revelation equilibrium (`MainTheorem.IsIREq`) exists if and only if `MainTheorem.ΔI ρ ≤ 0` (condition (13)), and its effort and value are unique. The equilibrium is defined by the value equations (Lemma A.1); `Model.Main.irSuf` and `Model.Main.revNec` link it to the game.
Proof in the paper: Appendix F.2.
Proof in Lean: `e0I_exists_unique`, `Revelation.prop_IR`, `Unconditional.isIREq_iff_ΔI`, `Unconditional.isIREq_unique`.
-/
theorem proposition_11 :
    (∀ (a v r V1A V1B V0B : ℝ), 0 < a → 0 < v → 0 < r → 0 < V1A → V1A < v → 0 ≤ V1B → V1B < v →
      0 ≤ V0B →
        (∃! e : ℝ, 0 < e ∧ qIR a r V1A V0B e = 0 ∧ e < V1A / a) ∧
        ((∃ (e0 : ℝ) (v0 : ℝ), Revelation.IsInstantRevEq a v r V1A V1B V0B e0 v0) ↔
          ∀ (e : ℝ), 0 < e → qIR a r V1A V0B e = 0 → Revelation.revInstant a v r V1A V1B e ≤ 0)) ∧
    ∀ ρ : ℝ, 0 < ρ →
      ((∃ (e0 : ℝ) (v0 : ℝ), MainTheorem.IsIREq ρ e0 v0) ↔ MainTheorem.ΔI ρ ≤ 0) ∧
      ∀ (e0 v0 e0' v0' : ℝ),
        MainTheorem.IsIREq ρ e0 v0 → MainTheorem.IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0' := by
  refine ⟨fun a v r V1A V1B V0B ha hv hr h1 h2 h3 h4 h5 =>
    ⟨e0I_exists_unique ha hr h1 h5, Revelation.prop_IR ha hv hr h1 h2 h3 h4 h5⟩, fun ρ hρ =>
    ⟨Unconditional.isIREq_iff_ΔI hρ, Unconditional.isIREq_unique hρ⟩⟩

/-- **Lemma 1** (Section 7.3). Proved in the paper; verified in Lean.

Label: `lem:instantORnever`.
Statement: In any symmetric Markov perfect Bayesian equilibrium, the hazard rate of revelation is finite and the belief prior to any revelation is non-decreasing over time. Moreover, in a symmetric equilibrium other than instant revelation, firms reveal with probability strictly less than 1.
In Lean: For all a, v, r > 0 and every symmetric equilibrium of the whole game with optional revelation in which revelation may also happen with a positive probability at an instant (`Model.Atoms.IsFullGameMPBEAtom`): the belief that accounts for such atoms equals the ordinary belief and no atom is used except at belief 0; the belief is non-decreasing; the hazard g satisfies g ≤ E0 - p E1 (finite); and either the rescaled path is an equilibrium path other than instant revelation (`MainTheorem.IsEqPath` at ρ = a r / v) with g < E0 at every date, so the probability of revealing is below 1, or the belief stays at 0, g = E0 at belief 0 and the path is the instant-revelation equilibrium (`MainTheorem.IsIREq`). The last part is stated for the rescaled path because `MainTheorem.IsEqPath` and `MainTheorem.IsIREq` are defined at a = v = 1. Admissible strategies have G piecewise continuous and E0 - G Lipschitz at belief 0, the condition of Section 7.3.
Proof in the paper: Appendix F.3.
Proof in Lean: `Model.Atoms.lemma3_game_general` (from `Model.Atoms.lemma3_game`, `Model.Atoms.ScaleAtom.isFullGameMPBEAtom_scale`; the Lean names use `lemma3`, the number of this result in an earlier version of the paper).
-/
theorem lemma_1 {a v r : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) {e11 : ℝ}
    {τ : Model.PostRevStrategy} {post : ℝ → Model.PostPath} {σ : Model.Atoms.RevStrategyAtom}
    {p pm v0 v1 : ℝ → ℝ} (H : Model.Atoms.IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    (∀ (t : ℝ), 0 ≤ t → pm t = p t ∧ (pm t = 0 ∨ σ.A (pm t) = 0)) ∧
      MonotoneOn p (Set.Ici 0) ∧
        (∀ (t : ℝ), 0 ≤ t → σ.G (p t) ≤ σ.E0 (p t) - p t * σ.E1 (p t)) ∧
          ((MainTheorem.IsEqPath (a * r / v) (Model.Scale.tc (a / v) p) (Model.Scale.sk (a / v) σ.E0)
                (Model.Scale.sk (a / v) σ.E1) (Model.Scale.sk (a / v) σ.G) (Model.Scale.sv v (a / v) v0)
                (Model.Scale.sv v (a / v) v1) ∧
              ∀ (t : ℝ), 0 ≤ t → σ.G (p t) < σ.E0 (p t)) ∨
            (∀ (t : ℝ), 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0 ∧
              MainTheorem.IsIREq (a * r / v) (a / v * σ.E0 0) (v0 0 / v)) :=
  Model.Atoms.lemma3_game_general ha hv hr H

/-! ## Appendix -/

/-- **Lemma A.1** (Appendix A.1). Proved in the paper; verified in Lean.

Label: `lem:foc`.
Statement: The continuation value v_t of a firm satisfies the value equation -dv/dt = (a/2) e^2 + h_t (w_t - v_t) - r v_t with a e_t = max(v+_t - v_t, 0), where v+_t is its value after its own breakthrough and w_t its value after an event it does not control, arriving at hazard rate h_t.
In Lean: Three parts, at the level of paths (U is the value after the firm's own breakthrough, J the value after the other event, h its hazard, e the effort; `Model.payoff` is the expected discounted payoff as a hazard-rate integral). (1) The payoff of any admissible effort path is continuous and has the right derivative given by the value equation. (2) If no one-shot deviation of the effort on a short interval pays, then the value equation holds with the effort as the maximizer (`Model.HJBEq`). (3) Conversely, a bounded function with a right derivative that satisfies the value inequality (`Model.HJBIneq`) bounds the payoff of every admissible effort path from above. The lemma is not one theorem in Lean; these three parts are what the paper's proof uses.
Proof in the paper: Appendix A.1.
Proof in Lean: `Model.payoff_deriv`, `Model.necessity` (with `Model.payoff_bellman`, `Model.payoff_local`, `Model.oneShot_admissible`), `Model.verification` (with `Model.payoff_integrable`).
-/
theorem lemma_A_1 :
    (∀ (a r : ℝ) (U J h e : ℝ → ℝ),
      0 < r →
        Model.BoundedPath U →
          Model.BoundedPath J →
            Model.AdmissiblePath h →
              Model.AdmissiblePath e →
                ContinuousOn (Model.payoff a r U J h e) (Set.Ici 0) ∧
                  ∀ (t : ℝ),
                    0 ≤ t →
                      HasDerivWithinAt (Model.payoff a r U J h e)
                        (Model.exitRate r h e t * Model.payoff a r U J h e t - Model.flow a U J e t)
                        (Set.Ici t) t) ∧
    (∀ (a r : ℝ) (U J h e : ℝ → ℝ),
      0 < a →
        0 < r →
          Model.BoundedPath U →
            Model.BoundedPath J →
              Model.AdmissiblePath h →
                Model.AdmissiblePath e →
                  (∀ (t : ℝ),
                      0 ≤ t →
                        ∀ (c Δ : ℝ),
                          0 ≤ c → 0 < Δ →
                            Model.payoff a r U J h (Model.oneShot e t Δ c) t ≤
                              Model.payoff a r U J h e t) →
                    ∀ (t : ℝ),
                      0 ≤ t →
                        Model.HJBEq a r (U t) (J t) (h t) (Model.payoff a r U J h e t)
                          (Model.exitRate r h e t * Model.payoff a r U J h e t - Model.flow a U J e t)
                          (e t)) ∧
    (∀ (a r : ℝ) (U J h w wd : ℝ → ℝ),
      0 < a →
        0 < r →
          Model.BoundedPath U →
            Model.BoundedPath J →
              Model.AdmissiblePath h →
                ContinuousOn w (Set.Ici 0) →
                  (∃ (M : ℝ), ∀ (t : ℝ), 0 ≤ t → |w t| ≤ M) →
                    (∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt w (wd t) (Set.Ici t) t) →
                      (∀ (t : ℝ), 0 ≤ t → Model.HJBIneq a r (U t) (J t) (h t) (w t) (wd t)) →
                        ∀ (e : ℝ → ℝ), Model.AdmissiblePath e →
                          ∀ (t : ℝ), 0 ≤ t → Model.payoff a r U J h e t ≤ w t) :=
  ⟨Model.payoff_deriv,
    Model.necessity Model.payoff_bellman Model.payoff_local Model.payoff_deriv Model.oneShot_admissible,
    Model.verification Model.payoff_integrable⟩

/-- **Lemma A.2** (Appendix A.2). Proved in the paper; verified in Lean.

Label: `lem:lom`.
Statement: If a firm exerts effort e0_t in state 0 and, from the rival's perspective, patents or reveals at the total hazard rate h_t, then the belief that it is in state 1 satisfies dp/dt = (1 - p_t)(e0_t - h_t).
In Lean: The belief `Revelation.posteriorR`, defined by Bayes' rule from admissible effort paths e0, e1, a revelation probability ga in [0, 1] and a further hazard lam, starts at the prior p0 in [0, 1), stays in [0, 1), is continuous and has the right derivative (1 - p_t)(e0_t - p_t e1_t - revelation hazard): the total hazard h_t is split into patenting, p_t e1_t, and revealing. For continuous paths the two-sided derivative is `Belief.lem_dotpt` (without revelation) and `Revelation.lem_mixed` (with it).
Proof in the paper: Appendix A.2.
Proof in Lean: `Model.posteriorR_rderiv`.
-/
theorem lemma_A_2 :
    ∀ (e0 e1 ga lam : ℝ → ℝ) (p₀ : ℝ),
      Model.AdmissiblePath e0 →
        Model.AdmissiblePath e1 →
          Model.AdmissiblePath lam →
            MeasureTheory.AEStronglyMeasurable ga (MeasureTheory.volume.restrict (Set.Ici 0)) →
              (∀ (s : ℝ), 0 ≤ s → ga s ∈ Set.Icc 0 1) →
                (∀ (s : ℝ), 0 ≤ s → ContinuousWithinAt ga (Set.Ici s) s) →
                  0 ≤ p₀ →
                    p₀ < 1 →
                      ContinuousOn (Revelation.posteriorR e0 e1 ga lam p₀) (Set.Ici 0) ∧
                        Revelation.posteriorR e0 e1 ga lam p₀ 0 = p₀ ∧
                          (∀ (t : ℝ),
                              0 ≤ t →
                                0 ≤ Revelation.posteriorR e0 e1 ga lam p₀ t ∧
                                  Revelation.posteriorR e0 e1 ga lam p₀ t < 1) ∧
                            ∀ (t : ℝ),
                              0 ≤ t →
                                HasDerivWithinAt (Revelation.posteriorR e0 e1 ga lam p₀)
                                  ((1 - Revelation.posteriorR e0 e1 ga lam p₀ t) *
                                    (e0 t - Revelation.posteriorR e0 e1 ga lam p₀ t * e1 t -
                                      Revelation.revHazard e0 e1 ga lam p₀ t))
                                  (Set.Ici t) t :=
  Model.posteriorR_rderiv

/-- **Lemma A.3** (Appendix A.3). Proved in the paper; verified in Lean.

Label: `lem:norm`.
Statement: In each version of the game (Sections 3 to 7), a strategy profile is an equilibrium for the parameters (v, a, r) if and only if the same profile, expressed in the units of time a/v, is an equilibrium for the parameters (1, 1, ρ) with ρ = a r / v.
In Lean: One part per version of the game, as an equivalence or as a map from equilibria at (a, v, r) to equilibria at the rescaled parameters (a/(α c), v/α, c r) for any α, c > 0, which gives the equivalence by applying it with the inverse units. Complete information (Section 3), all four states: `CompleteInfo.isSymMPEG_iff`, `CompleteInfo.isMPEG_iff`, `CompleteInfo.isMarkovEqG_iff`; state (1,1) with deviations to arbitrary effort paths: `Model.Scale.isMPE11_scale`. Private information (Section 5): `Model.Scale.isSymMPBE_scale`. One known breakthrough (Section 6): `Model.asymNormalization_iff`. Optional revelation (Section 7): the subgame after a revelation, the phase before it, the game with the subgame, the whole game, and the versions with revelation atoms: `Model.Scale.isPostRevMPBE_scale`, `Model.Scale.isRevMPBE_scale`, `Model.Scale.isRevGameMPBE_scale`, `Model.Scale.isFullGameMPBE_scale`, `Model.Atoms.ScaleAtom.isRevMPBEAtom_scale`, `Model.Atoms.ScaleAtom.isFullGameMPBEAtom_scale`.
Proof in the paper: Appendix A.3.
Proof in Lean: the twelve theorems named above.
-/
theorem lemma_A_3 :
    (∀ (a v r : ℝ), 0 < a → 0 < v → ∀ (p : CompleteInfo.Profile),
      CompleteInfo.IsSymMPEG a v r p ↔ CompleteInfo.IsSymMPE (a * r / v) (CompleteInfo.normP a v p)) ∧
    (∀ (a v r : ℝ), 0 < a → 0 < v → ∀ (pA pB : CompleteInfo.Profile),
      CompleteInfo.IsMPEG a v r pA pB ↔
        CompleteInfo.IsMPE (a * r / v) (CompleteInfo.normP a v pA) (CompleteInfo.normP a v pB)) ∧
    (∀ (a v r : ℝ), 0 < a → 0 < v → ∀ (σA σB : CompleteInfo.Strategy),
      CompleteInfo.IsMarkovEqG a v r σA σB ↔
        CompleteInfo.IsMarkovEq (a * r / v) (CompleteInfo.sS (a / v) σA) (CompleteInfo.sS (a / v) σB)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (eA eB : ℝ),
      Model.IsMPE11 a v r eA eB → Model.IsMPE11 (a / (α * c)) (v / α) (c * r) (c * eA) (c * eB)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (ph : ℝ) (σ : Model.SymStrategy) (p v1 v0 : ℝ → ℝ),
      Model.IsSymMPBE a v r ph σ p v1 v0 →
        Model.IsSymMPBE (a / (α * c)) (v / α) (c * r) ph (Model.Scale.sym c σ) (Model.Scale.tc c p)
          (Model.Scale.sv α c v1) (Model.Scale.sv α c v0)) ∧
    (∀ (a v r ph : ℝ), 0 < a → 0 < v → ∀ (τ : Model.AsymStrategy) (p v1A v1B v0B : ℝ → ℝ),
      Model.IsAsymMPBE a v r ph τ p v1A v1B v0B ↔
        Model.IsAsymMPBE 1 1 (a * r / v) ph (Model.Scale.asym (a / v) τ) (Model.Scale.tc (a / v) p)
          (Model.Scale.sv v (a / v) v1A) (Model.Scale.sv v (a / v) v1B) (Model.Scale.sv v (a / v) v0B)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (ph v11 : ℝ) (τ : Model.PostRevStrategy)
        (p v1A v1B v0B : ℝ → ℝ),
      Model.IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B →
        Model.IsPostRevMPBE (a / (α * c)) (v / α) (c * r) ph (v11 / α) (Model.Scale.postRev c τ)
          (Model.Scale.tc c p) (Model.Scale.sv α c v1A) (Model.Scale.sv α c v1B) (Model.Scale.sv α c v0B)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (V1A V1B V0B V1A' V1B' V0B' : ℝ → ℝ) (σ : Model.RevStrategy)
        (p v0 v1 : ℝ → ℝ),
      Model.IsRevMPBE a v r V1A V1B V0B σ p v0 v1 →
        (∀ (x : ℝ), V1A' x = V1A x / α) → (∀ (x : ℝ), V1B' x = V1B x / α) →
          (∀ (x : ℝ), V0B' x = V0B x / α) →
            Model.IsRevMPBE (a / (α * c)) (v / α) (c * r) V1A' V1B' V0B' (Model.Scale.rev c σ)
              (Model.Scale.tc c p) (Model.Scale.sv α c v0) (Model.Scale.sv α c v1)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (v11 : ℝ) (τ : Model.PostRevStrategy)
        (post : ℝ → Model.PostPath) (σ : Model.RevStrategy) (p v0 v1 : ℝ → ℝ),
      Model.IsRevGameMPBE a v r v11 τ post σ p v0 v1 →
        Model.IsRevGameMPBE (a / (α * c)) (v / α) (c * r) (v11 / α) (Model.Scale.postRev c τ)
          (fun (ph : ℝ) => Model.Scale.postPath α c (post ph)) (Model.Scale.rev c σ) (Model.Scale.tc c p)
          (Model.Scale.sv α c v0) (Model.Scale.sv α c v1)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (e11 : ℝ) (τ : Model.PostRevStrategy)
        (post : ℝ → Model.PostPath) (σ : Model.RevStrategy) (p v0 v1 : ℝ → ℝ),
      Model.IsFullGameMPBE a v r e11 τ post σ p v0 v1 →
        Model.IsFullGameMPBE (a / (α * c)) (v / α) (c * r) (c * e11) (Model.Scale.postRev c τ)
          (fun (ph : ℝ) => Model.Scale.postPath α c (post ph)) (Model.Scale.rev c σ) (Model.Scale.tc c p)
          (Model.Scale.sv α c v0) (Model.Scale.sv α c v1)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (v11 : ℝ) (VA VB1 VB0 VA' VB1' VB0' : ℝ → ℝ)
        (σ : Model.Atoms.RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ),
      Model.Atoms.IsRevMPBEAtom a v r v11 VA VB1 VB0 σ p pm v0 v1 →
        (∀ (x : ℝ), VA' x = VA x / α) → (∀ (x : ℝ), VB1' x = VB1 x / α) →
          (∀ (x : ℝ), VB0' x = VB0 x / α) →
            Model.Atoms.IsRevMPBEAtom (a / (α * c)) (v / α) (c * r) (v11 / α) VA' VB1' VB0'
              (Model.Atoms.ScaleAtom.revAtom c σ) (Model.Scale.tc c p) (Model.Scale.tc c pm)
              (Model.Scale.sv α c v0) (Model.Scale.sv α c v1)) ∧
    (∀ (a v r α c : ℝ), 0 < α → 0 < c → ∀ (e11 : ℝ) (τ : Model.PostRevStrategy)
        (post : ℝ → Model.PostPath) (σ : Model.Atoms.RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ),
      Model.Atoms.IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1 →
        Model.Atoms.IsFullGameMPBEAtom (a / (α * c)) (v / α) (c * r) (c * e11) (Model.Scale.postRev c τ)
          (fun (ph : ℝ) => Model.Scale.postPath α c (post ph)) (Model.Atoms.ScaleAtom.revAtom c σ)
          (Model.Scale.tc c p) (Model.Scale.tc c pm) (Model.Scale.sv α c v0) (Model.Scale.sv α c v1)) :=
  ⟨fun _ _ _ ha hv p => CompleteInfo.isSymMPEG_iff ha hv p,
    fun _ _ _ ha hv pA pB => CompleteInfo.isMPEG_iff ha hv pA pB,
    fun _ _ _ ha hv σA σB => CompleteInfo.isMarkovEqG_iff ha hv σA σB,
    fun _ _ _ _ _ hα hc _ _ H => Model.Scale.isMPE11_scale hα hc H,
    fun _ _ _ _ _ hα hc _ _ _ _ _ H => Model.Scale.isSymMPBE_scale hα hc H,
    fun _ _ _ _ ha hv τ p v1A v1B v0B => Model.asymNormalization_iff ha hv τ p v1A v1B v0B,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ H => Model.Scale.isPostRevMPBE_scale hα hc H,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ _ _ _ H hA hB1 hB0 => Model.Scale.isRevMPBE_scale hα hc H hA hB1 hB0,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ H => Model.Scale.isRevGameMPBE_scale hα hc H,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ H => Model.Scale.isFullGameMPBE_scale hα hc H,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ _ _ _ _ _ H hA hB1 hB0 =>
      Model.Atoms.ScaleAtom.isRevMPBEAtom_scale hα hc H hA hB1 hB0,
    fun _ _ _ _ _ hα hc _ _ _ _ _ _ _ _ H => Model.Atoms.ScaleAtom.isFullGameMPBEAtom_scale hα hc H⟩

/-- **Lemma A.4** (Appendix A.4). Proved in the paper; verified in Lean.

Label: `lem:monotone`.
Statement: Let p_t be continuous in t ≥ 0, and suppose that at every t its right derivative exists and equals σ(p_t) for some function σ. Then p_t is monotone in t.
In Lean: The same, on [a, ∞) for any starting time a: the path is non-decreasing or non-increasing there.
Proof in the paper: Supplementary Appendix SA.
Proof in Lean: `monotoneOn_or_antitoneOn_of_autonomous`.
-/
theorem lemma_A_4 {p Φ : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn p (Set.Ici a))
    (hd : ∀ t ∈ Set.Ici a, HasDerivWithinAt p (Φ (p t)) (Set.Ici t) t) :
    MonotoneOn p (Set.Ici a) ∨ AntitoneOn p (Set.Ici a) :=
  monotoneOn_or_antitoneOn_of_autonomous hc hd

/-- **Lemma B.1** (Appendix B). Proved in the paper; verified in Lean.

Label: `lem:pub`.
Statement: The equilibrium system of Section 3 (the Bellman equations with their first-order conditions, k, l in {0, 1}) has a unique solution. In it, (a) the two firms have the same values and efforts, and the efforts are positive; (b) v(k,l+1) < v(k,l) < v(k+1,l) for all k, l, and e01 < e00.
In Lean: At a = v = 1 and r > 0 (Proposition 1 has all a, v, r). Exactly one pair of profiles solves the system (`CompleteInfo.IsMPE`); in it the two profiles are equal and symmetric (`CompleteInfo.IsSymMPE`), the value inequalities hold in every state (`CompleteInfo.vDown`, `CompleteInfo.vUp` are the values one step down and up) and e01 < e00. "The efforts are positive" is not among the conclusions.
Proof in the paper: Supplementary Appendix SB.
Proof in Lean: `CompleteInfo.only_symmetric_mpe`, `CompleteInfo.lem_pubineq`, `CompleteInfo.prop_pub`.
-/
theorem lemma_B_1 {r : ℝ} (hr : 0 < r) :
    (∃! q : CompleteInfo.Profile × CompleteInfo.Profile, CompleteInfo.IsMPE r q.1 q.2) ∧
      ∀ (pA pB : CompleteInfo.Profile), CompleteInfo.IsMPE r pA pB →
        pA = pB ∧ CompleteInfo.IsSymMPE r pA ∧
          (∀ k l : Fin 2, CompleteInfo.vDown pA.V k l < pA.V k l ∧ pA.V k l < CompleteInfo.vUp pA.V k l) ∧
          pA.e 0 1 < pA.e 0 0 := by
  obtain ⟨hex, hsym⟩ := CompleteInfo.only_symmetric_mpe hr
  obtain ⟨-, hineq⟩ := CompleteInfo.prop_pub hr
  refine ⟨hex, fun pA pB h => ?_⟩
  obtain ⟨heq, hs⟩ := hsym pA pB h
  exact ⟨heq, hs, CompleteInfo.lem_pubineq hr hs, (hineq pA hs).1⟩

/-- **Lemma D.1** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:uniqueSSpp`.
Statement: The system of ODEs of Section 5 has a unique critical point (e1*, e0*, p*) with e1* in (0, 1), e0* in (0, e1*) and p* in (0, 1). Moreover, e0* < 1 - e1*.
In Lean: The same, at a = v = 1 and r > 0 (`Symmetric.IsCritical`).
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_uniqueSSpp`, `Symmetric.IsCritical.e0_lt_one_sub`.
-/
theorem lemma_D_1 {r : ℝ} (hr : 0 < r) :
    (∃! x : ℝ × ℝ × ℝ,
      Symmetric.IsCritical r x.1 x.2.1 x.2.2 ∧ 0 < x.1 ∧ x.1 < 1 ∧ 0 < x.2.1 ∧ x.2.1 < x.1 ∧
        0 < x.2.2 ∧ x.2.2 < 1) ∧
    ∀ e1 e0 p : ℝ, Symmetric.IsCritical r e1 e0 p → 0 < e1 → e1 < 1 → 0 < e0 → e0 < e1 → 0 < p →
      p < 1 → e0 < 1 - e1 :=
  ⟨Symmetric.lem_uniqueSSpp hr, fun _ _ _ h h1 _ _ _ hp0 hp1 =>
    Symmetric.IsCritical.e0_lt_one_sub hr h h1 hp0.le hp1⟩

/-- **Lemma D.2** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:uniquenu`.
Statement: The Jacobian of the system of Section 5 at the critical point has one negative eigenvalue and two eigenvalues with positive real part.
In Lean: At a = v = 1, r > 0, for a critical point with e1 > 0 and p in [0, 1): the roots of the characteristic polynomial of the Jacobian `Symmetric.jac` are a real l1 < 0 and two complex numbers with positive real part.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_uniquenu`.
-/
theorem lemma_D_2 {r e1 e0 p : ℝ} (hr : 0 < r) (h : Symmetric.IsCritical r e1 e0 p) (he1 : 0 < e1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    ∃ l1 : ℝ, l1 < 0 ∧
      ∃ (l2 : ℂ) (l3 : ℂ),
        0 < l2.re ∧ 0 < l3.re ∧
          (Polynomial.map (algebraMap ℝ ℂ) (Symmetric.jac r e1 e0 p).charpoly).roots = {(l1 : ℂ), l2, l3} :=
  Symmetric.lem_uniquenu hr h he1 hp0 hp1

/-- **Lemma D.3** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:SalltoSS`.
Statement: Any solution of Problem 1 converges to the critical point (e1*, e0*, p*) as t tends to infinity. Moreover, if p_0 < p*, then the belief is increasing over time.
In Lean: The same, at a = v = 1, r > 0, for every prior p̂ and every solution of Problem 1 (`Symmetric.Prob1Sol`); the belief is strictly increasing when p̂ < p*.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_SalltoSS`.
-/
theorem lemma_D_3 {r : ℝ} (hr : 0 < r) {ph : ℝ} {e1 e0 p : ℝ → ℝ} (h : Symmetric.Prob1Sol r ph e1 e0 p)
    {e1s e0s ps : ℝ} (hcrit : Symmetric.IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hps0 : 0 ≤ ps)
    (hps1 : ps < 1) :
    Filter.Tendsto e1 Filter.atTop (nhds e1s) ∧
      Filter.Tendsto e0 Filter.atTop (nhds e0s) ∧
        Filter.Tendsto p Filter.atTop (nhds ps) ∧ (ph < ps → StrictMonoOn p (Set.Ici 0)) :=
  Symmetric.lem_SalltoSS hr h hcrit he1s hps0 hps1

/-- **Lemma D.4** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:nunu`.
Statement: The eigenvector (μ1, μ0, μp) of the Jacobian associated with the negative eigenvalue satisfies μ1/μp > 0 and μ0/μp < 0.
In Lean: The same, at a = v = 1, r > 0, for a critical point with e1 > 0 and p in [0, 1) and any nonzero eigenvector μ for an eigenvalue l1 < 0 (entries in the order μ1, μ0, μp); Lean also shows μp ≠ 0.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_nunu`.
-/
theorem lemma_D_4 {r e1 e0 p : ℝ} (hr : 0 < r) (h : Symmetric.IsCritical r e1 e0 p) (he1 : 0 < e1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) {l1 : ℝ} (hl1 : l1 < 0) {μ : Fin 3 → ℝ} (hμ : μ ≠ 0)
    (heig : (Symmetric.jac r e1 e0 p).mulVec μ = l1 • μ) : μ 2 ≠ 0 ∧ 0 < μ 0 / μ 2 ∧ μ 1 / μ 2 < 0 :=
  Symmetric.lem_nunu hr h he1 hp0 hp1 hl1 hμ heig

/-- **Lemma D.5** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:e over time`.
Statement: Let (e1_t, e0_t, p_t) be a solution of Problem 1 with prior p̂ in [0, p*). If dp/dt > 0 for all t ≥ 0, then de1/dt > 0 and de0/dt < 0 for all t ≥ 0.
In Lean: The same at a = v = 1, r > 0, stated with the right-hand sides of the ODEs (`Symmetric.Fp`, `Symmetric.F1`, `Symmetric.F0`); no restriction on the prior is needed (stronger).
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Unconditional.lem_e_over_time`.
-/
theorem lemma_D_5 {r e1s e0s ps : ℝ} (hr : 0 < r) (hcrit : Symmetric.IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) {ph : ℝ} {e1 e0 p : ℝ → ℝ}
    (h : Symmetric.Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ (t : ℝ), 0 ≤ t → 0 < Symmetric.Fp r (e1 t) (e0 t) (p t)) :
    (∀ (t : ℝ), 0 ≤ t → 0 < Symmetric.F1 r (e1 t) (e0 t) (p t)) ∧
      ∀ (t : ℝ), 0 ≤ t → Symmetric.F0 r (e1 t) (e0 t) (p t) < 0 :=
  Unconditional.lem_e_over_time hr hcrit he1s hps0 hps1 h hpdot

/-- **Lemma D.6** (Appendix D). Proved in the paper; verified in Lean.

Label: `lem:constraints`.
Statement: Let (e1_t, e0_t, p_t) be a solution of Problem 1 for t > 0, with p_0 < p* and dp/dt > 0 for all t > 0. Then the constraints of Problem 1 and dp/dt > 0 also hold at t = 0.
In Lean: Stronger: Lean needs only the ODEs on t ≥ 0 (a right derivative at 0), the constraints and the Markov property for t > 0, and p_0 < p*; the hypothesis dp/dt > 0 for t > 0 is not needed.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Unconditional.lem_constraints`.
-/
theorem lemma_D_6 {r e1s e0s ps : ℝ} (hr : 0 < r) (hcrit : Symmetric.IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) {e1 e0 p : ℝ → ℝ}
    (hd1 : ∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt e1 (Symmetric.F1 r (e1 t) (e0 t) (p t)) (Set.Ici 0) t)
    (hd0 : ∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt e0 (Symmetric.F0 r (e1 t) (e0 t) (p t)) (Set.Ici 0) t)
    (hdp : ∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt p (Symmetric.Fp r (e1 t) (e0 t) (p t)) (Set.Ici 0) t)
    (hc : ∀ (t : ℝ), 0 < t → 0 < e1 t ∧ e1 t < 1 ∧ 0 < e0 t ∧ e0 t < 1 - e1 t ∧ 0 ≤ p t ∧ p t < 1)
    (hmk : ∃ (E1 : ℝ → ℝ) (E0 : ℝ → ℝ), ∀ (t : ℝ), 0 < t → e1 t = E1 (p t) ∧ e0 t = E0 (p t))
    (hp0 : p 0 < ps) :
    (0 < e1 0 ∧ e1 0 < 1 ∧ 0 < e0 0 ∧ e0 0 < 1 - e1 0 ∧ 0 ≤ p 0 ∧ p 0 < 1) ∧
      0 < Symmetric.Fp r (e1 0) (e0 0) (p 0) :=
  Unconditional.lem_constraints hr hcrit he1s hps0 hps1 hd1 hd0 hdp hc hmk hp0

/-- **Lemma E.1** (Appendix E). Proved in the paper; verified in Lean.

Label: `lem:uniqueSS1p`.
Statement: The system of ODEs of Section 6 has a unique critical point (e1A*, e1B*, e0B*, pB*) with e1A*, e1B* in (0, 1), e0B* in (0, e1B*) and pB* in (0, 1). Moreover, e0B* < 1 - e1B*.
In Lean: At a = v = 1 and r > 0. The bounds are part of the definition `Asymmetric.IsCrit`; the second part says that every such critical point satisfies the constraints of the problem of Section 6 (`Asymmetric.Admissible`), which include e0B* < 1 - e1B*.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_uniqueSS1p`, `Model.AsymCrit.admissible_crit`.
-/
theorem lemma_E_1 {r : ℝ} (hr : 0 < r) :
    (∃! x : ℝ × ℝ × ℝ × ℝ, Asymmetric.IsCrit r x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
      ∀ a b c q : ℝ, Asymmetric.IsCrit r a b c q → Asymmetric.Admissible ![a, b, c, q] :=
  ⟨Asymmetric.lem_uniqueSS1p hr, fun _ _ _ _ h => Model.AsymCrit.admissible_crit h⟩

/-- **Lemma F.2** (Appendix F.4). Proved in the paper; verified in Lean.

Label: `lem:postponeRcor`.
Statement: Consider a symmetric equilibrium that involves randomization, and suppose that T, the first time after which the hazard of revelation stays 0, is finite. (i) T > 0, V1A(p_T) = V1S(p_T) and 0 < p_T ≤ p*_S. (ii) If, in addition, the solution V0M of the differential equation (36) with V0M(p_T) = V0S(p_T) exists on [0, p_T] and satisfies three inequalities there, then on [0, T) the hazard equals G_M(p_t) > 0, v1 = V1A(p_t) and v0 = V0M(p_t), and the equilibrium is determined by p_T.
In Lean: At a = v = 1, r = ρ > 0, for equilibrium paths (`MainTheorem.IsEqPath`). (i) for a path that randomizes (`MainTheorem.Randomizes`: the hazard is positive at some date) and whose hazard vanishes from some date on, with T = `Revelation.revEnd` of the hazard. (ii) with the hypotheses on V0M collected in `MainTheorem.MixSol` (at the belief pb = p_T) and the terminal conditions at T as hypotheses; G_M is `MainTheorem.GM`.
Proof in the paper: Supplementary Appendix SF.
Proof in Lean: `D4iii.lem_postponeRcor_iii`, `N7b.junction` (with `oneDimStableManifoldStatement`), `MainTheorem.IsEqPath.follows_mix`.
-/
theorem lemma_F_2 :
    (∀ (ρ : ℝ) (p E0 E1 G v0 v1 : ℝ → ℝ), 0 < ρ → MainTheorem.IsEqPath ρ p E0 E1 G v0 v1 →
      MainTheorem.Randomizes p G → (∃ (T₀ : ℝ), 0 ≤ T₀ ∧ ∀ (t : ℝ), T₀ ≤ t → G (p t) = 0) →
        ∀ T : ℝ, T = Revelation.revEnd (fun t => G (p t)) →
          0 < T ∧ MainTheorem.V1A ρ (p T) = MainTheorem.V1S ρ (p T) ∧ 0 < p T ∧
            p T ≤ MainTheorem.pStarS ρ) ∧
    (∀ (ρ pb : ℝ) (V0M p E0 E1 G v0 v1 : ℝ → ℝ), MainTheorem.IsEqPath ρ p E0 E1 G v0 v1 →
      MainTheorem.MixSol ρ pb V0M → ∀ T : ℝ, 0 < T → p T = pb → v1 T = MainTheorem.V1A ρ pb →
        v0 T = MainTheorem.V0S ρ pb →
          (∀ t ∈ Set.Icc 0 T, v1 t = MainTheorem.V1A ρ (p t) ∧ v0 t = V0M (p t)) ∧
            ∀ t ∈ Set.Ico 0 T, G (p t) = MainTheorem.GM ρ (p t) (V0M (p t))) := by
  refine ⟨?_, fun ρ pb V0M p E0 E1 G v0 v1 hP hM T hT hpT hv1 hv0 =>
    MainTheorem.IsEqPath.follows_mix hP hM hT hpT hv1 hv0⟩
  rintro ρ p E0 E1 G v0 v1 hρ hP hR hstop T rfl
  obtain ⟨hT, -, -, heq⟩ := D4iii.lem_postponeRcor_iii hρ hP hR hstop
  obtain ⟨-, -, -, -, -, hp0, hpS⟩ := N7b.junction oneDimStableManifoldStatement hρ hP hR hstop
  exact ⟨hT, heq, hp0, hpS⟩

/-! ## Supplementary Appendix -/

/-- **Lemma SB.1** (Supplementary Appendix SB). Proved in the paper; verified in Lean.

Label: `lem:pubineq`.
Statement: In a solution of the equilibrium system of Section 3 with positive efforts, v(k,l+1) < v(k,l) < v(k+1,l) for all k, l in {0, 1}.
In Lean: At a = v = 1 and r > 0, for every symmetric solution (`CompleteInfo.IsSymMPE`); positivity of the efforts is not assumed. `CompleteInfo.vDown` and `CompleteInfo.vUp` are the values one step down and one step up.
Proof in the paper: Supplementary Appendix SB.
Proof in Lean: `CompleteInfo.lem_pubineq`.
-/
theorem lemma_SB_1 {r : ℝ} (hr : 0 < r) {p : CompleteInfo.Profile} (hp : CompleteInfo.IsSymMPE r p)
    (k l : Fin 2) : CompleteInfo.vDown p.V k l < p.V k l ∧ p.V k l < CompleteInfo.vUp p.V k l :=
  CompleteInfo.lem_pubineq hr hp k l

/-- **Lemma SD.1** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:psi`.
Statement: For r > 0 the function ψ(z) = z^2/(2(1 - z)) - r on [0, 1) is strictly increasing and strictly convex and has a strictly increasing, strictly concave inverse on [-r, ∞). It has a unique positive fixed point z*, which lies in (2/3, 1); ψ(z) < z on [0, z*) and ψ(z) > z on (z*, 1).
In Lean: The same (`Symmetric.psi`, `Symmetric.psiInv`, `Symmetric.zStar`).
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_psi`.
-/
theorem lemma_SD_1 {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (Symmetric.psi r) (Set.Ico 0 1) ∧
      StrictConvexOn ℝ (Set.Ico 0 1) (Symmetric.psi r) ∧
        Set.MapsTo (Symmetric.psi r) (Set.Ico 0 1) (Set.Ici (-r)) ∧
          Set.MapsTo (Symmetric.psiInv r) (Set.Ici (-r)) (Set.Ico 0 1) ∧
            (∀ y ∈ Set.Ici (-r), Symmetric.psi r (Symmetric.psiInv r y) = y) ∧
              (∀ z ∈ Set.Ico 0 1, Symmetric.psiInv r (Symmetric.psi r z) = z) ∧
                StrictMonoOn (Symmetric.psiInv r) (Set.Ici (-r)) ∧
                  StrictConcaveOn ℝ (Set.Ici (-r)) (Symmetric.psiInv r) ∧
                    (Symmetric.zStar r ∈ Set.Ioo (2 / 3) 1 ∧
                        Symmetric.psi r (Symmetric.zStar r) = Symmetric.zStar r ∧
                          ∀ z ∈ Set.Ioo 0 1, Symmetric.psi r z = z → z = Symmetric.zStar r) ∧
                      (∀ z ∈ Set.Ico 0 (Symmetric.zStar r), Symmetric.psi r z < z) ∧
                        ∀ z ∈ Set.Ioo (Symmetric.zStar r) 1, z < Symmetric.psi r z :=
  Symmetric.lem_psi hr

/-- **Lemma SD.2** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:ppSSineq`.
Statement: At the critical point (e1, e0, p) of Section 5: (i) e1 > 1/2 > v1, where v1 = 1 - e1; (ii) e0 > v1 e1; (iii) r + e0 > e1/2.
In Lean: The same, at a = v = 1, r > 0, for a critical point with e1 > 0 and p in [0, 1).
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_ppSSineq`.
-/
theorem lemma_SD_2 {r e1 e0 p : ℝ} (hr : 0 < r) (h : Symmetric.IsCritical r e1 e0 p) (he1 : 0 < e1)
    (hp0 : 0 ≤ p) (hp1 : p < 1) : (1 / 2 < e1 ∧ 1 - e1 < 1 / 2) ∧ (1 - e1) * e1 < e0 ∧ e1 / 2 < r + e0 :=
  Symmetric.lem_ppSSineq hr h he1 hp0 hp1

/-- **Lemma SD.3** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:bothConv`.
Statement: Let ω^t on [0, 1] be continuously differentiable functions that converge uniformly to a continuous ω^∞ with a unique root z∞ and (ω^∞)'(z∞) > 0. If dz/dt = ω^t(z_t) with z_t in [0, 1] for all t ≥ 0, then z_t tends to z∞.
In Lean: Stronger: continuous differentiability of ω^t is not needed; z has the right derivative ω^t(z_t). A variant with a sign condition on ω^∞ in place of the derivative, starting at any time, is `Asymmetric.lem_bothConv`.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_bothConv`.
-/
theorem lemma_SD_3 {ω : ℝ → ℝ → ℝ} {ωinf z : ℝ → ℝ} {zinf d : ℝ}
    (hunif : TendstoUniformlyOn ω ωinf Filter.atTop (Set.Icc 0 1)) (hcont : ContinuousOn ωinf (Set.Icc 0 1))
    (hzinf : zinf ∈ Set.Icc 0 1) (hroot : ωinf zinf = 0) (huniq : ∀ y ∈ Set.Icc 0 1, ωinf y = 0 → y = zinf)
    (hderiv : HasDerivAt ωinf d zinf) (hd : 0 < d)
    (hz : ∀ (t : ℝ), 0 ≤ t → HasDerivWithinAt z (ω t (z t)) (Set.Ici 0) t)
    (hzI : ∀ (t : ℝ), 0 ≤ t → z t ∈ Set.Icc 0 1) : Filter.Tendsto z Filter.atTop (nhds zinf) :=
  Symmetric.lem_bothConv hunif hcont hzinf hroot huniq hderiv hd hz hzI

/-- **Lemma SD.4** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:ppSSeqOMG`.
Statement: At the critical point (e1, e0, p) of Section 5: (i) e1^2 - e1 + e0 (2 e1 + r + e0 - p) = r p (2 - e1); (ii) 2r - r e1 + 2 e0 - 2 e0 e1 - 3 e0^2 = r (2 e0 + e1).
In Lean: The same, for a critical point with e1 > 0 and p < 1.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_ppSSeqOMG`.
-/
theorem lemma_SD_4 {r e1 e0 p : ℝ} (h : Symmetric.IsCritical r e1 e0 p) (he1 : 0 < e1) (hp1 : p < 1) :
    e1 ^ 2 - e1 + e0 * (2 * e1 + r + e0 - p) = r * p * (2 - e1) ∧
      2 * r - r * e1 + 2 * e0 - 2 * e0 * e1 - 3 * e0 ^ 2 = r * (2 * e0 + e1) :=
  Symmetric.lem_ppSSeqOMG h he1 hp1

/-- **Lemma SD.5** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:alpha`.
Statement: For p in [p̂, p*] and m ≥ 0, α(·, p; m) has a unique positive root Y(p; m) with α_x > 0 there. Given p̃ in [p̂, p*), if Y'(p; m) < m for all p in [p̃, p*), then (E1_S)'(p) < m for all p in [p̃, p*).
In Lean: The second statement, the one used later, with the regularity of E1_S and E0_S as hypotheses (continuity, the ODE in the belief, positivity of the belief's drift) and the root Y given by `Symmetric.Yiso`.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_alpha`.
-/
theorem lemma_SD_5 {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) {e1s e0s ps pt : ℝ}
    (hcrit : Symmetric.IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hpt0 : 0 ≤ pt) (hpt : pt < ps)
    (hps1 : ps < 1) {E1 E0 dE1 dY : ℝ → ℝ} (hE1c : ContinuousOn E1 (Set.Icc pt ps))
    (hE0c : ContinuousOn E0 (Set.Icc pt ps)) (hE0 : ∀ p ∈ Set.Icc pt ps, 0 ≤ E0 p)
    (hE1pos : ∀ p ∈ Set.Ico pt ps, 0 < E1 p)
    (hE1d : ∀ p ∈ Set.Ico pt ps, HasDerivWithinAt E1 (dE1 p) (Set.Ici p) p)
    (hFp : ∀ p ∈ Set.Ico pt ps, 0 < Symmetric.Fp r (E1 p) (E0 p) p)
    (hode : ∀ p ∈ Set.Ico pt ps, dE1 p * Symmetric.Fp r (E1 p) (E0 p) p = Symmetric.F1 r (E1 p) (E0 p) p)
    (hE1s : E1 ps = e1s) (hE0s : E0 ps = e0s)
    (hYd : ∀ p ∈ Set.Ico pt ps,
      HasDerivWithinAt (fun (q : ℝ) => Symmetric.Yiso r m (E0 q) q) (dY p) (Set.Ici p) p)
    (hdY : ∀ p ∈ Set.Ico pt ps, dY p < m) (p : ℝ) : p ∈ Set.Ico pt ps → dE1 p < m :=
  Symmetric.lem_alpha hr hm hcrit he1s hpt0 hpt hps1 hE1c hE0c hE0 hE1pos hE1d hFp hode hE1s hE0s hYd hdY p

/-- **Lemma SD.6** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:beta`.
Statement: For p̃ in [p̂, p*) and m ≥ 0 with (1 - p*) m ≥ 1/2 - e1*, if β(e1* - (p* - p) m, p; m) > 0 for all p in [p̃, p*], then (E1_S)'(p) < m for all p in [p̃, p*).
In Lean: The same, with the regularity of E1_S and E0_S as hypotheses; Lean also concludes that the slope of the root Y is below m. One claim inside the paper's proof is a proof step with no separate theorem.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Symmetric.lem_beta`.
-/
theorem lemma_SD_6 {r m : ℝ} (hr : 0 < r) (hm : 0 ≤ m) {e1s e0s ps pt : ℝ}
    (hcrit : Symmetric.IsCritical r e1s e0s ps) (he1s : 0 < e1s) (hpt0 : 0 ≤ pt) (hpt : pt < ps)
    (hps1 : ps < 1) {E1 E0 dE1 dE0 : ℝ → ℝ} (hE1c : ContinuousOn E1 (Set.Icc pt ps))
    (hE0 : ∀ p ∈ Set.Icc pt ps, 0 ≤ E0 p) (hE1pos : ∀ p ∈ Set.Ico pt ps, 0 < E1 p)
    (hE1d : ∀ p ∈ Set.Ico pt ps, HasDerivWithinAt E1 (dE1 p) (Set.Ici p) p)
    (hE0d : ∀ p ∈ Set.Icc pt ps, HasDerivAt E0 (dE0 p) p)
    (hFp : ∀ p ∈ Set.Ico pt ps, 0 < Symmetric.Fp r (E1 p) (E0 p) p)
    (hode : ∀ p ∈ Set.Ico pt ps, dE1 p * Symmetric.Fp r (E1 p) (E0 p) p = Symmetric.F1 r (E1 p) (E0 p) p)
    (hE1s : E1 ps = e1s) (hE0s : E0 ps = e0s) (hmcond : 1 / 2 - e1s ≤ (1 - ps) * m)
    (hbeta : ∀ p ∈ Set.Icc pt ps, 0 < Symmetric.beta r m (E0 p) (dE0 p) p (e1s - (ps - p) * m)) :
    (∀ p ∈ Set.Ico pt ps, deriv (fun (q : ℝ) => Symmetric.Yiso r m (E0 q) q) p < m) ∧
      ∀ p ∈ Set.Ico pt ps, dE1 p < m :=
  Symmetric.lem_beta hr hm hcrit he1s hpt0 hpt hps1 hE1c hE0 hE1pos hE1d hE0d hFp hode hE1s hE0s hmcond hbeta

/-- **Lemma SD.7** (Supplementary Appendix SD). Proved in the paper; verified in Lean.

Label: `lem:e0e1slope`.
Statement: Let p̂ < p* be such that Problem 1 from p̂ has a unique solution, and assume dp/dt > 0 for all t ≥ 0. Then (i) de0/dt < 0 for all t ≥ 0; (ii) de1/dt < e0* dp/dt for all t > 0.
In Lean: Stronger: the uniqueness hypothesis is not needed. Stated with the right-hand sides of the ODEs. Two claims inside the paper's proof are proof steps with no separate theorem.
Proof in the paper: Supplementary Appendix SD.
Proof in Lean: `Unconditional.lem_e0e1slope`.
-/
theorem lemma_SD_7 {r e1s e0s ps : ℝ} (hr : 0 < r) (hcrit : Symmetric.IsCritical r e1s e0s ps)
    (he1s : 0 < e1s) (hps0 : 0 ≤ ps) (hps1 : ps < 1) {ph : ℝ} {e1 e0 p : ℝ → ℝ}
    (h : Symmetric.Prob1Sol r ph e1 e0 p)
    (hpdot : ∀ (t : ℝ), 0 ≤ t → 0 < Symmetric.Fp r (e1 t) (e0 t) (p t)) :
    (∀ (t : ℝ), 0 ≤ t → Symmetric.F0 r (e1 t) (e0 t) (p t) < 0) ∧
      ∀ (t : ℝ), 0 < t → Symmetric.F1 r (e1 t) (e0 t) (p t) < e0s * Symmetric.Fp r (e1 t) (e0 t) (p t) :=
  Unconditional.lem_e0e1slope hr hcrit he1s hps0 hps1 h hpdot

/-- **Lemma SE.1** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:uniquenu1p`.
Statement: The Jacobian of the system of Section 6 at the critical point has one negative eigenvalue and three eigenvalues with positive real part.
In Lean: At a = v = 1 and r > 0, for the Jacobian `Asymmetric.JA` at a critical point: there is a real eigenvalue l1 < 0, it is the only eigenvalue ≤ 0, every complex eigenvalue other than l1 has positive real part, and l1 is a simple root (the derivative of the characteristic determinant at l1 is negative).
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_uniquenu1p`.
-/
theorem lemma_SE_1 {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : Asymmetric.IsCrit r e1A e1B e0B p) :
    ∃ l₁ < 0,
      Module.End.HasEigenvalue (Matrix.toLin' (Asymmetric.JA r e1A e1B e0B p)) l₁ ∧
        (∀ l ≤ 0, Module.End.HasEigenvalue (Matrix.toLin' (Asymmetric.JA r e1A e1B e0B p)) l → l = l₁) ∧
          (∀ (z : ℂ),
              Module.End.HasEigenvalue
                  (Matrix.toLin' (Asymmetric.JA (r : ℂ) (e1A : ℂ) (e1B : ℂ) (e0B : ℂ) (p : ℂ))) z →
                z = (l₁ : ℂ) ∨ 0 < z.re) ∧
            ∃ (q' : ℝ), HasDerivAt (fun (l : ℝ) => (Asymmetric.JA r e1A e1B e0B p - l • 1).det) q' l₁ ∧
              q' < 0 :=
  Asymmetric.lem_uniquenu1p hr h

/-- **Lemma SE.2** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:convSS1p`.
Statement: Any solution of Problem SA.1 (the system of Section 6) converges to the critical point (e1A*, e1B*, e0B*, pB*) as t tends to infinity. Moreover, if pB_0 < pB*, the belief is increasing over time.
In Lean: The same, at a = v = 1, r > 0 (`Asymmetric.IsProblemSol`; the state is the vector (e1A, e1B, e0B, pB)); Lean also shows the belief strictly decreases when it starts above pB*.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_convSS1p`.
-/
theorem lemma_SE_2 {r : ℝ} (hr : 0 < r) {a b c q ph : ℝ} (hcrit : Asymmetric.IsCrit r a b c q)
    {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol r ph x) :
    Filter.Tendsto x Filter.atTop (nhds ![a, b, c, q]) ∧
      (ph < q → StrictMonoOn (fun (t : ℝ) => x t 3) (Set.Ici 0)) ∧
        (q < ph → StrictAntiOn (fun (t : ℝ) => x t 3) (Set.Ici 0)) :=
  Asymmetric.lem_convSS1p hr hcrit hx

/-- **Lemma SE.3** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:EAB`.
Statement: Let φ1B(pB) be the unique fixed point of Υ(z) = ψ^{-1}(ψ^{-1}(pB z)) and φ1A = ψ(φ1B). These functions are well defined and strictly increasing. (i) If pB_t ≥ p_lo for all t ≥ t0, then e1A_t ≥ φ1A(p_lo) and e1B_t ≥ φ1B(p_lo) for t ≥ t0. (ii) If pB_t ≤ p_hi for all t ≥ t0, then e1A_t ≤ φ1A(p_hi) and e1B_t ≤ φ1B(p_hi) for t ≥ t0.
In Lean: Three parts at a = v = 1, r > 0: the properties of φ1A, φ1B (`Asymmetric.phiA`, `Asymmetric.phiB`, `Asymmetric.Upsilon`; also continuity and the position of Υ(z) relative to z); (i) and (ii) along any trajectory of the two efforts after a breakthrough (ODEs with right-hand side `Asymmetric.chi`) that stays in [0, 1).
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.ShortProofs.lem_EAB_text`, `Asymmetric.lem_EAB_i`, `Asymmetric.lem_EAB_ii`.
-/
theorem lemma_SE_3 {r : ℝ} (hr : 0 < r) :
    ((∀ p ∈ Set.Icc 0 1, ∃! z : ℝ, z ∈ Set.Icc 0 1 ∧ Asymmetric.Upsilon r p z = z) ∧
      (∀ p ∈ Set.Icc 0 1,
          Asymmetric.Upsilon r p (Asymmetric.phiB r p) = Asymmetric.phiB r p ∧
            Asymmetric.phiB r p ∈ Set.Icc 0 1 ∧ Asymmetric.phiA r p ∈ Set.Icc 0 1) ∧
        StrictMonoOn (Asymmetric.phiB r) (Set.Icc 0 1) ∧
          StrictMonoOn (Asymmetric.phiA r) (Set.Icc 0 1) ∧
            ContinuousOn (Asymmetric.phiB r) (Set.Icc 0 1) ∧
              ContinuousOn (Asymmetric.phiA r) (Set.Icc 0 1) ∧
                ∀ p ∈ Set.Icc 0 1, ∀ (z : ℝ), 0 ≤ z → z < 1 →
                  (Asymmetric.Upsilon r p z < z ↔ Asymmetric.phiB r p < z)) ∧
    (∀ (e1A e1B p : ℝ → ℝ) (t₀ plo : ℝ), 0 ≤ plo → plo ≤ 1 → ContinuousOn e1A (Set.Ici t₀) →
      ContinuousOn e1B (Set.Ici t₀) →
      (∀ (t : ℝ), t₀ ≤ t → HasDerivWithinAt e1A (Asymmetric.chi r (e1A t) (p t * e1B t)) (Set.Ici t) t) →
      (∀ (t : ℝ), t₀ ≤ t → HasDerivWithinAt e1B (Asymmetric.chi r (e1B t) (e1A t)) (Set.Ici t) t) →
      (∀ (t : ℝ), t₀ ≤ t → 0 ≤ e1A t ∧ e1A t < 1) → (∀ (t : ℝ), t₀ ≤ t → 0 ≤ e1B t ∧ e1B t < 1) →
      (∀ (t : ℝ), t₀ ≤ t → plo ≤ p t) →
        ∀ (t : ℝ), t₀ ≤ t → Asymmetric.phiA r plo ≤ e1A t ∧ Asymmetric.phiB r plo ≤ e1B t) ∧
    (∀ (e1A e1B p : ℝ → ℝ) (t₀ phi : ℝ), 0 ≤ phi → phi ≤ 1 → ContinuousOn e1A (Set.Ici t₀) →
      ContinuousOn e1B (Set.Ici t₀) →
      (∀ (t : ℝ), t₀ ≤ t → HasDerivWithinAt e1A (Asymmetric.chi r (e1A t) (p t * e1B t)) (Set.Ici t) t) →
      (∀ (t : ℝ), t₀ ≤ t → HasDerivWithinAt e1B (Asymmetric.chi r (e1B t) (e1A t)) (Set.Ici t) t) →
      (∀ (t : ℝ), t₀ ≤ t → 0 ≤ e1A t ∧ e1A t < 1) → (∀ (t : ℝ), t₀ ≤ t → 0 ≤ e1B t ∧ e1B t < 1) →
      (∀ (t : ℝ), t₀ ≤ t → 0 ≤ p t ∧ p t ≤ phi) →
        ∀ (t : ℝ), t₀ ≤ t → e1A t ≤ Asymmetric.phiA r phi ∧ e1B t ≤ Asymmetric.phiB r phi) :=
  ⟨Asymmetric.ShortProofs.lem_EAB_text hr,
    fun _ _ _ _ _ h0 h1 hcA hcB hdA hdB hA hB hp t ht =>
      Asymmetric.lem_EAB_i hr h0 h1 hcA hcB hdA hdB hA hB hp t ht,
    fun _ _ _ _ _ h0 h1 hcA hcB hdA hdB hA hB hp t ht =>
      Asymmetric.lem_EAB_ii hr h0 h1 hcA hcB hdA hdB hA hB hp t ht⟩

/-- **Lemma SE.4** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:e1ABinc`.
Statement: (E1A)'(p) > 0 and (E1B)'(p) > 0 for all p in [p_L, pB*).
In Lean: Two parts at a = v = 1, r > 0, in time rather than in the belief. The first is the lemma's argument: along a solution from time t0 whose belief moves in the direction σ, if the drifts of e1A and e1B are eventually positive (multiplied by σ), they are positive from t0 on. The second is the conclusion on the equilibrium path: for a prior below pB*, the drifts of e1A and e1B are positive at every date and both efforts are strictly increasing.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_e1ABinc`, `Unconditional.prop_1peff`.
-/
theorem lemma_SE_4 {r : ℝ} (hr : 0 < r) :
    (∀ (σ t₀ : ℝ) (x : ℝ → Fin 4 → ℝ), Asymmetric.IsSolFrom r x t₀ →
      (∀ (t : ℝ), t₀ ≤ t → x t 0 < 1 ∧ 0 < x t 1 ∧ x t 1 < 1 ∧ 0 ≤ x t 3) →
      (∀ (t : ℝ), t₀ ≤ t → 0 < σ * Asymmetric.field r (x t) 3) →
      (∀ᶠ (t : ℝ) in Filter.atTop,
        0 < σ * Asymmetric.field r (x t) 0 ∧ 0 < σ * Asymmetric.field r (x t) 1) →
        ∀ (t : ℝ), t₀ ≤ t → 0 < σ * Asymmetric.field r (x t) 0 ∧ 0 < σ * Asymmetric.field r (x t) 1) ∧
    (∀ (a b c q ph : ℝ) (x : ℝ → Fin 4 → ℝ), Asymmetric.IsCrit r a b c q → 0 ≤ ph → ph < q →
      Asymmetric.IsProblemSol r ph x →
        (∀ (t : ℝ), 0 ≤ t → 0 < Asymmetric.field r (x t) 0 ∧ 0 < Asymmetric.field r (x t) 1) ∧
          StrictMonoOn (fun (t : ℝ) => x t 0) (Set.Ici 0) ∧
          StrictMonoOn (fun (t : ℝ) => x t 1) (Set.Ici 0)) :=
  ⟨fun _ _ _ hx hbox hp hev t ht => Asymmetric.lem_e1ABinc hx hbox hp hev t ht,
    fun _ _ _ _ _ _ hcrit hph0 hph hx => Unconditional.prop_1peff hr hcrit hph0 hph hx⟩

/-- **Lemma SE.5** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:e0Bdec`.
Statement: For any δ > 0 there is ε > 0 such that |E0B(p) - p E1B(p)| ≤ ε implies that the drift of e0B is negative, for all p in [p_L, pB* - δ].
In Lean: The same at a = v = 1, r > 0, with the bounds on the strategy functions that the paper takes from Lemmas SE.3 (i) and SE.4 as hypotheses (E1A ≤ e1A*, φ1B ≤ E1B < 1, 0 ≤ E1A, 0 ≤ E0B < 1 on [p_L, pB*)); the drift is `Asymmetric.F0B`. A variant with non-strict upper bounds is `Asymmetric.ShortProofs.lem_e0Bdec_weak`.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.ShortProofs.lem_e0Bdec_text`.
-/
theorem lemma_SE_5 {r a b c q : ℝ} (hr : 0 < r) (h : Asymmetric.IsCrit r a b c q)
    {pL : ℝ} (hpL : 0 ≤ pL) {E1A E1B E0B : ℝ → ℝ} (hA : ∀ p ∈ Set.Ico pL q, E1A p ≤ a)
    (hB : ∀ p ∈ Set.Ico pL q, Asymmetric.phiB r p ≤ E1B p) (hA0 : ∀ p ∈ Set.Ico pL q, 0 ≤ E1A p)
    (hB1 : ∀ p ∈ Set.Ico pL q, E1B p < 1) (hC0 : ∀ p ∈ Set.Ico pL q, 0 ≤ E0B p)
    (hC1 : ∀ p ∈ Set.Ico pL q, E0B p < 1) (δ : ℝ) :
    δ > 0 → ∃ ε > 0, ∀ p ∈ Set.Icc pL (q - δ), |E0B p - p * E1B p| ≤ ε →
      Asymmetric.F0B r (E1A p) (E1B p) (E0B p) p < 0 :=
  Asymmetric.ShortProofs.lem_e0Bdec_text hr h hpL hA hB hA0 hB1 hC0 hC1 δ

/-- **Lemma SE.6** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:constraints1p`.
Statement: Let (e1A_t, e1B_t, e0B_t, pB_t) solve Problem SA.1 for t > 0, with pB_0 < pB* and dpB/dt > 0 for all t > 0. Then the constraints of Problem SA.1 and dpB/dt > 0 also hold at t = 0.
In Lean: Narrower: Lean asks for a positive initial belief below 1 and for two further inputs at t = 0 (if e0B_0 = pB_0 e1B_0 then the drift of e0B is negative there, and the drift of e1B is non-negative there); it needs the ODEs only at t = 0 and the constraints for t > 0.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_constraints1p`.
-/
theorem lemma_SE_6 {r : ℝ} (hr : 0 < r) {e1A e1B e0B p : ℝ → ℝ}
    (hA : HasDerivWithinAt e1A (Asymmetric.F1A r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Set.Ici 0) 0)
    (hB : HasDerivWithinAt e1B (Asymmetric.F1B r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Set.Ici 0) 0)
    (hC : HasDerivWithinAt e0B (Asymmetric.F0B r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Set.Ici 0) 0)
    (hp : HasDerivWithinAt p (Asymmetric.Fp r (e1A 0) (e1B 0) (e0B 0) (p 0)) (Set.Ici 0) 0)
    (hcons :
      ∀ (t : ℝ),
        0 < t → 0 < e1A t ∧ e1A t < 1 ∧ 0 < e1B t ∧ e1B t < 1 ∧ 0 < e0B t ∧ e0B t < 1 - e1B t ∧
          p t * e1B t < e0B t)
    (hp0 : 0 < p 0) (hp1 : p 0 < 1)
    (h06 : e0B 0 = p 0 * e1B 0 → Asymmetric.F0B r (e1A 0) (e1B 0) (e0B 0) (p 0) < 0)
    (h05 : 0 ≤ Asymmetric.F1B r (e1A 0) (e1B 0) (e0B 0) (p 0)) :
    (0 < e1A 0 ∧ e1A 0 < 1) ∧
      (0 < e1B 0 ∧ e1B 0 < 1) ∧ (0 < e0B 0 ∧ e0B 0 < 1 - e1B 0) ∧
        0 < Asymmetric.Fp r (e1A 0) (e1B 0) (e0B 0) (p 0) :=
  Asymmetric.lem_constraints1p hr hA hB hC hp hcons hp0 hp1 h06 h05

/-- **Lemma SE.7** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:e1ASS`.
Statement: At the critical point of Section 6, with v1A = 1 - e1A and v1B = 1 - e1B: (i) v1B < v1A < 1/2 < e1A < e1B; (ii) e0B > e1B v1B; (iii) r + e1A + e0B > e1B.
In Lean: The same, at a = v = 1, r > 0.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_e1ASS`.
-/
theorem lemma_SE_7 {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : Asymmetric.IsCrit r e1A e1B e0B p) :
    (1 - e1B < 1 - e1A ∧ 1 - e1A < 1 / 2 ∧ 1 / 2 < e1A ∧ e1A < e1B) ∧ e1B * (1 - e1B) < e0B ∧
      e1B < r + e1A + e0B :=
  Asymmetric.lem_e1ASS hr h

/-- **Lemma SE.8** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:nunu1p`.
Statement: The eigenvector (μ1A, μ1B, μ0B, μpB) of the Jacobian J_A associated with the negative eigenvalue satisfies μ1A/μpB > 0, μ1B/μpB > 0 and μ0B/μpB < 0.
In Lean: The same, at a = v = 1, r > 0, for any nonzero eigenvector of a negative eigenvalue; Lean also shows μpB ≠ 0.
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_nunu1p`.
-/
theorem lemma_SE_8 {r e1A e1B e0B p : ℝ} (hr : 0 < r) (h : Asymmetric.IsCrit r e1A e1B e0B p) {l : ℝ}
    (hl : l < 0) {μ : Fin 4 → ℝ} (hμ : μ ≠ 0) (hev : (Asymmetric.JA r e1A e1B e0B p).mulVec μ = l • μ) :
    μ 3 ≠ 0 ∧ 0 < μ 0 / μ 3 ∧ 0 < μ 1 / μ 3 ∧ μ 2 / μ 3 < 0 :=
  Asymmetric.lem_nunu1p hr h hl hμ hev

/-- **Lemma SE.9** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:gdec`.
Statement: The function g(p) = (1 - p^2) φ1B(p)/p is strictly decreasing on (0, 1].
In Lean: The same, at a = v = 1, r > 0 (`Asymmetric.gH0`).
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.ShortProofs.lem_gdec_text`.
-/
theorem lemma_SE_9 {r : ℝ} (hr : 0 < r) : StrictAntiOn (Asymmetric.gH0 r) (Set.Ioc 0 1) :=
  Asymmetric.ShortProofs.lem_gdec_text hr

/-- **Lemma SE.10** (Supplementary Appendix SE). Proved in the paper; verified in Lean.

Label: `lem:alltoSS1p`.
Statement: Assume that pB_t < 1 for all t ≥ 0 and that pB_t converges to some pB∞ in [0, 1]. Then (e1A_t, e1B_t, e0B_t, pB_t) converges to the critical point.
In Lean: The same at a = v = 1, r > 0, for a solution of the ODEs of Section 6 from any time t0 that satisfies the constraints (`Asymmetric.Admissible`).
Proof in the paper: Supplementary Appendix SE.
Proof in Lean: `Asymmetric.lem_alltoSS1p`.
-/
theorem lemma_SE_10 {r : ℝ} (hr : 0 < r) {a b c q : ℝ} (hcrit : Asymmetric.IsCrit r a b c q)
    {x : ℝ → Fin 4 → ℝ} {t₀ : ℝ} (hx : Asymmetric.IsSolFrom r x t₀)
    (hadm : ∀ (t : ℝ), t₀ ≤ t → Asymmetric.Admissible (x t)) {pinf : ℝ}
    (hp : Filter.Tendsto (fun (t : ℝ) => x t 3) Filter.atTop (nhds pinf)) :
    Filter.Tendsto x Filter.atTop (nhds ![a, b, c, q]) :=
  Asymmetric.lem_alltoSS1p hr hcrit hx hadm hp

end Paper
