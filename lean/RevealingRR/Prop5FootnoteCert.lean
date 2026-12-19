import RevealingRR.TubeDataProp5b

/-!
# Footnote to Proposition 5 `prop:1peff` from a tube certificate

`Prop5Footnote.lean` reduces the footnote to Proposition 5 `prop:1peff` — along the
equilibrium of Proposition 4 `prop:uniqeq1p`, firm `B`'s effort `e^{0,B}` decreases and `e^{0,B} < e^{1,B}` — for every
`ρ > 0` to two pointwise polynomial inequalities at the states of the lower asymmetric branch,
`QU φ > 0` and `QW φ ≥ 0` (`E0B_strictAnti_of_branch`, `prop_1peff_footnote`). Here they are
discharged for `φ = 2/3` and **every `ρ > 0`** by the certified A tube of design (a)
(`Tube.Data_exclusive.Certificate`, the hypothesis `hex` of the Theorem S headlines): every state
of the lower branch lies in that tube (`Tube.pathA_in_tube`, Lemma T′), and the certificate
`Data_prop5b.Certificate` (`TubeDataProp5b.lean`) says that `QU` and `QW` have the right sign
on the whole tube (all `p ∈ [0, (53/100) s]`, cube `|δ_i| ≤ (49/100000) s^5`, `s = 1/(1 + ρ)`).

Main results:
* `Prop5Footnote.xA_eq_state`: the state of the lower branch at `q ∈ [0, p*_BA)` is a tube state;
* `Unconditional.prop_1peff_footnote_cert`: `E^{0,B}_A` strictly decreasing on `[0, p*_BA)` and
  `E^{0,B}_A < E^{1,B}_A` there (Markov form), for every `ρ > 0`;
* `Unconditional.prop_1peff_footnote_cert_path`: along every equilibrium path of Proposition 4 `prop:uniqeq1p` (prior
  `p̂ ∈ [0, p*_BA)`), `ė^{0,B}_t < 0`, `e^{0,B}_t < e^{1,B}_t` for all `t ≥ 0`, and `t ↦ e^{0,B}_t`
  strictly decreasing.

Inputs: the two polynomial certificates `hex` (exclusivity tubes, already a hypothesis of the
Theorem S headlines) and `hc` (this footnote); no ODE certificate, no other hypothesis.
-/

namespace RevealingRR

open Set Filter Topology RevealingRR.Tube RevealingRR.MainTheorem

namespace Prop5Footnote

/-- **The lower branch lies in the A tube of design (a)** (Lemma T′ along the equilibrium path
from `p̂ = 0`, `Tube.pathA_in_tube`; Proposition 4 `prop:uniqeq1p`, Lemma SE.2 `lem:convSS1p`): for
`ρ > 0` and `q ∈ [0, p*_BA)`, `q ≤ p_max(ρ)` and `xA ρ q = (Z_A(q, ρ) + δ, q)` with
`|δ_i| ≤ θ′(ρ)`. -/
theorem xA_eq_state (hex : Data_exclusive.Certificate) {ρ : ℝ} (hρ : 0 < ρ) {q : ℝ}
    (hq : q ∈ Ico 0 (pStarA ρ)) :
    q ∈ Icc 0 (chartPmax (53 / 100) ρ) ∧ ∃ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) ∧ xA ρ q = Data_prop5b.state ρ q δ := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hx, hP, -⟩ := Regularity.lower_incPath hSM hρ
  obtain ⟨t, ht, hpt⟩ := hP.surj hq
  have ht0 : (0 : ℝ) ≤ t := ht
  have hpath := Regularity.xA_path hSM hρ hx ht0 (hP.lt_lim ht0).ne
  have htube := pathA_in_tube tubeLemma boundary_symA critInTube_symA (poly2Deriv _ _ _ _ _)
    hex.tubeA (mem_Ioi.2 hρ) hρ t ht0
  have hpt' : solA ρ 0 t 3 = q := hpt
  rw [hpt'] at hpath htube
  have hθ : 0 ≤ chartθ' (49 / 100000) 4 ρ :=
    (chart_consts (Rz := 1 / 100) (θ₀z := 0) (μz := 1) 4 (by norm_num) (by norm_num) le_rfl
      (by norm_num) hρ.le).1.le
  have hcrit : pStarA ρ ≤ chartPmax (53 / 100) ρ :=
    (hex.tubeA.crit ρ (mem_Ioi.2 hρ) ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1] (pStarA ρ)
      (critA_spec hρ)).1
  refine ⟨⟨hq.1, hq.2.le.trans hcrit⟩, fun i => pathA ρ t i - Data_exclusive.centerA.Z q ρ i,
    fun i => (abs_lt.2 (abs_lt_of_sqDist_lt hθ htube i)).le, ?_⟩
  rw [hpath]
  funext i
  fin_cases i <;> simp [Data_prop5b.state, pathA, hpt']

/-- **The two face conditions along the lower branch**, from the certificates: for `ρ > 0` and
`q ∈ [0, p*_BA)`, `QU (2/3) > 0` and `QW (2/3) ≥ 0` at `xA ρ q`. -/
theorem branch_faces_cert (hex : Data_exclusive.Certificate) (hc : Data_prop5b.Certificate)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ q ∈ Ico 0 (pStarA ρ), 0 < QU (2 / 3) ρ (xA ρ q)) ∧
      ∀ q ∈ Ico 0 (pStarA ρ), 0 ≤ QW (2 / 3) (xA ρ q) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨hpq, δ, hδ, he⟩ := xA_eq_state hex hρ hq
    rw [he]
    exact hc.qu ρ (mem_Ioi.2 hρ) q hpq δ hδ
  · obtain ⟨hpq, δ, hδ, he⟩ := xA_eq_state hex hρ hq
    rw [he]
    exact hc.qw ρ (mem_Ioi.2 hρ) q hpq δ hδ

end Prop5Footnote

namespace Unconditional

/-- **Proposition 5 `prop:1peff`, footnote, for the Markov strategies, certified**: for
every `ρ > 0`, `E^{0,B}_A` is strictly decreasing on `[0, p*_BA)` and `E^{0,B}_A < E^{1,B}_A`
there. Inputs: the polynomial certificates `hex` (the exclusivity tubes, design (a)) and `hc`
(`QU`, `QW` on the A tube). -/
theorem prop_1peff_footnote_cert (hex : Tube.Data_exclusive.Certificate)
    (hc : Prop5Footnote.Data_prop5b.Certificate) {ρ : ℝ} (hρ : 0 < ρ) :
    StrictAntiOn (E0B ρ) (Ico 0 (pStarA ρ)) ∧ ∀ q ∈ Ico 0 (pStarA ρ), E0B ρ q < E1B ρ q :=
  Prop5Footnote.E0B_strictAnti_of_branch hρ (by norm_num) (by norm_num)
    (Prop5Footnote.branch_faces_cert hex hc hρ).1 (Prop5Footnote.branch_faces_cert hex hc hρ).2

/-- **Proposition 5 `prop:1peff`, footnote, along the equilibrium path, certified**: for
every `ρ > 0` and every prior `p̂ ∈ [0, p*_BA)`, the solution of Problem S1 `prob:ODE1pe` (the equilibrium
of Proposition 4 `prop:uniqeq1p`) has `ė^{0,B}_t < 0` and `e^{0,B}_t < e^{1,B}_t` for all `t ≥ 0`,
and `t ↦ e^{0,B}_t` is strictly decreasing. Inputs: the polynomial certificates `hex` and `hc`. -/
theorem prop_1peff_footnote_cert_path (hex : Tube.Data_exclusive.Certificate)
    (hc : Prop5Footnote.Data_prop5b.Certificate) {r : ℝ} (hr : 0 < r) {ph : ℝ} (hph0 : 0 ≤ ph)
    (hph : ph < pStarA r) {x : ℝ → Fin 4 → ℝ} (hx : Asymmetric.IsProblemSol r ph x) :
    (∀ t, 0 ≤ t → Asymmetric.field r (x t) 2 < 0 ∧ x t 2 < x t 1) ∧
      StrictAntiOn (fun t => x t 2) (Ici 0) := by
  have hSM := oneDimStableManifoldStatement
  obtain ⟨hlim, hinc, -⟩ := Asymmetric.lem_convSS1p hr (critA_spec hr) hx
  have hP : Symmetric.IncPath (fun t => x t 3) ph (pStarA r) :=
    ⟨hx.sol.coord_cont 3, hinc hph, hx.init, by simpa [pStarA] using (tendsto_pi_nhds.1 hlim) 3⟩
  have hmem : ∀ t, 0 ≤ t → x t 3 ∈ Ico 0 (pStarA r) := fun t ht =>
    ⟨(hx.adm t ht).p_nonneg, hP.lt_lim ht⟩
  have hpath : ∀ t, 0 ≤ t → xA r (x t 3) = x t := fun t ht =>
    Regularity.xA_path hSM hr hx ht (hP.lt_lim ht).ne
  obtain ⟨hU, hW⟩ := Prop5Footnote.branch_faces_cert hex hc hr
  exact Prop5Footnote.prop_1peff_footnote (φ := 2 / 3) hr (critA_spec hr) hph0 hph hx (by norm_num)
    (by norm_num)
    (fun t ht _ => by rw [← hpath t ht]; exact hU _ (hmem t ht))
    (fun t ht _ => by rw [← hpath t ht]; exact hW _ (hmem t ht))

end Unconditional

end RevealingRR
