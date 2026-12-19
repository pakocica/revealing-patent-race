import RevealingRR.TubeDataThresholds
import RevealingRR.TubeMain

/-!
# The thresholds of Proposition 8 `nprop:alleq` and the small-`ρ` frame from polynomial tubes

Data: `TubeDataThresholds.lean`. The method is that of `TubeMain.lean` (Theorem S).

* **Design (d)** (`Data_thresholds.Certificate`, two tubes `Sn`, `Aw`; together with design (a),
  `Data_exclusive.Certificate`): the sign conjuncts of the numerical hypotheses `hN1`, `hN1_tail`,
  `hN3`, `hN3_tail` of `MainTheorem.prop_alleq_SM'''` (N1, N3; `nlem:singleCrossing`,
  `prop:NR`, `prop:IR`, `nprop:alleq`), with the same ranges and ends:
  `Certificate.hN1_signs`, `Data_exclusive.Certificate.hN1_tail`, `Certificate.hN3_signs`,
  `Certificate.hN3_tail`. On the way: `Δ_N < 0` on `(0, 0.1113]`, `Δ_N > 0` on `[0.1114, ∞)`,
  `Δ_I > 0` on `(0, 0.1706]`, `Δ_I < 0` on `[0.1707, ∞)` (`deltaN_neg`, `deltaN_pos`,
  `deltaI_pos`, `deltaI_neg`). The two `C¹` root conjuncts (`hN1.2.2`, `hN3.2.2`) are not given
  by tubes (no `ρ`-regularity of the branch in Lean).
* **Design (e)** (`Data_small.Certificate`, two tubes `S0`, `A0`): for `ρ ∈ (0, 1/50]` ("patient
  firms"), `Δ_N < 0` and `Δ_I > 0` (`Data_small.Certificate.signs`); hence no instant-revelation
  equilibrium (`no_instant`, via `Unconditional.isIREq_iff_ΔI`), and, given N2 at `ρ`, the
  no-revelation equilibrium exists (`noRev`, via `Unconditional.isNoRevEq_iff_ΔN`).

Sign convention (as in `MainTheorem`): `Δ_N = ΔN ρ = E¹_S(0) − E^{1,A}_A(0)` (`ΔN_eq`), `Δ_I = ΔI ρ`
the right side of `eq:revinstant` at `e⁰_I`.
-/

namespace RevealingRR.Tube

open Set RevealingRR.MainTheorem RevealingRR.Revelation

noncomputable section

namespace Data_thresholds

/-- **The certified hypotheses of design (d)** (data
`TubeDataThresholds.lean`, namespace `Data_thresholds`). Chart
`s = 1/(1 + ρ)`, all `k = 0`. `Sn`: S system on `Ioc 0 (1/7)` (`s ∈ [7/8, 1]`), `q_max = 3/5`,
`θ₀_z = 11/200000000`, `μ_z = 183/2500`, `θ′_z = 91/100000000`, `R_z = 1/100`. `Aw`: A system on
`Icc (1/10) (19/100)` (`s ∈ [100/119, 10/11]`), `q_max = 1/2`, `θ₀_z = 99/2500000000`,
`μ_z = 403/1000`, `θ′_z = 3/25000000`, `R_z = 1/100`. The reused design-(a) A tube is
`Data_exclusive.centerA` with `θ′ = chartθ' (49/100000) 4` on `Ioi 0`. -/
structure Certificate : Prop where
  /-- `Sn`, (H1) and (H2′) on `s ∈ [7/8, 1]`, `q ∈ [0, q_max]`. -/
  boxS : TubeBoxIneqs symS (Ioc 0 (1 / 7)) centerSn (chartPmax (3 / 5))
    (chartθ₀ (11 / 200000000) 0) (chartμ (183 / 2500)) (chartR (1 / 100))
  /-- `Sn`, closed-form critical point for every `q ∈ (0, 1)`. -/
  critQS : CritQS (Ioc 0 (1 / 7)) centerSn (chartPmax (3 / 5)) (chartR (1 / 100))
  /-- `Aw`, (H1) and (H2′) on `s ∈ [100/119, 10/11]`. -/
  boxA : TubeBoxIneqs symA (Icc (1 / 10) (19 / 100)) centerAw (chartPmax (1 / 2))
    (chartθ₀ (99 / 2500000000) 0) (chartμ (403 / 1000)) (chartR (1 / 100))
  /-- `Aw`, closed-form critical point. -/
  critQA : CritQA (Icc (1 / 10) (19 / 100)) centerAw (chartPmax (1 / 2)) (chartR (1 / 100))
  /-- `Δ_N < 0` margin on `(0, 1/10]` (`Sn` and the design-(a) A tube). -/
  nNeg1 : NNegIneq (Ioc 0 (1 / 10)) centerSn Data_exclusive.centerA
    (chartθ' (91 / 100000000) 0) (chartθ' (49 / 100000) 4)
  /-- `Δ_N < 0` margin on `[1/10, 0.1113]`. -/
  nNeg2 : NNegIneq (Icc (1 / 10) (1113 / 10000)) centerSn centerAw (chartθ' (91 / 100000000) 0)
    (chartθ' (3 / 25000000) 0)
  /-- `Δ_N > 0` margin on `[0.1114, 1/7]`. -/
  nPos : NPosIneq (Icc (1114 / 10000) (1 / 7)) centerSn centerAw (chartθ' (91 / 100000000) 0)
    (chartθ' (3 / 25000000) 0)
  /-- `Δ_I > 0` cube test on `[1/7, 0.1706]` (`s σ` and `s² Π` are polynomials in the
  chart, and `s > 0`). -/
  iPos : IPosIneq (Icc (1 / 7) (1706 / 10000)) centerAw (chartθ' (3 / 25000000) 0)
  /-- `Δ_I < 0` cube test on `[0.1707, 0.19]` (second disjunct, `Π < 0`). -/
  iNeg1 : INegIneq (Icc (1707 / 10000) (19 / 100)) centerAw (chartθ' (3 / 25000000) 0)
  /-- `Δ_I < 0` cube test on `[0.19, ∞)` with the design-(a) A tube (`s ∈ (0, 100/119]`; the
  cube is `δ = s⁵ η`, `|η_i| ≤ θ′_z`, and `s² Π(Z + s⁵ η) = s⁷ F(s, η)` exactly). -/
  iNeg2 : INegIneq (Ici (19 / 100)) Data_exclusive.centerA (chartθ' (49 / 100000) 4)

/-- The tube `Sn` satisfies `TubeIneqs` ((H4) by `chart_consts`: `11/200000000 < 183/2500 ·
91/100000000`). -/
theorem Certificate.tubeSn (h : Certificate) :
    TubeIneqs symS (Ioc 0 (1 / 7)) centerSn (chartPmax (3 / 5)) (chartθ₀ (11 / 200000000) 0)
      (chartμ (183 / 2500)) (chartθ' (91 / 100000000) 0) (chartR (1 / 100)) :=
  h.boxS.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) h.critQS

/-- The tube `Aw` satisfies `TubeIneqs` ((H4) by `chart_consts`: `99/2500000000 < 403/1000 ·
3/25000000`). -/
theorem Certificate.tubeAw (h : Certificate) :
    TubeIneqs symA (Icc (1 / 10) (19 / 100)) centerAw (chartPmax (1 / 2))
      (chartθ₀ (99 / 2500000000) 0) (chartμ (403 / 1000)) (chartθ' (3 / 25000000) 0)
      (chartR (1 / 100)) :=
  h.boxA.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (le_trans (by norm_num) (mem_Icc.1 hρ).1)) h.critQA

/-- **`Δ_N < 0` on `(0, 0.1113]`** (N1, `nlem:singleCrossing`; no revelation passes the
test at `t = 0`, `prop:NR`): `nNeg1` on `(0, 1/10]`, `nNeg2` on `[1/10, 0.1113]`. -/
theorem Certificate.deltaN_neg (hex : Data_exclusive.Certificate) (h : Certificate) :
    ∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0 := by
  intro ρ hρ
  rcases le_or_gt ρ (1 / 10) with h10 | h10
  · exact deltaN_neg_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeSn hex.tubeA
      (by intro x hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩) Ioc_subset_Ioi_self h.nNeg1 ρ
      ⟨hρ.1, h10⟩ hρ.1
  · exact deltaN_neg_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeSn h.tubeAw
      (by intro x hx; exact ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans (by norm_num)⟩)
      (by intro x hx; exact ⟨hx.1, hx.2.trans (by norm_num)⟩) h.nNeg2 ρ ⟨h10.le, hρ.2⟩ hρ.1

/-- **`Δ_N > 0` for every `ρ ≥ 0.1114`** (N1; no no-revelation equilibrium, `prop:NR`):
`nPos` on `[0.1114, 1/7]`, design (a) (`Data_exclusive.Certificate.deltaN_pos`) on `[1/7, ∞)`. -/
theorem Certificate.deltaN_pos (hex : Data_exclusive.Certificate) (h : Certificate) (ρ : ℝ)
    (hρ : 1114 / 10000 ≤ ρ) : 0 < ΔN ρ := by
  rcases le_or_gt ρ (1 / 7) with h7 | h7
  · exact deltaN_pos_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeSn h.tubeAw
      (by intro x hx; exact ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩)
      (by intro x hx; exact ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩) h.nPos ρ
      ⟨hρ, h7⟩
      (lt_of_lt_of_le (by norm_num) hρ)
  · exact hex.deltaN_pos ρ h7.le

/-- **`Δ_I > 0` on `(0, 0.1706]`** (N3; no instant-revelation equilibrium, `prop:IR`):
design (a) (`Data_exclusive.Certificate.deltaI_pos`) on `(0, 1/7]`, `iPos` on `[1/7, 0.1706]`. -/
theorem Certificate.deltaI_pos (hex : Data_exclusive.Certificate) (h : Certificate) :
    ∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ := by
  intro ρ hρ
  rcases le_or_gt ρ (1 / 7) with h7 | h7
  · exact hex.deltaI_pos ρ ⟨hρ.1, h7⟩
  · exact deltaI_pos_of_tube (poly2Deriv _ _ _ _ _) h.tubeAw
      (by intro x hx; exact ⟨le_trans (by norm_num) hx.1, hx.2.trans (by norm_num)⟩) h.iPos ρ
      ⟨h7.le, hρ.2⟩ hρ.1

/-- **`Δ_I < 0` for every `ρ ≥ 0.1707`** (N3; the instant-revelation equilibrium exists,
`prop:IR`): `iNeg1` on `[0.1707, 0.19]`, `iNeg2` (design-(a) A tube, reaching `ρ = ∞` in the
chart) on `[0.19, ∞)`; no tail theorem is used. -/
theorem Certificate.deltaI_neg (hex : Data_exclusive.Certificate) (h : Certificate) (ρ : ℝ)
    (hρ : 1707 / 10000 ≤ ρ) : ΔI ρ < 0 := by
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  rcases le_or_gt ρ (19 / 100) with h19 | h19
  · exact deltaI_neg_of_tube (poly2Deriv _ _ _ _ _) h.tubeAw
      (by intro x hx; exact ⟨le_trans (by norm_num) hx.1, hx.2⟩) h.iNeg1 ρ ⟨hρ, h19⟩ hρ0
  · exact deltaI_neg_of_tube (poly2Deriv _ _ _ _ _) hex.tubeA
      (by intro x hx; exact lt_of_lt_of_le (by norm_num) (mem_Ici.1 hx)) h.iNeg2 ρ
      (mem_Ici.2 h19.le) hρ0

/-- **The sign conjuncts of `hN1`** (`hN1.1`, `hN1.2.1` of `MainTheorem.prop_alleq_SM'''`,
verbatim: N1, `nlem:singleCrossing`), from the certificates of designs (a) and (d). -/
theorem Certificate.hN1_signs (hex : Data_exclusive.Certificate) (h : Certificate) :
    (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧ (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) :=
  ⟨h.deltaN_neg hex, fun ρ hρ => h.deltaN_pos hex ρ hρ.1⟩

/-- **The sign conjuncts of `hN3`** (`hN3.1`, `hN3.2.1` of `MainTheorem.prop_alleq_SM'''`,
verbatim: N3, `prop:IR`), from the certificates of designs (a) and (d). -/
theorem Certificate.hN3_signs (hex : Data_exclusive.Certificate) (h : Certificate) :
    (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧ (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) :=
  ⟨h.deltaI_pos hex, fun ρ hρ => h.deltaI_neg hex ρ hρ.1⟩

/-- **`hN3_tail`** of `MainTheorem.prop_alleq_SM'''` (verbatim; N3 for `ρ ≥ 6`), from the
certificates of designs (a) and (d). -/
theorem Certificate.hN3_tail (hex : Data_exclusive.Certificate) (h : Certificate) :
    ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0 := fun ρ hρ => h.deltaI_neg hex ρ (by linarith)

end Data_thresholds

/-- **`hN1_tail`** of `MainTheorem.prop_alleq_SM'''` (verbatim; N1 for `ρ ≥ 6`), from the
certificate of design (a) alone (design (a) gives `Δ_N > 0` on `[1/7, ∞)`). -/
theorem Data_exclusive.Certificate.hN1_tail (hex : Data_exclusive.Certificate) :
    ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ := fun ρ hρ => hex.deltaN_pos ρ (by linarith)

namespace Data_small

/-- **The certified hypotheses of design (e)** ("patient firms"; data
`TubeDataThresholds.lean`, namespace `Data_small`). Both tubes on
`J = Ioc 0 (1/50)` (`s ∈ [50/51, 1]`), `k = 0`, `R_z = 1/100`. `S0`: `q_max = 3/5`,
`θ₀_z = 67/250000`, `μ_z = 731/10000`, `θ′_z = 11/2500`. `A0`: `q_max = 1/2`, `θ₀_z = 119/500000`,
`μ_z = 273/1000`, `θ′_z = 11/10000`. -/
structure Certificate : Prop where
  /-- `S0`, (H1) and (H2′). -/
  boxS : TubeBoxIneqs symS (Ioc 0 (1 / 50)) centerS0 (chartPmax (3 / 5))
    (chartθ₀ (67 / 250000) 0) (chartμ (731 / 10000)) (chartR (1 / 100))
  /-- `S0`, closed-form critical point. -/
  critQS : CritQS (Ioc 0 (1 / 50)) centerS0 (chartPmax (3 / 5)) (chartR (1 / 100))
  /-- `A0`, (H1) and (H2′). -/
  boxA : TubeBoxIneqs symA (Ioc 0 (1 / 50)) centerA0 (chartPmax (1 / 2))
    (chartθ₀ (119 / 500000) 0) (chartμ (273 / 1000)) (chartR (1 / 100))
  /-- `A0`, closed-form critical point. -/
  critQA : CritQA (Ioc 0 (1 / 50)) centerA0 (chartPmax (1 / 2)) (chartR (1 / 100))
  /-- `Δ_N < 0` margin. -/
  nNeg : NNegIneq (Ioc 0 (1 / 50)) centerS0 centerA0 (chartθ' (11 / 2500) 0)
    (chartθ' (11 / 10000) 0)
  /-- `Δ_I > 0` cube test. -/
  iPos : IPosIneq (Ioc 0 (1 / 50)) centerA0 (chartθ' (11 / 10000) 0)

/-- The tube `S0` satisfies `TubeIneqs` ((H4) by `chart_consts`). -/
theorem Certificate.tubeS0 (h : Certificate) :
    TubeIneqs symS (Ioc 0 (1 / 50)) centerS0 (chartPmax (3 / 5)) (chartθ₀ (67 / 250000) 0)
      (chartμ (731 / 10000)) (chartθ' (11 / 2500) 0) (chartR (1 / 100)) :=
  h.boxS.tubeIneqsS (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) h.critQS

/-- The tube `A0` satisfies `TubeIneqs` ((H4) by `chart_consts`). -/
theorem Certificate.tubeA0 (h : Certificate) :
    TubeIneqs symA (Ioc 0 (1 / 50)) centerA0 (chartPmax (1 / 2)) (chartθ₀ (119 / 500000) 0)
      (chartμ (273 / 1000)) (chartθ' (11 / 10000) 0) (chartR (1 / 100)) :=
  h.boxA.tubeIneqsA (fun _ hρ => chart_consts 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (mem_Ioc.1 hρ).1.le) h.critQA

/-- **Patient firms** (N1, N3 on `(0, 1/50]`): for every
`ρ ∈ (0, 1/50]`, `Δ_N(ρ) < 0` and `Δ_I(ρ) > 0`, from the certificate of design (e). -/
theorem Certificate.signs (h : Certificate) : ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), ΔN ρ < 0 ∧ 0 < ΔI ρ :=
  fun ρ hρ =>
    ⟨deltaN_neg_of_tubes (poly2Deriv _ _ _ _ _) (poly2Deriv _ _ _ _ _) h.tubeS0 h.tubeA0
        subset_rfl subset_rfl h.nNeg ρ hρ hρ.1,
      deltaI_pos_of_tube (poly2Deriv _ _ _ _ _) h.tubeA0 subset_rfl h.iPos ρ hρ hρ.1⟩

/-- **Patient firms do not reveal instantly** (Proposition 11 `prop:IR`, sign form
`Unconditional.isIREq_iff_ΔI`): for `ρ ∈ (0, 1/50]` there is no instant-revelation equilibrium,
because `Δ_I(ρ) > 0` (design (e)). -/
theorem Certificate.no_instant (h : Certificate) :
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), ¬ ∃ e0 v0, IsIREq ρ e0 v0 := fun ρ hρ hIR => by
  have := (Unconditional.isIREq_iff_ΔI hρ.1).1 hIR
  linarith [(h.signs ρ hρ).2]

/-- **Patient firms: no revelation is an equilibrium** (Proposition 10 `prop:NR` with Lemma F.1
`nlem:singleCrossing`, sign form `Unconditional.isNoRevEq_iff_ΔN`): for `ρ ∈ (0, 1/50]` and N2 at
`ρ` (`N2Shape ρ`, the shape of `D`; certified on `(0, 0.1707]` as `hN2` of `prop_alleq_SM'''`),
the no-revelation equilibrium exists, because `Δ_N(ρ) < 0` (design (e)). -/
theorem Certificate.noRev (h : Certificate) :
    ∀ ρ ∈ Ioc (0 : ℝ) (1 / 50), N2Shape ρ → IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) :=
  fun ρ hρ hN2 => (Unconditional.isNoRevEq_iff_ΔN hρ.1 fun _ => hN2).2 (h.signs ρ hρ).1.le

end Data_small

end

end RevealingRR.Tube
