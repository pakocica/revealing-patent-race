import RevealingRR.EffCompInterface
import RevealingRR.CompleteInfo
import RevealingRR.ModelInterface

/-!
# Welfare: effort comparisons with complete information (Section 7.4; Figure `fig:ET`): interface

The welfare paragraph of the paper (Section 7.4, after Figure `fig:T rev r`, before Figure
`fig:ET`): "Private information slows the race before the first breakthrough and speeds it up after
it. Under complete information, a firm known to be behind is discouraged … The firm ahead, facing a
discouraged rival, slackens. Under private information, the leader does not learn that it is ahead,
and the rival does not learn that it is behind and keeps up its effort; both keep the leader's
effort high. … the higher effort under complete information when neither or both firms have a
breakthrough". In formulas (normalization `a = v = 1`, `r = ρ`), at every belief `p ∈ [0, p*_S]`:

    e¹⁰_C < E¹_S(p),   e⁰¹_C < E⁰_S(p),   E⁰_S(p) < e⁰⁰_C,   E¹_S(p) < e¹¹_C,

where `(E¹_S, E⁰_S)` is the symmetric private-information branch (Problem 1 `prob:ODEsyme`,
Proposition 2 `prop:uniqeq`; `MainTheorem.E1S`, `E0S`) and `e^{kl}_C` the complete-information
efforts of Proposition 1 `prop:pub` (`CompleteInfo.EffortSystem`).

## The reduction

* The S tube encloses `(E¹_S, E⁰_S)(p)` at every `p ∈ [0, p*_S]` (`F234.stS_cube`).
* The complete-information efforts are handled through `τ = e¹¹_C`: `ρ = Rτ τ` exactly
  (`Rτ_eq`, from `ζ¹¹ = 0`). `ζ⁰¹ = 0` is linear in `e¹⁰`: `e¹⁰ = φ(e⁰¹)` with
  `φ(y) = y²/(2(1 − τ − y)) − ρ` (`e10_eq`), increasing in `y` (`phiC_lt`). Then `e⁰¹` is the
  zero of `D(y) = ζ¹⁰(φ(y), y)`, and a
  sign change `D(L) < 0 < D(U)` gives `L < e⁰¹ < U` by the intermediate value theorem and the
  uniqueness of the effort system (`e01_bracket`, `CompleteInfo.EffortSystem.unique`).
* With the bracket, all four inequalities become polynomial inequalities in `(τ, t)`,
  `p = t·(3/5)/(1 + ρ)`
  (`TubeFields`; the one for `e⁰⁰_C` through the sign of `ζ⁰⁰` at `Z_{S,1} + θ`, `quad_neg_iff`),
  and the bracket is a set of one-variable inequalities in `τ` (`BracketFields`). Both are proved by
  the kernel with affine arithmetic in `CertCheckWelfareEff*.lean`; `welfare_of_piece` assembles one
  piece.
-/

set_option autoImplicit false

namespace RevealingRR.WelfareEff

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.MainTheorem RevealingRR.CompleteInfo
  RevealingRR.EffComp

/-- `ρ` as a function of `τ = e¹¹_C` (solving `ζ¹¹ = 3/2 τ² + (ρ − 1) τ − ρ = 0` for `ρ`). -/
noncomputable def Rτ (τ : ℝ) : ℝ := τ * (3 / 2 * τ - 1) / (1 - τ)

/-- `φ(y)`: `ζ⁰¹ = 0` solved for `e¹⁰` given `e⁰¹ = y`, `e¹¹ = τ`. -/
noncomputable def phiC (ρ τ y : ℝ) : ℝ := y ^ 2 / (2 * (1 - τ - y)) - ρ

/-- `D(y) = ζ¹⁰(φ(y), y)`. -/
noncomputable def DC (ρ τ y : ℝ) : ℝ :=
  1 / 2 * phiC ρ τ y ^ 2 + (ρ + y) * phiC ρ τ y - y * τ - ρ

/-- The conclusion at one `ρ`: the four comparisons at every `p ∈ [0, p*_S]`, for the (unique)
solution of the complete-information effort system. -/
def WelfareAt (ρ : ℝ) : Prop :=
  ∀ e00 e01 e10 e11 : ℝ, EffortSystem ρ e00 e01 e10 e11 →
    ∀ p ∈ Icc 0 (pStarS ρ), e10 < E1S ρ p ∧ e01 < E0S ρ p ∧ E0S ρ p < e00 ∧ E1S ρ p < e11

/-- **Bracket fields** on a `τ`-piece: the sign change of `D` and the side conditions. -/
def BracketFields (Kτ : Set ℝ) (Lf Uf : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Kτ, 0 < Lf τ ∧ 0 < Uf τ - Lf τ ∧ 0 < 1 - τ - Uf τ ∧ 0 < phiC (Rτ τ) τ (Lf τ) ∧
    0 < 1 - phiC (Rτ τ) τ (Uf τ) ∧ 0 < -DC (Rτ τ) τ (Lf τ) ∧ 0 < DC (Rτ τ) τ (Uf τ)

/-- **Tube fields** on a `τ`-piece, at `ρ = Rτ τ`, `p = t (3/5)/(1 + ρ)`: (4) `Z₀ + θ < τ`;
(1) `φ(U) < Z₀ − θ`; (2) `U < Z₁ − θ`; (3) the upper bound of `ζ⁰⁰` at `w = Z₁ + θ` is negative. -/
def TubeFields (Kτ : Set ℝ) (c : TubeCenter 2) (θ : ℝ → ℝ) (Lf Uf : ℝ → ℝ) : Prop :=
  ∀ τ ∈ Kτ, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < τ - (c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 + θ (Rτ τ)) ∧
    0 < c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 0 - θ (Rτ τ) - phiC (Rτ τ) τ (Uf τ) ∧
    0 < c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 - θ (Rτ τ) - Uf τ ∧
    0 < -(3 / 2 * (c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + θ (Rτ τ)) ^ 2 +
      (Rτ τ - τ) * (c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + θ (Rτ τ)) - Rτ τ +
      phiC (Rτ τ) τ (Uf τ) * ((c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + θ (Rτ τ)) + Rτ τ) -
      Lf τ * (c.Z (t * chartPmax (3 / 5) (Rτ τ)) (Rτ τ) 1 + θ (Rτ τ)) + 0)

/-- `ρ = Rτ(e¹¹_C)` (from `ζ¹¹ = 0`, `e¹¹ < 1`). -/
theorem Rτ_eq {ρ τ : ℝ} (h11 : 3 / 2 * τ ^ 2 + (ρ - 1) * τ - ρ = 0) (h1 : τ < 1) : Rτ τ = ρ := by
  unfold Rτ
  rw [div_eq_iff (by linarith)]
  linear_combination h11

/-- `e¹⁰_C = φ(e⁰¹_C)` (`ζ⁰¹ = 0` is linear in `e¹⁰`). -/
theorem e10_eq {ρ e00 e01 e10 e11 : ℝ} (hρ : 0 < ρ) (h : EffortSystem ρ e00 e01 e10 e11) :
    e10 = phiC ρ e11 e01 := by
  have hc : 0 < 1 - e11 - e01 := by linarith [h.e01_lt hρ]
  unfold phiC
  rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
  linear_combination (-2 : ℝ) * h.z01

/-- `φ` is increasing on `(0, 1 − τ)`. -/
theorem phiC_lt {ρ τ y1 y2 : ℝ} (hy : 0 < y1) (h12 : y1 < y2) (hc : y2 < 1 - τ) :
    phiC ρ τ y1 < phiC ρ τ y2 := by
  unfold phiC
  have h1 : 0 < 2 * (1 - τ - y1) := by linarith
  have h2 : 0 < 2 * (1 - τ - y2) := by linarith
  have k : 0 < (1 - τ) * (y1 + y2) - y1 * y2 := by
    nlinarith [mul_pos hy (by linarith : (0 : ℝ) < 1 - τ - y2),
      mul_pos (by linarith : (0 : ℝ) < 1 - τ) (by linarith : (0 : ℝ) < y2)]
  have : y1 ^ 2 / (2 * (1 - τ - y1)) < y2 ^ 2 / (2 * (1 - τ - y2)) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [mul_pos (sub_pos.2 h12) k]
  linarith

/-- **The bracket of `e⁰¹_C`**: a sign change of `D` on `[L, U] ⊂ (0, 1 − e¹¹)` with `0 < φ(L)`,
`φ(U) < 1` gives `L < e⁰¹_C < U` (intermediate value theorem; uniqueness of the effort system). -/
theorem e01_bracket {ρ e00 e01 e10 e11 L U : ℝ} (hρ : 0 < ρ) (h : EffortSystem ρ e00 e01 e10 e11)
    (hL : 0 < L) (hLU : L < U) (hUc : U < 1 - e11) (hφL : 0 < phiC ρ e11 L)
    (hφU : phiC ρ e11 U < 1) (hDL : DC ρ e11 L < 0) (hDU : 0 < DC ρ e11 U) :
    L < e01 ∧ e01 < U := by
  have hφc : ContinuousOn (fun y => phiC ρ e11 y) (Icc L U) := by
    unfold phiC
    refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) continuousOn_const
    intro y hy
    exact ne_of_gt (by linarith [hy.2])
  have hcont : ContinuousOn (fun y => DC ρ e11 y) (Icc L U) := by
    unfold DC
    exact ((((continuousOn_const.mul (hφc.pow 2)).add
      ((continuousOn_const.add continuousOn_id).mul hφc)).sub
      (continuousOn_id.mul continuousOn_const)).sub continuousOn_const)
  obtain ⟨y, ⟨hy1, hy2⟩, hy0⟩ := intermediate_value_Ioo hLU.le hcont ⟨hDL, hDU⟩
  have hyc : y < 1 - e11 := hy2.trans hUc
  have hx0 : 0 < phiC ρ e11 y := hφL.trans (phiC_lt hL hy1 hyc)
  have hx1 : phiC ρ e11 y < 1 := (phiC_lt (hL.trans hy1) hy2 hUc).trans hφU
  set x := phiC ρ e11 y with hxdef
  have hD : 2 * (1 - e11 - y) ≠ 0 := ne_of_gt (by linarith)
  have hxy : (ρ + x) * (2 * (1 - e11 - y)) = y ^ 2 := by
    rw [hxdef]; unfold phiC
    rw [show ρ + (y ^ 2 / (2 * (1 - e11 - y)) - ρ) = y ^ 2 / (2 * (1 - e11 - y)) by ring,
      div_mul_cancel₀ _ hD]
  obtain ⟨ha0, haq⟩ := posRoot_spec (a := 3 / 2) (b := ρ - e11 + x - y) (c := -(ρ * (1 - x)))
    (by norm_num) (by nlinarith)
  have h' : EffortSystem ρ (posRoot (3 / 2) (ρ - e11 + x - y) (-(ρ * (1 - x)))) y x e11 :=
    { pos00 := ha0
      pos01 := hL.trans hy1
      pos10 := hx0
      pos11 := h.pos11
      z11 := h.z11
      z10 := by
        have := hy0; simp only [DC] at this; rw [← hxdef] at this; linear_combination this
      z01 := by linear_combination (-1 / 2 : ℝ) * hxy
      z00 := by linear_combination haq }
  have he := (EffortSystem.unique hρ h h').2.1
  rw [he]
  exact ⟨hy1, hy2⟩

/-- `τ_a < e¹¹_C` from the sign of `ζ¹¹` at `τ_a ≥ 0`. -/
theorem e11_gt {ρ e11 τa : ℝ} (hρ : 0 < ρ) (h11 : 3 / 2 * e11 ^ 2 + (ρ - 1) * e11 - ρ = 0)
    (he : 0 < e11) (hτ : 0 ≤ τa) (hq : 3 / 2 * τa ^ 2 + (ρ - 1) * τa - ρ < 0) : τa < e11 :=
  (quad_neg_iff (a := 3 / 2) (b := ρ - 1) (c := -ρ) (by norm_num) (by linarith) he
    (by linear_combination h11) hτ).1 (by linarith)

/-- `e¹¹_C < τ_b` from the sign of `ζ¹¹` at `τ_b ≥ 0`. -/
theorem e11_lt {ρ e11 τb : ℝ} (hρ : 0 < ρ) (h11 : 3 / 2 * e11 ^ 2 + (ρ - 1) * e11 - ρ = 0)
    (he : 0 < e11) (hτ : 0 ≤ τb) (hq : 0 < 3 / 2 * τb ^ 2 + (ρ - 1) * τb - ρ) : e11 < τb :=
  (quad_pos_iff (a := 3 / 2) (b := ρ - 1) (c := -ρ) (by norm_num) (by linarith) he
    (by linear_combination h11) hτ).1 (by linarith)

/-- **One piece**: a certified S tube with `p_max = (3/5)/(1 + ρ)`, a `τ`-interval containing
`e¹¹_C` for every `ρ` of the piece, and the two kinds of fields give the four comparisons. -/
theorem welfare_of_piece {K : Set ℝ} {TS : CTube 2} (hS : TS.Valid symS) (hKS : K ⊆ TS.J)
    (hpS : ∀ ρ ∈ K, TS.pmax ρ = chartPmax (3 / 5) ρ) {τa τb : ℝ} {Lf Uf : ℝ → ℝ}
    (hτ : ∀ ρ ∈ K, 0 < ρ → ∀ τ : ℝ, 0 < τ → 3 / 2 * τ ^ 2 + (ρ - 1) * τ - ρ = 0 → τ ∈ Icc τa τb)
    (hb : BracketFields (Icc τa τb) Lf Uf) (hf : TubeFields (Icc τa τb) TS.c TS.θ' Lf Uf) :
    ∀ ρ ∈ K, 0 < ρ → WelfareAt ρ := by
  intro ρ hρK hρ e00 e01 e10 e11 h p hp
  have h1 : e11 < 1 := h.e11_lt_one hρ
  have hR : Rτ e11 = ρ := Rτ_eq h.z11 h1
  have hτ' := hτ ρ hρK hρ e11 h.pos11 h.z11
  obtain ⟨hL, hLU, hUc, hφL, hφU, hDL, hDU⟩ := hb e11 hτ'
  rw [hR] at hφL hφU hDL hDU
  obtain ⟨hLe, heU⟩ := e01_bracket hρ h hL (by linarith) (by linarith) hφL (by linarith)
    (by linarith) hDU
  have hxU : e10 < phiC ρ e11 (Uf e11) := by
    rw [e10_eq hρ h]; exact phiC_lt h.pos01 heU (by linarith)
  have hpS' : p ≤ chartPmax (3 / 5) ρ := by
    rw [← hpS ρ hρK]; exact hp.2.trans (pStarS_le_pmax hS (hKS hρK) hρ)
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (lo := 0) le_rfl hρ.le ⟨hp.1, hpS'⟩
  obtain ⟨f4, f1, f2, f3⟩ := hf e11 hτ' t ⟨ht0, ht1⟩
  rw [hR, hpt] at f4 f1 f2 f3
  have hcS := stS_cube priorInTubeS hS (hKS hρK) hρ hp
  have s0 := abs_le.1 (hcS 0)
  have s1 := abs_le.1 (hcS 1)
  simp only [Pi.sub_apply, stS, Matrix.cons_val_zero, Matrix.cons_val_one] at s0 s1
  set w := TS.c.Z p ρ 1 + TS.θ' ρ with hw
  have hw0 : 0 < w := by linarith [s1.1, s1.2]
  have m1 := mul_lt_mul_of_pos_right hxU (show 0 < w + ρ by linarith)
  have m2 := mul_lt_mul_of_pos_right hLe hw0
  have hq : 3 / 2 * w ^ 2 + (ρ - e11 + e10 - e01) * w + -(ρ * (1 - e10)) < 0 := by
    nlinarith [m1, m2, f3]
  have hc : -(ρ * (1 - e10)) < 0 := by
    have := h.e10_lt_one hρ
    nlinarith
  have h00 := (quad_neg_iff (by norm_num) hc h.pos00 (by linear_combination h.z00) hw0.le).1 hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [s0.1]
  · linarith [s1.1]
  · linarith [s1.2]
  · linarith [s0.2]

end RevealingRR.WelfareEff
