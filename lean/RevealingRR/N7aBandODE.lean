import RevealingRR.N7aInterface

/-!
# N7(a), piece A: the clamped mixing ODE has a solution on the whole band interval

This file proves `N7a.BandODEStatement` of
`N7aInterface.lean`: for a field `qlField n₀ n₁ n₂ c s₀ s₁` that is quadratic over linear in the
state (`−(n₀ + n₁ w + n₂ w²) / (c (s₀ + s₁ w))`), with coefficients continuous on `[a, b]`, a
continuous band `lo ≤ hi` and a denominator `≥ σ > 0` on the band, the field clamped into the band,
`f q x = qlField … q (bandClamp lo hi q x)`, has a solution on all of `[a, b]` through any `x₀`
at `q = b`.

This is the ODE step of the barrier proof of N7(a) (paper Proposition 12 `prop:charmix`,
Proposition 8 `nprop:alleq`): piece D applies it to the mixing field
`mixRHS` (rewritten as `qlField` by piece B, `BandData.ql`) on `[0, p̄]` with the band
`v⁰_s + ε ≤ v⁰ ≤ m` and `x₀ = V⁰_S(p̄)`, then shows by barriers that the solution stays inside the
band, where the clamp is the identity (`bandClamp_of_mem`). The statement is generic: no paper
objects appear here.

Proof (steps A1–A6):
* A1 bounds on `[a, b]` for all coefficients and band edges by compactness, hence `|w| ≤ W` on the
  band;
* A2 `|qlField q w| ≤ L` on the band (numerator bounded, denominator `≥ σ`);
* A3 `qlField q` is `K`-Lipschitz on the band, by the cross-multiplication identity
  `N(w)D(w′) − N(w′)D(w) = c (w − w′)(n₁s₀ − n₀s₁ + n₂s₀(w + w′) + n₂s₁ w w′)`;
* A4 `bandClamp lo hi q` is `1`-Lipschitz and maps into the band, so the clamped field is bounded by
  `L` and `K`-Lipschitz in the state on all of `ℝ`;
* A5 the clamped field is continuous in `q` on `[a, b]` for each state;
* A6 one application of Mathlib's Picard–Lindelöf theorem (`IsPicardLindelof`, `t₀ = b`, `r = 0`,
  ball radius `L (b − a)`) on all of `[a, b]`: no continuation argument is needed.
-/

namespace RevealingRR.N7a

open Set

/-- **A6, generic Picard–Lindelöf on an interval.** A scalar field that is bounded by `L` and
`K`-Lipschitz in the state for every time in `[a, b]`, and continuous in time for every state, has a
solution on all of `[a, b]` through any `x₀` at the right end `b`. -/
theorem exists_sol_of_bounded_lipschitz {f : ℝ → ℝ → ℝ} {a b x₀ L K : ℝ} (hab : a ≤ b)
    (hL : 0 ≤ L) (hK : 0 ≤ K) (hbd : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ L)
    (hlip : ∀ t ∈ Icc a b, ∀ x y, |f t x - f t y| ≤ K * |x - y|)
    (hcont : ∀ x, ContinuousOn (f · x) (Icc a b)) :
    ∃ V : ℝ → ℝ, V b = x₀ ∧ ∀ t ∈ Icc a b, HasDerivWithinAt V (f t (V t)) (Icc a b) t := by
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hPL : IsPicardLindelof f (⟨b, hb⟩ : Icc a b) x₀ ⟨L * (b - a), mul_nonneg hL hba⟩ 0
      ⟨L, hL⟩ ⟨K, hK⟩ := by
    refine ⟨fun t ht => LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_, fun x _ => hcont x,
      fun t ht x _ => ?_, ?_⟩
    · rw [Real.dist_eq, Real.dist_eq]; exact hlip t ht x y
    · rw [Real.norm_eq_abs]; exact hbd t ht x
    · simp only [NNReal.coe_zero, sub_zero, sub_self]
      rw [max_eq_right hba]; exact le_rfl
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- A1: a function continuous on `[a, b]` has a nonnegative bound there. -/
private theorem exists_abs_bound_Icc {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) :
    ∃ C, 0 ≤ C ∧ ∀ q ∈ Icc a b, |g q| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  exact ⟨max C 0, le_max_right _ _, fun q hq =>
    ((Real.norm_eq_abs (g q)) ▸ hC q hq).trans (le_max_left _ _)⟩

private theorem abs_mul_le_of_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- A4: the clamp maps into the band. -/
private theorem bandClamp_mem {lo hi : ℝ → ℝ} {q : ℝ} (h : lo q ≤ hi q) (x : ℝ) :
    bandClamp lo hi q x ∈ Icc (lo q) (hi q) :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

/-- A4: the clamp is `1`-Lipschitz. -/
private theorem abs_bandClamp_sub_le (lo hi : ℝ → ℝ) (q x y : ℝ) :
    |bandClamp lo hi q x - bandClamp lo hi q y| ≤ |x - y| := by
  unfold bandClamp
  rw [max_comm (lo q), max_comm (lo q)]
  exact (abs_max_sub_max_le_abs _ _ _).trans (abs_inf_sub_inf_le_abs _ _ _)

/-- **Piece A** (`BandODEStatement`; used for N7(a) and paper Proposition 8
`nprop:alleq`): the clamped quadratic-over-linear field has a solution on all of `[a, b]` through
any `x₀` at `b`. -/
theorem bandODE : BandODEStatement := by
  intro a b σ x₀ n0 n1 n2 c s0 s1 lo hi hab hσ hn0 hn1 hn2 hc hs0 hs1 hlo hhi hlohi hden
  -- A1: bounds by compactness
  obtain ⟨N0, hN0, bN0⟩ := exists_abs_bound_Icc hn0
  obtain ⟨N1, hN1, bN1⟩ := exists_abs_bound_Icc hn1
  obtain ⟨N2, hN2, bN2⟩ := exists_abs_bound_Icc hn2
  obtain ⟨Cc, hCc, bCc⟩ := exists_abs_bound_Icc hc
  obtain ⟨S0, hS0, bS0⟩ := exists_abs_bound_Icc hs0
  obtain ⟨S1, hS1, bS1⟩ := exists_abs_bound_Icc hs1
  obtain ⟨Wl, hWl, bWl⟩ := exists_abs_bound_Icc hlo
  obtain ⟨Wh, hWh, bWh⟩ := exists_abs_bound_Icc hhi
  set W := Wl + Wh with hW
  have hW0 : 0 ≤ W := add_nonneg hWl hWh
  have bW : ∀ q ∈ Icc a b, ∀ w ∈ Icc (lo q) (hi q), |w| ≤ W := by
    intro q hq w hw
    have h1 := (abs_le.mp (bWl q hq)).1
    have h2 := (abs_le.mp (bWh q hq)).2
    exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  -- the field on the band
  set g : ℝ → ℝ → ℝ := qlField n0 n1 n2 c s0 s1 with hg
  -- A2: the bound `L`
  set L := (N0 + N1 * W + N2 * W ^ 2) / σ with hLdef
  have hL : 0 ≤ L := by positivity
  have bg : ∀ q ∈ Icc a b, ∀ w ∈ Icc (lo q) (hi q), |g q w| ≤ L := by
    intro q hq w hw
    have hD := hden q hq w hw
    have hDpos : 0 < c q * (s0 q + s1 q * w) := hσ.trans_le hD
    have hnum : |n0 q + n1 q * w + n2 q * w ^ 2| ≤ N0 + N1 * W + N2 * W ^ 2 := by
      refine (abs_add_three _ _ _).trans (add_le_add (add_le_add (bN0 q hq) ?_) ?_)
      · exact abs_mul_le_of_le (bN1 q hq) (bW q hq w hw)
      · refine abs_mul_le_of_le (bN2 q hq) ?_
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bW q hq w hw) 2
    simp only [hg, qlField, neg_div, abs_neg, abs_div, abs_of_pos hDpos]
    exact div_le_div₀ (by positivity) hnum hσ hD
  -- A3: the Lipschitz constant `K`
  set R := N1 * S0 + N0 * S1 + N2 * S0 * (2 * W) + N2 * S1 * (W * W) with hRdef
  set K := Cc * R / σ ^ 2 with hKdef
  have hK : 0 ≤ K := by positivity
  have lg : ∀ q ∈ Icc a b, ∀ w ∈ Icc (lo q) (hi q), ∀ w' ∈ Icc (lo q) (hi q),
      |g q w - g q w'| ≤ K * |w - w'| := by
    intro q hq w hw w' hw'
    have hD := hden q hq w hw
    have hD' := hden q hq w' hw'
    have hDpos : 0 < c q * (s0 q + s1 q * w) := hσ.trans_le hD
    have hDpos' : 0 < c q * (s0 q + s1 q * w') := hσ.trans_le hD'
    set E := n1 q * s0 q - n0 q * s1 q + n2 q * s0 q * (w + w') + n2 q * s1 q * (w * w') with hE
    have hid : g q w - g q w' = c q * (w' - w) * E /
        ((c q * (s0 q + s1 q * w)) * (c q * (s0 q + s1 q * w'))) := by
      simp only [hg, qlField]
      rw [div_sub_div _ _ hDpos.ne' hDpos'.ne']
      congr 1
      simp only [hE]; ring
    have hEb : |E| ≤ R := by
      have hww : |w + w'| ≤ 2 * W := by
        rw [two_mul]; exact (abs_add_le _ _).trans (add_le_add (bW q hq w hw) (bW q hq w' hw'))
      have hww' : |w * w'| ≤ W * W := abs_mul_le_of_le (bW q hq w hw) (bW q hq w' hw')
      have t1 := abs_mul_le_of_le (bN1 q hq) (bS0 q hq)
      have t2 := abs_mul_le_of_le (bN0 q hq) (bS1 q hq)
      have t3 := abs_mul_le_of_le (abs_mul_le_of_le (bN2 q hq) (bS0 q hq)) hww
      have t4 := abs_mul_le_of_le (abs_mul_le_of_le (bN2 q hq) (bS1 q hq)) hww'
      calc |E| ≤ |n1 q * s0 q - n0 q * s1 q + n2 q * s0 q * (w + w')|
              + |n2 q * s1 q * (w * w')| := abs_add_le _ _
        _ ≤ |n1 q * s0 q - n0 q * s1 q| + |n2 q * s0 q * (w + w')|
              + |n2 q * s1 q * (w * w')| := by gcongr; exact abs_add_le _ _
        _ ≤ |n1 q * s0 q| + |n0 q * s1 q| + |n2 q * s0 q * (w + w')|
              + |n2 q * s1 q * (w * w')| := by gcongr; exact abs_sub _ _
        _ ≤ R := by rw [hRdef]; linarith
    have hnum : |c q * (w' - w) * E| ≤ Cc * R * |w - w'| := by
      rw [abs_mul, abs_mul, abs_sub_comm w' w]
      calc |c q| * |w - w'| * |E| ≤ Cc * |w - w'| * R := by
            gcongr
            · exact bCc q hq
        _ = Cc * R * |w - w'| := by ring
    have hDD : σ ^ 2 ≤ (c q * (s0 q + s1 q * w)) * (c q * (s0 q + s1 q * w')) := by
      rw [sq]; exact mul_le_mul hD hD' hσ.le hDpos.le
    rw [hid, abs_div, abs_of_pos (mul_pos hDpos hDpos'), hKdef]
    calc |c q * (w' - w) * E| / ((c q * (s0 q + s1 q * w)) * (c q * (s0 q + s1 q * w')))
        ≤ Cc * R * |w - w'| / σ ^ 2 := div_le_div₀ (by positivity) hnum (by positivity) hDD
      _ = Cc * R / σ ^ 2 * |w - w'| := by ring
  -- A4: the clamped field
  set f : ℝ → ℝ → ℝ := fun q x => g q (bandClamp lo hi q x) with hf
  have bf : ∀ t ∈ Icc a b, ∀ x, |f t x| ≤ L := fun t ht x =>
    bg t ht _ (bandClamp_mem (hlohi t ht) x)
  have lf : ∀ t ∈ Icc a b, ∀ x y, |f t x - f t y| ≤ K * |x - y| := fun t ht x y =>
    (lg t ht _ (bandClamp_mem (hlohi t ht) x) _ (bandClamp_mem (hlohi t ht) y)).trans
      (mul_le_mul_of_nonneg_left (abs_bandClamp_sub_le lo hi t x y) hK)
  -- A5: continuity in time
  have cf : ∀ x, ContinuousOn (f · x) (Icc a b) := by
    intro x
    have hcl : ContinuousOn (fun q => bandClamp lo hi q x) (Icc a b) :=
      hlo.sup (continuousOn_const.inf hhi)
    have hnum : ContinuousOn (fun q => -(n0 q + n1 q * bandClamp lo hi q x +
        n2 q * bandClamp lo hi q x ^ 2)) (Icc a b) :=
      ((hn0.add (hn1.mul hcl)).add (hn2.mul (hcl.pow 2))).neg
    have hdenc : ContinuousOn (fun q => c q * (s0 q + s1 q * bandClamp lo hi q x)) (Icc a b) :=
      hc.mul (hs0.add (hs1.mul hcl))
    exact hnum.div hdenc fun q hq =>
      (hσ.trans_le (hden q hq _ (bandClamp_mem (hlohi q hq) x))).ne'
  -- A6: Picard–Lindelöf
  exact exists_sol_of_bounded_lipschitz hab.le hL hK bf lf cf

end RevealingRR.N7a
