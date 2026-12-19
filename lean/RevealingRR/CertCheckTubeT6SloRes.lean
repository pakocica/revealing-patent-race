import RevealingRR.CertCheckTubeZ
import RevealingRR.TubeDataN7bOrbit

set_option linter.style.longLine false

/-!
# T6S_lo, field `boxT6S_lo.residual` of `N7bT.Data_orbit.Certificate`, by the kernel

(H1) `Σᵢ hᵢ² ≤ θ₀²` for the chart tube `T6S_lo` (system `symS`, `centerChart rowsT6S_lo (3/5) (50 / 93)
(5000 / 5853)`, `k = 0`, `θ₀_z = 19 / 2000000000000`) on `ρ ∈ [853 / 5000, 43 / 50]`, `p ∈ [0, (3/5) s]`. The kernel composes each
residual exactly with natural-number fractions as a Laurent polynomial in `(u, s)`, `s = 1/(1 + ρ)`
(`Ex.toPolyF`), composes with `s = 126275 / 181443 + 9575 / 60481 v` and bounds it by the absolute sum of its
Chebyshev coefficients on `[−1, 1]²` (`resChkF`, one declaration per component;
`Σᵢ bᵢ / θ₀_z² = 0.984835`).
Generated file.
-/

namespace RevealingRR.CertCheck.TubeT6S_loRes

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.CertCheck
open RevealingRR.CertCheck.Poly RevealingRR.CertCheck.PolyZ RevealingRR.CertCheck.TubeCert

/-- `symS.h ρ (Z p ρ) p (Z_p p ρ) 0` (environment `[ρ, p]`). -/
def h0 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (Data_orbit.rowsT6S_lo 0) (.var 1) (.var 0))
  (.lett (.hz (Data_orbit.rowsT6S_lo 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_lo 0) (.var 3) (.var 2)) (.div (.mul (.nat 2) (.add .one (.var 4))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_lo 1) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 3) 2)) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.sub .one (.var 3)))) (.mul (.var 1) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- `symS.h ρ (Z p ρ) p (Z_p p ρ) 1` (environment `[ρ, p]`). -/
def h1 : Ex :=
  (.lett (.add (.mul (.var 1) (.div (.mul (.nat 2) (.add .one (.var 0))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 1)))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.lett (.hz (Data_orbit.rowsT6S_lo 0) (.var 1) (.var 0))
  (.lett (.hz (Data_orbit.rowsT6S_lo 1) (.var 2) (.var 1))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_lo 0) (.var 3) (.var 2)) (.div (.mul (.nat 2) (.add .one (.var 4))) (.div (.nat 3) (.nat 5))))
  (.lett (.mul (.hzD (Data_orbit.rowsT6S_lo 1) (.var 4) (.var 3)) (.div (.mul (.nat 2) (.add .one (.var 5))) (.div (.nat 3) (.nat 5))))
  (.sub (.add (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.div .one (.nat 2)) (.pow (.var 3) 2))) (.mul (.add (.var 6) (.mul (.var 7) (.var 3))) (.var 2))) (.mul (.var 0) (.mul (.sub .one (.var 7)) (.sub (.var 2) (.mul (.var 7) (.var 3))))))))))))

/-- The variables in `(u, x)`, `x = s`: `ρ = (1 − s)/s`, `p = (3 / 10)(1 + u) s`. -/
def envF : List LF :=
  [([[Fz.one, Fz.neg Fz.one]], 1), ([[Fz.zero, Fz.ofQ (3 / 10)], [Fz.zero, Fz.ofQ (3 / 10)]], 0)]

/-- Component 0: `h0² ≤ 112705569586243/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk0 : resChkF (126275 / 181443) (9575 / 60481) 0 h0 envF 112705569586243 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- Component 1: `h1² ≤ 5437966230863/1329227995784915872903807060280344576` (one kernel declaration). -/
theorem chk1 : resChkF (126275 / 181443) (9575 / 60481) 0 h1 envF 5437966230863 1329227995784915872903807060280344576 = true := by
  decide +kernel

/-- The bounds `bᵢ`. -/
def bs : List (ℕ × ℕ) := [(112705569586243, 1329227995784915872903807060280344576), (5437966230863, 1329227995784915872903807060280344576)]

theorem chks : List.Forall₂ (fun e b => resChkF (126275 / 181443) (9575 / 60481) 0 e envF b.1 b.2 = true)
    [h0, h1] bs :=
  (.cons chk0 (.cons chk1 .nil))

theorem reify (ρ p : ℝ) :
    ∑ i, symS.h ρ ((centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo).Z p ρ) p ((centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo).Zp p ρ) i ^ 2 = sqSum [h0, h1] [ρ, p] :=
  sum_two_eq_sqSum _ h0 h1 [ρ, p] rfl rfl

theorem x_eq {ρ : ℝ} (h1 : 0 < 1 + ρ) :
    ((126275 / 181443 : ℚ) : ℝ) + ((9575 / 60481 : ℚ) : ℝ) * ((2 * sChart ρ - Data_orbit.saT6S_lo - Data_orbit.sbT6S_lo) / (Data_orbit.sbT6S_lo - Data_orbit.saT6S_lo)) = 1 / (1 + ρ) := by
  unfold Data_orbit.saT6S_lo Data_orbit.sbT6S_lo sChart
  push_cast
  field_simp
  ring

/-- **`N7bT.Data_orbit.Certificate.boxT6S_lo.residual`, proved in Lean** (no external certificate). -/
theorem residual_field :
    ∀ ρ ∈ Icc Data_orbit.ρaT6S_lo Data_orbit.ρbT6S_lo, ∀ p ∈ Icc 0 (chartPmax Data_orbit.qmaxT6S_lo ρ),
      ∑ i, symS.h ρ ((centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo).Z p ρ) p ((centerChart Data_orbit.rowsT6S_lo Data_orbit.qmaxT6S_lo Data_orbit.saT6S_lo Data_orbit.sbT6S_lo).Zp p ρ) i ^ 2 ≤ chartθ₀ Data_orbit.θ₀zT6S_lo 0 ρ ^ 2 := by
  refine residual_of_resChkF (126275 / 181443) (9575 / 60481) [h0, h1] envF bs chks
    (fun ρ p => p * (2 * (1 + ρ) / Data_orbit.qmaxT6S_lo) + -1)
    (fun ρ _ => (2 * sChart ρ - Data_orbit.saT6S_lo - Data_orbit.sbT6S_lo) / (Data_orbit.sbT6S_lo - Data_orbit.saT6S_lo))
    (fun ρ p => [ρ, p]) ?_ ?_ ?_ ?_ (fun ρ _ p _ => (reify ρ p).le) ?_
  · intro ρ hρ p hp
    have hρ1 : (853 / 5000 : ℝ) ≤ ρ := hρ.1
    have hp0 : 0 ≤ p := hp.1
    have hp1 : p ≤ (3 / 5 : ℝ) * (1 / (1 + ρ)) := hp.2
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hq : p * (1 + ρ) ≤ 3 / 5 := by
      rw [mul_one_div, le_div_iff₀ h1] at hp1; linarith
    have hq0 : 0 ≤ p * (1 + ρ) := mul_nonneg hp0 h1.le
    change |p * (2 * (1 + ρ) / (3 / 5 : ℝ)) + -1| ≤ 1
    rw [show p * (2 * (1 + ρ) / (3 / 5 : ℝ)) = 2 / (3 / 5) * (p * (1 + ρ)) by ring, abs_le]
    constructor <;> nlinarith
  · intro ρ hρ p _
    have hρ1 : (853 / 5000 : ℝ) ≤ ρ := hρ.1
    have hρ2 : ρ ≤ (43 / 50 : ℝ) := hρ.2
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    have hs1 : (50 / 93 : ℝ) ≤ 1 / (1 + ρ) := by rw [le_div_iff₀ h1]; nlinarith
    have hs2 : 1 / (1 + ρ) ≤ (5000 / 5853 : ℝ) := by rw [div_le_iff₀ h1]; nlinarith
    change |(2 * (1 / (1 + ρ)) - (50 / 93 : ℝ) - 5000 / 5853) / ((5000 / 5853 : ℝ) - 50 / 93)| ≤ 1
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith
    · rw [div_le_iff₀ (by norm_num)]; linarith
  · intro ρ hρ p _
    have hρ1 : (853 / 5000 : ℝ) ≤ ρ := hρ.1
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    rw [x_eq h1]
    positivity
  · intro ρ hρ p _
    have hρ1 : (853 / 5000 : ℝ) ≤ ρ := hρ.1
    have h1 : (0 : ℝ) < 1 + ρ := by linarith
    rw [x_eq h1]
    simp only [envF, List.map_cons, List.map_nil, evLF, evF2, evF1, evL, horner, Fz.val_zero,
      Fz.val_one, Fz.val_neg, Fz.val_ofQ, List.cons.injEq, and_true]
    unfold Data_orbit.qmaxT6S_lo
    push_cast
    constructor
    · field_simp; ring
    · field_simp; ring
  · intro ρ _
    simp only [bsum, bs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    norm_num [chartθ₀, Data_orbit.θ₀zT6S_lo]

end RevealingRR.CertCheck.TubeT6S_loRes
