import Mathlib
import RevealingRR.Revelation
import RevealingRR.Symmetric
import RevealingRR.Asymmetric
import RevealingRR.NumericalReductionsN4

/-!
# Numerical facts N4, N5, N7: analytic reductions

Lean versions of the analytic reductions of the numerical facts. Normalization `v = a = 1`, so
`r = ρ`.

* **N4** at `p*_{BA}` (`NumericalReductionsN4.lean`): reduced to `Q_A(λ̂) > 0` and **proved** for
  every `ρ > 0` (`N4_at_crit`).
* **N5** (proof of Lemma F.3 `nlem:mixing` (i), Supplementary Appendix SF): `N5_crit_iff`
  (Lemma N5.1: critical points of the planar mixing system do not involve `V̄`; they are the zeros
  of the scalar function `Φ`, `PhiN5`), `N5_at_zero`, `N5_sign_at_zero` (Lemma N5.2:
  `sign Φ(0) = sign Δ_I`).
* **N7** (proof of Proposition 8 `nprop:alleq`): `N7_J1`, `N7_J1_pos_iff` (hazard at the junction
  `p̄_M`), `N7_J2` (feasibility at the junction), `N7_P0`, `Q_nonpos_iff`, `N7_P0_boundary`,
  `N7_P0_boundary_e0I` (the boundary `p = 0`).

## What is taken as given
Values of the ODE solutions at a point (`E^{1,A}_A(p)`, slopes, `V̄`) are real parameters. The facts
used about them (N4 at a point, `σ^{1,A}(0) > 0`, `E^{1,A}_A < E^{1,B}_A` (Proposition 6 `prop:e1Ae1B`), the chain rule
`(E^1_S)' F^p_S = F¹_S` along the symmetric manifold) are explicit hypotheses.
-/

namespace RevealingRR.NumericalReductions

open RevealingRR.Revelation RevealingRR.Asymmetric

noncomputable section

/-! ## N5: critical points of the planar mixing system (Lemma F.3 `nlem:mixing` (i))

Normalization `v = a = 1`. Along the asymmetric manifold write `A = E^{1,A}_A(p)`,
`B = E^{1,B}_A(p)`, `C = E^{0,B}_A(p)`, so `V^{1,A}_A = 1 − A`, `V^{1,B}_A = 1 − B`,
`V^{0,B}_A = 1 − B − C`. In the mixing phase `v¹ = V^{1,A}_A(p)` (`eq:mix:indifference`), so
`e¹ = A`, `e⁰ = 1 − A − v⁰`, and the hazard is `G = thetaMix` (`eq:revODEthetamix`), with
`V̄ = V^{1,A}_A + (1 − p)(V^{1,A}_A)'` an arbitrary number here. The planar system in
`(v⁰, p)` is `−v̇⁰ = (e⁰)²/2 + G V^{0,B}_A − (r + G + p A) v⁰` (`eq:revODE0`) and
`ṗ = (1 − p)(e⁰ − p A − G)` (`eq:revODEp`). -/

/-- `e⁰` at a critical point of the mixing system: `e⁰ = p + σ^{1,A}/(B − A)`, with
`σ^{1,A} = A²/2 − (r + p B)(1 − A)` (`F1A`). -/
def e0crit (r A B p : ℝ) : ℝ := p + F1A r A B 0 p / (B - A)

/-- The hazard at a critical point: `G = e⁰ − p A = p (1 − A) + σ^{1,A}/(B − A)`. -/
def Gcrit (r A B p : ℝ) : ℝ := p * (1 - A) + F1A r A B 0 p / (B - A)

/-- The scalar critical-point function of the research note (N5.1):
`Φ(p) = (e⁰)²/2 + G (1 − B − C) − (r + G + p A)(1 − A − e⁰)` at `e⁰ = e0crit`, `G = Gcrit`. -/
def PhiN5 (r A B C p : ℝ) : ℝ :=
  e0crit r A B p ^ 2 / 2 + Gcrit r A B p * (1 - B - C)
    - (r + Gcrit r A B p + p * A) * (1 - A - e0crit r A B p)

/-- The `V̄`-free form of `eq:revODEthetamix` on `ṗ = 0`: `thetaMix = e⁰ − p A ⇔ e⁰ = e0crit`. -/
theorem thetaMix_eq_iff {r A B p e0 VBar : ℝ} (hAB : A ≠ B) (hden : VBar ≠ 1 - B) :
    thetaMix 1 r p e0 A (1 - A) VBar (1 - B) = e0 - p * A ↔ e0 = e0crit r A B p := by
  have h1 : VBar - (1 - B) ≠ 0 := sub_ne_zero.2 hden
  have h2 : B - A ≠ 0 := sub_ne_zero.2 (Ne.symm hAB)
  have key : 1 / 2 * A ^ 2 - (r + e0) * (1 - A) + (e0 - p * A) * VBar
      - (e0 - p * A) * (VBar - (1 - B)) = (B - A) * (e0crit r A B p - e0) := by
    unfold e0crit F1A; field_simp; ring
  unfold thetaMix
  rw [div_eq_iff h1, ← sub_eq_zero, key, mul_eq_zero, or_iff_right h2, sub_eq_zero, eq_comm]

/-- **Lemma N5.1: critical points of the mixing system are
`V̄`-free.** For `p < 1`, `A ≠ B` and `V̄ ≠ V^{1,B}_A`, a state `(v⁰, p)` is a critical point of
the planar system (`ṗ = 0` and `v̇⁰ = 0`) iff `e⁰ = p + σ^{1,A}/(B − A)` and `Φ(p) = 0`. The
derivative `(V^{1,A}_A)'` (through `V̄`) does not enter. Reduces N5 (proof of
Lemma F.3 `nlem:mixing` (i): a rest point with positive limit hazard is a zero of `Φ`) to the
scalar equation `Φ = 0` along the manifold. -/
theorem N5_crit_iff {r A B C p VBar v0 : ℝ} (hp : p < 1) (hAB : A ≠ B) (hden : VBar ≠ 1 - B) :
    ((1 - p) * ((1 - A - v0) - p * A - thetaMix 1 r p (1 - A - v0) A (1 - A) VBar (1 - B)) = 0 ∧
      (1 - A - v0) ^ 2 / 2 + thetaMix 1 r p (1 - A - v0) A (1 - A) VBar (1 - B) * (1 - B - C)
        - (r + thetaMix 1 r p (1 - A - v0) A (1 - A) VBar (1 - B) + p * A) * v0 = 0) ↔
      (1 - A - v0 = e0crit r A B p ∧ PhiN5 r A B C p = 0) := by
  have h1p : (1 - p) ≠ 0 := by linarith
  constructor
  · rintro ⟨hpd, hv⟩
    have hθ : thetaMix 1 r p (1 - A - v0) A (1 - A) VBar (1 - B) = (1 - A - v0) - p * A := by
      have := (mul_eq_zero.1 hpd).resolve_left h1p; linarith
    have he := (thetaMix_eq_iff hAB hden).1 hθ
    refine ⟨he, ?_⟩
    have hGc : Gcrit r A B p = 1 - A - v0 - p * A := by rw [he]; unfold e0crit Gcrit; ring
    rw [hθ] at hv
    unfold PhiN5; rw [hGc, ← he]
    linear_combination hv
  · rintro ⟨he, hΦ⟩
    have hθ := (thetaMix_eq_iff (e0 := 1 - A - v0) (VBar := VBar) (r := r) hAB hden).2 he
    have hGc : Gcrit r A B p = 1 - A - v0 - p * A := by rw [he]; unfold e0crit Gcrit; ring
    refine ⟨by rw [hθ]; ring, ?_⟩
    unfold PhiN5 at hΦ; rw [hGc, ← he] at hΦ
    rw [hθ]
    linear_combination hΦ

/-- **Lemma N5.2, identities at `p = 0`.** `e⁰(0) = σ^{1,A}(0)/(B − A) = e⁰_Q` (the root of
`Q(e) = σ^{1,A}(0) − e (B − A)`), `G(0) = e⁰(0)`, and `Φ(0) = P₁₃(e⁰_Q)` where `P₁₃` is the
quadratic of `eq:e0bullet` (`qIR`, with `a = 1`, `V^{1,A}_A(0) = 1 − A`,
`V^{0,B}_A(0) = 1 − B − C`). -/
theorem N5_at_zero (r A B C : ℝ) :
    e0crit r A B 0 = F1A r A B 0 0 / (B - A) ∧ Gcrit r A B 0 = e0crit r A B 0 ∧
      PhiN5 r A B C 0 = qIR 1 r (1 - A) (1 - B - C) (e0crit r A B 0) := by
  refine ⟨by unfold e0crit; ring, by unfold Gcrit e0crit; ring, ?_⟩
  have hG : Gcrit r A B 0 = e0crit r A B 0 := by unfold Gcrit e0crit; ring
  unfold PhiN5 qIR; rw [hG]; ring

/-- `Δ_I = Q(e⁰_I)`: the right side of `eq:revinstant` (`revInstant`, `a = v = 1`) is
`σ^{1,A}(0) − e (B − A)`. -/
theorem revInstant_eq (r A B e : ℝ) :
    revInstant 1 1 r (1 - A) (1 - B) e = F1A r A B 0 0 - e * (B - A) := by
  unfold revInstant F1A; ring

/-- Sign of `qIR` (`eq:e0bullet`, `a = 1`) at `e > 0` is the sign of `e − e⁰_I`:
`e⁰_I · qIR(e) = (e − e⁰_I)(3/2 · e e⁰_I + r V^{1,A}_A(0))`. -/
theorem qIR_mul_eq {r V1A V0B e e0I : ℝ} (hq : qIR 1 r V1A V0B e0I = 0) :
    e0I * qIR 1 r V1A V0B e = (e - e0I) * (3 / 2 * e * e0I + r * V1A) := by
  unfold qIR at hq ⊢; linear_combination e * hq

/-- **Lemma N5.2 (at `p = 0`, N5 is N3).** With `σ^{1,A}(0) > 0` (`ė^{1,A} > 0` at `p = 0` on the
lower branch), `A < B` (Proposition 6 `prop:e1Ae1B`), `A < 1`, `r > 0`, and `e⁰_I > 0` the root of
`eq:e0bullet`: `Φ(0)` has exactly the sign of `Δ_I` (the right side of `eq:revinstant` at `e⁰_I`;
`prop:IR`). So "a critical point of the mixing dynamics at `p = 0`" and "`ρ = ρ_I`" coincide. -/
theorem N5_sign_at_zero {r A B C e0I : ℝ} (hr : 0 < r) (hA1 : A < 1) (hAB : A < B)
    (hσ : 0 < F1A r A B 0 0) (he0I : 0 < e0I) (hq : qIR 1 r (1 - A) (1 - B - C) e0I = 0) :
    (0 < PhiN5 r A B C 0 ↔ 0 < revInstant 1 1 r (1 - A) (1 - B) e0I) ∧
    (PhiN5 r A B C 0 = 0 ↔ revInstant 1 1 r (1 - A) (1 - B) e0I = 0) ∧
    (PhiN5 r A B C 0 < 0 ↔ revInstant 1 1 r (1 - A) (1 - B) e0I < 0) := by
  obtain ⟨he, -, hΦ⟩ := N5_at_zero r A B C
  set eQ := e0crit r A B 0
  have hBA : 0 < B - A := by linarith
  have heQ : 0 < eQ := by rw [he]; positivity
  have hm := qIR_mul_eq (e := eQ) hq
  rw [← hΦ] at hm
  have hpos : 0 < 3 / 2 * eQ * e0I + r * (1 - A) := by
    have : 0 < 1 - A := by linarith
    positivity
  have hΔ : revInstant 1 1 r (1 - A) (1 - B) e0I = (B - A) * (eQ - e0I) := by
    rw [revInstant_eq, he]; field_simp
  rw [hΔ]
  have key : e0I * PhiN5 r A B C 0 = (eQ - e0I) * (3 / 2 * eQ * e0I + r * (1 - A)) := hm
  -- the three sign cases of `eQ − e0I`
  rcases lt_trichotomy eQ e0I with hlt | heq | hgt
  · have h1 : eQ - e0I < 0 := by linarith
    have hP : PhiN5 r A B C 0 < 0 := by
      have : e0I * PhiN5 r A B C 0 < 0 := by rw [key]; exact mul_neg_of_neg_of_pos h1 hpos
      exact neg_of_mul_neg_right this he0I.le
    have hD : (B - A) * (eQ - e0I) < 0 := mul_neg_of_pos_of_neg hBA h1
    refine ⟨⟨fun H => by linarith, fun H => by linarith⟩, ⟨fun H => by linarith, fun H => by
      linarith⟩, ⟨fun _ => hD, fun _ => hP⟩⟩
  · have hP : PhiN5 r A B C 0 = 0 := by
      have : e0I * PhiN5 r A B C 0 = 0 := by rw [key, heq, sub_self, zero_mul]
      exact (mul_eq_zero.1 this).resolve_left he0I.ne'
    have hD : (B - A) * (eQ - e0I) = 0 := by rw [heq, sub_self, mul_zero]
    rw [hP, hD]
    exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩
  · have h1 : 0 < eQ - e0I := by linarith
    have hP : 0 < PhiN5 r A B C 0 := by
      have : 0 < e0I * PhiN5 r A B C 0 := by rw [key]; exact mul_pos h1 hpos
      exact pos_of_mul_pos_right this he0I.le
    have hD : 0 < (B - A) * (eQ - e0I) := mul_pos hBA h1
    refine ⟨⟨fun _ => hD, fun _ => hP⟩, ⟨fun H => by linarith, fun H => by linarith⟩,
      ⟨fun H => by linarith, fun H => by linarith⟩⟩

/-! ## N7: the junction `p̄_M` and the boundary `p = 0` (proof of `nprop:alleq`)

At the crossing `p̄ = p̄_M` (`nlem:crossingPoint`): `e = E^{1,A}_A(p̄) = E^1_S(p̄)`
(`D(p̄) = 0`), `e⁰ = E^0_S(p̄)` (terminal condition `V⁰_M(p̄) = V⁰_S(p̄)`), `b = E^{1,B}_A(p̄)`,
`dA = (E^{1,A}_A)'(p̄)`, `dS = (E^1_S)'(p̄)`. Then `V̄(p̄) = (1 − e) − (1 − p̄) dA`,
`D'(p̄) = dS − dA` (`D = V^{1,A}_A − V^1_S = E^1_S − E^{1,A}_A`), and the symmetric manifold
satisfies `dS · F^p_S = F¹_S` (chain rule along (27), (29)). -/

/-- **N7 (J1): the hazard at the junction.** `G_M(p̄) = σ^p_S(p̄) D'(p̄)/(V̄(p̄) − V^{1,B}_A(p̄))`,
where `G_M = thetaMix` (`eq:revODEthetamix`) and `σ^p_S = F^p_S`. -/
theorem N7_J1 {r pb e e0 b dA dS : ℝ}
    (hS : dS * Symmetric.Fp r e e0 pb = Symmetric.F1 r e e0 pb) :
    thetaMix 1 r pb e0 e (1 - e) ((1 - e) - (1 - pb) * dA) (1 - b)
      = Symmetric.Fp r e e0 pb * (dS - dA) / (((1 - e) - (1 - pb) * dA) - (1 - b)) := by
  unfold thetaMix
  congr 1
  unfold Symmetric.Fp Symmetric.F1 at *
  linear_combination -hS

/-- **N7 (J1), sign form.** Given N4 at `p̄` (`V̄ < V^{1,B}_A`) and `σ^p_S(p̄) > 0`:
`G_M(p̄) > 0 ⇔ D'(p̄) < 0`. The positivity of the hazard at the end of the mixing phase is the
transversality of the crossing (N2(b)). -/
theorem N7_J1_pos_iff {r pb e e0 b dA dS : ℝ}
    (hS : dS * Symmetric.Fp r e e0 pb = Symmetric.F1 r e e0 pb)
    (hN4 : (1 - e) - (1 - pb) * dA < 1 - b) (hσ : 0 < Symmetric.Fp r e e0 pb) :
    0 < thetaMix 1 r pb e0 e (1 - e) ((1 - e) - (1 - pb) * dA) (1 - b) ↔ dS - dA < 0 := by
  rw [N7_J1 hS, lt_div_iff_of_neg (by linarith), zero_mul]
  constructor
  · intro H; by_contra hc; push Not at hc; nlinarith [mul_nonneg hσ.le hc]
  · intro H; nlinarith [mul_neg_of_pos_of_neg hσ H]

/-- **N7 (J2): feasibility at the junction.** Given N4 at `p̄` (`V̄ < V^{1,B}_A`), `p̄ < 1` and
`e⁰ − p̄ e > 0`:
`G_M(p̄) ≤ E⁰_S(p̄) − p̄ E¹_S(p̄) ⇔ (1 − p̄)(E^1_S)'(p̄) ≥ E^{1,B}_A(p̄) − E^1_S(p̄)`,
the N4-type slope inequality for the symmetric effort. (The research note states this without
N4; the direction of the equivalence uses the sign of `V̄ − V^{1,B}_A`.) -/
theorem N7_J2 {r pb e e0 b dA dS : ℝ}
    (hS : dS * Symmetric.Fp r e e0 pb = Symmetric.F1 r e e0 pb)
    (hN4 : (1 - e) - (1 - pb) * dA < 1 - b) (hp : pb < 1) (hs : 0 < e0 - pb * e) :
    thetaMix 1 r pb e0 e (1 - e) ((1 - e) - (1 - pb) * dA) (1 - b) ≤ e0 - pb * e ↔
      b - e ≤ (1 - pb) * dS := by
  rw [N7_J1 hS, div_le_iff_of_neg (by linarith)]
  unfold Symmetric.Fp
  have h1 : 0 < 1 - pb := by linarith
  constructor
  · intro H
    have : (e0 - pb * e) * (b - e - (1 - pb) * dS) ≤ 0 := by nlinarith
    by_contra hc; push Not at hc
    nlinarith [mul_pos hs (show 0 < b - e - (1 - pb) * dS by linarith)]
  · intro H
    nlinarith [mul_nonneg hs.le (show 0 ≤ (1 - pb) * dS - (b - e) by linarith)]

/-- **N7 (P0): the boundary `p = 0`.** With `V¹_M(0) = V^{1,A}_A(0)` and N4 at `0`
(`V̄(0) < V^{1,B}_A(0)`): `G_M(0) ≥ E⁰_M(0) ⇔ Q(E⁰_M(0)) ≤ 0`, where
`Q(e) = A²/2 − r(1 − A) − e (B − A)` is the right side of `eq:revinstant` at `e` (`revInstant_eq`);
strict version likewise. -/
theorem N7_P0 {r A B e0 VBar : ℝ} (hN4 : VBar < 1 - B) :
    (e0 ≤ thetaMix 1 r 0 e0 A (1 - A) VBar (1 - B) ↔ F1A r A B 0 0 - e0 * (B - A) ≤ 0) ∧
    (e0 < thetaMix 1 r 0 e0 A (1 - A) VBar (1 - B) ↔ F1A r A B 0 0 - e0 * (B - A) < 0) := by
  have hd : VBar - (1 - B) < 0 := by linarith
  unfold thetaMix F1A
  rw [le_div_iff_of_neg hd, lt_div_iff_of_neg hd]
  constructor <;> constructor <;> intro H <;> nlinarith

/-- `Q(e) ≤ 0 ⇔ e ≥ e⁰_Q = σ^{1,A}(0)/(B − A)` (for `A < B`). -/
theorem Q_nonpos_iff {r A B e0 : ℝ} (hAB : A < B) :
    F1A r A B 0 0 - e0 * (B - A) ≤ 0 ↔ e0crit r A B 0 ≤ e0 := by
  have : 0 < B - A := by linarith
  unfold e0crit
  rw [zero_add, div_le_iff₀ this]
  constructor <;> intro H <;> linarith

/-- **N7 (P0), boundary case.** If the backward mixing solution reaches `p = 0` with
`G_M(0) = E⁰_M(0)` (so `ṗ = 0`) and `V⁰_M` has a finite slope there (`v̇⁰ = (V⁰_M)'(0) · ṗ`,
hence `v̇⁰ = 0`), then `E⁰_M(0)` solves `eq:e0bullet` and `Δ_I = Q(E⁰_M(0)) = 0`. So the boundary
case of N7 at `p = 0` occurs exactly when `eq:revinstant` holds with equality (`ρ = ρ_I`). -/
theorem N7_P0_boundary {r A B C e0 VBar G v0 v0d D0 : ℝ} (hden : VBar ≠ 1 - B)
    (hGdef : G = thetaMix 1 r 0 e0 A (1 - A) VBar (1 - B)) (hGe : G = e0)
    (hv0 : v0 = 1 - A - e0)
    (hode : -v0d = e0 ^ 2 / 2 + G * (1 - B - C) - (r + G + 0 * A) * v0)
    (hchain : v0d = D0 * ((1 - 0) * (e0 - 0 * A - G))) :
    qIR 1 r (1 - A) (1 - B - C) e0 = 0 ∧ revInstant 1 1 r (1 - A) (1 - B) e0 = 0 := by
  refine ⟨?_, ?_⟩
  · have h0 : v0d = 0 := by rw [hchain, hGe]; ring
    rw [h0, hGe, hv0] at hode
    unfold qIR; linear_combination -hode
  · rw [revInstant_eq]
    have h1 : VBar - (1 - B) ≠ 0 := sub_ne_zero.2 hden
    rw [hGe] at hGdef
    unfold thetaMix at hGdef
    rw [eq_div_iff h1] at hGdef
    unfold F1A; linear_combination (-1 : ℝ) * hGdef

/-- **N7 (P0), boundary case, with `e⁰_I`.** Under the hypotheses of `N7_P0_boundary` and
`E⁰_M(0) > 0`, `V^{1,A}_A(0) = 1 − A > 0`, `r > 0`: `E⁰_M(0) = e⁰_I` (the positive root of
`eq:e0bullet`, `e0I_exists_unique`) and `Δ_I = 0`. -/
theorem N7_P0_boundary_e0I {r A B C e0 VBar G v0 v0d D0 e0I : ℝ} (hr : 0 < r) (hA1 : A < 1)
    (he0 : 0 < e0) (he0I : 0 < e0I) (hqI : qIR 1 r (1 - A) (1 - B - C) e0I = 0)
    (hden : VBar ≠ 1 - B)
    (hGdef : G = thetaMix 1 r 0 e0 A (1 - A) VBar (1 - B)) (hGe : G = e0)
    (hv0 : v0 = 1 - A - e0)
    (hode : -v0d = e0 ^ 2 / 2 + G * (1 - B - C) - (r + G + 0 * A) * v0)
    (hchain : v0d = D0 * ((1 - 0) * (e0 - 0 * A - G))) :
    e0 = e0I ∧ revInstant 1 1 r (1 - A) (1 - B) e0I = 0 := by
  obtain ⟨hq, hΔ⟩ := N7_P0_boundary hden hGdef hGe hv0 hode hchain
  have := qIR_pos_root_unique one_pos hr (by linarith) he0 he0I hq hqI
  exact ⟨this, this ▸ hΔ⟩

end

end RevealingRR.NumericalReductions
