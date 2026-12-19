import RevealingRR.CertCheckPolyZ
import RevealingRR.CertCheckTube

/-!
# CertCheckTubeZ: the residual field (H1) from the natural-fraction check

The glue between `PolyZ.resChkF` (one kernel declaration per component, `CertCheckPolyZ.lean`) and
the residual field of `Tube.TubeBoxIneqs`: if each component `eᵢ` passes `resChkF σ₀ σ₁ 0 eᵢ envP
bᵢ.1 bᵢ.2` and `Σᵢ bᵢ.1/bᵢ.2 ≤ θ₀(ρ)²`, the residual field holds (`residual_of_resChkF`). The box
coordinates are `u = uOf ρ p ∈ [−1, 1]`, `v = vOf ρ p ∈ [−1, 1]`, and the second polynomial
variable is `x = σ₀ + σ₁ v` (`x = s = 1/(1 + ρ)` on chart tubes, `x = ρ` on plain tubes), with
`x ≠ 0` on the box.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly
open RevealingRR.CertCheck.PolyZ

/-- `Σ` over `Fin 6` as `Poly.sqSum` (the reification of a residual of `symAE`). -/
theorem sum_six_eq_sqSum (f : Fin 6 → ℝ) (e0 e1 e2 e3 e4 e5 : Ex) (env : List ℝ)
    (h0 : f 0 = e0.eval env) (h1 : f 1 = e1.eval env) (h2 : f 2 = e2.eval env)
    (h3 : f 3 = e3.eval env) (h4 : f 4 = e4.eval env) (h5 : f 5 = e5.eval env) :
    ∑ i, f i ^ 2 = sqSum [e0, e1, e2, e3, e4, e5] env := by
  rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  change _ = e0.eval env ^ 2 + (e1.eval env ^ 2 + (e2.eval env ^ 2 + (e3.eval env ^ 2 +
    (e4.eval env ^ 2 + (e5.eval env ^ 2 + 0)))))
  ring

/-- The bound `Σᵢ bᵢ.1 / bᵢ.2`. -/
noncomputable def bsum (bs : List (ℕ × ℕ)) : ℝ := (bs.map fun b => (b.1 : ℝ) / b.2).sum

theorem bsum_cons (b : ℕ × ℕ) (bs : List (ℕ × ℕ)) :
    bsum (b :: bs) = (b.1 : ℝ) / b.2 + bsum bs := by
  simp [bsum]

/-- `Σᵢ eᵢ² ≤ (Σᵢ bᵢ) s^{2k}` from one `resChkF` per component. -/
theorem sqSum_le_of_chksF (σ0 σ1 : ℚ) (k : ℕ) (envP : List LF) {u v : ℝ} (hu : |u| ≤ 1)
    (hv : |v| ≤ 1) (hs : (σ0 : ℝ) + σ1 * v ≠ 0) :
    ∀ (es : List Ex) (bs : List (ℕ × ℕ)),
      List.Forall₂ (fun e b => resChkF σ0 σ1 k e envP b.1 b.2 = true) es bs →
      sqSum es (envP.map fun y => evLF y u ((σ0 : ℝ) + σ1 * v)) ≤
        bsum bs * ((σ0 : ℝ) + σ1 * v) ^ (2 * k)
  | [], [], _ => by simp [sqSum, bsum]
  | e :: es, b :: bs, .cons h hs' => by
      change e.eval _ ^ 2 + sqSum es _ ≤ _
      rw [bsum_cons, add_mul]
      exact add_le_add (resChkF_sound h hu hv hs)
        (sqSum_le_of_chksF σ0 σ1 k envP hu hv hs es bs hs')

/-- **(H1) from the natural-fraction check** (`k = 0`), one kernel declaration per component. -/
theorem residual_of_resChkF {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax θ₀ : ℝ → ℝ} (σ0 σ1 : ℚ) (es : List Ex) (envP : List LF) (bs : List (ℕ × ℕ))
    (hchk : List.Forall₂ (fun e b => resChkF σ0 σ1 0 e envP b.1 b.2 = true) es bs)
    (uOf vOf : ℝ → ℝ → ℝ) (envOf : ℝ → ℝ → List ℝ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (hs : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), (σ0 : ℝ) + σ1 * vOf ρ p ≠ 0)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun y => evLF y (uOf ρ p) ((σ0 : ℝ) + σ1 * vOf ρ p)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : ∀ ρ ∈ J, bsum bs ≤ θ₀ ρ ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ θ₀ ρ ^ 2 := by
  intro ρ hρ p hp
  have h := sqSum_le_of_chksF σ0 σ1 0 envP (hu ρ hρ p hp) (hv ρ hρ p hp) (hs ρ hρ p hp) es bs hchk
  rw [henv ρ hρ p hp, Nat.mul_zero, pow_zero, mul_one] at h
  exact (hreify ρ hρ p hp).trans (h.trans (hθ ρ hρ))

end RevealingRR.CertCheck.TubeCert
