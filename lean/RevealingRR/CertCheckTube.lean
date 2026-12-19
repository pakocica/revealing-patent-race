import RevealingRR.CertCheckPolyD
import RevealingRR.TubeMain

/-!
# CertCheckTube: tube validity from kernel-checked data

Generic lemmas that turn kernel-checked data into the fields of `Tube.TubeBoxIneqs` (residual (H1)
and repulsion (H2′)) and into the closed forms `CritQA` / `CritQS` of the critical point (H3′). The
checks themselves are `decide +kernel` on `CertCheck.checkG` (ball goals) and `Poly.resCheck`
(exact polynomials); the tube files (`CertCheckTubeT5*.lean`, …) supply the data and the `rfl`
reifications.

* §1 **residual**: `residual_of_resCheck` (the residual sum is bounded by `Poly.sqSum` of
  expressions whose exact polynomials pass `resCheck`); on chart tubes (`θ₀ = chartθ₀ θ₀_z k`)
  `residual_of_resCheckD` (Laurent polynomials in `s`, `CertCheckPolyD.lean`).
* §2 **repulsion**: the positivity tests as conjunctions of strict atoms (`gersh2_of`,
  `gersh3_of`, `gersh4_of`, `gersh6_of`); `mem_eta` / `envMem_eta3` for the cube variables
  `δᵢ = θ ηᵢ`.
* §3 **`CritQA` in the variables `(q, g)`**: the root `a ∈ (0, 1)` of `a² − 2(1 + M)a + 2M = 0` is
  `a = 1 − N/(Dn + g)` with `g = N/(1 − a) − Dn`, `g² = Dn² + N²`, `g ∈ [0, 3]` (`critA_g`), and
  `ρ = K(q) − a` has the regular forms `q (1 + ρ) = P1(q, g)`, `ρ = (1 − q²) ρ_over(q, g)`.
  `critQA_of_qg` reduces `CritQA` to a statement on the box `[0, 1] × [0, 3]` (a ball `Goal`: two
  atoms `g² ≷ Dn² + N²`, the vacuity atoms of `J`, the conclusion); `vacIoc` are the vacuity atoms
  of `J = Ioc 0 ρ_b`.
* §4 **`CritQS`** in the variable `q` (`critQS_of_q`, `vacIocS`).
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.TubeCert

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly

/-! ## 1. Residual (H1) -/

/-- **(H1) from an exact polynomial check.** On a box with coordinates `uOf, vOf ∈ [−1, 1]` (the
variable polynomials `envP` evaluate to the environment `envOf ρ p`), if the residual sum is at
most `Poly.sqSum es (envOf ρ p)` (for a plain box: equality, by `rfl`) and `resCheck` accepts,
the residual field holds. -/
theorem residual_of_resCheck {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax θ₀ : ℝ → ℝ} (es : List Ex) (envP : List P2) (θsq : ℚ)
    (hchk : resCheck es envP θsq = true) (uOf vOf : ℝ → ℝ → ℝ) (envOf : ℝ → ℝ → List ℝ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun P => ev2 P (uOf ρ p) (vOf ρ p)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : ∀ ρ ∈ J, (θsq : ℝ) ≤ θ₀ ρ ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ θ₀ ρ ^ 2 := by
  intro ρ hρ p hp
  have h := resCheck_sound es envP θsq hchk (hu ρ hρ p hp) (hv ρ hρ p hp)
  rw [henv ρ hρ p hp] at h
  exact (hreify ρ hρ p hp).trans (h.trans (hθ ρ hρ))

/-- **(H1) on a chart tube from the Laurent check** `resCheckD`: the box coordinates `uOf, vOf` lie
in `[−1, 1]`, `D(vOf) = s = 1/(1 + ρ)`, and the variable Laurent polynomials evaluate to the
environment; then `Σ hᵢ² ≤ (θ₀_z s^k)² = chartθ₀ θ₀_z k ρ ^ 2`. -/
theorem residual_of_resCheckD {m : ℕ} {S : TubeSystem m} {J : Set ℝ} {c : TubeCenter m}
    {pmax : ℝ → ℝ} {d0 d1 : ℚ} (hd : d1 ≠ 0) (k : ℕ) (es : List Ex) (envP : List LP)
    (θsq : ℚ) (θz : ℝ) (hchk : resCheckD d0 d1 k es envP θsq = true) (uOf vOf : ℝ → ℝ → ℝ)
    (envOf : ℝ → ℝ → List ℝ) (hJ : ∀ ρ ∈ J, 0 ≤ ρ)
    (hu : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |uOf ρ p| ≤ 1)
    (hv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), |vOf ρ p| ≤ 1)
    (hD : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), Dval d0 d1 (vOf ρ p) = sChart ρ)
    (henv : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      envP.map (fun x => evLP d0 d1 x (uOf ρ p) (vOf ρ p)) = envOf ρ p)
    (hreify : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ sqSum es (envOf ρ p))
    (hθ : (θsq : ℝ) ≤ θz ^ 2) :
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
      ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ chartθ₀ θz k ρ ^ 2 := by
  intro ρ hρ p hp
  have hs : 0 < sChart ρ := by unfold sChart; have := hJ ρ hρ; positivity
  have hD' : Dval d0 d1 (vOf ρ p) ≠ 0 := by rw [hD ρ hρ p hp]; exact hs.ne'
  have h := resCheckD_sound hd k es envP θsq hchk (hu ρ hρ p hp) (hv ρ hρ p hp) hD'
  rw [henv ρ hρ p hp, hD ρ hρ p hp] at h
  refine (hreify ρ hρ p hp).trans (h.trans ?_)
  unfold chartθ₀
  rw [mul_pow, ← pow_mul, mul_comm k 2]
  exact mul_le_mul_of_nonneg_right hθ (by positivity)

/-- `Σ` over `Fin 3` as `Poly.sqSum` of three expressions (the reification of a plain residual). -/
theorem sum_three_eq_sqSum (f : Fin 3 → ℝ) (e0 e1 e2 : Ex) (env : List ℝ)
    (h0 : f 0 = e0.eval env) (h1 : f 1 = e1.eval env) (h2 : f 2 = e2.eval env) :
    ∑ i, f i ^ 2 = sqSum [e0, e1, e2] env := by
  rw [Fin.sum_univ_three, h0, h1, h2]
  change _ = e0.eval env ^ 2 + (e1.eval env ^ 2 + (e2.eval env ^ 2 + 0))
  ring

/-- `Σ` over `Fin 2` as `Poly.sqSum`. -/
theorem sum_two_eq_sqSum (f : Fin 2 → ℝ) (e0 e1 : Ex) (env : List ℝ)
    (h0 : f 0 = e0.eval env) (h1 : f 1 = e1.eval env) :
    ∑ i, f i ^ 2 = sqSum [e0, e1] env := by
  rw [Fin.sum_univ_two, h0, h1]
  change _ = e0.eval env ^ 2 + (e1.eval env ^ 2 + 0)
  ring

/-- The plain box coordinate `u = 2p/p_max − 1 ∈ [−1, 1]` for `p ∈ [0, p_max]`, in the form
`p * (2/p_max) + -1` of `TubeCenter.ofPoly2` (`w = 2/p_max`, `u₀ = −1`). -/
theorem abs_u_le {p a pm : ℝ} (ha : 0 < a) (hpm : pm * a = 2) (hp : p ∈ Icc 0 pm) :
    |p * a + -1| ≤ 1 := by
  rw [abs_le]
  have h1 : 0 ≤ p * a := mul_nonneg hp.1 ha.le
  have h2 : p * a ≤ 2 := by
    have := mul_le_mul_of_nonneg_right hp.2 ha.le
    linarith
  constructor <;> linarith

/-! ## 2. Repulsion (H2′): positivity tests from strict atoms -/

theorem gersh2_of {M : Fin 2 → Fin 2 → ℝ} {μ : ℝ} (h0 : 0 < M 0 0 - μ - |M 0 1|)
    (h1 : 0 < M 1 1 - μ - |M 1 0|) : GershTest M μ := by
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_two] <;> linarith

theorem gersh3_of {M : Fin 3 → Fin 3 → ℝ} {μ : ℝ} (h0 : 0 < M 0 0 - μ - |M 0 1| - |M 0 2|)
    (h1 : 0 < M 1 1 - μ - |M 1 0| - |M 1 2|) (h2 : 0 < M 2 2 - μ - |M 2 0| - |M 2 1|) :
    GershTest M μ := by
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_three] <;> linarith

theorem gersh4_of {M : Fin 4 → Fin 4 → ℝ} {μ : ℝ}
    (h0 : 0 < M 0 0 - μ - |M 0 1| - |M 0 2| - |M 0 3|)
    (h1 : 0 < M 1 1 - μ - |M 1 0| - |M 1 2| - |M 1 3|)
    (h2 : 0 < M 2 2 - μ - |M 2 0| - |M 2 1| - |M 2 3|)
    (h3 : 0 < M 3 3 - μ - |M 3 0| - |M 3 1| - |M 3 2|) : GershTest M μ := by
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_four] <;> linarith

theorem gersh6_of {M : Fin 6 → Fin 6 → ℝ} {μ : ℝ}
    (h0 : 0 < M 0 0 - μ - |M 0 1| - |M 0 2| - |M 0 3| - |M 0 4| - |M 0 5|)
    (h1 : 0 < M 1 1 - μ - |M 1 0| - |M 1 2| - |M 1 3| - |M 1 4| - |M 1 5|)
    (h2 : 0 < M 2 2 - μ - |M 2 0| - |M 2 1| - |M 2 3| - |M 2 4| - |M 2 5|)
    (h3 : 0 < M 3 3 - μ - |M 3 0| - |M 3 1| - |M 3 2| - |M 3 4| - |M 3 5|)
    (h4 : 0 < M 4 4 - μ - |M 4 0| - |M 4 1| - |M 4 2| - |M 4 3| - |M 4 5|)
    (h5 : 0 < M 5 5 - μ - |M 5 0| - |M 5 1| - |M 5 2| - |M 5 3| - |M 5 4|) :
    GershTest M μ := by
  intro i
  fin_cases i <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_succ] <;> linarith

/-- The strict atoms of `GershTest M μ ∨ Sylv3 M μ` (`symA.pdTest`): what the ball `Goal` checks. -/
def Pd3Atoms (M : Fin 3 → Fin 3 → ℝ) (μ : ℝ) : Prop :=
  (0 < M 0 0 - μ - |M 0 1| - |M 0 2| ∧ 0 < M 1 1 - μ - |M 1 0| - |M 1 2| ∧
    0 < M 2 2 - μ - |M 2 0| - |M 2 1|) ∨ Sylv3 M μ

theorem pd3_of_atoms {M : Fin 3 → Fin 3 → ℝ} {μ : ℝ} (h : Pd3Atoms M μ) :
    GershTest M μ ∨ Sylv3 M μ := by
  rcases h with ⟨h0, h1, h2⟩ | h
  · exact Or.inl (gersh3_of h0 h1 h2)
  · exact Or.inr h

/-- The strict atoms of `GershTest M μ ∨ Sylv2 M μ` (`symS.pdTest`). -/
def Pd2Atoms (M : Fin 2 → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  (0 < M 0 0 - μ - |M 0 1| ∧ 0 < M 1 1 - μ - |M 1 0|) ∨ Sylv2 M μ

theorem pd2_of_atoms {M : Fin 2 → Fin 2 → ℝ} {μ : ℝ} (h : Pd2Atoms M μ) :
    GershTest M μ ∨ Sylv2 M μ := by
  rcases h with ⟨h0, h1⟩ | h
  · exact Or.inl (gersh2_of h0 h1)
  · exact Or.inr h

/-- The ball `[−1, 1]` (scale `2^64`) used for the cube variables `η`. -/
def etaBall : Ball := ⟨0, 0, 18446744073709551616, 0⟩

/-- A cube variable `δ` with `|δ| ≤ θ` gives `η = δ/θ ∈ [−1, 1]`. -/
theorem mem_eta {θ δ : ℝ} (hθ : 0 < θ) (hδ : |δ| ≤ θ) : Ball.Mem 64 (δ / θ) etaBall := by
  rw [abs_le] at hδ
  refine mem_of_bounds (lo := -1) (hi := 1) (by norm_num [etaBall]) (by norm_num [etaBall]) ?_ ?_
  · rw [le_div_iff₀ hθ]; linarith
  · rw [div_le_iff₀ hθ]; linarith

/-- The three cube variables. -/
theorem envMem_eta3 {θ : ℝ} (hθ : 0 < θ) {δ : Fin 3 → ℝ} (hδ : ∀ i, |δ i| ≤ θ)
    (env : List ℝ) (box : List Ball) (h : EnvMem 64 env box) :
    EnvMem 64 (env ++ [δ 0 / θ, δ 1 / θ, δ 2 / θ]) (box ++ [etaBall, etaBall, etaBall]) :=
  List.rel_append h (List.Forall₂.cons (mem_eta hθ (hδ 0)) (List.Forall₂.cons (mem_eta hθ (hδ 1))
    (List.Forall₂.cons (mem_eta hθ (hδ 2)) List.Forall₂.nil)))

/-- `θ ηᵢ = δᵢ`. -/
theorem eta3_eq {θ : ℝ} (hθ : θ ≠ 0) (δ : Fin 3 → ℝ) :
    (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
  funext i; fin_cases i <;> simp [mul_div_cancel₀ _ hθ]

/-- `sqDist` in three coordinates. -/
theorem sqDist_three (x y : Fin 3 → ℝ) :
    sqDist x y = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  unfold sqDist; rw [Fin.sum_univ_three]

/-- `sqDist` in two coordinates. -/
theorem sqDist_two (x y : Fin 2 → ℝ) : sqDist x y = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  unfold sqDist; rw [Fin.sum_univ_two]

/-! ## 3. `CritQA` in the variables `(q, g)` -/

/-- `N(q) = 2q(1 + q − q²)` (closed forms: `M = Dn/N`, `K = (1 − q²)²/N`). -/
noncomputable def Nq (q : ℝ) : ℝ := 2 * q * (1 + q - q ^ 2)
/-- `Dn(q) = 1 − q⁴`. -/
noncomputable def Dnq (q : ℝ) : ℝ := 1 - q ^ 4
/-- The root `a = 1 − N/(Dn + g)` (`g = √(Dn² + N²)`). -/
noncomputable def aOf (q g : ℝ) : ℝ := 1 - Nq q / (Dnq q + g)
/-- `P1 = q (1 + ρ)` at the critical point, `ρ = K(q) − a`. -/
noncomputable def P1q (q g : ℝ) : ℝ :=
  (1 - q ^ 2) ^ 2 / (2 * (1 + q - q ^ 2)) + q * Nq q / (Dnq q + g)
/-- `ρ_over = ρ/(1 − q²)` at the critical point. -/
noncomputable def rhoOver (q g : ℝ) : ℝ :=
  (1 - q ^ 2) / Nq q - (1 + q ^ 2) * (1 + Dnq q / (g + Nq q)) / (Dnq q + g)

/-- **The critical point of the asymmetric system in the variables `(q, g)`**. -/
theorem critA_g {q a : ℝ} (hq : q ∈ Ioo 0 1) (ha : a ∈ Ioo 0 1)
    (hf : a ^ 2 - 2 * (1 + Mq q) * a + 2 * Mq q = 0) :
    0 ≤ Nq q / (1 - a) - Dnq q ∧ Nq q / (1 - a) - Dnq q ≤ 3 ∧
      (Nq q / (1 - a) - Dnq q) ^ 2 = Dnq q ^ 2 + Nq q ^ 2 ∧
      a = aOf q (Nq q / (1 - a) - Dnq q) ∧
      q * (1 + (Kq q - a)) = P1q q (Nq q / (1 - a) - Dnq q) ∧
      Kq q - a = (1 - q ^ 2) * rhoOver q (Nq q / (1 - a) - Dnq q) := by
  obtain ⟨hq0, hq1⟩ := hq
  obtain ⟨ha0, ha1⟩ := ha
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hD2 : 1 + q - q ^ 2 ≤ 5 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]
  have hN : 0 < Nq q := by unfold Nq; positivity
  have hN2 : Nq q ≤ 5 / 2 := by unfold Nq; nlinarith
  have hq2 : q ^ 2 < 1 := by nlinarith
  have hq4 : q ^ 4 < 1 := by nlinarith
  have hDn : 0 < Dnq q := by unfold Dnq; linarith
  have hDn1 : Dnq q ≤ 1 := by unfold Dnq; nlinarith [pow_two_nonneg (q ^ 2)]
  have ht : 0 < 1 - a := by linarith
  have hf' : Nq q * a ^ 2 - 2 * (Nq q + Dnq q) * a + 2 * Dnq q = 0 := by
    have hM : Mq q = Dnq q / Nq q := by
      unfold Mq Dnq Nq; ring_nf
    rw [hM] at hf
    field_simp at hf
    linear_combination hf
  set g := Nq q / (1 - a) - Dnq q with hg
  have hgD : Dnq q + g = Nq q / (1 - a) := by rw [hg]; ring
  have hgsq : g ^ 2 = Dnq q ^ 2 + Nq q ^ 2 := by
    rw [hg]; field_simp; linear_combination (-(Nq q)) * hf'
  have hg0 : 0 < g := by
    by_contra h
    rw [not_lt] at h
    have h1 : Nq q / (1 - a) > 0 := div_pos hN ht
    nlinarith
  have hgD' : 0 < Dnq q + g := by linarith
  have hgN : 0 < g + Nq q := by linarith
  have hA : a = aOf q g := by
    unfold aOf; rw [hgD]; field_simp; ring
  refine ⟨hg0.le, ?_, hgsq, hA, ?_, ?_⟩
  · nlinarith
  · unfold P1q Kq
    have : Nq q / (Dnq q + g) = 1 - a := by rw [hgD]; field_simp
    rw [mul_div_assoc, this]
    unfold Nq at *
    field_simp
    ring
  · unfold rhoOver Kq
    have hNa : Nq q / (Dnq q + g) = 1 - a := by rw [hgD]; field_simp
    have hDn' : Dnq q = (1 - q ^ 2) * (1 + q ^ 2) := by unfold Dnq; ring
    have hK : (1 - q ^ 2) ^ 2 / (2 * q * (1 + q - q ^ 2)) = (1 - q ^ 2) ^ 2 / Nq q := by
      unfold Nq; ring
    rw [hK]
    have key : -1 + Nq q / (Dnq q + g) =
        -(Dnq q * (g + Nq q + Dnq q) / ((g + Nq q) * (Dnq q + g))) := by
      field_simp
      linear_combination (-1 : ℝ) * hgsq
    rw [show (1 - q ^ 2) ^ 2 / Nq q - a = (1 - q ^ 2) ^ 2 / Nq q + (-1 + Nq q / (Dnq q + g)) by
      rw [hNa]; ring, key, hDn']
    field_simp
    ring

/-- **`CritQA` from a statement on `(q, g) ∈ [0, 1] × [0, 3]`.** `V q g` are vacuity conditions
(no critical point with `ρ ∈ J` there, `hV`); the first two disjuncts exclude `g² ≠ Dn² + N²`. -/
theorem critQA_of_qg {J : Set ℝ} {c : TubeCenter 3} {pmax R : ℝ → ℝ} (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        (q ≤ pmax (Kq q - aOf q g) ∧
          sqDist ![aOf q g, E1q q, q * E1q q] (c.Z q (Kq q - aOf q g)) ≤
            R (Kq q - aOf q g) ^ 2)) :
    CritQA J c pmax R := by
  intro q hq a ha hf hρ
  obtain ⟨hg0, hg3, hgsq, hA, hP1, hro⟩ := critA_g hq ha hf
  set g := Nq q / (1 - a) - Dnq q
  have hq2 : q ^ 2 < 1 := by nlinarith [hq.1, hq.2]
  have hDn : 0 < Dnq q := by unfold Dnq; nlinarith
  rcases h q g hq.1.le hq.2.le hg0 hg3 with h1 | h1 | h1 | h1
  · rw [hgsq] at h1; linarith
  · rw [hgsq] at h1; linarith
  · exact absurd h1 (hV q g (Kq q - a) hq.1 hq.2 (by linarith) hP1 hro hρ)
  · rw [hA]; exact h1

/-- The conclusion of `CritQA` for constant `p_max = pm`, `R = Rv`, as strict atoms (what the ball
`Goal` checks), at `a = aOf q g`, `ρ = K(q) − a`. -/
def CritAtomsA (c : TubeCenter 3) (pm Rv q g : ℝ) : Prop :=
  0 < pm - q ∧ 0 < Rv ^ 2 - ((aOf q g - c.Z q (Kq q - aOf q g) 0) ^ 2 +
    (E1q q - c.Z q (Kq q - aOf q g) 1) ^ 2 + (q * E1q q - c.Z q (Kq q - aOf q g) 2) ^ 2)

/-- `critQA_of_qg` for constant `p_max`, `R`, with the conclusion as atoms. -/
theorem critQA_of_atoms {J : Set ℝ} {c : TubeCenter 3} {pm Rv : ℝ} (V : ℝ → ℝ → Prop)
    (hV : ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ J → ¬ V q g)
    (h : ∀ q g, 0 ≤ q → q ≤ 1 → 0 ≤ g → g ≤ 3 →
      0 < g ^ 2 - (Dnq q ^ 2 + Nq q ^ 2) ∨ 0 < Dnq q ^ 2 + Nq q ^ 2 - g ^ 2 ∨ V q g ∨
        CritAtomsA c pm Rv q g) :
    CritQA J c (fun _ => pm) (fun _ => Rv) := by
  refine critQA_of_qg V hV fun q g h0 h1 h2 h3 => ?_
  rcases h q g h0 h1 h2 h3 with h | h | h | ⟨hp, hR⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr ⟨by linarith, ?_⟩))
    rw [sqDist_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith

/-- The vacuity conditions of `J = Ioc 0 ρ_b`: `ρ > ρ_b` (`P1 − (1 + ρ_b) q > 0`) or `ρ < 0`
(`ρ_over < 0`). -/
theorem vacIoc (ρb : ℝ) :
    ∀ q g ρ, 0 < q → q < 1 → 0 < Dnq q + g → q * (1 + ρ) = P1q q g →
      ρ = (1 - q ^ 2) * rhoOver q g → ρ ∈ Ioc 0 ρb →
      ¬ (0 < P1q q g - (1 + ρb) * q ∨ 0 < -rhoOver q g) := by
  intro q g ρ hq hq1 _ hP hro hρ h
  rcases h with h | h
  · have : q * (1 + ρ) ≤ q * (1 + ρb) := mul_le_mul_of_nonneg_left (by linarith [hρ.2]) hq.le
    linarith
  · have hq2 : 0 < 1 - q ^ 2 := by nlinarith
    have : ρ < 0 := by rw [hro]; nlinarith
    linarith [hρ.1]

/-! ## 4. `CritQS` in the variable `q` -/

/-- **`CritQS` from a statement on `q ∈ [0, 1]`** with vacuity conditions `V q` (no
`ρ_S(q) ∈ J`). -/
theorem critQS_of_q {J : Set ℝ} {c : TubeCenter 2} {pmax R : ℝ → ℝ} (V : ℝ → Prop)
    (hV : ∀ q, 0 < q → q < 1 → rhoSq q ∈ J → ¬ V q)
    (h : ∀ q, 0 ≤ q → q ≤ 1 → V q ∨
      (q ≤ pmax (rhoSq q) ∧ sqDist ![E1q q, q * E1q q] (c.Z q (rhoSq q)) ≤ R (rhoSq q) ^ 2)) :
    CritQS J c pmax R := by
  intro q hq hρ
  rcases h q hq.1.le hq.2.le with h1 | h1
  · exact absurd h1 (hV q hq.1 hq.2 hρ)
  · exact h1

/-- The vacuity conditions of `J = Ioc 0 ρ_b` for the symmetric critical point, in the regular
form `ρ_S(q) · 2q(1 + q − q²) = (1 − q²)(1 − 3q²)`. -/
theorem vacIocS (ρb : ℝ) :
    ∀ q, 0 < q → q < 1 → rhoSq q ∈ Ioc 0 ρb →
      ¬ (0 < (1 - q ^ 2) * (1 - 3 * q ^ 2) - ρb * (2 * q * (1 + q - q ^ 2)) ∨
        0 < -((1 - q ^ 2) * (1 - 3 * q ^ 2))) := by
  intro q hq hq1 hρ h
  have hD1 : 0 < 1 + q - q ^ 2 := by nlinarith
  have hD : 0 < 2 * q * (1 + q - q ^ 2) := by positivity
  have he : rhoSq q * (2 * q * (1 + q - q ^ 2)) = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
    unfold rhoSq; field_simp
  rcases h with h | h
  · have : rhoSq q * (2 * q * (1 + q - q ^ 2)) ≤ ρb * (2 * q * (1 + q - q ^ 2)) :=
      mul_le_mul_of_nonneg_right hρ.2 hD.le
    linarith
  · have : 0 < rhoSq q * (2 * q * (1 + q - q ^ 2)) := mul_pos hρ.1 hD
    linarith

end RevealingRR.CertCheck.TubeCert
