import RevealingRR.N7bC1TubeS

/-!
# N7(b), statement E1: the C¹ tube of the asymmetric branch (state and slopes, through `p*_{BA}`)

Interface: `N7bTubeInterface.lean` §7
(`stA6`, `slopeField`, `C1PriorStatement`). Same construction as the symmetric case
(`N7bC1TubeS.lean`), for Problem S1 (`prob:ODE1pe`) on both branches (Proposition 4 `prop:uniqeq1p`
below `p*_{BA}`, H0 above), used by the stage-2 pieces of Proposition 8 (`nprop:alleq`).

The extended asymmetric system is `ė = F_A(e, p)`, `Ṡ = slopeField`, `ṗ = F^p(e, p)`,
`e = (a, b, c) = (e^{1,A}, e^{1,B}, e^{0,B})`, `S = (a′, b′, c′)`. Along the path `solA ρ p̂` with
`p̂ ≠ p*_{BA}` we have `F^p ≠ 0` (`ṗ > 0` below, `ṗ < 0` above), the quotient `S = F/F^p` solves
the slope equation (`hasDerivWithinAt_slopeA3`), and it converges to the stable eigenvector ratios
of `J_A` (Lemma SE.8 `lem:nunu1p`, `AsymSM`), which are a zero of the slope field with `λ < 0`
(`crit_of_eigA`). Lemma T′ in the range form (`F234.path_in_tube_of_range`) puts the starting
point `stA6 ρ p̂` in the open tube. At `p̂ = p*_{BA}` the state is the critical point and the true
slopes `aStar`, `bStar`, `cStar` are the eigenvector ratios of `N7b.tangent_both`
(`trueSlopes_eq`), so `stA6 ρ p*_{BA}` is the extended critical point, in the tube by
`critInTube_symAE`.

Main results: `midpoint_symAE`, `pdSound_symAE`, `critZero_symAE`; **`c1Prior : C1PriorStatement`
from `TubeIneqs symAE`** (`E1Statement`, `e1`); the closed form `CritQAE` of the `crit` field
(`critQAE_crit`) and its univariate form `CritQAEnu` in the stable eigenvalue (`critQAE_of_nu`).
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234

noncomputable section

/-! ## 1. The extended asymmetric system -/

/-- `λ = D_eF^p · S + ∂_pF^p` for the asymmetric system (`F^p = (1 − p)(c − p b)`, Problem S1
`prob:ODE1pe`, equation (S16) `eq:ODE1pe-eq4`), written as in `slopeField` (interface
§7). -/
def lamA (p b c b1 c1 : ℝ) : ℝ := -(c - p * b) + (1 - p) * (c1 - (b + p * b1))

theorem slopeField_eq (ρ p a b c a1 b1 c1 : ℝ) :
    slopeField ρ p a b c a1 b1 c1 =
      ![(a + ρ + p * b) * a1 - (b + p * b1) * (1 - a) - a1 * lamA p b c b1 c1,
        -(1 - b) * a1 + (b + ρ + a) * b1 - b1 * lamA p b c b1 c1,
        c * a1 - b * b1 + (c + ρ + a) * c1 - c1 * lamA p b c b1 c1] := by
  funext i
  fin_cases i <;> simp [slopeField, lamA]
  ring

/-- `D_x h` for `h = F_ext − z F^p`, `x = (a, b, c, a′, b′, c′)` (the `ee` block as
`symA`, the `SS` block `D_eF − λ I − S ⊗ D_eF^p`, the `Se` block from second derivatives;
verified by `midpoint_symAE`). -/
def DhAE (ρ : ℝ) (e : Fin 6 → ℝ) (p : ℝ) (z : Fin 6 → ℝ) : Fin 6 → Fin 6 → ℝ :=
  let a := e 0; let b := e 1; let c := e 2; let a1 := e 3; let b1 := e 4; let c1 := e 5
  let lam := lamA p b c b1 c1
  let g := p * (1 - p); let g1 := (1 - p)
  !![a + ρ + p * b, -p * (1 - a) + z 0 * g, -(z 0 * g1), 0, 0, 0;
    -(1 - b), b + ρ + a + z 1 * g, -(z 1 * g1), 0, 0, 0;
    c, -b + z 2 * g, c + ρ + a - z 2 * g1, 0, 0, 0;
    a1 + b + p * b1, (1 - p) * a1 - (1 - a) + z 3 * g, a1 - z 3 * g1,
      (a + ρ + p * b) - lam, -p * (1 - a) + g * a1, -(a1 * g1);
    b1, a1 + 2 * (1 - p) * b1 + z 4 * g, b1 - z 4 * g1,
      -(1 - b), (b + ρ + a) - lam + g * b1, -(b1 * g1);
    c1, -b1 - c1 * (2 * p - 1) + z 5 * g, a1 + 2 * c1 - z 5 * g1,
      c, -b + g * c1, (c + ρ + a) - lam - c1 * g1]

/-- **The extended asymmetric system** as a `TubeSystem 6` (interface §7):
`Fe = (F_A, slopeField)`, `Fp = F^p_A`, `J` the symmetric part of `D_x h`, Gershgorin's test, and
`crit` = the critical point of Lemma E.1 (`lem:uniqueSS1p`) with `S` a zero of the slope field
with `λ < 0` (the stable eigenvector ratios, Lemma SE.1 `lem:uniquenu1p`). -/
def symAE : TubeSystem 6 where
  Fe ρ e p := ![Asymmetric.F1A ρ (e 0) (e 1) (e 2) p, Asymmetric.F1B ρ (e 0) (e 1) (e 2) p,
    Asymmetric.F0B ρ (e 0) (e 1) (e 2) p,
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 0,
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 1,
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 2]
  Fp ρ e p := Asymmetric.Fp ρ (e 0) (e 1) (e 2) p
  J ρ e p z := fun i j => (DhAE ρ e p z i j + DhAE ρ e p z j i) / 2
  pdTest M μ := GershTest M μ
  crit ρ e p := Asymmetric.IsCrit ρ (e 0) (e 1) (e 2) p ∧
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 0 = 0 ∧
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 1 = 0 ∧
    slopeField ρ p (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) 2 = 0 ∧
    lamA p (e 1) (e 2) (e 4) (e 5) < 0

/-- **E1**: `C1PriorStatement` from `TubeIneqs symAE`. Proved below: `e1`. -/
def E1Statement : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter 6) (pmax θ₀ μ θ' R : ℝ → ℝ), c.IsDeriv →
    TubeIneqs symAE J c pmax θ₀ μ θ' R → C1PriorStatement J c pmax θ'

/-! ## 2. The algebraic inputs of the tube lemma for `symAE` -/

/-- **Exact midpoint identity for the extended asymmetric system** (`h` is
quadratic in `x`, `DhAE` is exactly `D_x h` up to its antisymmetric part). -/
theorem midpoint_symAE : MidpointProp symAE := by
  intro ρ p e d zp
  simp only [TubeSystem.h, symAE, quadForm, DhAE, Fin.sum_univ_six, Pi.add_apply,
    Asymmetric.F1A, Asymmetric.F1B, Asymmetric.F0B, Asymmetric.Fp, slopeField, lamA,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val]
  ring

/-- `symAE.J` is symmetric. -/
theorem J_symm_AE (ρ p : ℝ) (e z : Fin 6 → ℝ) (i j : Fin 6) :
    symAE.J ρ e p z i j = symAE.J ρ e p z j i := by
  simp only [symAE, add_comm]

/-- The extended asymmetric system's test (Gershgorin, `6 × 6`) is sound. -/
theorem pdSound_symAE : PDSoundProp symAE := fun ρ p _ e zp h =>
  quadLB_of_gersh (J_symm_AE ρ p e zp) h

/-- The extended critical point is a zero of the extended field (Lemma E.1 `lem:uniqueSS1p`
and the slope-field equations in `symAE.crit`). -/
theorem critZero_symAE : CritZeroProp symAE := by
  intro ρ e p h
  obtain ⟨hc, hs0, hs1, hs2, -⟩ := h
  refine ⟨fun i => ?_, hc.fp⟩
  fin_cases i
  · exact hc.f1A
  · exact hc.f1B
  · exact hc.f0B
  · exact hs0
  · exact hs1
  · exact hs2

/-- **Boundary repulsion, extended asymmetric system**. -/
theorem boundary_symAE : BoundaryStatement symAE := boundary_of midpoint_symAE pdSound_symAE

/-- **Lemma C replaced, extended asymmetric system**: the extended critical
point is in the open tube. -/
theorem critInTube_symAE : CritInTubeStatement symAE :=
  critInTube_of midpoint_symAE pdSound_symAE critZero_symAE fun _ _ _ h => h.1.p_pos.le

/-! ## 3. The slopes along a solution: quotient rule and eigenvector limit -/

section Path

variable {ρ : ℝ} {a b c p : ℝ → ℝ} {s : Set ℝ} {t da db dc dp : ℝ}

/-- Time derivatives of `F^{1,A}`, `F^{1,B}`, `F^{0,B}`, `F^p` (Problem S1 `prob:ODE1pe`) along a
differentiable path. -/
theorem hasDerivWithinAt_FA_comp (ha : HasDerivWithinAt a da s t)
    (hb : HasDerivWithinAt b db s t) (hc : HasDerivWithinAt c dc s t)
    (hp : HasDerivWithinAt p dp s t) :
    HasDerivWithinAt (fun u => Asymmetric.F1A ρ (a u) (b u) (c u) (p u))
        (a t * da - (dp * b t + p t * db) * (1 - a t) + (ρ + p t * b t) * da) s t ∧
      HasDerivWithinAt (fun u => Asymmetric.F1B ρ (a u) (b u) (c u) (p u))
        (b t * db - da * (1 - b t) + (ρ + a t) * db) s t ∧
      HasDerivWithinAt (fun u => Asymmetric.F0B ρ (a u) (b u) (c u) (p u))
        (c t * dc - b t * db + da * c t + (ρ + a t) * dc) s t ∧
      HasDerivWithinAt (fun u => Asymmetric.Fp ρ (a u) (b u) (c u) (p u))
        (-dp * (c t - p t * b t) + (1 - p t) * (dc - (dp * b t + p t * db))) s t := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := ((ha.pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hasDerivWithinAt_const t s ρ).add (hp.mul hb)).mul
        ((hasDerivWithinAt_const t s (1 : ℝ)).sub ha))
    convert this using 1
    · funext u; simp [Asymmetric.F1A]
    · simp; ring
  · have := ((hb.pow 2).const_mul (1 / 2 : ℝ)).sub
      (((hasDerivWithinAt_const t s ρ).add ha).mul ((hasDerivWithinAt_const t s (1 : ℝ)).sub hb))
    convert this using 1
    · funext u; simp [Asymmetric.F1B]
    · simp; ring
  · have := (((hc.pow 2).const_mul (1 / 2 : ℝ)).sub ((hb.pow 2).const_mul (1 / 2 : ℝ))).add
      (((hasDerivWithinAt_const t s ρ).add ha).mul hc)
    convert this using 1
    · funext u; simp [Asymmetric.F0B]
    · simp; ring
  · have := ((hasDerivWithinAt_const t s (1 : ℝ)).sub hp).mul (hc.sub (hp.mul hb))
    convert this using 1
    · funext u; simp [Asymmetric.Fp]
    · simp only [Pi.sub_apply, Pi.mul_apply]; ring

/-- **The quotient rule for the slopes** (Problem S1 `prob:ODE1pe`): along a
solution with `F^p ≠ 0`, `S = (F^{1,A}, F^{1,B}, F^{0,B})/F^p` solves `Ṡ = slopeField`. -/
theorem hasDerivWithinAt_slopeA3
    (ha : HasDerivWithinAt a (Asymmetric.F1A ρ (a t) (b t) (c t) (p t)) s t)
    (hb : HasDerivWithinAt b (Asymmetric.F1B ρ (a t) (b t) (c t) (p t)) s t)
    (hc : HasDerivWithinAt c (Asymmetric.F0B ρ (a t) (b t) (c t) (p t)) s t)
    (hp : HasDerivWithinAt p (Asymmetric.Fp ρ (a t) (b t) (c t) (p t)) s t)
    (hne : Asymmetric.Fp ρ (a t) (b t) (c t) (p t) ≠ 0) :
    let S := ![Asymmetric.F1A ρ (a t) (b t) (c t) (p t) / Asymmetric.Fp ρ (a t) (b t) (c t) (p t),
      Asymmetric.F1B ρ (a t) (b t) (c t) (p t) / Asymmetric.Fp ρ (a t) (b t) (c t) (p t),
      Asymmetric.F0B ρ (a t) (b t) (c t) (p t) / Asymmetric.Fp ρ (a t) (b t) (c t) (p t)]
    HasDerivWithinAt
        (fun u => Asymmetric.F1A ρ (a u) (b u) (c u) (p u) /
          Asymmetric.Fp ρ (a u) (b u) (c u) (p u))
        (slopeField ρ (p t) (a t) (b t) (c t) (S 0) (S 1) (S 2) 0) s t ∧
      HasDerivWithinAt
        (fun u => Asymmetric.F1B ρ (a u) (b u) (c u) (p u) /
          Asymmetric.Fp ρ (a u) (b u) (c u) (p u))
        (slopeField ρ (p t) (a t) (b t) (c t) (S 0) (S 1) (S 2) 1) s t ∧
      HasDerivWithinAt
        (fun u => Asymmetric.F0B ρ (a u) (b u) (c u) (p u) /
          Asymmetric.Fp ρ (a u) (b u) (c u) (p u))
        (slopeField ρ (p t) (a t) (b t) (c t) (S 0) (S 1) (S 2) 2) s t := by
  intro S
  obtain ⟨h1A, h1B, h0B, hFp⟩ := hasDerivWithinAt_FA_comp (ρ := ρ) ha hb hc hp
  refine ⟨(h1A.div hFp hne).congr_deriv ?_, (h1B.div hFp hne).congr_deriv ?_,
    (h0B.div hFp hne).congr_deriv ?_⟩
  · simp only [S, slopeField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  · simp only [S, slopeField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring
  · simp only [S, slopeField, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
    ring

end Path

/-- **The stable eigenvector ratios are the extended critical point** (Lemma SE.1
`lem:uniquenu1p`, Lemma SE.8 `lem:nunu1p`): for an eigenvector `μ` of `J_A` at
the critical point with eigenvalue `l < 0` and `μ_p ≠ 0`, `S = (μ₀, μ₁, μ₂)/μ_p` is a zero of the
slope field with `λ(S) = l < 0`. -/
theorem crit_of_eigA {ρ a b c q l : ℝ} {μ : Fin 4 → ℝ} (hc : Asymmetric.IsCrit ρ a b c q)
    (hl : l < 0) (hμ3 : μ 3 ≠ 0) (heig : (Asymmetric.JA ρ a b c q).mulVec μ = l • μ) :
    symAE.crit ρ ![a, b, c, μ 0 / μ 3, μ 1 / μ 3, μ 2 / μ 3] q := by
  have hce : c = q * b := hc.e0B_eq
  have r0 := congrFun heig 0
  have r1 := congrFun heig 1
  have r2 := congrFun heig 2
  have r3 := congrFun heig 3
  simp only [Matrix.mulVec, dotProduct, Asymmetric.JA, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, Fin.sum_univ_four,
    Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul] at r0 r1 r2 r3
  subst hce
  have hlam : lamA q b (q * b) (μ 1 / μ 3) (μ 2 / μ 3) = l := by
    unfold lamA
    field_simp
    linear_combination r3
  refine ⟨hc, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.cons_val, slopeField_eq]
    rw [hlam]
    field_simp
    linear_combination r0
  · simp only [Matrix.cons_val, slopeField_eq]
    rw [hlam]
    field_simp
    linear_combination r1
  · simp only [Matrix.cons_val, slopeField_eq]
    rw [hlam]
    field_simp
    linear_combination r2
  · simp only [Matrix.cons_val]
    rw [hlam]
    exact hl

/-! ## 4. The extended branch lies in the tube (piece E1) -/

/-- **The true slopes at `p*_{BA}` are one stable eigenvector's ratios** (`N7b.tangent_both`;
Lemma SE.8 `lem:nunu1p`): `aStar`, `bStar`, `cStar` (the limits of `F_i/F^p` along the branch
from both sides) are `μ₀/μ₃`, `μ₁/μ₃`, `μ₂/μ₃` for one eigenvector `μ` of `J_A` with eigenvalue
`l < 0`. -/
theorem trueSlopes_eq {ρ : ℝ} (hρ : 0 < ρ) : ∃ (μ : Fin 4 → ℝ) (l : ℝ), l < 0 ∧ μ 3 ≠ 0 ∧
    (Asymmetric.JA ρ (critA ρ).1 (critA ρ).2.1 (critA ρ).2.2.1 (critA ρ).2.2.2).mulVec μ =
      l • μ ∧ N7b.aStar ρ = μ 0 / μ 3 ∧ bStar ρ = μ 1 / μ 3 ∧ cStar ρ = μ 2 / μ 3 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  obtain ⟨μ, l, hl, hμ3, heig, htan⟩ := N7b.tangent_both hSM hρ
  have hP0 := pStarA_pos hρ
  have hP1 := pStarA_lt_one hρ
  have hT : ∀ (i : Fin 4) (g : ℝ → ℝ), (∀ q, 0 ≤ q → q < 1 →
      g q = Asymmetric.field ρ (xA ρ q) i / Asymmetric.field ρ (xA ρ q) 3) →
      Tendsto g (𝓝[≠] pStarA ρ) (𝓝 (μ i / μ 3)) := by
    intro i g hg
    refine (htan i).congr' ?_
    filter_upwards [inter_mem_nhdsWithin {pStarA ρ}ᶜ (Ioo_mem_nhds hP0 hP1)] with q hq
    exact (hg q hq.2.1.le hq.2.2).symm
  refine ⟨μ, l, hl, hμ3, heig, ?_, ?_, ?_⟩
  · refine (hT 0 (slopeA ρ) fun q h0 h1 => ?_).limUnder_eq
    rw [N7b.field_xA hSM hρ h0 h1]
    simp [slopeA, N7b.F1Aq, N7b.Fpq]
  · refine (hT 1 (N7b.slopeB ρ) fun q h0 h1 => ?_).limUnder_eq
    rw [N7b.field_xA hSM hρ h0 h1]
    simp [N7b.slopeB, N7b.Fpq]
  · refine (hT 2 (N7b.slope0B ρ) fun q h0 h1 => ?_).limUnder_eq
    rw [N7b.field_xA hSM hρ h0 h1]
    simp [N7b.slope0B, N7b.Fpq]

/-- **The extended asymmetric branch off `p*_{BA}` lies in the open tube** (Proposition 4
`prop:uniqeq1p` below `p*_{BA}`, H0 `Asymmetric.H0_upper_of_SM` above, both through `solA_spec`;
Lemma SE.2 `lem:convSS1p`; Lemma SE.8 `lem:nunu1p` for the slope limits):
along `solA ρ p̂` the extended path `(a, b, c, F/F^p)` solves the extended system (`F^p ≠ 0`:
`ṗ > 0` below, `ṗ < 0` above), converges to the extended critical point `crit_of_eigA`, and its
belief stays in `[0, p_max]`, so Lemma T′ (`F234.path_in_tube_of_range`) applies; at `t = 0` it is
`stA6 ρ p̂`. -/
theorem offCritAE_in_tube {J : Set ℝ} {c : TubeCenter 6} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symAE J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) {ph : ℝ} (hph0 : 0 ≤ ph) (hphm : ph ≤ pmax ρ) (hph1 : ph < 1)
    (hne : ph ≠ pStarA ρ) :
    sqDist (stA6 ρ ph) (c.Z ph ρ) < θ' ρ ^ 2 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have hx := solA_spec hSM hρ hph0 hph1 hne
  set x := solA ρ ph with hxd
  have hcs := critA_spec hρ
  have hconv := Asymmetric.lem_convSS1p hρ hcs hx
  have hlim := tendsto_pi_nhds.1 hconv.1
  have hFp : ∀ t, 0 ≤ t → Asymmetric.field ρ (x t) 3 ≠ 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact fun t ht => (Regularity.lower_pdot_pos hSM hρ hph0 hlt hx t ht).ne'
    · exact fun t ht => ((Asymmetric.H0_upper_of_SM hSM hρ hcs hgt hph1).2.2 x hx t ht).2.2.ne
  obtain ⟨C⟩ := Asymmetric.asymSM_of_statement hSM hρ hcs
  have hcrit := crit_of_eigA hcs C.hlam C.hμ3 (by simpa using C.heig)
  have hpmax : (critA ρ).2.2.2 ≤ pmax ρ := (hT.crit ρ hρJ _ _ hcrit).1
  -- the slopes converge to the stable eigenvector ratios (tangency)
  have hY : ∀ t, 0 ≤ t → HasDerivWithinAt x (Asymmetric.field ρ (x t)) (Ici 0) t := by
    intro t ht
    rcases ht.lt_or_eq with h | h
    · exact (hx.sol.hasDerivAt h).hasDerivWithinAt
    · subst h; exact hx.sol.deriv 0 le_rfl
  have hne' : ∀ᶠ t in atTop,
      x t ≠ ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1, (critA ρ).2.2.2] := by
    filter_upwards [eventually_ge_atTop 0] with t ht heq
    apply hFp t ht
    rw [heq]
    exact hcs.fp
  have hrat : ∀ i, Tendsto (fun t => Asymmetric.field ρ (x t) i / Asymmetric.field ρ (x t) 3)
      atTop (𝓝 (C.μ i / C.μ 3)) := by
    intro i
    have := C.tendsto_ratio (G := fun y => Asymmetric.field ρ y i)
      (H := fun y => Asymmetric.field ρ y 3) (C.hasDerivAt_field_comp i)
      (C.hasDerivAt_field_comp 3) (C.field_comp_zero i) (C.field_comp_zero 3)
      (mul_ne_zero C.hlam.ne C.hμ3) hY hconv.1 hne'
    rwa [mul_div_mul_left _ _ C.hlam.ne] at this
  -- the extended path
  set E : ℝ → Fin 6 → ℝ := fun u =>
    ![x u 0, x u 1, x u 2,
      Asymmetric.F1A ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3),
      Asymmetric.F1B ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3),
      Asymmetric.F0B ρ (x u 0) (x u 1) (x u 2) (x u 3) /
        Asymmetric.Fp ρ (x u 0) (x u 1) (x u 2) (x u 3)] with hE
  have hder : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun u => E u i) (symAE.Fe ρ (E t) (x t 3) i) (Ici 0) t := by
    intro t ht i
    have d0 : HasDerivWithinAt (fun u => x u 0)
        (Asymmetric.F1A ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 0 ht
    have d1 : HasDerivWithinAt (fun u => x u 1)
        (Asymmetric.F1B ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 1 ht
    have d2 : HasDerivWithinAt (fun u => x u 2)
        (Asymmetric.F0B ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 2 ht
    have d3 : HasDerivWithinAt (fun u => x u 3)
        (Asymmetric.Fp ρ (x t 0) (x t 1) (x t 2) (x t 3)) (Ici 0) t :=
      Regularity.coord_deriv hx.sol 3 ht
    have hF : Asymmetric.Fp ρ (x t 0) (x t 1) (x t 2) (x t 3) ≠ 0 := hFp t ht
    obtain ⟨s0, s1, s2⟩ := hasDerivWithinAt_slopeA3 (a := fun u => x u 0) (b := fun u => x u 1)
      (c := fun u => x u 2) (p := fun u => x u 3) d0 d1 d2 d3 hF
    fin_cases i
    · exact d0
    · exact d1
    · exact d2
    · exact s0
    · exact s1
    · exact s2
  have hEl : ∀ i, Tendsto (fun t => E t i) atTop
      (𝓝 (![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1,
        C.μ 0 / C.μ 3, C.μ 1 / C.μ 3, C.μ 2 / C.μ 3] i)) := by
    intro i
    fin_cases i
    · exact hlim 0
    · exact hlim 1
    · exact hlim 2
    · exact hrat 0
    · exact hrat 1
    · exact hrat 2
  have hpath := path_in_tube_of_range (S := symAE) boundary_symAE critInTube_symAE hc hT hρJ
    (fun i => fun t ht => (hder t ht i).continuousWithinAt) (hx.sol.coord_cont 3)
    (fun t ht i => (hder t ht i).mono (Ici_subset_Ici.2 ht))
    (fun t ht => hx.sol.coord 3 ht) ?_ hEl (hlim 3) hcrit 0 le_rfl
  · have h3 : x 0 3 = ph := hx.init
    have h3' : solA ρ ph 0 3 = ph := hx.init
    have hst : stA6 ρ ph = E 0 := by
      funext i
      fin_cases i <;>
        simp [stA6, hE, E1A, E1B, E0B, xA, hne, N7b.tslopeA, tslopeB, tslope0B, slopeA,
          N7b.slopeB, N7b.slope0B, h3', hxd]
    rw [hst]
    rwa [h3] at hpath
  · intro t ht
    refine ⟨(hx.adm t ht).p_nonneg, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono := (hconv.2.1 hlt).monotoneOn
      have hle : x t 3 ≤ (critA ρ).2.2.2 :=
        ge_of_tendsto (hlim 3) (eventually_atTop.2 ⟨t, fun u hu =>
          hmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu⟩)
      exact hle.trans hpmax
    · have := (hconv.2.2 hgt).antitoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht
      have h3 : x 0 3 = ph := hx.init
      linarith

/-- **E1** (interface §7 `C1PriorStatement`; Proposition 4 `prop:uniqeq1p`, H0, Lemma E.1
`lem:uniqueSS1p`, Lemma SE.2 `lem:convSS1p`, Lemma SE.8 `lem:nunu1p`; used by
the stage-2 pieces of Proposition 8 `nprop:alleq`): every certified extended asymmetric tube contains
`(E^{1,A}_A, E^{1,B}_A, E^{0,B}_A)` with its true slopes `(tslopeA, tslopeB, tslope0B)` at every
belief `p ∈ [0, p_max]`, `p < 1`, in the closed cube of radius `θ′` — through `p*_{BA}`, where the
point is the extended critical point (`trueSlopes_eq`, `critInTube_symAE`). -/
theorem e1 : E1Statement := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ p hp hp1 i
  have hθ := (hT.consts ρ hρJ).1
  have hin : sqDist (stA6 ρ p) (c.Z p ρ) < θ' ρ ^ 2 := by
    by_cases hne : p = pStarA ρ
    · obtain ⟨μv, l, hl, hμ3, heig, ha, hb, hc'⟩ := trueSlopes_eq hρ
      have hst : stA6 ρ p = ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1,
          μv 0 / μv 3, μv 1 / μv 3, μv 2 / μv 3] := by
        funext i
        fin_cases i <;> simp [stA6, E1A, E1B, E0B, xA, hne, N7b.tslopeA, tslopeB, tslope0B,
          ha, hb, hc']
      rw [hst, hne]
      exact (critInTube_symAE J c pmax θ₀ μ θ' R hT ρ hρJ _ _
        (crit_of_eigA (critA_spec hρ) hl hμ3 heig)).2
    · exact offCritAE_in_tube hc hT hρJ hρ hp.1 hp.2 hp1 hne
  have h := abs_lt_of_sqDist_lt hθ.le hin i
  exact abs_le.2 ⟨h.1.le, h.2.le⟩

/-- **`C1PriorStatement` holds for every certified extended asymmetric tube** (interface §7, the
form consumed by `VConePiece1`, `SourcePiece1`): `e1` with its hypotheses spelled out. -/
theorem c1Prior {J : Set ℝ} {c : TubeCenter 6} {pmax θ₀ μ θ' R : ℝ → ℝ} (hc : c.IsDeriv)
    (hT : TubeIneqs symAE J c pmax θ₀ μ θ' R) : C1PriorStatement J c pmax θ' :=
  e1 J c pmax θ₀ μ θ' R hc hT

/-! ## 5. The `crit` field in closed form (what the certificate checks) -/

/-- **(H3′) for the extended asymmetric system, closed form** (as in `Tube.CritQA`):
at `q ∈ (0, 1)` and `a ∈ (0, 1)` with `a² − 2(1 + M(q))a + 2M(q) = 0`, `ρ = K(q) − a`,
`e = (a, E1(q), q E1(q))`, every zero `(a′, b′, c′)` of the slope field with `λ < 0` is within `R`
of the centre, and `q ≤ p_max`. -/
def CritQAE (J : Set ℝ) (c : TubeCenter 6) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ioo (0 : ℝ) 1, a ^ 2 - 2 * (1 + Mq q) * a + 2 * Mq q = 0 →
    Kq q - a ∈ J → ∀ a1 b1 c1 : ℝ,
    slopeField (Kq q - a) q a (E1q q) (q * E1q q) a1 b1 c1 0 = 0 →
    slopeField (Kq q - a) q a (E1q q) (q * E1q q) a1 b1 c1 1 = 0 →
    slopeField (Kq q - a) q a (E1q q) (q * E1q q) a1 b1 c1 2 = 0 →
    lamA q (E1q q) (q * E1q q) b1 c1 < 0 →
      q ≤ pmax (Kq q - a) ∧
        sqDist ![a, E1q q, q * E1q q, a1, b1, c1] (c.Z q (Kq q - a)) ≤ R (Kq q - a) ^ 2

/-- **`CritQAE` gives the `crit` field of `TubeIneqs symAE`** (Lemma E.1 `lem:uniqueSS1p` via
`Tube.critA_q`). -/
theorem critQAE_crit {J : Set ℝ} {c : TubeCenter 6} {pmax R : ℝ → ℝ} (hq : CritQAE J c pmax R) :
    ∀ ρ ∈ J, ∀ (e : Fin 6 → ℝ) (p : ℝ), symAE.crit ρ e p →
      p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) ≤ R ρ ^ 2 := by
  intro ρ hρ e p hcrit
  obtain ⟨hc, hs0, hs1, hs2, hl⟩ := hcrit
  obtain ⟨h1, h2, h3, h4⟩ := critA_q hc
  subst h3
  have he : ![e 0, E1q p, p * E1q p, e 3, e 4, e 5] = e := by
    funext i; fin_cases i
    · simp
    · simp [h2]
    · simp [h1, h2]
    · simp
    · simp
    · simp
  rw [h1, h2] at hs0 hs1 hs2 hl
  have := hq p ⟨hc.p_pos, hc.p_lt⟩ (e 0) ⟨hc.e1A_pos, hc.e1A_lt⟩ h4 hρ (e 3) (e 4) (e 5)
    hs0 hs1 hs2 hl
  rwa [he] at this

/-- The stable slope `a′` as a function of the eigenvalue `ν` (rows 0 and 1 of
`(J_A − ν)[S; 1] = 0`): `a′ = b(1 − a)(A₂₂ − ν)/((A₁₁ − ν)(A₂₂ − ν) − q(1 − a)(1 − b))`,
`A₁₁ = a + ρ + q b`, `A₂₂ = b + ρ + a`. -/
def a1Nu (ρ q a b ν : ℝ) : ℝ :=
  b * (1 - a) * (b + ρ + a - ν) /
    ((a + ρ + q * b - ν) * (b + ρ + a - ν) - q * (1 - a) * (1 - b))

/-- The stable slope `b′ = (1 − b) a′/(A₂₂ − ν)` (row 1). -/
def b1Nu (ρ q a b ν : ℝ) : ℝ := (1 - b) * a1Nu ρ q a b ν / (b + ρ + a - ν)

/-- The stable slope `c′ = (b b′ − c a′)/(A₃₃ − ν)`, `A₃₃ = c + ρ + a` (row 2). -/
def c1Nu (ρ q a b c ν : ℝ) : ℝ := (b * b1Nu ρ q a b ν - c * a1Nu ρ q a b ν) / (c + ρ + a - ν)

/-- **(H3′) for the extended asymmetric system, univariate in the eigenvalue** (Lemma SE.1
`lem:uniquenu1p`: `ν` is the negative root of the characteristic quartic, here the rational
equation `ν = λ(S(ν))`). -/
def CritQAEnu (J : Set ℝ) (c : TubeCenter 6) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ioo (0 : ℝ) 1, a ^ 2 - 2 * (1 + Mq q) * a + 2 * Mq q = 0 →
    Kq q - a ∈ J → ∀ ν : ℝ, ν < 0 →
    (a + (Kq q - a) + q * E1q q - ν) * (E1q q + (Kq q - a) + a - ν) -
      q * (1 - a) * (1 - E1q q) ≠ 0 →
    ν = lamA q (E1q q) (q * E1q q) (b1Nu (Kq q - a) q a (E1q q) ν)
      (c1Nu (Kq q - a) q a (E1q q) (q * E1q q) ν) →
      q ≤ pmax (Kq q - a) ∧
        sqDist ![a, E1q q, q * E1q q, a1Nu (Kq q - a) q a (E1q q) ν,
          b1Nu (Kq q - a) q a (E1q q) ν, c1Nu (Kq q - a) q a (E1q q) (q * E1q q) ν]
          (c.Z q (Kq q - a)) ≤ R (Kq q - a) ^ 2

/-- `CritQAEnu` implies `CritQAE`: a zero `S` of the slope field with `ν = λ(S) < 0` is
`(a1Nu, b1Nu, c1Nu)` at `ν`, because `A₂₂ − ν`, `A₃₃ − ν > 0` (`A₂₂ = E1(q) + K(q)`,
`A₃₃ = q E1(q) + K(q)`) and `a′ · D(ν) = b(1 − a)(A₂₂ − ν) > 0`. -/
theorem critQAE_of_nu {J : Set ℝ} {c : TubeCenter 6} {pmax R : ℝ → ℝ}
    (hq : CritQAEnu J c pmax R) : CritQAE J c pmax R := by
  intro q hq01 a ha hquad hρ a1 b1 c1 hs0 hs1 hs2 hl
  obtain ⟨hq0, hq1⟩ := hq01
  set ν := lamA q (E1q q) (q * E1q q) b1 c1 with hν
  set ρ := Kq q - a with hρdef
  set b := E1q q with hb
  have hden : 0 < 1 + q - q ^ 2 := by nlinarith
  have hb0 : 0 < b := by rw [hb]; unfold E1q; apply div_pos <;> nlinarith
  have hb1 : b < 1 := by rw [hb]; unfold E1q; rw [div_lt_one hden]; nlinarith
  have hK : 0 < Kq q := by
    unfold Kq; apply div_pos
    · have : 0 < 1 - q ^ 2 := by nlinarith
      positivity
    · positivity
  have hA22 : 0 < b + ρ + a - ν := by rw [hρdef]; linarith
  have hA33 : 0 < q * b + ρ + a - ν := by rw [hρdef]; nlinarith
  rw [slopeField_eq] at hs0 hs1 hs2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hs0 hs1 hs2
  rw [← hν] at hs0 hs1 hs2
  have hb1' : b1 * (b + ρ + a - ν) = (1 - b) * a1 := by linear_combination hs1
  have hD : a1 * ((a + ρ + q * b - ν) * (b + ρ + a - ν) - q * (1 - a) * (1 - b)) =
      b * (1 - a) * (b + ρ + a - ν) := by
    linear_combination (b + ρ + a - ν) * hs0 + q * (1 - a) * hb1'
  have hpos : 0 < b * (1 - a) * (b + ρ + a - ν) :=
    mul_pos (mul_pos hb0 (by linarith [ha.2])) hA22
  have hDne : (a + ρ + q * b - ν) * (b + ρ + a - ν) - q * (1 - a) * (1 - b) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hD; linarith
  have ha1 : a1 = a1Nu ρ q a b ν := by
    unfold a1Nu; rw [eq_div_iff hDne]; linear_combination hD
  have hbb : b1 = b1Nu ρ q a b ν := by
    unfold b1Nu; rw [eq_div_iff hA22.ne', ← ha1]; linear_combination hb1'
  have hcc : c1 = c1Nu ρ q a b (q * b) ν := by
    unfold c1Nu; rw [eq_div_iff hA33.ne', ← ha1, ← hbb]; linear_combination hs2
  have := hq q ⟨hq0, hq1⟩ a ha hquad hρ ν hl hDne (by rw [← hbb, ← hcc])
  rwa [← ha1, ← hbb, ← hcc] at this

/-- **`TubeIneqs symAE` from the box inequalities, (H4) and the closed form `CritQAE`**
(as `Tube.TubeBoxIneqs.tubeIneqsA`): what the certificate checks for an extended asymmetric tube. -/
theorem tubeIneqsAE_of_box {J : Set ℝ} {c : TubeCenter 6} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (h : TubeBoxIneqs symAE J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQAE J c pmax R) : TubeIneqs symAE J c pmax θ₀ μ θ' R :=
  ⟨h.residual, h.repulsion, hk, critQAE_crit hq⟩

/-- **E1 from the certificate's checks**: the box inequalities (H1), (H2′)
of `symAE`, the constants (H4) and the closed form `CritQAE` give `C1PriorStatement`. -/
theorem c1Prior_of_box {J : Set ℝ} {c : TubeCenter 6} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (h : TubeBoxIneqs symAE J c pmax θ₀ μ R)
    (hk : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ)
    (hq : CritQAE J c pmax R) : C1PriorStatement J c pmax θ' :=
  e1 J c pmax θ₀ μ θ' R hc (tubeIneqsAE_of_box h hk hq)

end

end RevealingRR.N7bT
