import RevealingRR.N7bC1TubeS
import RevealingRR.N7bTubeVCone
import RevealingRR.N7bX0

/-!
# N7(b), piece X: the `ρ_x` range from a C¹ symmetric tube and a C⁰ asymmetric tube

Part of N7(b), i.e. of the proof of Proposition 8 `nprop:alleq` through Lemma F.3
`nlem:mixing` (iv): `N7b.RhoXCert ρ` is the certificate that `RhoXData.no_rand` (case
`D(p*_S) ≠ 0`) and `RhoXData.no_rand_x0` (case `D(p*_S) = 0`) consume near `ρ_x ≈ 1.4548`.

**The piece** (`rhoXPiece : RhoXPieceStatement`). At one `ρ > 0` of a ρ-box `K` with
* the C¹ symmetric tube of piece E1-S (`C1PriorStatementS`: `(E¹_S, E⁰_S, slopeS, slope0S)` in the
  closed cube on `[0, p*_S)`),
* a certified stage-1 C⁰ asymmetric tube (`CTube.Valid symA`, so `F234.priorInTubeA` puts
  `(E^{1,A}_A, E^{1,B}_A, E^{0,B}_A)` in the cube on `[0, p_max]`),
* the cube inequalities `RhoXIneqs`,
every field of `N7b.RhoXData` holds at the true branch states:
* `plo < p*_S ≤ phi` from `RhoSqStatement` (piece R, `N7bT.rhoSq`);
* the zero structure (`D_ne`, `D_u_pos`) from the C⁰ parts of both cubes (`D = E¹_S − E^{1,A}_A`);
* the sign field `c − q b < 0` (`F^p_A < 0`) makes `q ≠ p*_{BA}` (`PieceV1.ne_pStarA_of_Fp`), so
  `tslopeA = slopeA = F^{1,A}/F^p` at the state (`D_neg_deriv`, `dD_bd`) and `p*_{BA} < pK`
  (`pK_gt`);
* the coefficient fields are their state forms by definition (`dsdv`, `GcD`, `Hc` with
  `a″ = slope2AS`) or by algebra (`PhiD = dPhiS`, `PieceX.PhiD_eq_dPhiS`);
* `φ_bd`, `γ_bd`: identity (X2) `PhiN5(ρ, e¹_*, b, c, p*_S) = 0 = Gcrit(ρ, e¹_*, b, p*_S)` for every
  `b ≠ e¹_*`, `c` (`PieceX.crit_zero`, the general form of `N7b.PhiA_pS`, `N7b.Gc_pS`), and the mean
  value theorem in `a` on the segment between `e¹_*` and `a(p*_S)`
  (`PieceX.exists_mul_of_deriv_bounds`), with the explicit `a`-derivatives `dPhidaS`, `dGcdaS`;
  `e¹_*` lies in the closed S cube at `p*_S` as the left limit of `E¹_S` (`N7b.sym_branch`,
  Lemma D.3 `lem:SalltoSS`) and of the continuous centre (`cS.IsDeriv`).

Main results: `rhoXPiece : RhoXPieceStatement`; `gen_inputs_of_range`.
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234 RevealingRR.N7b

noncomputable section

/-! ## 1. State forms (branch values replaced by a state, slopes `F/F^p` at the state) -/

/-- `N7b.GcD` (`G_crit′` along the branch) in state form (first slopes `F/F^p`). -/
def GcDS (ρ q a b c : ℝ) : ℝ := e0cDS ρ q a b c - a - q * slopeAS ρ q a b c
/-- `N7b.QJ` (the junction factor (X3)) with the S slope `S1` and the A state. -/
def QJS (ρ q e1 S1 a b c : ℝ) : ℝ := ((1 - q) * S1 - (b - e1)) / ZqS ρ q a b c
/-- `N7b.sigSD` (`σ_S′`) in state form. -/
def sigSDS (q e1 S1 S0 : ℝ) : ℝ := S0 - e1 - q * S1

/-- `∂_a k` for `k = σ^{1,A}/(b − a)`, `σ^{1,A} = F^{1,A}(a, b, ·, q)`:
`((a + ρ + q b)(b − a) + σ)/(b − a)²` (field `phigam`). -/
def dkdaS (ρ q a b : ℝ) : ℝ :=
  ((a + ρ + q * b) * (b - a) + Asymmetric.F1A ρ a b 0 q) / (b - a) ^ 2

/-- `∂_a NumericalReductions.Gcrit = −q + ∂_a k` (`Gcrit = q (1 − a) + k`). -/
def dGcdaS (ρ q a b : ℝ) : ℝ := -q + dkdaS ρ q a b

/-- `∂_a NumericalReductions.PhiN5` (`E = e0crit = q + k`, `G = Gcrit`,
`Φ = E²/2 + G (1 − b − c) − (ρ + G + q a)(1 − a − E)`). -/
def dPhidaS (ρ q a b c : ℝ) : ℝ :=
  NumericalReductions.e0crit ρ a b q * dkdaS ρ q a b + (dkdaS ρ q a b - q) * (1 - b - c) -
    dkdaS ρ q a b * (1 - a - NumericalReductions.e0crit ρ a b q) +
    (ρ + NumericalReductions.Gcrit ρ a b q + q * a) * (1 + dkdaS ρ q a b)

/-! ## 2. The cube inequalities (the fields of `N7b.RhoXData` at cube points)

The fields are chosen so that every field is a true cube statement that Lean can use:
* `dD` has the sign field `c − q b < 0` on `[u0, phi]`: `D_neg_deriv` is stated with the true
  slope `tslopeA` on `[u0, p*_S)`, which is the state slope only off `p*_{BA}`; a sign field on
  `[pK, phi]` only would not do, as `u0 ≥ pK` can fail (e.g.
  `u0 = p*_S − w − 0.01 < pK = p*_S − 1.5 w`).
* `phigam` has `0 < b − a` on the hull (the denominator of `∂_a k`, so that the mean value
  theorem applies on the whole segment), and the derivatives are the explicit rational functions
  `dPhidaS`, `dGcdaS` instead of `deriv`.
* `RhoXPiece` has `derivS : cS.IsDeriv` (as required by E1-S anyway): `C1PriorStatementS` is open
  at `p*_S`, and `e¹_* = E¹_S(p*_S)` enters the hull of `phigam` only as the left limit, which
  needs the S centre continuous in `p`.
* `RhoXPiece.pmax_le` has only `phi ≤ p_max,A` (the S side is not used: `C1PriorStatementS`
  covers all of `[0, p*_S)` without reference to its `p_max`). -/

/-- **The cube inequalities of the `ρ_x` piece** (the fields of `N7b.RhoXData`,
Proposition 8 `nprop:alleq` / Lemma F.3 `nlem:mixing` (iv)). `cS` is the C¹ S centre (4 coordinates
`(e¹, e⁰, S¹, S⁰)`), `cA` the C⁰ A centre `(a, b, c)`; `plo < p*_S ≤ phi` is read off `rhoSq`
(`RhoSqStatement`); `Smax = (phi − u)(−dl) h` covers `RhoXData.H_bd`'s range. All constants may
depend on `ρ` (piecewise constant on sub-boxes). -/
structure RhoXIneqs (K : Set ℝ) (cS : TubeCenter 4) (cA : TubeCenter 3)
    (θS θA u0 u pK plo phi : ℝ → ℝ) (XL Xtl XR h ℓ : ℝ)
    (kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh : ℝ → ℝ) : Prop where
  /-- `plo < p*_S ≤ phi` via `rhoSq`. -/
  pS_loc : ∀ ρ ∈ K, 0 < plo ρ ∧ plo ρ < phi ρ ∧ phi ρ < 1 ∧ ρ < Tube.rhoSq (plo ρ) ∧
    Tube.rhoSq (phi ρ) ≤ ρ
  /-- `0 < u0 < u < plo`, `pK ≤ u`, and `pK_ok`: `pK ≤ plo − (phi − u)(−dl)(−XL)`. -/
  pts : ∀ ρ ∈ K, 0 < u0 ρ ∧ u0 ρ < u ρ ∧ u ρ < plo ρ ∧ pK ρ ≤ u ρ ∧
    pK ρ ≤ plo ρ - (phi ρ - u ρ) * (-dl ρ) * (-XL)
  /-- zero structure: `D > 0` on `[0, u0]` and at `u` (C⁰ cubes). -/
  D_pos_low : ∀ ρ ∈ K, ∀ p ∈ Icc 0 (u0 ρ), θS ρ + θA ρ < cS.Z p ρ 0 - cA.Z p ρ 0
  D_u_pos : ∀ ρ ∈ K, θS ρ + θA ρ < cS.Z (u ρ) ρ 0 - cA.Z (u ρ) ρ 0
  /-- on `[u0, phi]`: upper A branch (`F^p < 0`, so `p*_{BA} ∉ [u0, p*_S]`) and `D′ = S¹ − a′ < 0`;
  on `[u, phi]`: bounds on `D′`, `σ′`, `Q_J`. -/
  dD : ∀ ρ ∈ K, ∀ p ∈ Icc (u0 ρ) (phi ρ), ∀ (δS : Fin 4 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ θS ρ) → (∀ i, |δA i| ≤ θA ρ) →
    let x := cS.Z p ρ + δS
    let y := cA.Z p ρ + δA
    y 2 - p * y 1 < 0 ∧ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) < 0 ∧
      (u ρ ≤ p → dl ρ ≤ x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ∧
        x 2 - slopeAS ρ p (y 0) (y 1) (y 2) ≤ dh ρ ∧
        σl ρ ≤ sigSDS p (x 0) (x 2) (x 3) ∧ sigSDS p (x 0) (x 2) (x 3) ≤ σh ρ ∧
        Ql ρ ≤ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ∧ QJS ρ p (x 0) (x 2) (y 0) (y 1) (y 2) ≤ Qh ρ)
  /-- on `[pK, phi]` (C⁰ A cube): upper branch (`F^p < 0`, so `p*_{BA} ∉ [pK, p*_S]`), `b > a`, N4,
  and the coefficient bounds `k`, `Φ′`, `G_crit′`, `H` (with `a″ = slope2AS` inside `HcS`). -/
  coeffs : ∀ ρ ∈ K, ∀ p ∈ Icc (pK ρ) (phi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    y 2 - p * y 1 < 0 ∧ 0 < y 1 - y 0 ∧ 0 < ZqS ρ p (y 0) (y 1) (y 2) ∧
      kl ρ ≤ dsdvS ρ p (y 0) (y 1) (y 2) ∧ dsdvS ρ p (y 0) (y 1) (y 2) ≤ kh ρ ∧
      fl ρ ≤ dPhiS ρ p (y 0) (y 1) (y 2) ∧ dPhiS ρ p (y 0) (y 1) (y 2) ≤ fh ρ ∧
      gl ρ ≤ GcDS ρ p (y 0) (y 1) (y 2) ∧ GcDS ρ p (y 0) (y 1) (y 2) ≤ gh ρ ∧
      ∀ S ∈ Icc 0 ((phi ρ - u ρ) * (-dl ρ) * h),
        Hl ρ ≤ HcS ρ p (y 0) (y 1) (y 2) S ∧ HcS ρ p (y 0) (y 1) (y 2) S ≤ Hh ρ
  /-- `φ_bd`, `γ_bd`: `∂_a PhiN5` and `∂_a Gcrit` on the hull of `e¹_*` and `a(p*_S)` (both within
  the tubes at `p = p*_S ∈ [plo, phi]`), for every `(b, c)` of the A cube, with `b − a > 0` on the
  hull. The piece turns this into `PhiA ρ p*_S = c ε` by the identity `PhiN5 ρ e¹_* b c p*_S = 0`
  (identity (X2), `PieceX.crit_zero`) and the mean value theorem in `a`. -/
  phigam : ∀ ρ ∈ K, ∀ p ∈ Icc (plo ρ) (phi ρ), ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let y := cA.Z p ρ + δ
    ∀ a ∈ Icc (min (cS.Z p ρ 0 - θS ρ) (cA.Z p ρ 0 - θA ρ))
        (max (cS.Z p ρ 0 + θS ρ) (cA.Z p ρ 0 + θA ρ)),
      0 < y 1 - a ∧ φl ρ ≤ dPhidaS ρ p a (y 1) (y 2) ∧ dPhidaS ρ p a (y 1) (y 2) ≤ φh ρ ∧
        γl ρ ≤ dGcdaS ρ p a (y 1) ∧ dGcdaS ρ p a (y 1) ≤ γh ρ
  /-- the polygon (verbatim the last block of `RhoXData`, with `ρ`-dependent constants). -/
  poly_shape : XL < Xtl ∧ Xtl < XR ∧ XR < 0 ∧ 0 < h ∧ 0 < ℓ ∧ Xtl = XL + h / ℓ
  signs : ∀ ρ ∈ K, 0 < kl ρ ∧ 0 < fl ρ ∧ dh ρ < 0
  top : ∀ ρ ∈ K, ∀ k ∈ Icc (kl ρ) (kh ρ), ∀ φ ∈ Icc (φl ρ) (φh ρ), ∀ f ∈ Icc (fl ρ) (fh ρ),
    ∀ X ∈ Icc Xtl XR, ∀ H ∈ Icc (Hl ρ) (Hh ρ), 0 < -k * (φ + f * X) + H * h
  left1 : ∀ ρ ∈ K, ∀ φ ∈ Icc (φl ρ) (φh ρ), ∀ f ∈ Icc (fl ρ) (fh ρ), φ + f * Xtl < 0
  left2 : ∀ ρ ∈ K, ∀ q ∈ Icc (pK ρ) (phi ρ), ∀ H ∈ Icc (Hl ρ) (Hh ρ), 0 < H - ℓ * (1 - q)
  right : ∀ ρ ∈ K, ∀ φ ∈ Icc (φl ρ) (φh ρ), ∀ f ∈ Icc (fl ρ) (fh ρ), 0 < φ + f * XR
  GMc : ∀ ρ ∈ K, ∀ γ ∈ Icc (γl ρ) (γh ρ), ∀ g ∈ Icc (gl ρ) (gh ρ), ∀ X ∈ Icc XL XR,
    ∀ k ∈ Icc (kl ρ) (kh ρ), 0 < γ + g * X - h * (1 + 1 / k)
  J : ∀ ρ ∈ K, ∀ d ∈ Icc (dl ρ) (dh ρ), ∀ σ ∈ Icc (σl ρ) (σh ρ), ∀ Q ∈ Icc (Ql ρ) (Qh ρ),
    Xtl < 1 / d ∧ 1 / d < XR ∧ 0 < 1 / d * σ * Q ∧ 1 / d * σ * Q < h

/-! ## 3. The piece and its statement -/

/-- **The `ρ_x` piece on a ρ-box `K`**: a valid C¹ S tube (piece E1-S, with its
centre's `p`-derivative), a valid C⁰ A tube (stage 1), and the cube inequalities. -/
structure RhoXPiece (K : Set ℝ) (cS : TubeCenter 4) (pmaxS θS : ℝ → ℝ) (TA : CTube 3)
    (u0 u pK plo phi : ℝ → ℝ) (XL Xtl XR h ℓ : ℝ)
    (kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh : ℝ → ℝ) : Prop where
  validS : C1PriorStatementS K cS pmaxS θS
  derivS : cS.IsDeriv
  validA : TA.Valid symA
  subA : K ⊆ TA.J
  pmax_le : ∀ ρ ∈ K, phi ρ ≤ TA.pmax ρ
  ineqs : RhoXIneqs K cS TA.c θS TA.θ' u0 u pK plo phi XL Xtl XR h ℓ
    kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh

/-- **X (the `ρ_x` piece gives `RhoXCert`)** (N7(b) near `ρ_x`, Proposition 8
`nprop:alleq` / Lemma F.3 `nlem:mixing` (iv)): premises `RhoSqStatement` (for `plo < p*_S ≤ phi`),
`F234.PriorInTubeA` (the A state at every `p ≤ p_max` is in the C⁰ tube), `pStarA_lt_pStarS` with
the sign field (so `p*_{BA} < u0, pK`), the identity `PhiN5 ρ e¹_* b c p*_S = 0` for all
`b ≠ e¹_*`, `c` (as `N7b.PhiA_pS`), and the mean value theorem in `a` (`φ_bd`, `γ_bd`). Proved
below: `rhoXPiece`. -/
def RhoXPieceStatement : Prop :=
  ∀ (K : Set ℝ) (cS : TubeCenter 4) (pmaxS θS : ℝ → ℝ) (TA : CTube 3)
    (u0 u pK plo phi : ℝ → ℝ) (XL Xtl XR h ℓ : ℝ)
    (kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh : ℝ → ℝ),
    RhoXPiece K cS pmaxS θS TA u0 u pK plo phi XL Xtl XR h ℓ
      kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh σl σh Ql Qh →
    ∀ ρ ∈ K, 0 < ρ → N7b.RhoXCert ρ

/-- **What replaces `hN7b_stripX` and `hN7b_rhox` of `Stage2Headline`**: `RhoXCert`
on a box containing `[1.44, 1.455]`; with it, `hnorand` on the box is `RhoXData.no_rand` and `hx0`
is immediate. -/
def RhoXRangeStatement (a b : ℝ) : Prop := ∀ ρ ∈ Icc a b, N7b.RhoXCert ρ

/-- The `GenHeadline` inputs on the box from `RhoXRangeStatement` (the cover lemma's
new case for Proposition 8 `nprop:alleq` / Lemma F.3 `nlem:mixing` (iv)). -/
theorem gen_inputs_of_range {a b : ℝ} (hX : RhoXRangeStatement a b) :
    (∀ ρ ∈ Icc a b, 0 < ρ → D ρ (pStarS ρ) ≠ 0 → NoRandStop ρ) ∧
      (∀ ρ ∈ Icc a b, D ρ (pStarS ρ) = 0 → N7b.RhoXCert ρ) := by
  refine ⟨fun ρ hρ hρ0 hD p E0 E1 G v0 v1 hP hrand hstop => ?_, fun ρ hρ _ => hX ρ hρ⟩
  obtain ⟨u0, u, pK, XL, Xtl, XR, h, ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl, dh, σl,
    σh, Ql, Qh, hd⟩ := hX ρ hρ
  exact hd.no_rand RevealingRR.oneDimStableManifoldStatement hρ0 hD hP hrand hstop

/-! ## 4. Helpers: the `a`-derivatives, the mean value step, identity (X2), state identities -/

namespace PieceX

/-- `k = σ^{1,A}/(b − a)` has the `a`-derivative `dkdaS` where `b ≠ a`. -/
theorem hasDerivAt_k (ρ q b : ℝ) {a : ℝ} (hab : b - a ≠ 0) :
    HasDerivAt (fun a => Asymmetric.F1A ρ a b 0 q / (b - a)) (dkdaS ρ q a b) a := by
  have hid := hasDerivAt_id' a
  have hσ := ((hid.pow 2).const_mul (1 / 2 : ℝ)).sub ((hid.const_sub 1).const_mul (ρ + q * b))
  have h := hσ.div (hid.const_sub b) hab
  unfold Asymmetric.F1A
  refine h.congr_deriv ?_
  unfold dkdaS Asymmetric.F1A
  simp only [Pi.sub_apply, Pi.pow_apply, Nat.cast_ofNat]
  ring

/-- `∂_a Gcrit = dGcdaS` where `b ≠ a` (field `phigam`). -/
theorem hasDerivAt_Gcrit_a (ρ q b : ℝ) {a : ℝ} (hab : b - a ≠ 0) :
    HasDerivAt (fun a => NumericalReductions.Gcrit ρ a b q) (dGcdaS ρ q a b) a := by
  have h := (((hasDerivAt_id' a).const_sub 1).const_mul q).add (hasDerivAt_k ρ q b hab)
  unfold NumericalReductions.Gcrit
  refine h.congr_deriv ?_
  unfold dGcdaS
  ring

/-- `∂_a PhiN5 = dPhidaS` where `b ≠ a` (field `phigam`; chain rule through
`e0crit = q + k`, `Gcrit = q (1 − a) + k`). -/
theorem hasDerivAt_PhiN5_a (ρ q b c : ℝ) {a : ℝ} (hab : b - a ≠ 0) :
    HasDerivAt (fun a => NumericalReductions.PhiN5 ρ a b c q) (dPhidaS ρ q a b c) a := by
  have hid := hasDerivAt_id' a
  have hk := hasDerivAt_k ρ q b hab
  have hE := hk.const_add q
  have hG := ((hid.const_sub 1).const_mul q).add hk
  have h := (((hE.pow 2).div_const 2).add (hG.mul_const (1 - b - c))).sub
    (((hG.const_add ρ).add (hid.const_mul q)).mul ((hid.const_sub 1).sub hE))
  unfold NumericalReductions.PhiN5 NumericalReductions.e0crit NumericalReductions.Gcrit
  refine h.congr_deriv ?_
  unfold dPhidaS NumericalReductions.e0crit NumericalReductions.Gcrit
  simp only [Pi.sub_apply, Pi.add_apply, Nat.cast_ofNat]
  ring

/-- **The mean value step** (`φ_bd`, `γ_bd`): if `f′ ∈ [m, M]` on the segment
between `x` and `y` (either order), then `f(y) − f(x) = c (y − x)` with `c ∈ [m, M]`. -/
theorem exists_mul_of_deriv_bounds {f f' : ℝ → ℝ} {x y m M : ℝ}
    (hd : ∀ z ∈ uIcc x y, HasDerivAt f (f' z) z) (hb : ∀ z ∈ uIcc x y, m ≤ f' z ∧ f' z ≤ M) :
    ∃ c ∈ Icc m M, f y - f x = c * (y - x) := by
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨ξ, hξ, hfξ⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz => (hd z (Icc_subset_uIcc hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Icc_subset_uIcc (Ioo_subset_Icc_self hz)))
    refine ⟨f' ξ, hb ξ (Icc_subset_uIcc (Ioo_subset_Icc_self hξ)), ?_⟩
    rw [hfξ, div_mul_cancel₀ _ (sub_ne_zero.2 hxy.ne')]
  · exact ⟨f' x, hb x left_mem_uIcc, by ring⟩
  · obtain ⟨ξ, hξ, hfξ⟩ := exists_hasDerivAt_eq_slope f f' hxy
      (fun z hz => (hd z (Icc_subset_uIcc' hz)).continuousAt.continuousWithinAt)
      (fun z hz => hd z (Icc_subset_uIcc' (Ioo_subset_Icc_self hz)))
    refine ⟨f' ξ, hb ξ (Icc_subset_uIcc' (Ioo_subset_Icc_self hξ)), ?_⟩
    rw [hfξ]
    field_simp [sub_ne_zero.2 hxy.ne]
    ring

/-- **Identity (X2)**: at the
symmetric critical point `(e¹_*, p*_S)` (Lemma D.1 `lem:uniqueSSpp`), `G_crit = 0` and `Φ = 0` for
**every** `b ≠ e¹_*` and `c` (`N7b.Gc_pS`, `N7b.PhiA_pS` are the instances `b = E1B`, `c = E0B` at
`δ = 0`). -/
theorem crit_zero {ρ : ℝ} (hρ : 0 < ρ) {b c : ℝ} (hb : b - (critS ρ).1 ≠ 0) :
    NumericalReductions.Gcrit ρ (critS ρ).1 b (pStarS ρ) = 0 ∧
      NumericalReductions.PhiN5 ρ (critS ρ).1 b c (pStarS ρ) = 0 := by
  have hc : Symmetric.IsCritical ρ (critS ρ).1 (critS ρ).2.1 (pStarS ρ) := (critS_spec hρ).1
  obtain ⟨he0, h1, h2⟩ := hc.eqs (pStarS_lt_one hρ)
  set P := pStarS ρ
  set a := (critS ρ).1
  have hG : NumericalReductions.Gcrit ρ a b P = 0 := by
    unfold NumericalReductions.Gcrit Asymmetric.F1A
    field_simp
    linear_combination h1 + 2 * (1 - a) * he0
  have he : NumericalReductions.e0crit ρ a b P = P * a := by
    have : NumericalReductions.e0crit ρ a b P = NumericalReductions.Gcrit ρ a b P + P * a := by
      unfold NumericalReductions.e0crit NumericalReductions.Gcrit; ring
    rw [this, hG, zero_add]
  refine ⟨hG, ?_⟩
  unfold NumericalReductions.PhiN5
  rw [hG, he, ← he0]
  linear_combination h1 / 2 - h2 / 2

/-- `G_crit` along the branch (`N7b.Gc = e⁰_c − q a`) is `NumericalReductions.Gcrit` at the
branch state where `b ≠ a`. -/
theorem Gc_eq_Gcrit {ρ q : ℝ} (hba : E1B ρ q - E1A ρ q ≠ 0) :
    Gc ρ q = NumericalReductions.Gcrit ρ (E1A ρ q) (E1B ρ q) q := by
  unfold Gc e0c e0cN NumericalReductions.Gcrit Asymmetric.F1A
  field_simp
  ring

/-- **`Φ′` in two forms**: `N7b.PhiD` (through `e⁰_c`, `(e⁰_c)′`) is `F234.dPhiS` (through
`e0crit`, `∂ k`) at the branch state where `b ≠ a` (`e⁰_c = e0crit`, `(e⁰_c)′ = 1 + kD`). -/
theorem PhiD_eq_dPhiS {ρ q : ℝ} (hba : E1B ρ q - E1A ρ q ≠ 0) :
    PhiD ρ q = dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) := by
  have e1 : slopeAS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = slopeA ρ q := rfl
  have e2 : slopeBS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = N7b.slopeB ρ q := rfl
  have e3 : slope0BS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = N7b.slope0B ρ q := rfl
  rw [dPhiS, e1, e2, e3]
  unfold PhiD e0c e0cD e0cND e0cN
  generalize slopeA ρ q = a1, N7b.slopeB ρ q = b1, N7b.slope0B ρ q = c1
  generalize E1A ρ q = a, E1B ρ q = b, E0B ρ q = c at hba ⊢
  unfold dPhiDual GcritD kD sigQD sigQ NumericalReductions.e0crit NumericalReductions.Gcrit
    Asymmetric.F1A
  field_simp
  ring

end PieceX

open PieceX

/-! ## 5. Piece X -/

/-- **Piece X** (N7(b) near `ρ_x`, Proposition 8 `nprop:alleq` / Lemma F.3
`nlem:mixing` (iv)): a `ρ_x` piece gives `N7b.RhoXCert ρ` at every `ρ > 0` of the box. The fields
of `RhoXData` at the true states: piece R for `plo < p*_S ≤ phi`; the S tube
(E1-S) on `[0, p*_S)` and the A tube (`priorInTubeA`) on `[0, phi]` for the cube points; the sign
field for `q ≠ p*_{BA}` (true slopes, `pK_gt`); the state forms; identity (X2) and the mean value
theorem in `a` for `φ_bd`, `γ_bd`. -/
theorem rhoXPiece : RhoXPieceStatement := by
  intro K cS pmaxS θS TA u0 u pK plo phi XL Xtl XR h ℓ kl kh fl fh gl gh Hl Hh φl φh γl γh dl dh
    σl σh Ql Qh hX ρ hρK hρ
  have hI := hX.ineqs
  have hρA := hX.subA hρK
  obtain ⟨hplo0, hplophi, hphi1, hρlo, hρhi⟩ := hI.pS_loc ρ hρK
  obtain ⟨hu00, hu0u, huplo, hpKu, hpKok⟩ := hI.pts ρ hρK
  obtain ⟨hXLtl, hXtlR, hXR0, hh0, hℓ0, hXtl⟩ := hI.poly_shape
  obtain ⟨hkl, hfl, hdh⟩ := hI.signs ρ hρK
  have hP0 := pStarS_pos hρ
  -- piece R: `plo < p*_S ≤ phi`
  have hploP : plo ρ < pStarS ρ :=
    (N7bT.rhoSq ρ hρ (plo ρ) ⟨hplo0, hplophi.trans hphi1⟩).2 hρlo
  have hPphi : pStarS ρ ≤ phi ρ := not_lt.1 fun hlt => by
    have := (N7bT.rhoSq ρ hρ (phi ρ) ⟨hplo0.trans hplophi, hphi1⟩).1 hlt
    linarith
  have huP : u ρ < pStarS ρ := huplo.trans hploP
  -- the true states in the cubes: S on `[0, p*_S)` (E1-S), A on `[0, phi]` (piece A)
  have hcS : ∀ q ∈ Ico 0 (pStarS ρ), ∀ i, |(stS4 ρ q - cS.Z q ρ) i| ≤ θS ρ :=
    fun q hq i => (hX.validS ρ hρK hρ).2 q hq i
  have hcA : ∀ q ∈ Icc 0 (phi ρ), ∀ i, |(stA ρ q - TA.c.Z q ρ) i| ≤ TA.θ' ρ := fun q hq =>
    stA_cube priorInTubeA hX.validA hρA hρ ⟨hq.1, hq.2.trans (hX.pmax_le ρ hρK)⟩
      (hq.2.trans_lt hphi1)
  -- `D > 0` where the C⁰ parts of the two cubes separate
  have hDpos : ∀ q ∈ Ico 0 (pStarS ρ), θS ρ + TA.θ' ρ < cS.Z q ρ 0 - TA.c.Z q ρ 0 →
      0 < D ρ q := by
    intro q hq hlt
    have h1 := abs_le.1 (hcS q hq 0)
    have h2 := abs_le.1 (hcA q ⟨hq.1, hq.2.le.trans hPphi⟩ 0)
    have e1 : (stS4 ρ q - cS.Z q ρ) 0 = E1S ρ q - cS.Z q ρ 0 := rfl
    have e2 : (stA ρ q - TA.c.Z q ρ) 0 = E1A ρ q - TA.c.Z q ρ 0 := rfl
    rw [e1] at h1
    rw [e2] at h2
    rw [D_eq]
    linarith [h1.1, h2.2]
  -- the field `dD` at the true states on `[u0, p*_S)`
  have hdD : ∀ q ∈ Ico (u0 ρ) (pStarS ρ),
      E0B ρ q - q * E1B ρ q < 0 ∧ slopeS ρ q - slopeA ρ q < 0 ∧
        (u ρ ≤ q → dl ρ ≤ slopeS ρ q - slopeA ρ q ∧ slopeS ρ q - slopeA ρ q ≤ dh ρ ∧
          σl ρ ≤ sigSD ρ q ∧ sigSD ρ q ≤ σh ρ ∧ Ql ρ ≤ QJ ρ q ∧ QJ ρ q ≤ Qh ρ) := by
    intro q hq
    have hq0 : 0 ≤ q := hu00.le.trans hq.1
    have hd := hI.dD ρ hρK q ⟨hq.1, hq.2.le.trans hPphi⟩ _ _ (hcS q ⟨hq0, hq.2⟩)
      (hcA q ⟨hq0, hq.2.le.trans hPphi⟩)
    simp only [add_sub_center] at hd
    exact hd
  -- the field `coeffs` at the true states on `[pK, phi]`
  have hcoef : ∀ q ∈ Icc (pK ρ) (phi ρ), 0 ≤ q →
      E0B ρ q - q * E1B ρ q < 0 ∧ 0 < E1B ρ q - E1A ρ q ∧ 0 < Zq ρ q ∧
        kl ρ ≤ dsdv ρ q ∧ dsdv ρ q ≤ kh ρ ∧
        fl ρ ≤ dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) ∧
        dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) ≤ fh ρ ∧
        gl ρ ≤ GcD ρ q ∧ GcD ρ q ≤ gh ρ ∧
        ∀ S ∈ Icc 0 ((phi ρ - u ρ) * (-dl ρ) * h), Hl ρ ≤ Hc ρ q S ∧ Hc ρ q S ≤ Hh ρ := by
    intro q hq hq0
    have hc := hI.coeffs ρ hρK q hq _ (hcA q ⟨hq0, hq.2⟩)
    simp only [add_sub_center] at hc
    exact hc
  -- off `p*_{BA}` (`F^p = 0` there), and `p*_{BA} < pK`
  have hFp : ∀ q, E0B ρ q - q * E1B ρ q < 0 → q ≠ pStarA ρ := fun q hq =>
    PieceV1.ne_pStarA_of_Fp hρ hq.ne
  have hpKA : pStarA ρ < pK ρ := by
    by_contra hle
    exact hFp _ (hcoef (pStarA ρ) ⟨not_lt.1 hle, (pStarA_lt_pStarS hρ).le.trans hPphi⟩
      (pStarA_pos hρ).le).1 rfl
  have hpK0 : 0 < pK ρ := (pStarA_pos hρ).trans hpKA
  have hdl : dl ρ < 0 := by
    have := (hdD (u ρ) ⟨hu0u.le, huP⟩).2.2 le_rfl
    linarith [this.1, this.2.1]
  have hSmax : (pStarS ρ - u ρ) * (-dl ρ) * h ≤ (phi ρ - u ρ) * (-dl ρ) * h :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hh0.le
  -- `φ_bd`, `γ_bd` at `p*_S`: identity (X2) and the mean value theorem in `a`
  have hPK : pStarS ρ ∈ Icc (pK ρ) (phi ρ) := ⟨hpKu.trans huP.le, hPphi⟩
  have hcP := hcA (pStarS ρ) ⟨hP0.le, hPphi⟩
  have hbaP := (hcoef (pStarS ρ) hPK hP0.le).2.1
  have hpg := hI.phigam ρ hρK (pStarS ρ) ⟨hploP.le, hPphi⟩ _ hcP
  simp only [add_sub_center] at hpg
  -- `e¹_*` within `θ_S` of the S centre at `p*_S`: left limit of the S tube (`lem:SalltoSS`)
  have heS : |(critS ρ).1 - cS.Z (pStarS ρ) ρ 0| ≤ θS ρ := by
    have hl := (sym_branch oneDimStableManifoldStatement hρ).2.1
    have hc : Tendsto (fun q => cS.Z q ρ 0) (𝓝[<] pStarS ρ) (𝓝 (cS.Z (pStarS ρ) ρ 0)) :=
      (hX.derivS ρ (pStarS ρ) 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto (hl.sub hc).abs ?_
    filter_upwards [Ioo_mem_nhdsLT hP0] with q hq
    exact hcS q ⟨hq.1.le, hq.2⟩ 0
  have hS0 := abs_le.1 heS
  have hA0 := abs_le.1 (hcP 0)
  have e2 : (stA ρ (pStarS ρ) - TA.c.Z (pStarS ρ) ρ) 0 = E1A ρ (pStarS ρ) - TA.c.Z (pStarS ρ) ρ 0 :=
    rfl
  rw [e2] at hA0
  have hseg : ∀ a ∈ uIcc (critS ρ).1 (E1A ρ (pStarS ρ)),
      0 < E1B ρ (pStarS ρ) - a ∧
        φl ρ ≤ dPhidaS ρ (pStarS ρ) a (E1B ρ (pStarS ρ)) (E0B ρ (pStarS ρ)) ∧
        dPhidaS ρ (pStarS ρ) a (E1B ρ (pStarS ρ)) (E0B ρ (pStarS ρ)) ≤ φh ρ ∧
        γl ρ ≤ dGcdaS ρ (pStarS ρ) a (E1B ρ (pStarS ρ)) ∧
        dGcdaS ρ (pStarS ρ) a (E1B ρ (pStarS ρ)) ≤ γh ρ := by
    intro a ha
    refine hpg a ?_
    rcases mem_uIcc.1 ha with h' | h'
    · exact ⟨(min_le_left _ _).trans (by linarith), h'.2.trans (le_max_of_le_right (by linarith))⟩
    · exact ⟨(min_le_right _ _).trans (by linarith), h'.2.trans (le_max_of_le_left (by linarith))⟩
  have hb0 : E1B ρ (pStarS ρ) - (critS ρ).1 ≠ 0 := (hseg _ left_mem_uIcc).1.ne'
  have hφ : ∃ c ∈ Icc (φl ρ) (φh ρ),
      PhiA ρ (pStarS ρ) = c * (E1A ρ (pStarS ρ) - (critS ρ).1) := by
    obtain ⟨c, hc, hce⟩ := exists_mul_of_deriv_bounds
      (f := fun a => NumericalReductions.PhiN5 ρ a (E1B ρ (pStarS ρ)) (E0B ρ (pStarS ρ)) (pStarS ρ))
      (fun z hz => hasDerivAt_PhiN5_a ρ _ _ _ (hseg z hz).1.ne')
      (fun z hz => ⟨(hseg z hz).2.1, (hseg z hz).2.2.1⟩)
    refine ⟨c, hc, ?_⟩
    rw [(crit_zero hρ (c := E0B ρ (pStarS ρ)) hb0).2, sub_zero] at hce
    exact hce
  have hγ : ∃ c ∈ Icc (γl ρ) (γh ρ),
      Gc ρ (pStarS ρ) = c * (E1A ρ (pStarS ρ) - (critS ρ).1) := by
    obtain ⟨c, hc, hce⟩ := exists_mul_of_deriv_bounds
      (f := fun a => NumericalReductions.Gcrit ρ a (E1B ρ (pStarS ρ)) (pStarS ρ))
      (fun z hz => hasDerivAt_Gcrit_a ρ _ _ (hseg z hz).1.ne')
      (fun z hz => ⟨(hseg z hz).2.2.2.1, (hseg z hz).2.2.2.2⟩)
    refine ⟨c, hc, ?_⟩
    rw [(crit_zero hρ (c := 0) hb0).1, sub_zero] at hce
    rw [Gc_eq_Gcrit hbaP.ne']
    exact hce
  refine ⟨u0 ρ, u ρ, pK ρ, XL, Xtl, XR, h, ℓ, kl ρ, kh ρ, fl ρ, fh ρ, gl ρ, gh ρ, Hl ρ, Hh ρ,
    φl ρ, φh ρ, γl ρ, γh ρ, dl ρ, dh ρ, σl ρ, σh ρ, Ql ρ, Qh ρ,
    { u0_pos := hu00
      u0_lt := hu0u
      u_lt := huP
      D_ne := fun q hq => (hDpos q ⟨hq.1, hq.2.trans_lt (hu0u.trans huP)⟩
        (hI.D_pos_low ρ hρK q hq)).ne'
      D_neg_deriv := fun q hq => by
        rw [tslopeA_eq (hFp q (hdD q hq).1)]
        exact (hdD q hq).2.1
      D_u_pos := hDpos (u ρ) ⟨hu00.le.trans hu0u.le, huP⟩ (hI.D_u_pos ρ hρK)
      pK_gt := hpKA
      pK_le := hpKu
      pK_ok := fun ε _ hεle => by
        have h1 : (pStarS ρ - u ρ) * (-dl ρ) ≤ (phi ρ - u ρ) * (-dl ρ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have h2 : (phi ρ - u ρ) * (-dl ρ) * XL ≤ ε * XL :=
          mul_le_mul_of_nonpos_right (hεle.trans h1) (by linarith)
        have e : (phi ρ - u ρ) * (-dl ρ) * (-XL) = -((phi ρ - u ρ) * (-dl ρ) * XL) := by ring
        rw [e] at hpKok
        linarith
      N4 := fun q hq => (hcoef q ⟨hq.1, hq.2.trans hPphi⟩ (hpK0.le.trans hq.1)).2.2.1
      kl_pos := hkl
      k_bd := fun q hq => by
        obtain ⟨-, -, -, hk1, hk2, -⟩ := hcoef q ⟨hq.1, hq.2.trans hPphi⟩ (hpK0.le.trans hq.1)
        exact ⟨hk1, hk2⟩
      fl_pos := hfl
      f_bd := fun q hq => by
        obtain ⟨-, hba, -, -, -, hf1, hf2, -⟩ :=
          hcoef q ⟨hq.1, hq.2.trans hPphi⟩ (hpK0.le.trans hq.1)
        rw [PhiD_eq_dPhiS hba.ne']
        exact ⟨hf1, hf2⟩
      g_bd := fun q hq => by
        obtain ⟨-, -, -, -, -, -, -, hg1, hg2, -⟩ :=
          hcoef q ⟨hq.1, hq.2.trans hPphi⟩ (hpK0.le.trans hq.1)
        exact ⟨hg1, hg2⟩
      H_bd := fun q hq S hS =>
        (hcoef q ⟨hq.1, hq.2.trans hPphi⟩ (hpK0.le.trans hq.1)).2.2.2.2.2.2.2.2.2 S
          ⟨hS.1, hS.2.trans hSmax⟩
      φ_bd := hφ
      γ_bd := hγ
      dD_bd := fun q hq => by
        have hd := hdD q ⟨hu0u.le.trans hq.1, hq.2⟩
        rw [tslopeA_eq (hFp q hd.1)]
        exact ⟨(hd.2.2 hq.1).1, (hd.2.2 hq.1).2.1⟩
      dh_neg := hdh
      σ_bd := fun q hq => by
        have hd := (hdD q ⟨hu0u.le.trans hq.1, hq.2⟩).2.2 hq.1
        exact ⟨hd.2.2.1, hd.2.2.2.1⟩
      Q_bd := fun q hq => by
        have hd := (hdD q ⟨hu0u.le.trans hq.1, hq.2⟩).2.2 hq.1
        exact ⟨hd.2.2.2.2.1, hd.2.2.2.2.2⟩
      XL_lt := hXLtl
      Xtl_lt := hXtlR
      XR_neg := hXR0
      h_pos := hh0
      ℓ_pos := hℓ0
      Xtl_eq := hXtl
      top := hI.top ρ hρK
      left1 := hI.left1 ρ hρK
      left2 := fun q hq => hI.left2 ρ hρK q ⟨hq.1, hq.2.trans hPphi⟩
      right := hI.right ρ hρK
      GMc := hI.GMc ρ hρK
      J := hI.J ρ hρK }⟩

end

end RevealingRR.N7bT
