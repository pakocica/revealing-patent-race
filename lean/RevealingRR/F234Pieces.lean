import RevealingRR.F234Interface

/-!
# F2–F4: from a certified ρ-piece to the pointwise facts along the branch (piece C)

Interface: `F234Interface.lean` (`F2PieceStatement`, `F3PieceStatement`, `F4PieceStatement`).

The argument, at one `ρ` of a certified piece:
* the branch state at belief `p` lies in the open ball `|e − Z(p, ρ)| < θ′` of the tube (piece A:
  `PriorInTubeS` for `p ∈ [0, p*_S]`, `PriorInTubeA` for `p ∈ [0, p_max]`, `p < 1`), hence in
  the cube `|δ_i| ≤ θ′` (`TubeMain.abs_lt_of_sqDist_lt`), on which the certificate checks its
  inequality;
* the belief ranges fit: `p*_S ≤ p_max` and `p*_{BA} ≤ p_max` from the tube's `crit` field at the
  critical points (`critS_spec`, `critA_spec`; Lemma D.1 `lem:uniqueSSpp`, Lemma E.1
  `lem:uniqueSS1p`), and `1/8 < p*_{BA} < p*_S` (Lemma P, piece B; Proposition 7 `prop:compSS`);
* three algebraic reductions turn the certified sign
  conditions into the slope facts; the remaining facts are the state forms by definition (`slopeA`,
  `PhiA`) or by piece D1 (`etaP = etaPS`).

Pieces A (`PriorInTubeS`, `PriorInTubeA`), B (`LemmaPStatement`) and D1 (`EtaStateStatement`) enter
as hypotheses, as `TubeAtZero.atZeroA_of` did.

Main results: `f2PieceStatement_of`, `f3PieceStatement_of`, `f4PieceStatement_of`.
-/

namespace RevealingRR.F234

open Set RevealingRR.MainTheorem RevealingRR.Tube

/-! ## 1. Ball ⇒ cube, and the belief ranges of a certified tube -/

/-- **Ball ⇒ cube**: if
`|x − z| < θ` then `δ = x − z` satisfies `|δ_i| ≤ θ`. -/
theorem cube_of_ball {m : ℕ} {x z : Fin m → ℝ} {θ : ℝ} (hθ : 0 ≤ θ) (h : sqDist x z < θ ^ 2) :
    ∀ i, |(x - z) i| ≤ θ := fun i =>
  abs_le.2 ⟨(abs_lt_of_sqDist_lt hθ h i).1.le, (abs_lt_of_sqDist_lt hθ h i).2.le⟩

/-- `p*_S ≤ p_max` for a certified symmetric tube: its `crit` field at the symmetric critical point
(Lemma D.1 `lem:uniqueSSpp`, `critS_spec`). -/
theorem pStarS_le_pmax {T : CTube 2} (hT : T.Valid symS) {ρ : ℝ} (hρJ : ρ ∈ T.J) (hρ : 0 < ρ) :
    pStarS ρ ≤ T.pmax ρ :=
  (hT.2.crit ρ hρJ ![(critS ρ).1, (critS ρ).2.1] (critS ρ).2.2 (critS_spec hρ)).1

/-- `p*_{BA} ≤ p_max` for a certified asymmetric tube: its `crit` field at the asymmetric critical
point (Lemma E.1 `lem:uniqueSS1p`, `critA_spec`). -/
theorem pStarA_le_pmax {T : CTube 3} (hT : T.Valid symA) {ρ : ℝ} (hρJ : ρ ∈ T.J) (hρ : 0 < ρ) :
    pStarA ρ ≤ T.pmax ρ :=
  (hT.2.crit ρ hρJ ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1] (critA ρ).2.2.2
    (critA_spec hρ)).1

/-- **The symmetric branch state in the open tube** (piece A1, `PriorInTubeS`; Proposition 2
`prop:uniqeq`), at every `p ∈ [0, p*_S]`. -/
theorem stS_ball (hPS : PriorInTubeS) {T : CTube 2} (hT : T.Valid symS) {ρ : ℝ} (hρJ : ρ ∈ T.J)
    (hρ : 0 < ρ) {p : ℝ} (hp : p ∈ Icc 0 (pStarS ρ)) :
    sqDist (stS ρ p) (T.c.Z p ρ) < T.θ' ρ ^ 2 :=
  hPS T.J T.c T.pmax T.θ₀ T.μ T.θ' T.R hT.1 hT.2 ρ hρJ hρ p hp

/-- **The asymmetric branch state in the open tube** (piece A2, `PriorInTubeA`; Proposition 4
`prop:uniqeq1p`), at every `p ∈ [0, p_max]`, `p < 1`. -/
theorem stA_ball (hPA : PriorInTubeA) {T : CTube 3} (hT : T.Valid symA) {ρ : ℝ} (hρJ : ρ ∈ T.J)
    (hρ : 0 < ρ) {p : ℝ} (hp : p ∈ Icc 0 (T.pmax ρ)) (hp1 : p < 1) :
    sqDist (stA ρ p) (T.c.Z p ρ) < T.θ' ρ ^ 2 :=
  hPA T.J T.c T.pmax T.θ₀ T.μ T.θ' T.R hT.1 hT.2 ρ hρJ hρ p hp hp1

/-- **The symmetric branch state in the cube**: for `p ∈ [0, p*_S]`, `stS ρ p − Z_S(p, ρ)` lies in
the cube of radius `θ′` (`stS_ball`, `cube_of_ball`). -/
theorem stS_cube (hPS : PriorInTubeS) {T : CTube 2} (hT : T.Valid symS) {ρ : ℝ} (hρJ : ρ ∈ T.J)
    (hρ : 0 < ρ) {p : ℝ} (hp : p ∈ Icc 0 (pStarS ρ)) :
    ∀ i, |(stS ρ p - T.c.Z p ρ) i| ≤ T.θ' ρ :=
  cube_of_ball (hT.2.consts ρ hρJ).1.le (stS_ball hPS hT hρJ hρ hp)

/-- **The asymmetric branch state in the cube**: for `p ∈ [0, p_max]`, `p < 1`,
`stA ρ p − Z_A(p, ρ)` lies in the cube of radius `θ′` (`stA_ball`, `cube_of_ball`). -/
theorem stA_cube (hPA : PriorInTubeA) {T : CTube 3} (hT : T.Valid symA) {ρ : ℝ} (hρJ : ρ ∈ T.J)
    (hρ : 0 < ρ) {p : ℝ} (hp : p ∈ Icc 0 (T.pmax ρ)) (hp1 : p < 1) :
    ∀ i, |(stA ρ p - T.c.Z p ρ) i| ≤ T.θ' ρ :=
  cube_of_ball (hT.2.consts ρ hρJ).1.le (stA_ball hPA hT hρJ hρ hp hp1)

/-- `Z + (x − Z) = x`: the cube point `δ = x − Z` gives back the state. -/
theorem add_sub_center {m : ℕ} (z x : Fin m → ℝ) : z + (x - z) = x := by abel

/-! ## 2. The algebraic reductions -/

/-- **(bD) ⇒ `D′ < 0`** (N2, `nlem:crossingPoint`): with
`F^p_S = (1 − p)(e⁰ − p e¹) > 0` and `F^p_A = (1 − p)(c − p b) > 0`,
`F¹_S/F^p_S − F^{1,A}/F^p_A = (bD)/((1 − p)(e⁰ − p e¹)(c − p b))`, so (bD) `< 0` gives
`slopeS − slopeA < 0`. -/
theorem slope_sub_neg_of_bD {ρ p : ℝ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} (hp : p < 1)
    (h1 : 0 < x 1 - p * x 0) (h2 : 0 < y 2 - p * y 1) (hD : bDS ρ p x y < 0) :
    Symmetric.F1 ρ (x 0) (x 1) p / Symmetric.Fp ρ (x 0) (x 1) p -
      Asymmetric.F1A ρ (y 0) (y 1) (y 2) p / Asymmetric.Fp ρ (y 0) (y 1) (y 2) p < 0 := by
  unfold bDS at hD
  have hq : 0 < 1 - p := by linarith
  unfold Symmetric.Fp Asymmetric.Fp
  rw [div_sub_div _ _ (by positivity) (by positivity)]
  apply div_neg_of_neg_of_pos _ (by positivity)
  have e : Symmetric.F1 ρ (x 0) (x 1) p * ((1 - p) * (y 2 - p * y 1)) -
      (1 - p) * (x 1 - p * x 0) * Asymmetric.F1A ρ (y 0) (y 1) (y 2) p =
      (1 - p) * (Symmetric.F1 ρ (x 0) (x 1) p * (y 2 - p * y 1) -
        Asymmetric.F1A ρ (y 0) (y 1) (y 2) p * (x 1 - p * x 0)) := by ring
  rw [e]
  exact mul_neg_of_pos_of_neg hq hD

/-- **(bJ) ⇒ (J2)** (the junction condition of Proposition 8 `nprop:alleq`): with
`e⁰ − p e¹ > 0`, `(1 − p)·F¹_S/F^p_S = F¹_S/(e⁰ − p e¹)`, so (bJ) `> 0` gives
`b − e¹ < (1 − p)·slopeS`. -/
theorem j2_of_bJ {ρ p : ℝ} {x : Fin 2 → ℝ} {y : Fin 3 → ℝ} (hp : p < 1)
    (h1 : 0 < x 1 - p * x 0) (hJ : 0 < bJS ρ p x y) :
    y 1 - x 0 < (1 - p) * (Symmetric.F1 ρ (x 0) (x 1) p / Symmetric.Fp ρ (x 0) (x 1) p) := by
  unfold bJS at hJ
  have hq : 0 < 1 - p := by linarith
  unfold Symmetric.Fp
  rw [show (1 - p) * (Symmetric.F1 ρ (x 0) (x 1) p / ((1 - p) * (x 1 - p * x 0)))
      = Symmetric.F1 ρ (x 0) (x 1) p / (x 1 - p * x 0) by field_simp]
  rw [lt_div_iff₀ h1]
  linarith

/-- **`M > 0` ⇒ N4** (N4 of Proposition 12 `prop:charmix`): with `c − p b > 0`,
`(1 − p)·F^{1,A}/F^p = F^{1,A}/(c − p b)`, so
`M = F^{1,A} − (b − a)(c − p b) > 0` gives `b − a < (1 − p)·slopeA`. -/
theorem n4_of_M {ρ p : ℝ} {y : Fin 3 → ℝ} (hp : p < 1) (h2 : 0 < y 2 - p * y 1)
    (hM : 0 < MS ρ p y) :
    y 1 - y 0 < (1 - p) * (Asymmetric.F1A ρ (y 0) (y 1) (y 2) p /
      Asymmetric.Fp ρ (y 0) (y 1) (y 2) p) := by
  unfold MS at hM
  have hq : 0 < 1 - p := by linarith
  unfold Asymmetric.Fp
  rw [show (1 - p) * (Asymmetric.F1A ρ (y 0) (y 1) (y 2) p / ((1 - p) * (y 2 - p * y 1)))
      = Asymmetric.F1A ρ (y 0) (y 1) (y 2) p / (y 2 - p * y 1) by field_simp]
  rw [lt_div_iff₀ h2]
  linarith

/-- `D = E¹_S − E^{1,A}_A` (`D = V^{1,A}_A − V^1_S` with `V = 1 − E`). -/
theorem D_eq (ρ p : ℝ) : D ρ p = E1S ρ p - E1A ρ p := by
  simp only [D, V1A, V1S]
  ring

/-- `σ^{1,A}(0) = a²/2 − ρ(1 − a)` (`Tube.sigmaI` is `F^{1,A}` at `p = 0`). -/
theorem sigmaI_eq (ρ A B : ℝ) : sigmaI ρ A B = A ^ 2 / 2 - ρ * (1 - A) := by
  simp only [sigmaI, Asymmetric.F1A]
  ring

/-! ## 3. Piece C2: F2 (`nlem:crossingPoint`, junction (J2)) -/

/-- **C2** (N2, Lemma F.1 `nlem:crossingPoint`, and (J2) of Proposition 8
`nprop:alleq`): a certified F2 piece gives `F2At ρ`. (F2-a) on `[1/8, p*_S]`: both states in their
open tubes (`p ≤ p*_S ≤ p_max,S ≤ p_max,A`), so
`D = E¹_S − E^{1,A}_A < Z_{S,0} + θ_S − Z_{A,0} + θ_A ≤ 0` (`DNegIneq`; strict from the open ball).
(F2-b) on `[0, 1/8]` (`1/8 < p*_{BA} < p*_S`, Lemma P and Proposition 7 `prop:compSS`):
(bP), (bD), (bJ) at the true states (`F2bIneq`) and the identities `slope_sub_neg_of_bD`,
`j2_of_bJ`. Pieces A and B enter as hypotheses. -/
theorem f2PieceStatement_of (hPS : PriorInTubeS) (hPA : PriorInTubeA) (hP : LemmaPStatement) :
    F2PieceStatement := by
  intro K TS TA hK ρ hρK hρ hρ1
  have hρS := hK.subS hρK
  have hρA := hK.subA hρK
  have hpS := pStarS_le_pmax hK.validS hρS hρ
  have hpm := hK.pmax_le ρ hρK
  have hS1 := pStarS_lt_one hρ
  have h8 : 1 / 8 < pStarS ρ := (hP ρ hρ (by linarith)).trans (pStarA_lt_pStarS hρ)
  refine ⟨fun p hp => ?_, fun p hp => ?_⟩
  · -- (F2-a): `D < 0` on `[1/8, p*_S]`
    have hp0 : (0 : ℝ) ≤ p := by linarith [hp.1]
    have cS := abs_lt_of_sqDist_lt (hK.validS.2.consts ρ hρS).1.le
      (stS_ball hPS hK.validS hρS hρ ⟨hp0, hp.2⟩) 0
    have cA := abs_lt_of_sqDist_lt (hK.validA.2.consts ρ hρA).1.le
      (stA_ball hPA hK.validA hρA hρ ⟨hp0, hp.2.trans (hpS.trans hpm)⟩ (by linarith [hp.2])) 0
    have hneg := hK.dNeg ρ hρK p ⟨hp.1, hp.2.trans hpS⟩
    have e1 : stS ρ p 0 = E1S ρ p := rfl
    have e2 : stA ρ p 0 = E1A ρ p := rfl
    rw [e1] at cS
    rw [e2] at cA
    rw [D_eq]
    linarith [cS.2, cA.1]
  · -- (F2-b): `slopeS − slopeA < 0` and (J2) on `[0, 1/8]`
    have hpS' : p ≤ pStarS ρ := by linarith [hp.2]
    have cS := stS_cube hPS hK.validS hρS hρ ⟨hp.1, hpS'⟩
    have cA := stA_cube hPA hK.validA hρA hρ ⟨hp.1, hpS'.trans (hpS.trans hpm)⟩
      (by linarith [hp.2])
    have h := hK.f2b ρ hρK p hp (stS ρ p - TS.c.Z p ρ) (stA ρ p - TA.c.Z p ρ) cS cA
    simp only [add_sub_center] at h
    obtain ⟨hbP1, hbP2, hbD, hbJ⟩ := h
    have hp1 : p < 1 := by linarith [hp.2]
    exact ⟨slope_sub_neg_of_bD (x := stS ρ p) (y := stA ρ p) hp1 hbP1 hbP2 hbD,
      j2_of_bJ (x := stS ρ p) (y := stA ρ p) hp1 hbP1 hbJ⟩

/-! ## 4. Piece C3: F3 (N4 weakened, H_g) -/

/-- **C3** (N4 of Proposition 12 `prop:charmix`, and
the hazard barrier H_g of Proposition 8 `nprop:alleq`): a certified F3 piece gives `F3At ρ`. On
`[0, 1/8]` (`1/8 < p*_{BA} ≤ p_max`, Lemma P and the tube's `crit` field) the A state is in the
cube; `N4Ineq` and `n4_of_M` give N4 (`slopeA = F^{1,A}/F^p` at the state, by definition);
`EtaIneq` and piece D1 (`etaP = etaPS` at the state) give `etaP > 0`. Pieces A, B, D1 enter as
hypotheses. -/
theorem f3PieceStatement_of (hPA : PriorInTubeA) (hP : LemmaPStatement)
    (hD1 : EtaStateStatement) : F3PieceStatement := by
  intro K TA hK ρ hρK hρ hρ1 p hp
  have hρA := hK.subA hρK
  have h8 := hP ρ hρ (by linarith)
  have hpA := pStarA_le_pmax hK.validA hρA hρ
  have hp1 : p < 1 := by linarith [hp.2]
  have cA := stA_cube hPA hK.validA hρA hρ ⟨hp.1, by linarith [hp.2]⟩ hp1
  have h4 := hK.n4 ρ hρK p hp _ cA
  have he := hK.eta ρ hρK p hp _ cA
  simp only [add_sub_center] at h4 he
  refine ⟨n4_of_M (y := stA ρ p) hp1 h4.1 h4.2, ?_⟩
  rw [hD1]
  exact he

/-! ## 5. Piece C4: F4 (N5, Lemma F.3 (i) `nlem:mixing`) -/

/-- **C4, below `1/8`** (input of Lemma C, N5 of Lemma F.3 (i)
`nlem:mixing`): a certified F4-low piece gives `F4LowAt ρ`. At `p = 0` the A state is in the
cube (`0 < p*_{BA} ≤ p_max`), and `SigmaZeroIneq` with `sigmaI_eq` gives `σ^{1,A}(0) > 0`; on
`[0, 1/8]` (`1/8 < p*_{BA} ≤ p_max`, Lemma P) `DPhiIneq` gives `dPhiS > 0` at the state. -/
theorem f4LowAt_of (hPA : PriorInTubeA) (hP : LemmaPStatement) {K : Set ℝ} {TA : CTube 3}
    (hK : F4LowPiece K TA) {ρ : ℝ} (hρK : ρ ∈ K) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1707 / 10000) :
    F4LowAt ρ := by
  have hρA := hK.subA hρK
  have h8 := hP ρ hρ (by linarith)
  have hpA := pStarA_le_pmax hK.validA hρA hρ
  refine ⟨?_, fun p hp => ?_⟩
  · have cA := stA_cube hPA hK.validA hρA hρ (p := 0) ⟨le_rfl, (pStarA_pos hρ).le.trans hpA⟩
      zero_lt_one
    have h := hK.sigma ρ hρK _ cA
    simp only [add_sub_center] at h
    rw [← sigmaI_eq]
    exact h
  · have hp1 : p < 1 := by linarith [hp.2]
    have cA := stA_cube hPA hK.validA hρA hρ ⟨hp.1, by linarith [hp.2]⟩ hp1
    have h := hK.dphi ρ hρK p hp _ cA
    simp only [add_sub_center] at h
    exact h

/-- **C4, on `[1/8, 19/20]`** (N5 above `p*_S`, input `hN5_hi` of Lemma F.3 (i)
`nlem:mixing`): a certified F4-high piece gives `F4HighAt ρ`. For `p ≤ 19/20 ≤ p_max`,
`p < 1`, the A state is in the cube, `PhiIneq` gives `PhiN5 > 0` there, and `PhiA` is `PhiN5` at
the state by definition. No Lemma P is needed. -/
theorem f4HighAt_of (hPA : PriorInTubeA) {K : Set ℝ} {TA : CTube 3} (hK : F4HighPiece K TA)
    {ρ : ℝ} (hρK : ρ ∈ K) (hρ : 0 < ρ) : F4HighAt ρ := by
  intro p hp
  have hρA := hK.subA hρK
  have hpm := hK.pmax_ge ρ hρK
  have cA := stA_cube hPA hK.validA hρA hρ ⟨by linarith [hp.1], hp.2.trans hpm⟩
    (by linarith [hp.2])
  have h := hK.phi ρ hρK p hp _ cA
  simp only [add_sub_center] at h
  exact h

/-- **C4**: `F4PieceStatement` from pieces A and B (`f4LowAt_of`,
`f4HighAt_of`). -/
theorem f4PieceStatement_of (hPA : PriorInTubeA) (hP : LemmaPStatement) : F4PieceStatement :=
  ⟨fun _ _ hK _ hρK hρ hρ1 => f4LowAt_of hPA hP hK hρK hρ hρ1,
    fun _ _ hK _ hρK hρ => f4HighAt_of hPA hK hρK hρ⟩

end RevealingRR.F234
