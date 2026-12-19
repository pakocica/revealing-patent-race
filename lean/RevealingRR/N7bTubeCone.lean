import RevealingRR.N7bTubeInterface

/-!
# N7(b) by tubes, piece C: the cone certificate from polynomial tube inequalities

`N7b.ConeData` is used verbatim. Interface `N7bTubeInterface.lean` §2
(`HcS`, `WcMVTS`), §3 (`SepIneq`, `CJuncIneq`, `CRegionIneq`, `CMVTIneq`; `F234.SigmaZeroIneq`),
§4 (`ConePiece`), §5 (`ConePieceStatement`).

`N7b.ConeCert ρ` is the certificate that `N7b.no_rand_of_cone` turns into N7(b) just above `ρ_I`
(part of the proof of Proposition 8 `nprop:alleq`, via Lemma F.3 (iv) `nlem:mixing`). Here it
comes from tube inequalities, with the integration-free choice `p₁ = p̄`, `V⁰_M ≡ V⁰_S(p̄)`:
* piece A of F2–F4 (`F234.priorInTubeS`, `F234.priorInTubeA`) puts both branch states in their
  tubes (`p ≤ p*_S ≤ p_max,S ≤ p_max,A`);
* `SepIneq` and `D = E¹_S − E^{1,A}_A` (`F234.D_eq`): `D > 0` below `lo`, `D < 0` above `hi`; with
  `hi < 1/8 < p*_{BA}` (Lemma P, `F234.lemmaP`, `ρ ≤ 2`) this is `D < 0` on `[p*_{BA}, p*_S]`, and
  every zero `p̄ ∈ [0, p*_{BA})` lies in `[lo, hi]`, so `p̄ > 0`;
* `CJuncIneq` at the true states (`x 0 = y 0` is `D(p̄) = 0`) gives the junction fields
  `slack_pos`, `entry`, `GM_curve`; `CRegionIneq` gives `N4` (and `N4_curve`) through the F3
  algebra `F234.n4_of_M`, and both ends of `GM_cone` (`G_M` is affine in the slack);
* `CMVTIneq` gives `cone`: by the mean value theorem and F2–F4 D2 (`F234.dPhiDeriv`),
  `(Φ(q) − Φ(0))/q = Φ′(ξ) = dPhiS(ξ)` for some `ξ ∈ (0, q)`, so `Wc ρ m q = WcMVTS ρ m q ξ` at the
  two branch states (`Wc_eq_mvt`; `Hc`, `dsdv` are `HcS`, `dsdvS` at the state by definition);
* `deriv` holds on the singleton `Icc p̄ p̄` for any derivative (`hasDerivWithinAt_Icc_self`);
* `F234.SigmaZeroIneq` at `p = 0` gives `σ^{1,A}(0) > 0`.
-/

namespace RevealingRR.N7bT

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234 RevealingRR.N7b

/-- **A derivative within a singleton is arbitrary** (`ConeData.deriv` with
`p₁ = p̄`): `{x}` has no accumulation point. -/
theorem hasDerivWithinAt_Icc_self (f : ℝ → ℝ) (f' x : ℝ) : HasDerivWithinAt f f' (Icc x x) x := by
  rw [Icc_self]
  refine HasFDerivWithinAt.of_not_accPt ?_
  rw [accPt_iff_nhds]
  push Not
  exact ⟨univ, univ_mem, fun y hy => hy.2⟩

/-- **`ConeData.cone` in mean-value form** (interface `WcMVTS`): on the lower
branch, `0 < q < p*_{BA}`, the cone function `Wc ρ m q` of `N7b.ConeData` equals `WcMVTS` at the
branch states at `q` and at some `ξ ∈ (0, q)`. Mean value theorem on `Φ_A` (the N5 function of
Lemma F.3 (i) `nlem:mixing`) with its derivative `dPhiS` from F2–F4 D2 (`F234.dPhiDeriv`);
`dsdv`, `Hc` are `dsdvS`, `HcS` at the state by definition. -/
theorem Wc_eq_mvt {ρ m q : ℝ} (hρ : 0 < ρ) (hq : 0 < q) (hqA : q < pStarA ρ) :
    ∃ ξ ∈ Ioo 0 q, Wc ρ m q = WcMVTS ρ m q ξ (stA ρ q) (stA ρ ξ) := by
  have hd : ∀ x ∈ Icc 0 q,
      HasDerivWithinAt (PhiA ρ) (dPhiS ρ x (E1A ρ x) (E1B ρ x) (E0B ρ x)) (Ici 0) x :=
    fun x hx => dPhiDeriv ρ hρ x ⟨hx.1, hx.2.trans_lt hqA⟩
  have hcont : ContinuousOn (PhiA ρ) (Icc 0 q) := fun x hx =>
    (hd x hx).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (PhiA ρ)
    (fun x => dPhiS ρ x (E1A ρ x) (E1B ρ x) (E0B ρ x)) hq hcont
    fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivAt (Ici_mem_nhds hx.1)
  refine ⟨ξ, hξ, ?_⟩
  rw [sub_zero] at hξeq
  unfold Wc WcMVTS
  rw [← hξeq]
  rfl

/-- **Piece C** (N7(b) just above `ρ_I` in the proof of Proposition 8 `nprop:alleq`,
Lemma F.3 (iv) `nlem:mixing`): a certified cone piece gives `N7b.ConeCert ρ` verbatim at
every `ρ > 0` of the piece, with `p₁ = p̄`, `m = m(ρ)`, `V⁰_M = fun _ => V⁰_S(p̄)`. Premises:
piece A (`priorInTubeS`, `priorInTubeA`; `p*_S ≤ p_max,S ≤ p_max,A` by the tubes' `crit` fields
and `pmax_le`); Lemma P (`lemmaP`, `ρ ≤ 2`) with `hi < 1/8`; `SepIneq`, `CJuncIneq`,
`CRegionIneq` with `n4_of_M`, `CMVTIneq` with `Wc_eq_mvt` (D2), `SigmaZeroIneq` with
`sigmaI_eq`. -/
theorem conePiece : ConePieceStatement := by
  intro K TS TA m lo hi hK ρ hρK hρ
  have hρS := hK.subS hρK
  have hρA := hK.subA hρK
  have hpS := pStarS_le_pmax hK.validS hρS hρ
  have hpm := hK.pmax_le ρ hρK
  have hpAm := pStarA_le_pmax hK.validA hρA hρ
  have hS1 := pStarS_lt_one hρ
  have hAS := pStarA_lt_pStarS hρ
  have h8 : 1 / 8 < pStarA ρ := lemmaP ρ hρ (hK.rho_le ρ hρK)
  have hhi := hK.hi_lt ρ hρK
  have hlo := hK.lo_pos ρ hρK
  have hθS := (hK.validS.2.consts ρ hρS).1
  have hθA := (hK.validA.2.consts ρ hρA).1
  -- `SepIneq` at the true states: the sign of `D` below `lo` and above `hi`
  have hsep : ∀ p ∈ Icc 0 (pStarS ρ), (p < lo ρ → 0 < D ρ p) ∧ (hi ρ < p → D ρ p < 0) := by
    intro p hp
    have cS := abs_lt_of_sqDist_lt hθS.le (stS_ball priorInTubeS hK.validS hρS hρ hp) 0
    have cA := abs_lt_of_sqDist_lt hθA.le (stA_ball priorInTubeA hK.validA hρA hρ
      ⟨hp.1, hp.2.trans (hpS.trans hpm)⟩ (hp.2.trans_lt hS1)) 0
    have e1 : stS ρ p 0 = E1S ρ p := rfl
    have e2 : stA ρ p 0 = E1A ρ p := rfl
    rw [e1] at cS
    rw [e2] at cA
    have h := hK.sep ρ hρK p ⟨hp.1, hp.2.trans hpS⟩
    rw [D_eq]
    exact ⟨fun hl => by linarith [h.1 hl, cS.1, cA.2], fun hh => by linarith [h.2 hh, cS.2, cA.1]⟩
  refine ⟨fun q hq => (hsep q ⟨(pStarA_pos hρ).le.trans hq.1, hq.2⟩).2 (by linarith [hq.1]),
    ?_, ?_⟩
  · -- `σ^{1,A}(0) > 0` (`SigmaZeroIneq`)
    have cA := stA_cube priorInTubeA hK.validA hρA hρ (p := 0)
      ⟨le_rfl, (pStarA_pos hρ).le.trans hpAm⟩ zero_lt_one
    have h := hK.sigma ρ hρK _ cA
    simp only [add_sub_center] at h
    rw [← sigmaI_eq]
    exact h
  intro pb hpb hD
  -- the zero `p̄` lies in `[lo, hi]`
  have hpbS : pb ∈ Icc 0 (pStarS ρ) := ⟨hpb.1, (hpb.2.trans hAS).le⟩
  have hlopb : lo ρ ≤ pb := not_lt.1 fun h => ((hsep pb hpbS).1 h).ne' hD
  have hpbhi : pb ≤ hi ρ := not_lt.1 fun h => ((hsep pb hpbS).2 h).ne hD
  have hpb0 : 0 < pb := hlo.trans_le hlopb
  -- the A state in the cube on `[0, hi]` (`hi < 1/8 < p*_{BA} ≤ p_max,A`)
  have cubeA : ∀ q ∈ Icc 0 (hi ρ), ∀ i, |(stA ρ q - TA.c.Z q ρ) i| ≤ TA.θ' ρ := fun q hq =>
    stA_cube priorInTubeA hK.validA hρA hρ ⟨hq.1, by linarith [hq.2]⟩ (by linarith [hq.2])
  -- region fields (`CRegionIneq`): N4, and `G_M` at both ends of the slack range
  have hreg : ∀ q ∈ Icc 0 (hi ρ), 0 < Zq ρ q ∧ 0 < e0c ρ q - q * E1A ρ q ∧
      0 < e0c ρ q - q * E1A ρ q - m ρ * q * (1 + 1 / dsdv ρ q) := by
    intro q hq
    have h := hK.region ρ hρK q hq _ (cubeA q hq)
    simp only [add_sub_center] at h
    obtain ⟨hc, -, hM, hG0, hG1⟩ := h
    exact ⟨sub_pos.2 (n4_of_M (y := stA ρ q) (by linarith [hq.2]) hc hM), hG0, hG1⟩
  -- junction fields (`CJuncIneq` with `E¹_S(p̄) = E^{1,A}_A(p̄)`)
  have cS := stS_cube priorInTubeS hK.validS hρS hρ hpbS
  have hJ := hK.junc ρ hρK pb ⟨hlopb, hpbhi⟩ _ _ cS (cubeA pb ⟨hpb0.le, hpbhi⟩)
  simp only [add_sub_center] at hJ
  have hx : stS ρ pb 0 = stA ρ pb 0 := by
    change E1S ρ pb = E1A ρ pb
    rw [D_eq] at hD
    linarith
  obtain ⟨hJs, hJe, hJg⟩ := hJ hx
  have hIcc : ∀ q ∈ Icc pb pb, q = pb := fun q hq => le_antisymm hq.2 hq.1
  refine ⟨pb, m ρ, fun _ => V0S ρ pb, ?_⟩
  exact
    { p1_pos := hpb0
      p1_le := le_rfl
      m_pos := hK.m_pos ρ hρK
      term := rfl
      deriv := fun q hq => by rw [hIcc q hq]; exact hasDerivWithinAt_Icc_self _ _ _
      slack_pos := fun q hq => by rw [hIcc q hq]; exact hJs
      N4_curve := fun q hq => by
        rw [hIcc q hq]; exact Zq_pos_iff.1 (hreg pb ⟨hpb0.le, hpbhi⟩).1
      GM_curve := fun q hq => by rw [hIcc q hq]; exact hJg
      entry := hJe
      N4 := fun q hq => (hreg q ⟨hq.1, hq.2.trans hpbhi⟩).1
      cone := fun q hq => by
        have hqhi : q ≤ hi ρ := hq.2.trans hpbhi
        obtain ⟨ξ, hξ, hW⟩ := Wc_eq_mvt (m := m ρ) hρ hq.1 (by linarith)
        rw [hW]
        have h := hK.mvt ρ hρK q ⟨hq.1, hqhi⟩ ξ ⟨hξ.1.le, hξ.2.le⟩ _ _
          (cubeA q ⟨hq.1.le, hqhi⟩) (cubeA ξ ⟨hξ.1.le, by linarith [hξ.2]⟩)
        simp only [add_sub_center] at h
        exact h
      GM_cone := fun q hq S hS => by
        obtain ⟨-, h0, h1⟩ := hreg q ⟨hq.1, hq.2.trans hpbhi⟩
        rcases le_or_gt (1 + 1 / dsdv ρ q) 0 with hB | hB
        · have := mul_nonpos_of_nonneg_of_nonpos hS.1 hB
          linarith
        · have := mul_le_mul_of_nonneg_right hS.2 hB.le
          linarith }

end RevealingRR.N7bT
