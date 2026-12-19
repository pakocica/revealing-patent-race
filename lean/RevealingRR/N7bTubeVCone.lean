import RevealingRR.N7bTubeRho

/-!
# N7(b) by tubes, pieces V1 and N: a certified ρ-piece gives `VConeCertReg`, resp. `D > 0`

Interface: `N7bTubeInterface.lean` §1.2 (`VConeData`,
`VConeCertReg`), §3 (`SepIneq`, `DPosIneq`, `VJuncIneq`, `VRegionIneq`), §4 (`VConePiece`,
`NoCandPiece`), §5 (`VConePieceStatement`, `NoCandPieceStatement`). Both are steps of N7(b), part of
the proof of Proposition 8 (`nprop:alleq`) through Lemma F.3 (`nlem:mixing`) (iv).

**V1**, at one `ρ > 0` of a certified v0-barrier piece:
* piece A (`F234.priorInTubeS`, `priorInTubeA`) puts both branch states in the open tubes for
  `p ≤ p*_S ≤ p_max,S ≤ p_max,A`, hence in the cubes on which the certificate checks;
* piece R (`lt_pStarS_iff`) with `ρ < ρ_S(hi)` gives `hi < p*_S`, so `SepIneq` gives
  `D(p*_S) < 0`, and every zero `p̄ ∈ [0, p*_S)` of `D` lies in `[lo, hi]`;
* on `[p_v, p̄]` the sign field `0 < sg·(c − qb)` gives `F^p ≠ 0` at the true state, hence
  `q ≠ p*_{BA}` (`F^p = 0` at the critical point, `ne_pStarA_of_Fp`): the region avoids `p*_{BA}`
  and the true slopes are Lean's `F/F^p`;
* there `crossVT = crossVS` at the state (`crossVT_eq`: `slackM_eq`, `GMT_eq_cone` and
  `k β (1 + 1/k) = β (k + 1)`), and the other fields of `VConeData` are the region and junction
  fields at the state by unfolding (junction: `E^{1,A}_A(p̄) = E^1_S(p̄)` from `D(p̄) = 0`).

**N**: piece A for both states, and piece R in the form `q ≤ p*_S ⟹ ρ ≤ ρ_S(q)`
(`le_rhoSq_of_le_pStarS`), so `DPosIneq` applies at every `p ∈ [0, p*_S]`.

Main results: `vconePiece` (`VConePieceStatement`), `noCandPiece` (`NoCandPieceStatement`).
-/

namespace RevealingRR.N7bT

open Set RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234 RevealingRR.N7b

/-! Helpers live in the sub-namespace `PieceV1` (no clash with lemmas of the parallel pieces). -/

namespace PieceV1

/-! ## 1. Off `p*_{BA}`: the sign field, the true slopes, the crossing rate in state form -/

/-- **`F^p = 0` at `p*_{BA}`** (Lemma E.1 `lem:uniqueSS1p`, `critA_spec`; `D4ii.xA_crit`): so a
belief `q` at which `c − q b ≠ 0` on the branch is not `p*_{BA}`. -/
theorem ne_pStarA_of_Fp {ρ q : ℝ} (hρ : 0 < ρ) (h : E0B ρ q - q * E1B ρ q ≠ 0) :
    q ≠ pStarA ρ := by
  rintro rfl
  have hc := critA_spec hρ
  have hfp := hc.fp
  have hp1 := hc.p_lt
  unfold Asymmetric.Fp at hfp
  apply h
  have e1 : E0B ρ (pStarA ρ) = (critA ρ).2.2.1 := by simp [E0B, D4ii.xA_crit]
  have e2 : E1B ρ (pStarA ρ) = (critA ρ).2.1 := by simp [E1B, D4ii.xA_crit]
  rw [e1, e2]
  have h1 : (1 - (critA ρ).2.2.2) ≠ 0 := by linarith
  exact (mul_eq_zero.1 hfp).resolve_left h1

/-- The true slope of `E^{1,B}_A` is Lean's `F^{1,B}/F^p` off `p*_{BA}`. -/
theorem tslopeB_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : tslopeB ρ q = slopeB ρ q := by
  simp [tslopeB, hq]

/-- `(v⁰_s)′` with the true slopes is Lean's `v0sD` off `p*_{BA}`. -/
theorem v0sDT_eq {ρ q : ℝ} (hq : q ≠ pStarA ρ) : v0sDT ρ q = v0sD ρ q := by
  simp only [v0sDT, e0cDT, e0cNDT, tslopeA_eq hq, tslopeB_eq hq, v0sD, e0cD, e0cND]

/-- **The crossing rate in state form** (the v0-barrier of N7(b), proof of
Proposition 8 `nprop:alleq` / Lemma F.3 `nlem:mixing` (iv)): off `p*_{BA}`, with `Z > 0` and
`b − a > 0` at the branch state, `crossVT = crossVS` at the state. On the barrier top the slack is
`s = k β` (`slackM_eq`, `β = m (q − p_v)`), so `G_M = e⁰_c − q a − s (1 + 1/k) =
e⁰_c − q a − β (k + 1)` (`GMT_eq_cone`). -/
theorem crossVT_eq {ρ m pv q : ℝ} (hq : q ≠ pStarA ρ)
    (hZ : 0 < ZqS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)) (hba : 0 < E1B ρ q - E1A ρ q) :
    crossVT ρ m pv q = crossVS ρ m pv q (E1A ρ q) (E1B ρ q) (E0B ρ q) := by
  have hZ' : Zq ρ q ≠ 0 := hZ.ne'
  have hk : dsdv ρ q ≠ 0 := div_ne_zero hba.ne' hZ'
  have hslack : slackMT ρ q (vTop ρ m pv q) = dsdv ρ q * (m * (q - pv)) := by
    rw [slackMT_eq hq, slackM_eq hZ' hba.ne']
    unfold vTop
    ring
  have hGM : GMT ρ q (vTop ρ m pv q) =
      e0c ρ q - q * E1A ρ q - m * (q - pv) * (dsdv ρ q + 1) := by
    rw [GMT_eq_cone (by rw [ZqT_eq hq]; exact hZ') hba.ne', hslack, dsdvT_eq hq]
    field_simp
  unfold crossVT FvT
  rw [hGM, hslack, v0sDT_eq hq]
  -- `crossVS` at the branch state is `crossVGS` with `dsdvGS = dsdv`, `v0sDGS = v0sD`,
  -- `e0cS = e0c`, `v0sS = v0s` (definitional)
  change _ = -(((1 - E1A ρ q) - (v0s ρ q + m * (q - pv))) ^ 2 / 2 +
      (e0c ρ q - q * E1A ρ q - (m * (q - pv)) * (dsdv ρ q + 1)) * (1 - E1B ρ q - E0B ρ q) -
      (ρ + (e0c ρ q - q * E1A ρ q - (m * (q - pv)) * (dsdv ρ q + 1)) + q * E1A ρ q) *
        (v0s ρ q + m * (q - pv))) -
    (v0sD ρ q + m) * ((1 - q) * (dsdv ρ q * (m * (q - pv))))
  simp only [e0M, V1A, V0B, vTop]

end PieceV1

open PieceR PieceV1

/-! ## 2. Piece V1 -/

/-- **Piece V1 (N7(b), proof of Proposition 8 `nprop:alleq` / Lemma F.3
`nlem:mixing` (iv))**: a certified v0-barrier piece gives `VConeCertReg ρ` at every `ρ > 0` of the
piece. Premises: piece A (`priorInTubeS`, `priorInTubeA`), piece R (`lt_pStarS_iff`), the tubes'
`crit` fields (`p*_S ≤ p_max`), `F^p = 0` at `p*_{BA}`, and `crossVT_eq`. -/
theorem vconePiece : VConePieceStatement := by
  intro K TS TA pv m lo hi sg hK ρ hρK hρ
  have hρS := hK.subS hρK
  have hρA := hK.subA hρK
  have hpS := pStarS_le_pmax hK.validS hρS hρ
  have hpm := hK.pmax_le ρ hρK
  have hS1 := pStarS_lt_one hρ
  have hpv0 := hK.pv_nonneg ρ hρK
  have hpvlo := hK.pv_lt ρ hρK
  have hlohi := hK.lo_le ρ hρK
  obtain ⟨hhi1, hhiρ⟩ := hK.hi_lt ρ hρK
  have hhi0 : 0 < hi ρ := by linarith
  -- piece R: `hi < p*_S`
  have hhiS : hi ρ < pStarS ρ := (lt_pStarS_iff ρ hρ (hi ρ) ⟨hhi0, hhi1⟩).2 hhiρ
  -- the sign of `D` from `SepIneq`, on `[0, p*_S]`
  have hDsep : ∀ p ∈ Icc 0 (pStarS ρ), (p < lo ρ → 0 < D ρ p) ∧ (hi ρ < p → D ρ p < 0) := by
    intro p hp
    have cS := abs_lt_of_sqDist_lt (hK.validS.2.consts ρ hρS).1.le
      (stS_ball priorInTubeS hK.validS hρS hρ hp) 0
    have cA := abs_lt_of_sqDist_lt (hK.validA.2.consts ρ hρA).1.le
      (stA_ball priorInTubeA hK.validA hρA hρ ⟨hp.1, hp.2.trans (hpS.trans hpm)⟩
        (hp.2.trans_lt hS1)) 0
    have hsep := hK.sep ρ hρK p ⟨hp.1, hp.2.trans hpS⟩
    have e1 : stS ρ p 0 = E1S ρ p := rfl
    have e2 : stA ρ p 0 = E1A ρ p := rfl
    rw [e1] at cS
    rw [e2] at cA
    rw [D_eq]
    exact ⟨fun h => by linarith [hsep.1 h, cS.1, cA.2], fun h => by linarith [hsep.2 h, cS.2, cA.1]⟩
  refine ⟨((hDsep _ ⟨(pStarS_pos hρ).le, le_rfl⟩).2 hhiS).ne, fun pb hpb hD => ?_⟩
  have hpbS : pb ≤ pStarS ρ := hpb.2.le
  have hlo : lo ρ ≤ pb := not_lt.1 fun h => ((hDsep pb ⟨hpb.1, hpbS⟩).1 h).ne' hD
  have hhi : pb ≤ hi ρ := not_lt.1 fun h => ((hDsep pb ⟨hpb.1, hpbS⟩).2 h).ne hD
  -- the region fields at the true state, on `[p_v, p̄]`
  have hR : ∀ q ∈ Icc (pv ρ) pb,
      0 < sg ρ * (E0B ρ q - q * E1B ρ q) ∧ 0 < E1B ρ q - E1A ρ q ∧
        0 < ZqS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) ∧
        (0 < q → 0 < crossVS ρ (m ρ) (pv ρ) q (E1A ρ q) (E1B ρ q) (E0B ρ q)) ∧
        0 < e0cS ρ q (E1A ρ q) (E1B ρ q) - q * E1A ρ q ∧
        0 < e0cS ρ q (E1A ρ q) (E1B ρ q) - q * E1A ρ q -
          m ρ * (q - pv ρ) * (dsdvS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) + 1) := by
    intro q hq
    have hq0 : 0 ≤ q := hpv0.trans hq.1
    have hq1 : q < 1 := (hq.2.trans hpbS).trans_lt hS1
    have cA := stA_cube priorInTubeA hK.validA hρA hρ
      ⟨hq0, (hq.2.trans hpbS).trans (hpS.trans hpm)⟩ hq1
    have h := hK.region ρ hρK q ⟨hq.1, hq.2.trans hhi⟩ _ cA
    simp only [add_sub_center] at h
    exact h
  -- the region avoids `p*_{BA}`
  have hne : ∀ q ∈ Icc (pv ρ) pb, q ≠ pStarA ρ := fun q hq =>
    ne_pStarA_of_Fp hρ fun h0 => by
      have := (hR q hq).1
      rw [h0, mul_zero] at this
      exact lt_irrefl 0 this
  -- the junction fields at the true states (`E^{1,A}_A(p̄) = E^1_S(p̄)`)
  have hpbR : pb ∈ Icc (pv ρ) pb := ⟨(hpvlo.trans_le hlo).le, le_rfl⟩
  have hpbA := hne pb hpbR
  have cS := stS_cube priorInTubeS hK.validS hρS hρ ⟨hpb.1, hpbS⟩
  have cA := stA_cube priorInTubeA hK.validA hρA hρ ⟨hpb.1, hpbS.trans (hpS.trans hpm)⟩
    (hpbS.trans_lt hS1)
  have hJ := hK.junc ρ hρK pb ⟨hlo, hhi⟩ _ _ cS cA
  simp only [add_sub_center] at hJ
  have hE : stS ρ pb 0 = stA ρ pb 0 := by
    have := D_eq ρ pb
    change E1S ρ pb = E1A ρ pb
    linarith
  obtain ⟨hJs, hJe, hJg⟩ := hJ hE
  refine ⟨pv ρ, m ρ, ⟨hpv0, hpvlo.trans_le hlo, hK.m_pos ρ hρK, ?_, hJe, ?_, fun q hq => ?_,
    fun q hq hq0 => ?_, fun q hq => (hR q hq).2.2.2.2.1, fun q hq => ?_⟩,
    fun h => hne _ h rfl⟩
  · rw [slackMT_eq hpbA]; exact hJs
  · rw [GMT_eq hpbA]; exact hJg
  · rw [ZqT_eq (hne q hq)]; exact (hR q hq).2.2.1
  · rw [crossVT_eq (hne q hq) (hR q hq).2.2.1 (hR q hq).2.1]; exact (hR q hq).2.2.2.1 hq0
  · rw [dsdvT_eq (hne q hq)]; exact (hR q hq).2.2.2.2.2

/-! ## 3. Piece N -/

/-- **Piece N (N7(b) "no junction candidate", proof of Proposition 8 `nprop:alleq` /
Lemma F.3 `nlem:mixing` (iv))**: a certified no-candidate piece gives `D > 0` on `[0, p*_S]` at
every `ρ > 0` of the piece. Premises: piece A for both states (`p ≤ p*_S ≤ p_max,S ≤ p_max,A`, the S
tube's `crit` field), piece R with the endpoint (`le_rhoSq_of_le_pStarS`: `p ≤ p*_S ⟹ ρ ≤ ρ_S(p)`,
so `DPosIneq` never needs the upper symmetric branch). -/
theorem noCandPiece : NoCandPieceStatement := by
  intro K TS TA hK ρ hρK hρ p hp
  have hρS := hK.subS hρK
  have hρA := hK.subA hρK
  have hpS := pStarS_le_pmax hK.validS hρS hρ
  have hpm := hK.pmax_le ρ hρK
  have hS1 := pStarS_lt_one hρ
  have cS := abs_lt_of_sqDist_lt (hK.validS.2.consts ρ hρS).1.le
    (stS_ball priorInTubeS hK.validS hρS hρ hp) 0
  have cA := abs_lt_of_sqDist_lt (hK.validA.2.consts ρ hρA).1.le
    (stA_ball priorInTubeA hK.validA hρA hρ ⟨hp.1, hp.2.trans (hpS.trans hpm)⟩
      (hp.2.trans_lt hS1)) 0
  have hor : p = 0 ∨ ρ ≤ Tube.rhoSq p := by
    rcases hp.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr (le_rhoSq_of_le_pStarS hρ h hp.2)
  have hpos := hK.dpos ρ hρK p ⟨hp.1, hp.2.trans hpS⟩ hor
  have e1 : stS ρ p 0 = E1S ρ p := rfl
  have e2 : stA ρ p 0 = E1A ρ p := rfl
  rw [e1] at cS
  rw [e2] at cA
  rw [D_eq]
  linarith [cS.1, cA.2]

end RevealingRR.N7bT
