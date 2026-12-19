import RevealingRR.F234PropZ

/-!
# F2–F4, piece D: the state form of `η`, `Φ′` along the branch, Lemma C, the split of N5

Exactly the piece-D statements of `F234Interface.lean` §5:
* `etaState : EtaStateStatement` (D1, `rfl`);
* `dPhiDeriv : DPhiDerivStatement` (D2, chain rule on `PhiN5` along the lower branch);
* `lemmaC : LemmaCStatement` (D3, Lemma C);
* `n5Split : N5SplitStatement` (D4, back to `hN5`, `hN5_low`, `hN5_hi` of Lemma F.3 (i)
  `nlem:mixing`).

The stable-manifold hypothesis of the branch lemmas is discharged by
`oneDimStableManifoldStatement` (`SMProof.lean`). Lemma P (`1/8 < p*_{BA}`) is piece B's
`lemmaP` (`F234PropZ.lean`).
-/

namespace RevealingRR.F234

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Tube

/-- **D1**: `N7a.etaP` (H_g; the `η` of the proof of Proposition 8,
`nprop:alleq`) is its state form `etaPS` at the branch state; definitional. -/
theorem etaState : EtaStateStatement := fun _ _ => rfl

/-- **D2**: on the lower asymmetric branch, `q ∈ [0, p*_{BA})`, the N5
function `Φ_A = PhiN5` at the branch state (Lemma F.3 (i) `nlem:mixing`) has the right
derivative `dPhiS`, i.e. `dPhiDual` with the slopes `F/F^p`. Chain rule on `PhiN5`
(`e0crit = p + σ/(b − a)`, `Gcrit = p (1 − a) + σ/(b − a)`, `σ = F^{1,A}(a, b, ·, p)`), with the
branch derivatives `N7b.hasDeriv_E1A`, `hasDeriv_E1B`, `hasDeriv_E0B` at the regular belief `q` and
`b − a > 0` (Proposition 6 `prop:e1Ae1B`; `D4ii.xA_bounds`). -/
theorem dPhiDeriv : DPhiDerivStatement := by
  intro ρ hρ q hq
  have hSM := oneDimStableManifoldStatement
  have hq1 : q < 1 := hq.2.trans (pStarA_lt_one hρ)
  have hreg : N7b.RegPt ρ q := ⟨hq.1, hq1, hq.2.ne⟩
  have ha := N7b.hasDeriv_E1A hSM hρ hreg
  have hb := N7b.hasDeriv_E1B hSM hρ hreg
  have hc := N7b.hasDeriv_E0B hSM hρ hreg
  have hba : E1B ρ q - E1A ρ q ≠ 0 := (sub_pos.2 (D4ii.xA_bounds hSM hρ hq.1 hq1).1).ne'
  have hid : HasDerivWithinAt (fun x : ℝ => x) 1 (Ici 0) q := (hasDerivAt_id' q).hasDerivWithinAt
  -- `σ^{1,A} = F^{1,A}(a, b, ·, p)` along the branch, then `k = σ/(b − a)`
  have hσ := ((ha.pow 2).const_mul (1 / 2 : ℝ)).sub
    (((hid.mul hb).const_add ρ).mul (ha.const_sub 1))
  have hk := hσ.div (hb.sub ha) hba
  -- `e0crit = p + k`, `Gcrit = p (1 − a) + k`
  have he := hid.add hk
  have hG := (hid.mul (ha.const_sub 1)).add hk
  have h := (((he.pow 2).div_const 2).add (hG.mul ((hb.const_sub 1).sub hc))).sub
    (((hG.const_add ρ).add (hid.mul ha)).mul ((ha.const_sub 1).sub he))
  unfold PhiA NumericalReductions.PhiN5 NumericalReductions.e0crit NumericalReductions.Gcrit
    Asymmetric.F1A
  refine h.congr_deriv ?_
  -- the slopes of `dPhiS` are the branch slopes (definitional), then pure algebra in `(a, b, c)`
  have e1 : slopeAS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = slopeA ρ q := rfl
  have e2 : slopeBS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = N7b.slopeB ρ q := rfl
  have e3 : slope0BS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q) = N7b.slope0B ρ q := rfl
  rw [dPhiS, e1, e2, e3]
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Pi.div_apply]
  generalize slopeA ρ q = a1, N7b.slopeB ρ q = b1, N7b.slope0B ρ q = c1
  generalize E1A ρ q = a, E1B ρ q = b, E0B ρ q = c
  unfold dPhiDual GcritD kD sigQD sigQ NumericalReductions.e0crit NumericalReductions.Gcrit
    Asymmetric.F1A
  simp only [show (2 : ℕ) - 1 = 1 from rfl, pow_one, Nat.cast_ofNat]
  ring

/-- **D3, Lemma C**: for
`ρ ∈ (0, 0.1707]` with `Δ_I > 0` (`prop:IR`), `σ^{1,A}(0) > 0` and `Φ′ > 0` on `[0, 1/8]`
(`F4LowAt`), and `Φ > 0` on `[1/8, 19/20]` (`F4HighAt`), the N5 function of Lemma F.3 (i)
(`nlem:mixing`) is positive on `(0, 19/20]`. `Φ(0) > 0` is `N7a.PhiA_zero_pos`; on
`[0, 1/8] ⊆ [0, p*_{BA})` (Lemma P) `Φ` is continuous and strictly increasing by D2
(`strictMonoOn_of_deriv_pos`). -/
theorem lemmaC : LemmaCStatement := by
  intro ρ hρ hρ1 hlow hhigh hI p hp
  have hP8 := lemmaP ρ hρ (by linarith)
  have h0 : 0 < PhiA ρ 0 := N7a.PhiA_zero_pos hρ hI hlow.1
  rcases lt_or_ge p (1 / 8) with hp8 | hp8
  · have hd : ∀ q ∈ Icc (0 : ℝ) (1 / 8),
        HasDerivWithinAt (PhiA ρ) (dPhiS ρ q (E1A ρ q) (E1B ρ q) (E0B ρ q)) (Ici 0) q :=
      fun q hq => dPhiDeriv ρ hρ q ⟨hq.1, hq.2.trans_lt hP8⟩
    have hcont : ContinuousOn (PhiA ρ) (Icc 0 (1 / 8)) := fun q hq =>
      (hd q hq).continuousWithinAt.mono Icc_subset_Ici_self
    have hmono : StrictMonoOn (PhiA ρ) (Icc 0 (1 / 8)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 8)) hcont fun q hq => ?_
      rw [interior_Icc] at hq
      rw [((hd q (Ioo_subset_Icc_self hq)).hasDerivAt (Ici_mem_nhds hq.1)).deriv]
      exact hlow.2 q (Ioo_subset_Icc_self hq)
    exact h0.trans (hmono (left_mem_Icc.2 (by norm_num)) ⟨hp.1.le, hp8.le⟩ hp.1)
  · exact hhigh p ⟨hp8, hp.2⟩

/-- **D4**: the merged N5 gives
`hN5` and, with `Δ_I > 0` on `(0, 0.1706]` (`hN3`, `prop:IR`), `hN5_low`, because
`p*_S < 19/20` (`D4ii.pStarS_lt_19_20`); `F4HighAt` gives `hN5_hi` (the input of Lemma F.3 (i)
`nlem:mixing`) because `1/8 < p*_{BA} < p*_S` (Lemma P; Proposition 7 `prop:compSS`). -/
theorem n5Split : N5SplitStatement := by
  intro hM hhigh hN3
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ hI p hp
    have hρ0 : 0 < ρ := by linarith [hρ.1]
    exact hM ρ ⟨hρ0, hρ.2⟩ hI p ⟨hp.1, (hp.2.trans (D4ii.pStarS_lt_19_20 hρ0)).le⟩
  · intro ρ hρ p hp
    exact hM ρ ⟨hρ.1, by linarith [hρ.2]⟩ (hN3 ρ ⟨hρ.1, by linarith [hρ.2]⟩) p
      ⟨hp.1, (hp.2.trans (D4ii.pStarS_lt_19_20 hρ.1)).le⟩
  · intro ρ hρ p hp
    have h8 := lemmaP ρ hρ.1 (by linarith [hρ.2])
    exact hhigh ρ hρ p ⟨(h8.trans (pStarA_lt_pStarS hρ.1)).le.trans hp.1, hp.2⟩

end RevealingRR.F234
