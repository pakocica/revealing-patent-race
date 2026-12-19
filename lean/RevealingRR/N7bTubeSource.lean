import RevealingRR.N7bTubeInterface

/-!
# N7(b) by tubes, piece S: the source property from a whole-manifold tube

Interface `N7bTubeInterface.lean` §3 (`SourceDecIneq`), §4 (`SourcePiece`), §5
(`SourcePieceStatement`).

The statement is the source hypothesis `hN7b_source` of Proposition 8 (`nprop:alleq`) at one `ρ`: a
rest point `P` of the planar mixing system (`Φ(P) = 0`, `G_crit(P) > 0`), which is where a path
that never stops revealing would converge (Lemma F.3 (i) `nlem:mixing`), is a source with
the true slopes. The argument, at one `ρ` of a certified piece:
* piece A of F2–F4 (`F234.priorInTubeA`) puts the asymmetric state at `P ≤ 19/20 ≤ p_max < 1` in
  the cube of the tube (both branches; `F234.stA_cube`);
* the certified decision `SourceDecIneq` at that cube point: `Φ ≠ 0` contradicts `Φ(P) = 0`
  (`PhiA` is `PhiN5` at the state by definition), `G_crit ≤ 0` contradicts `G_crit(P) > 0`, so the
  third case holds: `c − P b ≠ 0`, i.e. `F^p ≠ 0`;
* hence `P ≠ p*_{BA}` (there the state is the critical point, `F^p = 0`: `D4ii.xA_crit`,
  `critA_spec`), so `TrueSlopes` is its first case (`F/F^p`), and `SourceCertG` at these slopes is
  `SourceCertGS` at the state (definitional).
-/

namespace RevealingRR.N7bT

open Set RevealingRR.MainTheorem RevealingRR.Tube RevealingRR.F234

/-- At the critical belief `p*_{BA}` the asymmetric state is the critical point, where
`F^p = (1 − p)(c − p b) = 0`; so `E^{0,B}_A − p E^{1,B}_A = 0` there (Lemma E.1
`lem:uniqueSS1p`, `critA_spec`; `D4ii.xA_crit`). -/
theorem E0B_sub_pStarA {ρ : ℝ} (hρ : 0 < ρ) :
    E0B ρ (pStarA ρ) - pStarA ρ * E1B ρ (pStarA ρ) = 0 := by
  have hc := critA_spec hρ
  have hfp := hc.fp
  have h1 : 0 < 1 - (critA ρ).2.2.2 := by linarith [hc.p_lt]
  have hb : E1B ρ (pStarA ρ) = (critA ρ).2.1 := by simp [E1B, D4ii.xA_crit]
  have hc0 : E0B ρ (pStarA ρ) = (critA ρ).2.2.1 := by simp [E0B, D4ii.xA_crit]
  rw [hb, hc0]
  unfold Asymmetric.Fp at hfp
  exact (mul_eq_zero.1 hfp).resolve_left h1.ne'

/-- **Piece S** (the source hypothesis `hN7b_source` of Proposition 8 `nprop:alleq`,
Lemma F.3 (i) `nlem:mixing`): a certified source piece gives `SourceAt ρ` at every `ρ > 0`
of the piece. Premises: piece A (`F234.priorInTubeA`, both branches, `P ≤ 19/20 ≤ p_max < 1`); the
decision `SourceDecIneq` at the true state; `F^p = 0` at `p*_{BA}` (`E0B_sub_pStarA`); the
definitional identities `slopeA = slopeAS`, `SourceCertG = SourceCertGS` at the state. -/
theorem sourcePiece : SourcePieceStatement := by
  intro K TA hK ρ hρK hρ P hP hΦ hG a1 b1 c1 hT
  have hρA := hK.subA hρK
  have hpm := hK.pmax_ge ρ hρK
  have hP1 : P < 1 := by linarith [hP.2]
  have cA := stA_cube priorInTubeA hK.validA hρA hρ ⟨hP.1.le, hP.2.trans hpm.1⟩ hP1
  have h := hK.dec ρ hρK P ⟨hP.1.le, hP.2⟩ _ cA
  simp only [add_sub_center] at h
  rcases h with h | h | ⟨hFp, -, hsrc⟩
  · exact absurd hΦ h
  · exact absurd hG (not_lt.2 h)
  · rcases hT with ⟨-, rfl, rfl, rfl⟩ | ⟨hPA, -⟩
    · exact hsrc
    · exact absurd (by rw [hPA]; exact E0B_sub_pStarA hρ) hFp

end RevealingRR.N7bT
