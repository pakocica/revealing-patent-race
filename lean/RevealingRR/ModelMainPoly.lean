import RevealingRR.ModelMain
import RevealingRR.MainTheoremPoly

/-!
# Proposition 8 `nprop:alleq` for the game, from the certificates only

`Model.gameProp12_poly` is `Model.gameProp12`
(`ModelMain.lean`) with its two hypotheses discharged by the certificates:
* `F234.Prop12Conclusion` by `Unconditional.prop_alleq_poly` (`MainTheoremPoly.lean`);
* `F234.HN4w` (N4 for `ρ ∈ [0.1113, 0.1707]`, `p ∈ [0, 1/8]`, used for D‑LIP of the mixed path)
  by F3 of the F2–F4 certificate (`F234.f234 (F234.dataToCert … hex hth hf234)`, as in
  `RootBox.genHeadline_thr`).

The hypotheses are exactly those of `Unconditional.prop_alleq_poly`: the box certificates `hex`,
`hth`, `hf234`, the four N7(b) data certificates and the root‑box data certificate. Kept in its own
file so that `ModelMain.lean` does not depend on the certificate modules.
-/

namespace RevealingRR.Model

/-- **Proposition 8 (`nprop:alleq`) for the equilibria of the optional‑revelation game, from the
certificates** (`GameProp12Statement`): existence of a symmetric MPBE for every
`ρ > 0`, uniqueness on the pre‑revelation path and of the subgame values, and the classification
no revelation / mixed / instant revelation at `ρ_N ∈ (0.1113, 0.1114)`, `ρ_I ∈ (0.1706, 0.1707)`.
Hypotheses: the certificates of `Unconditional.prop_alleq_poly`. -/
theorem gameProp12_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12Statement :=
  gameProp12
    (F234.f234 (F234.dataToCert _ _ _ _ _ hex hth hf234) (hth.hN3_signs hex).1).2.2.2.2.2.2.2
    (Unconditional.prop_alleq_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

end RevealingRR.Model
