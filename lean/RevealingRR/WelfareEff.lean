import RevealingRR.CertCheckWelfareEffW1
import RevealingRR.CertCheckWelfareEffW2

/-!
# Welfare: effort comparisons with complete information, `ρ ∈ (0, 1/2]` (Section 7.4; `fig:ET`)

The welfare paragraph of the paper (Section 7.4, the paragraph before Figure `fig:ET`):
"Private information slows the race before the first breakthrough and speeds it up after it. …
The firm ahead, facing a discouraged rival, slackens. Under private information, the leader does
not learn that it is ahead, and the rival does not learn that it is behind and keeps up its effort;
both keep the leader's effort high. … the higher effort under complete information when neither or
both firms have a breakthrough". `WelfareEff.welfare_of_certs` proves, for every `ρ ∈ (0, 1/2]`
(the range of the paper's welfare computations, `ρ ∈ [0.01, 0.5]`) and every `p ∈ [0, p*_S]`,

    e¹⁰_C < E¹_S(p),   e⁰¹_C < E⁰_S(p),   E⁰_S(p) < e⁰⁰_C,   E¹_S(p) < e¹¹_C,

from the two tube certificates it uses (`Data_thresholds`, `Data_exclusive`, kernel-checked theorems
in `CertInLeanAll`); `WelfareEffInLean.lean` plugs them in.

## The proof

`WelfareEffInterface.welfare_of_piece` on two pieces, with the fields proved by the kernel
(`CertCheckWelfareEffW1`, `W2`; affine arithmetic in `(τ, t)`, `τ = e¹¹_C`, `ρ = Rτ τ`):

| piece | `ρ` | S tube | `τ = e¹¹_C` |
|---|---|---|---|
| W1 | `(0, 1/7]` | `Sn` (`Data_thresholds`) | `[2/3, 0.7063]` |
| W2 | `[1/7, 1/2]` | design (a) `S` (`Data_exclusive`) | `[0.7062, 0.768]` |

No ODE is integrated in Lean and no new tube is needed.
-/

set_option autoImplicit false

namespace RevealingRR.WelfareEff

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.MainTheorem RevealingRR.CompleteInfo
open RevealingRR.Model (pubProfile)

/-- **The four effort comparisons from the two tube certificates** (Section 7.4, welfare; Figure
`fig:ET`): for every `ρ ∈ (0, 1/2]`, every solution of the complete-information effort system
(Proposition 1 `prop:pub`) and every `p ∈ [0, p*_S]`: `e¹⁰_C < E¹_S(p)`, `e⁰¹_C < E⁰_S(p)`,
`E⁰_S(p) < e⁰⁰_C`,
`E¹_S(p) < e¹¹_C`. -/
theorem welfare_of_certs (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : WelfareAt ρ := by
  rcases le_or_gt ρ (1 / 7) with h1 | h1
  · refine welfare_of_piece (K := Ioc 0 (1 / 7)) (tubeSn_valid hth) (fun _ h => h)
      (fun _ _ => rfl) ?_ CertCheck.WelfareEffW1.bracket CertCheck.WelfareEffW1.fields ρ ⟨hρ, h1⟩ hρ
    intro ρ hρK hρ τ hτ h11
    exact ⟨(e11_gt hρ h11 hτ (by norm_num) (by nlinarith)).le,
      (e11_lt hρ h11 hτ (by norm_num) (by nlinarith [hρK.2])).le⟩
  · refine welfare_of_piece (K := Icc (1 / 7) (1 / 2)) (tubeSex_valid hex) (fun _ h => h.1)
      (fun _ _ => rfl) ?_ CertCheck.WelfareEffW2.bracket CertCheck.WelfareEffW2.fields ρ
      ⟨h1.le, hρ1⟩ hρ
    intro ρ hρK hρ τ hτ h11
    exact ⟨(e11_gt hρ h11 hτ (by norm_num) (by nlinarith [hρK.1])).le,
      (e11_lt hρ h11 hτ (by norm_num) (by nlinarith [hρK.2])).le⟩

/-- **The same for the equilibrium of Proposition 1 `prop:pub`** `pubProfile ρ` (the unique
symmetric MPE of the complete-information race, `a = v = 1`): with
`e^{kl}_C = (pubProfile ρ).e k l`. -/
theorem welfare_pub_of_certs (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ p ∈ Icc 0 (pStarS ρ),
      (pubProfile ρ).e 1 0 < E1S ρ p ∧ (pubProfile ρ).e 0 1 < E0S ρ p ∧
      E0S ρ p < (pubProfile ρ).e 0 0 ∧ E1S ρ p < (pubProfile ρ).e 1 1 := by
  have hspec : IsSymMPE ρ (pubProfile ρ) :=
    Classical.epsilon_spec (exists_unique_isSymMPE hρ).exists
  obtain ⟨hP, he⟩ := (isSymMPE_iff hρ).1 hspec
  rw [he]
  exact welfare_of_certs hex hth hρ hρ1 _ _ _ _ (pubSystem_iff.1 hP)

end RevealingRR.WelfareEff
