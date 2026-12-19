import RevealingRR.WelfareEffExt
import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds

/-!
# Welfare: effort comparisons with complete information, no hypotheses (Section 7.4; `fig:ET`)

`WelfareEff.welfare_of_certs` (`ρ ≤ 1/2`) and `welfare10_of_certs` (`ρ ≤ 10`) with the two tube
certificates replaced by their kernel-checked
theorems (`CertInLean.dataExclusive`, `dataThresholds`). Build target:
`lake build RevealingRR.CertInLeanAll` (the certificate modules are heavy; this module itself only
applies them).
-/

set_option autoImplicit false

namespace RevealingRR.Unconditional

open Set RevealingRR.MainTheorem RevealingRR.CertInLean RevealingRR.WelfareEff
open RevealingRR.Model (pubProfile)

/-- **Welfare paragraph: the four effort comparisons, all certificates checked in Lean**
(Section 7.4, welfare, the paragraph before Figure `fig:ET`: "Private information slows the race
before the first breakthrough and speeds it up after it … both keep the leader's effort high … the higher effort
under complete information when neither or both firms have a breakthrough"). Normalization
`a = v = 1`, `r = ρ`. For every `ρ ∈ (0, 1/2]` (the range of the paper's welfare computations) and
every belief `p ∈ [0, p*_S]`, with `e^{kl}_C = (pubProfile ρ).e k l` the efforts of the
complete-information equilibrium (Proposition 1 `prop:pub`) and `E¹_S`, `E⁰_S` the symmetric
private-information efforts (Problem 1 `prob:ODEsyme`, Proposition 2 `prop:uniqeq`):

* `e¹⁰_C < E¹_S(p)`: a leader that does not know it is ahead works harder than a leader facing a
  rival known to be behind;
* `e⁰¹_C < E⁰_S(p)`: a firm that does not know it is behind works harder than one known to be
  behind;
* `E⁰_S(p) < e⁰⁰_C`: before any breakthrough effort is higher under complete information;
* `E¹_S(p) < e¹¹_C`: head to head effort is higher under complete information. -/
theorem welfare_efforts_inLean {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) :
    ∀ p ∈ Icc 0 (pStarS ρ),
      (pubProfile ρ).e 1 0 < E1S ρ p ∧ (pubProfile ρ).e 0 1 < E0S ρ p ∧
      E0S ρ p < (pubProfile ρ).e 0 0 ∧ E1S ρ p < (pubProfile ρ).e 1 1 :=
  welfare_pub_of_certs dataExclusive dataThresholds hρ hρ1

/-- The same for every solution of the complete-information effort system
(`CompleteInfo.EffortSystem`; unique by `EffortSystem.unique`). -/
theorem welfare_efforts_system_inLean {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : WelfareAt ρ :=
  welfare_of_certs dataExclusive dataThresholds hρ hρ1

/-- **The four effort comparisons for `ρ ∈ (0, 10]`**, all certificates checked in Lean
(Section 7.4, welfare; Figure `fig:ET`): `welfare_efforts_inLean` extended by the pieces W3–W6 of
`WelfareEffExt.lean`. Same objects, normalization and beliefs `p ∈ [0, p*_S]`. -/
theorem welfare_efforts10_inLean {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 10) :
    ∀ p ∈ Icc 0 (pStarS ρ),
      (pubProfile ρ).e 1 0 < E1S ρ p ∧ (pubProfile ρ).e 0 1 < E0S ρ p ∧
      E0S ρ p < (pubProfile ρ).e 0 0 ∧ E1S ρ p < (pubProfile ρ).e 1 1 :=
  welfare10_pub_of_certs dataExclusive dataThresholds hρ hρ1

end RevealingRR.Unconditional
