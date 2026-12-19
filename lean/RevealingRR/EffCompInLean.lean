import RevealingRR.EffComp
import RevealingRR.CertCheckExclusive
import RevealingRR.CertCheckThresholds
import RevealingRR.CertCheckF234
import RevealingRR.CertCheckOrbitFull
import RevealingRR.CertCheckStage2Full
import RevealingRR.CertCheckSrcncFull

/-!
# Effort comparison after a revelation, no hypotheses (Section 7.1; `fig:effcomp`)

`EffComp.effcomp_of_certs` with the six tube certificates replaced by their kernel-checked
theorems (`CertInLean.dataExclusive`, `dataThresholds`, `dataF234`, `dataOrbitFull`,
`dataStage2Full`, `dataSrcncFull`). Build target: `lake build RevealingRR.CertInLeanAll` (the
certificate modules are heavy; this module itself only applies them).
-/

set_option autoImplicit false

namespace RevealingRR.Unconditional

open Set RevealingRR.MainTheorem RevealingRR.CertInLean

/-- **Effort comparison after a revelation, all certificates checked in Lean** (Section 7.1, the
paragraph after Proposition 9 `prop:NRS`; Figure `fig:effcomp`; the sentence "Numerical
computation and a computer-assisted proof certified in Lean 4 … show that …"). Normalization
`a = v = 1`, `r = ρ`. For every research difficulty `ρ > 0` and every belief `p ∈ [0, p*_S)` that
firm `B` has had a breakthrough:
`E^{0,B}_A(p) < E⁰_S(p)` (revelation discourages a rival still in state 0) and
`E^{1,B}_A(p) > E¹_S(p)` (it encourages a rival already in state 1). Here `E¹_S`, `E⁰_S` are the
efforts of the symmetric private-information equilibrium (Problem 1 `prob:ODEsyme`, Proposition 2
`prop:uniqeq`) and `E^{1,B}_A`, `E^{0,B}_A` firm `B`'s efforts after firm `A` has revealed (Problem
S1 `prob:ODE1pe`: the lower branch of Proposition 4 `prop:uniqeq1p` below `p*_{BA}`, the critical
point at `p*_{BA}`, the upper branch of H0 above). -/
theorem effcomp_inLean {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ p ∈ Ico 0 (pStarS ρ), E0B ρ p < E0S ρ p ∧ E1S ρ p < E1B ρ p :=
  EffComp.effcomp_of_certs' dataExclusive dataThresholds dataF234 dataOrbitFull dataStage2Full
    dataSrcncFull hρ

/-- The same on the closed interval `[0, p*_S]` (at `p*_S` both games' efforts are compared at the
symmetric critical point). -/
theorem effcomp_closed_inLean {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ p ∈ Icc 0 (pStarS ρ), E1S ρ p < E1B ρ p ∧ E0B ρ p < E0S ρ p :=
  EffComp.effcomp_of_certs dataExclusive dataThresholds dataF234 dataOrbitFull dataStage2Full
    dataSrcncFull hρ

end RevealingRR.Unconditional
