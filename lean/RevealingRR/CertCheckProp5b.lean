import RevealingRR.TubeDataProp5b

/-!
# The certificate for the footnote to Proposition 5 `prop:1peff` in Lean: `Prop5Footnote.Data_prop5b.Certificate`

The certificate of the footnote to Proposition 5 (`prop:1peff`; `TubeDataProp5b.lean`,
`Prop5FootnoteCert.lean`). Both of its fields, `qu` (`QU (2/3) > 0`) and `qw` (`QW (2/3) ≥ 0`),
quantify over **all** `ρ > 0` (`Ioi 0`) on the A tube of design (a), so a kernel check needs the
chart `s = 1/(1 + ρ)`: `s · QU` and `QW / s` are polynomials on the closed chart box. The chart
glue `CertCheckFamChart.lean` has no theorem for these two faces, so here both fields
enter `dataProp5b` as explicit hypotheses, each exactly the field's `Prop`; they are proved in
`CertCheckChartProp5b.lean`, and `CertCheckProp5bFull.lean` gives the version with no hypothesis.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.Prop5Footnote RevealingRR.Prop5Footnote.Data_prop5b

/-- **The data certificate for the footnote to Proposition 5 `prop:1peff`**
(`Prop5Footnote.Data_prop5b.Certificate`) from its two fields, the hypotheses `hqu`, `hqw` (each the field's statement
verbatim; unbounded `ρ`). -/
theorem dataProp5b
    (hqu : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 < QU phi ρ (state ρ p δ))
    (hqw : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 ≤ QW phi (state ρ p δ)) :
    Prop5Footnote.Data_prop5b.Certificate where
  qu := hqu
  qw := hqw

end RevealingRR.CertInLean
