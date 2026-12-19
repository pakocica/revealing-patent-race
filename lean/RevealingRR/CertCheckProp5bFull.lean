import RevealingRR.CertCheckChartProp5b

/-!
# The certificate for the footnote to Proposition 5 `prop:1peff` in Lean, with no hypothesis: `CertInLean.dataProp5bFull`

The certificate of the footnote to Proposition 5 (`prop:1peff`; data `TubeDataProp5b.lean`, use
`Prop5FootnoteCert.lean`), `Prop5Footnote.Data_prop5b.Certificate`, as a plain Lean theorem. Both
fields quantify over all `ρ > 0` on the A tube of design (a); they are proved in
`CertCheckChartProp5b.lean` in the chart `s = 1/(1 + ρ)` (`FamProp5b.qu_of`, `qw_of`: the z-form
identities and the bounded goals checked by affine arithmetic with `decide +kernel`). The
version with the two fields as hypotheses is
`CertInLean.dataProp5b` (`CertCheckProp5b.lean`).
-/

namespace RevealingRR.CertInLean

/-- **The data certificate for the footnote to Proposition 5 `prop:1peff`, proved in Lean**
(`Prop5Footnote.Data_prop5b.Certificate`): `QU (2/3) > 0` and `QW (2/3) ≥ 0` on the A tube of design (a)
for every `ρ > 0`, checked by the kernel (no external certificate, no hypothesis). -/
theorem dataProp5bFull : Prop5Footnote.Data_prop5b.Certificate :=
  ⟨CertCheck.ChartProp5b.qu_field, CertCheck.ChartProp5b.qw_field⟩

end RevealingRR.CertInLean
