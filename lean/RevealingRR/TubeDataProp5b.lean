import RevealingRR.TubeMain
import RevealingRR.Prop5Footnote

/-!
# Footnote to Proposition 5 `prop:1peff`: the certificate data

The statement of the certificate that discharges the two face conditions `QU φ > 0`,
`QW φ ≥ 0` of `Prop5Footnote.lean` for `φ = 2/3` and every `ρ > 0`: both hold on the cube
`|δ_i| ≤ θ′(ρ)` around the certified A tube of design (a) (`Tube.Data_exclusive.centerA`,
`J = Ioi 0`, chart `s = 1/(1 + ρ)`, `p_max = (53/100) s`, `θ′ = (49/100000) s^5`; the tube is
`Tube.Data_exclusive.Certificate.tubeA`). The namespace `RevealingRR.Prop5Footnote.Data_prop5b`
(`phi`, `state`, `Certificate`) is generated; do not edit it by hand. The proof that
the certificate gives the footnote is `Prop5FootnoteCert.lean`.
-/

set_option linter.style.longLine false

/- Generated file.  Do not edit.  Footnote to Proposition 5 (`prop:1peff`): the face conditions
   `QU`, `QW` of `Prop5Footnote.lean` on the certified A tube of design (a)
   (`Data_exclusive.centerA`, `ρ ∈ Ioi 0`). -/

namespace RevealingRR.Prop5Footnote.Data_prop5b

open Set RevealingRR.Tube

noncomputable section

/-- The weight `φ` of the cone (`Prop5Footnote.Uf`). -/
def phi : ℝ := 2 / 3

/-- The state at a point of the A tube of design (a): `(Z_A(p, ρ) + δ, p)`. -/
def state (ρ p : ℝ) (δ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![Data_exclusive.centerA.Z p ρ 0 + δ 0, Data_exclusive.centerA.Z p ρ 1 + δ 1,
    Data_exclusive.centerA.Z p ρ 2 + δ 2, p]

/-- **The certified hypotheses** (footnote to Proposition 5 `prop:1peff`): `QU φ > 0` and
`QW φ ≥ 0` on the cube `|δ_i| ≤ θ′(ρ)` around the A tube centre, for every `ρ > 0` and
`p ∈ [0, p_max(ρ)]` (`p_max = 53/100 s`, `θ′ = 49/100000 s^5`, `s = 1/(1 + ρ)`); proved in
Lean in `CertCheckProp5bFull.lean`. -/
structure Certificate : Prop where
  /-- `QU φ > 0` on the tube. -/
  qu : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
    (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 < QU phi ρ (state ρ p δ)
  /-- `QW φ ≥ 0` on the tube. -/
  qw : ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
    (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 ≤ QW phi (state ρ p δ)

end

end RevealingRR.Prop5Footnote.Data_prop5b
