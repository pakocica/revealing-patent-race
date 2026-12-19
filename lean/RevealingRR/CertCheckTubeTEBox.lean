import RevealingRR.CertCheckTubeTERes
import RevealingRR.CertCheckTubeTERep

/-!
# The C¹ tube TE of `N7bT.Data_stage2.Certificate`: field `boxTE`, proved in Lean

`boxTE : TubeBoxIneqs symAE JTE centerTE pmaxFTE θ₀FTE μFTE RFTE` with no external
certificate: the residual (H1) by exact natural-fraction polynomials (`CertCheckTubeTERes`, one
kernel declaration per component of `symAE`) and the repulsion (H2′) by a ball `Goal` on the six
Gershgorin rows (`CertCheckTubeTERep`). The critical-point field `critQAEnuTE` is in
`CertCheckTubeTE.lean`.
-/

namespace RevealingRR.CertCheck.TubeTE

open Set RevealingRR.Tube RevealingRR.N7bT

/-- **`Data_stage2.Certificate.boxTE`, proved in Lean.** -/
theorem boxTE_field :
    TubeBoxIneqs symAE Data_stage2.JTE Data_stage2.centerTE Data_stage2.pmaxFTE Data_stage2.θ₀FTE
      Data_stage2.μFTE Data_stage2.RFTE :=
  ⟨TubeTERes.residual_field, TubeTERep.repulsion_field⟩

end RevealingRR.CertCheck.TubeTE
