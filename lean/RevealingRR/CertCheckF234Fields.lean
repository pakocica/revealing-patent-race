import RevealingRR.MainTheoremF234
import RevealingRR.CertCheckSigma
import RevealingRR.CertCheckDneg2
import RevealingRR.CertCheckN4
import RevealingRR.CertCheckAAPhi
import RevealingRR.CertCheckAAEta
import RevealingRR.CertCheckF234Dneg1
import RevealingRR.CertCheckF234F2b1
import RevealingRR.CertCheckF234F2b2
import RevealingRR.CertCheckF234Dphi

/-!
# The F2–F4 data certificate from its pointwise fields, all proved in Lean

`F234.Data_F234.Certificate` (`MainTheoremF234.lean`) is the structure `F234.Data` (12 fields,
`F234Interface.lean`) for the tube T5 of `TubeDataF234.lean`. Its nine pointwise fields are Lean
theorems checked by the kernel (`decide +kernel`; no `native_decide`, no new axiom), and `constsT5`
is `norm_num` (`Data_F234.constsT5`):

| field | theorem | checker | leaves |
|---|---|---|---|
| `dNeg1` | `CertCheck.AADneg1.dNeg1_field` | affine (`CertCheckF234Dneg1`) | 10 |
| `f2b1` | `CertCheck.AAF2b1.f2b1_field` | affine, `Goal` (`CertCheckF234F2b1`) | 15 |
| `dNeg2` | `CertCheck.F234Dneg2.dNeg2_field` | balls (`CertCheckDneg2`) | 401 |
| `f2b2` | `CertCheck.AAF2b2.f2b2_field` | affine, `Goal` (`CertCheckF234F2b2`) | 4 |
| `n4` | `CertCheck.F234N4.n4_field` | balls, `Goal` (`CertCheckN4`) | 110 |
| `eta` | `CertCheck.AAEta.eta_field` | affine (`CertCheckAAEta`) | 94 |
| `sigma` | `CertCheck.F234Sigma.sigma_field` | balls (`CertCheckSigma`) | 2 |
| `dphi` | `CertCheck.AADphi.dphi_field` | affine (`CertCheckF234Dphi`) | 33 |
| `phi` | `CertCheck.AAPhi.phi_field` | affine (`CertCheckAAPhi`) | 111 |

The two remaining fields, `boxT5` ((H1) residual and (H2′) repulsion of T5) and `critQAT5` (its
closed-form critical point), are the tube-validity fields; here they are explicit
hypotheses (`dataF234_of_tubeT5`). `CertCheckF234.lean` discharges them with the theorems of
`CertCheckTubeT5.lean`.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck

/-- **The F2–F4 data certificate, given the two tube-validity fields of T5** (`boxT5`,
`critQAT5`): the other ten fields of `F234.Data` are Lean theorems (table above). -/
theorem dataF234_of_tubeT5
    (hbox : TubeBoxIneqs symA (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5)
      (fun _ => 19 / 20) (fun _ => Data_F234.θ₀T5) (fun _ => Data_F234.μT5)
      (fun _ => Data_F234.RT5))
    (hcrit : CritQA (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => 19 / 20)
      (fun _ => Data_F234.RT5)) :
    Data_F234.Certificate where
  boxT5 := hbox
  constsT5 := Data_F234.constsT5
  critQAT5 := hcrit
  dNeg1 := AADneg1.dNeg1_field
  f2b1 := AAF2b1.f2b1_field
  dNeg2 := F234Dneg2.dNeg2_field
  f2b2 := AAF2b2.f2b2_field
  n4 := F234N4.n4_field
  eta := AAEta.eta_field
  sigma := F234Sigma.sigma_field
  dphi := AADphi.dphi_field
  phi := AAPhi.phi_field

end RevealingRR.CertInLean
