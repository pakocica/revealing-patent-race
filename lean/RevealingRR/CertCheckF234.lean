import RevealingRR.CertCheckF234Fields
import RevealingRR.CertCheckTubeT5

/-!
# `F234.Data_F234.Certificate` as a Lean theorem

The F2–F4 data certificate is a plain Lean theorem: all twelve
fields of `F234.Data` for the tube T5 are checked by the kernel (`decide +kernel`, no
`native_decide`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`).

* the ten pointwise and constant fields: `dataF234_of_tubeT5` (`CertCheckF234Fields.lean`);
* the two tube-validity fields `boxT5` and `critQAT5`: `CertCheck.TubeT5.boxT5_field`,
  `critQAT5_field` (`CertCheckTubeT5.lean`).
-/

namespace RevealingRR.CertInLean

open RevealingRR.F234

/-- **The F2–F4 data certificate, proved in Lean** (no external certificate): every field of
`F234.Data rowsT5 θ₀T5 μT5 θ'T5 RT5`. -/
theorem dataF234 : F234.Data_F234.Certificate :=
  dataF234_of_tubeT5 CertCheck.TubeT5.boxT5_field CertCheck.TubeT5.critQAT5_field

end RevealingRR.CertInLean
