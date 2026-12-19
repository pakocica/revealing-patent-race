import RevealingRR.N6Interface

/-!
# N6, "the hazard decreases during mixing": certificate data (`prop:charmix` (ii), `nlem:mixing` (iii))

The namespace `RevealingRR.N6.Data_n6` (the lower bound `Plo` of the junction `p̄` on
`[1/7, 0.1707]` and the Lean proof `plo_field` of the field `plo` of `N6Data Plo`,
`N6Interface.lean` §7) is **copied verbatim** from the generator output.
The other four fields of `N6Data Plo` (`haz`, `j3lo`, `dposhi`, `j3hi`; cube inequalities for
`θ = 3` on the certified tubes T5, `Sn` and design (a) `S`) are not data of this file: they are
fields of `Data_n6.Certificate` (`N6DataCert.lean`), proved in `CertCheckN6.lean`.
The proof that the certificate gives "`g` decreasing" is `N6Hazard.n6Cert_of_data`,
`N6Wiring.gdec_mixed_data`, `N6Wiring.prop11ii_mixed`.

Do not edit the data by hand: regenerate and copy again.
-/

set_option linter.style.longLine false

/- Generated file.  Do not edit.
   The data of the N6 certificate (the structure `N6.N6Data Plo` of
   N6Interface.lean section 7): the lower bound `P_lo` of the junction `p̄` on
   [1/7, 0.1707] and the Lean proof of the field `plo`. -/

namespace RevealingRR.N6.Data_n6

open Set

/-- The lower bound `P_lo(ρ) = max(0, (4/5)(ρ − 31/200))` of the junction `p̄` for `ρ ∈ [1/7, 0.1707]`
(`N6Data`'s `plo`, `dposhi`, `j3hi`): `D > 0` on `[0, P_lo)` is certified from the tube centres
(`dposhi`), and (J3′_θ) on `[P_lo, 1/8]` (`j3hi`). `P_lo = 0` for `ρ ≤ 31/200`. -/
noncomputable def Plo (ρ : ℝ) : ℝ := max 0 (4 / 5 * (ρ - 31 / 200))

/-- **`N6Data`'s field `plo`**: `0 ≤ P_lo ≤ 1/8` on `[1/7, 0.1707]` (`P_lo ≤ (4/5)(0.1707 − 31/200) = 157/12500`). -/
theorem plo_field : ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), 0 ≤ Plo ρ ∧ Plo ρ ≤ 1 / 8 := by
  intro ρ hρ
  exact ⟨le_max_left _ _, max_le (by norm_num) (by linarith [hρ.2])⟩

end RevealingRR.N6.Data_n6
