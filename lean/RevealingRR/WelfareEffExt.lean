import RevealingRR.WelfareEff
import RevealingRR.CertCheckWelfareEffW3
import RevealingRR.CertCheckWelfareEffW4
import RevealingRR.CertCheckWelfareEffW5
import RevealingRR.CertCheckWelfareEffW6

/-!
# Welfare: effort comparisons with complete information, `ρ ∈ (0, 10]` (Section 7.4; `fig:ET`)

`WelfareEff.welfare_of_certs` (`ρ ∈ (0, 1/2]`) extended by four more pieces of the design (a)
tube `S` (`Data_exclusive`, valid on `ρ ≥ 1/7`). For large `ρ` the margins of the first and third
inequality fall fast (about `7·10⁻⁴` at `ρ = 1.5`, `10⁻⁵` at `ρ = 5`, `10⁻⁶` at `ρ = 10`) and the
bracket of `e⁰¹_C` must be much finer (`δ = 10⁻⁹ … 10⁻¹²`, because `e¹⁰_C = φ(e⁰¹_C)` has slope of
order `(1 − e¹¹_C − e⁰¹_C)⁻²`), so the kernel checks have many more leaves (chunked in part modules).

| piece | `ρ` | `τ = e¹¹_C` | `δ` |
|---|---|---|---|
| W3 | `[1/2, 3/2]` | `[0.7675, 0.8472]` | `10⁻⁹` |
| W4 | `[3/2, 3]` | `[0.8471, 0.8969]` | `10⁻¹⁰` |
| W5 | `[3, 5]` | `[0.8968, 0.9275]` | `10⁻¹¹` |
| W6 | `[5, 10]` | `[0.9274, 0.9582]` | `10⁻¹²` |

Not covered: `ρ > 10`.
-/

set_option autoImplicit false

namespace RevealingRR.WelfareEff

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.MainTheorem RevealingRR.CompleteInfo
open RevealingRR.Model (pubProfile)

/-- One design (a) piece `[a, b] ⊆ [1/7, ∞)`. -/
theorem welfare_ex_piece (hex : Data_exclusive.Certificate) {a b τa τb : ℝ} {Lf Uf : ℝ → ℝ}
    (ha : 1 / 7 ≤ a) (hτa : 0 ≤ τa) (hτb : 0 ≤ τb)
    (hqa : 3 / 2 * τa ^ 2 + (a - 1) * τa - a < 0) (hτa1 : τa < 1)
    (hqb : 0 < 3 / 2 * τb ^ 2 + (b - 1) * τb - b) (hτb1 : τb < 1)
    (hb : BracketFields (Icc τa τb) Lf Uf)
    (hf : TubeFields (Icc τa τb) Data_exclusive.centerS (chartθ' (9 / 10000) 4) Lf Uf)
    {ρ : ℝ} (hρ : ρ ∈ Icc a b) : WelfareAt ρ := by
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  refine welfare_of_piece (K := Icc a b) (tubeSex_valid hex) (fun _ h => le_trans ha h.1)
    (fun _ _ => rfl) ?_ hb hf ρ hρ hρ0
  intro ρ hρK hρ τ hτ h11
  refine ⟨(e11_gt hρ h11 hτ hτa ?_).le, (e11_lt hρ h11 hτ hτb ?_).le⟩
  · nlinarith [mul_nonneg (sub_nonneg.2 hρK.1) (sub_nonneg.2 hτa1.le)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hρK.2) (sub_nonneg.2 hτb1.le)]

/-- **The four effort comparisons for `ρ ∈ (0, 10]`, from the two tube certificates** (Section 7.4,
welfare; Figure `fig:ET`). -/
theorem welfare10_of_certs (hex : Data_exclusive.Certificate) (hth : Data_thresholds.Certificate)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 10) : WelfareAt ρ := by
  rcases le_or_gt ρ (1 / 2) with h1 | h1
  · exact welfare_of_certs hex hth hρ h1
  rcases le_or_gt ρ (3 / 2) with h2 | h2
  · exact welfare_ex_piece hex (a := 1 / 2) (b := 3 / 2) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) CertCheck.WelfareEffW3.bracket
      CertCheck.WelfareEffW3.fields ⟨h1.le, h2⟩
  rcases le_or_gt ρ 3 with h3 | h3
  · exact welfare_ex_piece hex (a := 3 / 2) (b := 3) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) CertCheck.WelfareEffW4.bracket
      CertCheck.WelfareEffW4.fields ⟨h2.le, h3⟩
  rcases le_or_gt ρ 5 with h4 | h4
  · exact welfare_ex_piece hex (a := 3) (b := 5) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) CertCheck.WelfareEffW5.bracket
      CertCheck.WelfareEffW5.fields ⟨h3.le, h4⟩
  · exact welfare_ex_piece hex (a := 5) (b := 10) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) CertCheck.WelfareEffW6.bracket
      CertCheck.WelfareEffW6.fields ⟨h4.le, hρ1⟩

/-- The same for the equilibrium `pubProfile ρ` of Proposition 1 `prop:pub`, `ρ ∈ (0, 10]`. -/
theorem welfare10_pub_of_certs (hex : Data_exclusive.Certificate)
    (hth : Data_thresholds.Certificate) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 10) :
    ∀ p ∈ Icc 0 (pStarS ρ),
      (pubProfile ρ).e 1 0 < E1S ρ p ∧ (pubProfile ρ).e 0 1 < E0S ρ p ∧
      E0S ρ p < (pubProfile ρ).e 0 0 ∧ E1S ρ p < (pubProfile ρ).e 1 1 := by
  have hspec : IsSymMPE ρ (pubProfile ρ) :=
    Classical.epsilon_spec (exists_unique_isSymMPE hρ).exists
  obtain ⟨hP, he⟩ := (isSymMPE_iff hρ).1 hspec
  rw [he]
  exact welfare10_of_certs hex hth hρ hρ1 _ _ _ _ (pubSystem_iff.1 hP)

end RevealingRR.WelfareEff
