import RevealingRR.CertCheckN6Fields
import RevealingRR.N6DataCert

/-!
# The N6 certificate in Lean: `N6.Data_n6.Certificate`

The N6 data certificate (`N6DataCert.lean`; "`g` decreasing", Proposition 12 `prop:charmix` (ii),
Lemma F.3 `nlem:mixing` (iii)) with all four fields proved in Lean by the kernel
(`CertCheckN6Fields.lean`: affine arithmetic, `checkGA_sound`, glue `CertCheck.Fam.<family>_of`;
a generated file):

* `haz` and `j3lo` directly (`N6.HazIneq`, `N6.J3Ineq`; the certificate's fields are these
  families unfolded);
* `dposhi` and `j3hi` involve `P_lo(ρ) = max 0 (4/5 (ρ − 31/200))` (`Data_n6.Plo`), which is `0`
  for `ρ ≤ 31/200` and affine above. The kernel checks the affine pieces: `dposhi` on
  `[31/200, 0.1707]` (below `31/200` it is vacuous, `p ∈ [0, 0)`), `j3hi` on `[1/7, 31/200]` with
  `P_lo = 0` and on `[31/200, 0.1707]` with the affine `P_lo`; this file joins the pieces.

No hypothesis remains: `dataN6` is the certificate outright.
-/

namespace RevealingRR.CertInLean

open Set RevealingRR.Tube RevealingRR.F234

/-- `P_lo = 0` for `ρ ≤ 31/200`. -/
theorem n6_Plo_eq_zero {ρ : ℝ} (h : ρ ≤ 31 / 200) : N6.Data_n6.Plo ρ = 0 := by
  unfold N6.Data_n6.Plo
  exact max_eq_left (by linarith)

/-- `P_lo = (4/5)(ρ − 31/200)` for `ρ ≥ 31/200`. -/
theorem n6_Plo_eq_aff {ρ : ℝ} (h : 31 / 200 ≤ ρ) : N6.Data_n6.Plo ρ = 4 / 5 * (ρ - 31 / 200) := by
  unfold N6.Data_n6.Plo
  exact max_eq_right (by linarith)

/-- **`Data_n6.Certificate.dposhi` in Lean**: vacuous for `ρ ≤ 31/200` (`P_lo = 0`), the
kernel-checked piece `N6Fields.dposhiB_field` above. -/
theorem n6_dposhi_field :
    ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), ∀ p ∈ Ico (0 : ℝ) (N6.Data_n6.Plo ρ),
    chartθ' (9 / 10000) 4 ρ + Data_F234.θ'T5 <
      Data_exclusive.centerS.Z p ρ 0 - (centerT5 Data_F234.rowsT5).Z p ρ 0 := by
  intro ρ hρ p hp
  rcases le_or_gt ρ (31 / 200) with h | h
  · rw [n6_Plo_eq_zero h] at hp
    exact absurd (hp.1.trans_lt hp.2) (lt_irrefl 0)
  · rw [n6_Plo_eq_aff h.le] at hp
    exact N6Fields.dposhiB_field ρ ⟨h.le, hρ.2⟩ p hp

/-- **`Data_n6.Certificate.j3hi` in Lean**: the kernel-checked pieces `N6Fields.j3hiA_field`
(`ρ ≤ 31/200`, `P_lo = 0`) and `N6Fields.j3hiB_field` (`ρ ≥ 31/200`, affine `P_lo`). -/
theorem n6_j3hi_field : ∀ ρ ∈ Icc (1 / 7 : ℝ) (1707 / 10000), ∀ p ∈ Icc (N6.Data_n6.Plo ρ) (1 / 8),
    ∀ (δS : Fin 2 → ℝ) (δA : Fin 3 → ℝ),
    (∀ i, |δS i| ≤ chartθ' (9 / 10000) 4 ρ) → (∀ i, |δA i| ≤ Data_F234.θ'T5) →
      let x := Data_exclusive.centerS.Z p ρ + δS
      let y := (centerT5 Data_F234.rowsT5).Z p ρ + δA
      0 < N6.J3JS ρ 3 p (x 1) (y 0) (y 1) (y 2) := by
  intro ρ hρ p hp
  rcases le_or_gt ρ (31 / 200) with h | h
  · rw [n6_Plo_eq_zero h] at hp
    exact N6Fields.j3hiA_field ρ ⟨hρ.1, h⟩ p hp
  · rw [n6_Plo_eq_aff h.le] at hp
    exact N6Fields.j3hiB_field ρ ⟨h.le, hρ.2⟩ p hp

/-- **The N6 data certificate in Lean** (`N6.Data_n6.Certificate`; Proposition 12 `prop:charmix`
(ii),
Lemma F.3 `nlem:mixing` (iii)): all four fields are kernel-checked theorems
(`CertInLean.N6Fields.<field>_field`, joined at `ρ = 31/200` for `dposhi`, `j3hi`). No
hypothesis. -/
theorem dataN6 : N6.Data_n6.Certificate where
  haz := N6Fields.haz_field
  j3lo := N6Fields.j3lo_field
  dposhi := n6_dposhi_field
  j3hi := n6_j3hi_field

end RevealingRR.CertInLean
