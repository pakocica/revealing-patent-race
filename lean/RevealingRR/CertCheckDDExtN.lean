import RevealingRR.CertCheckFamDD
import RevealingRR.CertCheckAA
import RevealingRR.RootBoxDataCert

/-!
# `RootBox.Data_rootbox.Certificate.ext_N` in Lean (divided differences)

Generated file. Do not edit.
The extraction field `ext_N` (Proposition 8 `nprop:alleq`, N1) from `FamDD.extN_of`: the
divided differences `(Z(0, ρ₁ + h) − Z(0, ρ₁))/h` of the two clock-1 centres are the exact
`ddVEx` expressions (`h = t (b − ρ₁)`, `t ∈ [0, 1]`, `h = 0` included), checked by affine
arithmetic in the kernel (`chk`).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.DDExtN

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.FamDD RevealingRR.N7bT RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-- The goal of `ext_N` at the data (a Lean term: `FamDD.extNGoal`). -/
def G : Goal :=
  extNGoal (rowsSN 0) (rowsAN 0) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (557 / 5000 : ℚ) (111 / 2500 : ℚ) (223 / 5000 : ℚ) (1 / 100000 : ℚ) (1 / 100000 : ℚ)

def box0 : List Ball :=
  [⟨2054044952607558573, 0, 922337203685479, 0⟩, ⟨9223372036854775808, 0, 9223372036854775810, 0⟩]

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkGA 64 G T box0 = true := by decide +kernel

/-- **`ext_N`**, the certificate field verbatim, proved in Lean (exact divided differences and
the affine checker in the kernel). -/
theorem extN_field : ∀ ρ₁ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∀ h ∈ Ioc (0 : ℝ) (1114 / 10000 - ρ₁),
    mN + θSN + θAN ≤ (cSN.Z 0 (ρ₁ + h) 0 - cSN.Z 0 ρ₁ 0) / h - (cAN.Z 0 (ρ₁ + h) 0 - cAN.Z 0 ρ₁ 0) / h ∧
    (cSN.Z 0 (ρ₁ + h) 0 - cSN.Z 0 ρ₁ 0) / h - (cAN.Z 0 (ρ₁ + h) 0 - cAN.Z 0 ρ₁ 0) / h + θSN + θAN ≤
    MN :=
  extN_of rowsSN rowsAN 0 0 pmaxSN pmaxAN (1113 / 10000) (1114 / 10000) mN MN θSN θAN ρaSN ρbSN ρaAN
    ρbAN (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (557 / 5000 : ℚ) (111 / 2500 : ℚ) (223 / 5000 : ℚ) (1 / 100000 : ℚ) (1 / 100000 : ℚ)
    (by norm_num [pmaxSN]) (by norm_num [pmaxAN]) (by norm_num) (by norm_num)
    (by norm_num [ρaSN]) (by norm_num [ρbSN]) (by norm_num [ρaAN]) (by norm_num [ρbAN]) (by norm_num)
    (by norm_num [mN]) (by norm_num [MN]) (by norm_num [θSN]) (by norm_num [θAN])
    (fun ρ₁ t hρ ht => checkGA_sound 64 G T box0 chk [ρ₁, t]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hρ.1 hρ.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

end RevealingRR.CertCheck.DDExtN
