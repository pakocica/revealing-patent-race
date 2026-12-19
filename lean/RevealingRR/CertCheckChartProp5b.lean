import RevealingRR.CertCheckFamProp5b
import RevealingRR.CertCheckAA

/-!
# `Prop5Footnote.Data_prop5b.Certificate.qu`, `.qw` in Lean (chart, `ρ ∈ Ioi 0`)

Generated file. Do not edit.
`qu` by `FamProp5b.qu_of` (`s · QU` with `s ρ = 1 − s`), `qw` by `FamProp5b.qw_of` (z-form
quotients `Q0`–`Q2`, exact divisions by the kernel, `QW = s · qwz`); both bounded goals are
checked by affine arithmetic in the kernel on `s, t ∈ [0, 1]`, `η ∈ [−1, 1]³`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.ChartProp5b

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamChart RevealingRR.CertCheck.FamProp5b RevealingRR.Prop5Footnote RevealingRR.Prop5Footnote.Data_prop5b

def box0 : List Ball :=
  [⟨9223372036854775808, 0, 9223372036854775810, 0⟩, ⟨9223372036854775808, 0, 9223372036854775810, 0⟩, ⟨0, 0, 18446744073709551618, 0⟩, ⟨0, 0, 18446744073709551618, 0⟩, ⟨0, 0, 18446744073709551618, 0⟩]

/-- z-form quotient `(rowsA 0 − 1) / s`. -/
def Q0 : List (List ℚ) :=
  [[(-52382573/104857600 : ℚ), (-1440333/419430400 : ℚ), (-200597/20971520 : ℚ), (-1510537/209715200 : ℚ), (-2705/1048576 : ℚ), (-32893/16777216 : ℚ), (-2831/2097152 : ℚ), (-3101/4194304 : ℚ), (79/2097152 : ℚ), (47/131072 : ℚ), (-51/262144 : ℚ), (-103/262144 : ℚ), (-21/131072 : ℚ)],
  [(4274779/209715200 : ℚ), (14512217/419430400 : ℚ), (123589/10485760 : ℚ), (-15337/209715200 : ℚ), (15377/8388608 : ℚ), (2489/16777216 : ℚ), (821/1048576 : ℚ), (293/1048576 : ℚ), (-53/2097152 : ℚ), (-235/1048576 : ℚ), (23/262144 : ℚ), (53/262144 : ℚ), (11/131072 : ℚ)],
  [(-163/8388608 : ℚ), (-757/8388608 : ℚ), (-327/2097152 : ℚ), (-437/4194304 : ℚ), (197/8388608 : ℚ), (671/8388608 : ℚ), (141/4194304 : ℚ), (-13/524288 : ℚ), (-9/524288 : ℚ), (3/131072 : ℚ), (7/262144 : ℚ), (1/131072 : ℚ)],
  [(-1/4194304 : ℚ), (-5/4194304 : ℚ), (-3/2097152 : ℚ), (5/2097152 : ℚ), (35/4194304 : ℚ), (39/4194304 : ℚ), (5/1048576 : ℚ), (1/1048576 : ℚ)]]

theorem hQ0 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 0) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q0 = true := by
  decide +kernel

/-- z-form quotient `(rowsA 1 − 1) / s`. -/
def Q1 : List (List ℚ) :=
  [[(-6312953/16777216 : ℚ), (48695/1048576 : ℚ), (-221891/4194304 : ℚ), (40091/4194304 : ℚ), (-167573/16777216 : ℚ), (5715/4194304 : ℚ), (-31691/8388608 : ℚ), (-1233/1048576 : ℚ), (1535/2097152 : ℚ), (2217/1048576 : ℚ), (-79/524288 : ℚ), (-317/262144 : ℚ), (-71/131072 : ℚ)],
  [(19379/16777216 : ℚ), (1019/262144 : ℚ), (40043/8388608 : ℚ), (11793/4194304 : ℚ), (20691/16777216 : ℚ), (3461/4194304 : ℚ), (3601/4194304 : ℚ), (643/1048576 : ℚ), (-589/2097152 : ℚ), (-555/1048576 : ℚ), (63/524288 : ℚ), (27/65536 : ℚ), (21/131072 : ℚ)],
  [(7/262144 : ℚ), (1033/8388608 : ℚ), (231/1048576 : ℚ), (789/4194304 : ℚ), (141/2097152 : ℚ), (-127/8388608 : ℚ), (-43/2097152 : ℚ), (41/2097152 : ℚ), (29/1048576 : ℚ), (-5/524288 : ℚ), (-3/131072 : ℚ), (-1/131072 : ℚ)],
  [(5/4194304 : ℚ), (15/2097152 : ℚ), (19/1048576 : ℚ), (13/524288 : ℚ), (81/4194304 : ℚ), (17/2097152 : ℚ), (3/2097152 : ℚ)]]

theorem hQ1 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 1) (.var 0) (.var 1)) (.rat 1)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q1 = true := by
  decide +kernel

/-- z-form quotient `(rowsA 2 − 0) / s`. -/
def Q2 : List (List ℚ) :=
  [[(6006453/16777216 : ℚ), (-670167/8388608 : ℚ), (72877/2097152 : ℚ), (-36235/2097152 : ℚ), (82825/16777216 : ℚ), (-25685/8388608 : ℚ), (17321/8388608 : ℚ), (1027/2097152 : ℚ), (-967/1048576 : ℚ), (-523/262144 : ℚ), (-65/524288 : ℚ), (227/262144 : ℚ), (27/65536 : ℚ)],
  [(-1057/1048576 : ℚ), (-26205/8388608 : ℚ), (-26341/8388608 : ℚ), (-3803/4194304 : ℚ), (855/4194304 : ℚ), (631/8388608 : ℚ), (-2625/8388608 : ℚ), (-769/2097152 : ℚ), (93/262144 : ℚ), (333/524288 : ℚ), (29/524288 : ℚ), (-19/65536 : ℚ), (-17/131072 : ℚ)],
  [(-179/8388608 : ℚ), (-741/8388608 : ℚ), (-523/4194304 : ℚ), (-187/4194304 : ℚ), (497/8388608 : ℚ), (671/8388608 : ℚ), (5/131072 : ℚ), (-37/2097152 : ℚ), (-29/1048576 : ℚ), (5/524288 : ℚ), (3/131072 : ℚ), (1/131072 : ℚ)],
  [(-1/1048576 : ℚ), (-5/1048576 : ℚ), (-9/1048576 : ℚ), (-5/1048576 : ℚ), (5/1048576 : ℚ), (9/1048576 : ℚ), (5/1048576 : ℚ), (1/1048576 : ℚ)]]

theorem hQ2 : polyIdChk (.sub (.hz (Data_exclusive.rowsA 2) (.var 0) (.var 1)) (.rat 0)) [X2, Y2]
    (Dpoly (1 / 2) (1 / 2)) 1 Q2 = true := by
  decide +kernel

/-- The bounded goal of `qu`. -/
def Gqu : Goal :=
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.var 2) 5))
  (.lett (.add (.hz (Data_exclusive.rowsA 1) (.var 2) (.var 1)) (.mul (.var 0) (.var 6)))
  (.lett (.mul (.div (.nat 2) (.nat 3)) (.var 0))
  (.lett (.add (.hz (Data_exclusive.rowsA 0) (.var 4) (.var 3)) (.mul (.var 2) (.var 7)))
  (.lett (.add (.hz (Data_exclusive.rowsA 2) (.var 5) (.var 4)) (.mul (.var 3) (.var 10)))
  (.lett (.mul (.var 8) (.mul (.div (.nat 53) (.nat 100)) (.var 7)))
  (.pos (.sub (.mul (.var 3) (.add (.add (.mul (.var 8) (.var 2)) (.sub .one (.var 8))) (.mul (.var 8) (.var 1)))) (.mul (.var 8) (.mul (.sub .one (.div (.nat 2) (.nat 3))) (.add (.add (.mul (.var 3) (.sub (.var 1) (.mul (.var 0) (.var 4)))) (.mul (.sub .one (.var 0)) (.pow (.var 4) 2))) (.mul (.mul (.mul (.var 0) (.div (.nat 2) (.nat 3))) (.sub .one (.var 2))) (.var 1)))))))))))))))

def Tqu : Tree :=
  (.node 0 .leaf (.node 0 .leaf .leaf))

theorem chkqu : checkGA 64 Gqu Tqu box0 = true := by decide +kernel

/-- The bounded goal of `qw`. -/
def Gqw : Goal :=
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.sub (.mul (.nat 2) (.var 1)) .one)
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.pow (.var 2) 4))
  (.lett (.add (.hz (Q2) (.var 2) (.var 1)) (.mul (.var 0) (.var 7)))
  (.lett (.add (.hz (Q1) (.var 3) (.var 2)) (.mul (.var 1) (.var 7)))
  (.lett (.pow (.add .one (.mul (.var 5) (.var 0))) 2)
  (.lett (.mul (.div (.nat 53) (.nat 100)) (.var 7))
  (.lett (.mul (.mul (.var 3) (.var 1)) (.sub .one (.mul (.var 7) (.var 0))))
  (.pos (.sub (.var 0) (.mul (.div (.nat 2) (.nat 3)) (.add (.sub (.mul (.neg (.var 3)) (.var 2)) (.var 0)) (.mul (.mul (.mul (.pow (.var 8) 3) (.pow (.var 4) 2)) (.var 1)) (.add (.hz (Q0) (.var 7) (.var 6)) (.mul (.var 5) (.var 10))))))))))))))))

def Tqw : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 1 .leaf (.node 0 .leaf .leaf))))))

theorem chkqw : checkGA 64 Gqw Tqw box0 = true := by decide +kernel

/-- **`Data_prop5b.Certificate.qu`**, proved in Lean. -/
theorem qu_field :
    ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 < QU phi ρ (state ρ p δ) :=
  qu_of (fun s t e0 e1 e2 hs ht h0 h1 h2 => checkGA_sound 64 Gqu Tqu box0 chkqu [s, t, e0, e1, e2]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h2.1 h2.2) <| .nil))

/-- **`Data_prop5b.Certificate.qw`**, proved in Lean. -/
theorem qw_field :
    ∀ ρ ∈ Ioi (0 : ℝ), ∀ p ∈ Icc 0 (chartPmax (53 / 100) ρ), ∀ δ : Fin 3 → ℝ,
      (∀ i, |δ i| ≤ chartθ' (49 / 100000) 4 ρ) → 0 ≤ QW phi (state ρ p δ) :=
  qw_of Q0 Q1 Q2 hQ0 hQ1 hQ2 (fun s t e0 e1 e2 hs ht h0 h1 h2 => checkGA_sound 64 Gqw Tqw box0 chkqw
      [s, t, e0, e1, e2]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h2.1 h2.2) <| .nil))

end RevealingRR.CertCheck.ChartProp5b
