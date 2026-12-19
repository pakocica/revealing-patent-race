import RevealingRR.CertCheckAA
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

/-!
# The field `dNeg1` of `F234.Data`, proved in Lean by the kernel with affine arithmetic

`DNegIneq (Ioc 0 (1/7)) Data_thresholds.centerSn (centerT5 rowsT5) (chartθ' (91/10⁸) 0)
(fun _ => θ'T5) (chartPmax (3/5))` (F2-a on `(0, 1/7]`, design (d) `Sn` × T5): `D < 0` on
`[1/8, p_max]`. Environment `[ρ, t]`, `p = 1/8 + t (p_max(ρ) − 1/8)`, `t ∈ [0, 1]`; closed box
`ρ ∈ [0, 1/7]`.

Generated file (witness, reification and glue): 10 leaf boxes of affine arithmetic
(`CertCheckAA.lean`), one `decide +kernel`.
Soundness: `checkA_sound` /
`checkGA_sound`; a wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.AADneg1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def E : Ex :=
  (.lett (.add (.div .one (.nat 8)) (.mul (.var 1) (.sub (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))) (.div .one (.nat 8)))))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.lett (.add (.mul (.var 2) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 4)) (.nat 1707)) .one)
  (.neg (.add (.add (.sub (.hz (Tube.Data_thresholds.rowsSn 0) (.add (.mul (.var 4) (.var 3)) (.neg .one)) (.var 2)) (.hz (F234.Data_F234.rowsT5 0) (.var 1) (.var 0))) (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.div .one (.add .one (.var 5))) 1))) (.div (.nat 9) (.nat 100000)))))))))

def box0 : List Ball :=
  [⟨1317624576693539402, 0, 1317624576693539403, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem chk : checkA 64 E T box0 = true := by decide +kernel

theorem reify (ρ t : ℝ) :
    E.eval [ρ, t] =
      -(Data_thresholds.centerSn.Z (1 / 8 + t * (chartPmax (3 / 5) ρ - 1 / 8)) ρ 0 -
          (centerT5 Data_F234.rowsT5).Z (1 / 8 + t * (chartPmax (3 / 5) ρ - 1 / 8)) ρ 0 +
          chartθ' (91 / 100000000) 0 ρ + Data_F234.θ'T5) := rfl

/-- **`F234.Data.dNeg1`, proved in Lean by affine arithmetic** (no external certificate). -/
theorem dNeg1_field :
    DNegIneq (Ioc 0 (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5)
      (chartθ' (91 / 100000000) 0) (fun _ => Data_F234.θ'T5) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  have h1 : (0 : ℝ) < 1 + ρ := by linarith [hρ.1]
  have hφ : 1 / 8 < chartPmax (3 / 5) ρ := by
    unfold chartPmax sChart
    rw [mul_one_div, lt_div_iff₀ h1]; linarith [hρ.2]
  set φ := chartPmax (3 / 5) ρ
  have hd : 0 < φ - 1 / 8 := by linarith
  set t := (p - 1 / 8) / (φ - 1 / 8)
  have ht0 : 0 ≤ t := div_nonneg (by linarith [hp.1]) hd.le
  have ht1 : t ≤ 1 := by rw [div_le_one hd]; linarith [hp.2]
  have hpt : 1 / 8 + t * (φ - 1 / 8) = p := by
    simp only [t]; rw [div_mul_cancel₀ _ hd.ne']; ring
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1 / 7) (by norm_num) (by norm_num) hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E T box0 chk _ henv
  rw [reify, hpt] at key
  linarith

end RevealingRR.CertCheck.AADneg1
