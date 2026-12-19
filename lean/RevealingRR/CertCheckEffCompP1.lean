import RevealingRR.CertCheckAA
import RevealingRR.EffCompInterface

set_option linter.style.longLine false

/-!
# Effort comparison on one ρ-piece: `Sn` × `T5` on `ρ ∈ [0, 1 / 7]`

The two fields `EncIneq`, `DisIneq` of `EffCompInterface.lean` (Section 7.1, after Proposition 9
`prop:NRS`; Figure `fig:effcomp`) on this ρ-piece, proved by the kernel with affine arithmetic
(`CertCheckAA.lean`, `checkA_sound`). Environment `[ρ, t]`, `p = t · (3/5)/(1 + ρ)`,
closed box `ρ ∈ [0, 1 / 7]`, `t ∈ [0, 1]`.

Generated file (witness, reification and glue; enc: 1 leaves, dis: 1 leaves).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.EffCompP1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.EffComp

set_option linter.style.longLine false

def box0 : List Ball :=
  [⟨1317624576693539402, 0, 1317624576693539403, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def E_enc : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.lett (.add (.mul (.var 2) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 4)) (.nat 1707)) .one)
  (.sub (.sub (.hz (Data_F234.rowsT5 1) (.var 1) (.var 0)) (.hz (Data_thresholds.rowsSn 0) (.var 3) (.var 2))) (.add (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.div .one (.add .one (.var 5))) 1)) (.div (.nat 9) (.nat 100000)))))))))

def T_enc : Tree :=
  .leaf

theorem chk_enc : checkA 64 E_enc T_enc box0 = true := by decide +kernel

theorem reify_enc (ρ t : ℝ) :
    E_enc.eval [ρ, t] =
      (centerT5 Data_F234.rowsT5).Z (t * chartPmax (3 / 5) ρ) ρ 1 - Data_thresholds.centerSn.Z (t * chartPmax (3 / 5) ρ) ρ 0 - (chartθ' (91 / 100000000) 0 ρ + (fun _ => Data_F234.θ'T5) ρ) := rfl

def E_dis : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.lett (.add (.mul (.var 2) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 4)) (.nat 1707)) .one)
  (.sub (.sub (.hz (Data_thresholds.rowsSn 1) (.var 3) (.var 2)) (.hz (Data_F234.rowsT5 2) (.var 1) (.var 0))) (.add (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.div .one (.add .one (.var 5))) 1)) (.div (.nat 9) (.nat 100000)))))))))

def T_dis : Tree :=
  .leaf

theorem chk_dis : checkA 64 E_dis T_dis box0 = true := by decide +kernel

theorem reify_dis (ρ t : ℝ) :
    E_dis.eval [ρ, t] =
      Data_thresholds.centerSn.Z (t * chartPmax (3 / 5) ρ) ρ 1 - (centerT5 Data_F234.rowsT5).Z (t * chartPmax (3 / 5) ρ) ρ 2 - (chartθ' (91 / 100000000) 0 ρ + (fun _ => Data_F234.θ'T5) ρ) := rfl

/-- **`EncIneq` on this ρ-piece**, proved by the kernel (affine arithmetic). -/
theorem enc_field :
    EncIneq (Icc (0) (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5) (chartθ' (91 / 100000000) 0) ((fun _ => Data_F234.θ'T5)) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 0) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1 / 7) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_enc T_enc box0 chk_enc _ henv
  rw [reify_enc, hpt] at key
  linarith

/-- **`DisIneq` on this ρ-piece**, proved by the kernel (affine arithmetic). -/
theorem dis_field :
    DisIneq (Icc (0) (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5) (chartθ' (91 / 100000000) 0) ((fun _ => Data_F234.θ'T5)) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 0) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 0) (hi := 1 / 7) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_dis T_dis box0 chk_dis _ henv
  rw [reify_dis, hpt] at key
  linarith

end RevealingRR.CertCheck.EffCompP1
