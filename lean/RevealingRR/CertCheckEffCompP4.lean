import RevealingRR.CertCheckAA
import RevealingRR.EffCompInterface

set_option linter.style.longLine false

/-!
# Effort comparison on one ρ-piece: `Sex` × `TE` on `ρ ∈ [43 / 50, 91 / 100]`

The two fields `EncIneq`, `DisIneq` of `EffCompInterface.lean` (Section 7.1, after Proposition 9
`prop:NRS`; Figure `fig:effcomp`) on this ρ-piece, proved by the kernel with affine arithmetic
(`CertCheckAA.lean`, `checkA_sound`). Environment `[ρ, t]`, `p = t · (3/5)/(1 + ρ)`,
closed box `ρ ∈ [43 / 50, 91 / 100]`, `t ∈ [0, 1]`.

Generated file (witness, reification and glue; enc: 1 leaves, dis: 1 leaves).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.EffCompP4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.EffComp

set_option linter.style.longLine false

def box0 : List Ball :=
  [⟨16325368505232953181, 0, 461168601842738792, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def E_enc : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.add (.mul (.var 2) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.sub (.sub (.hz (Data_stage2.rowsTE 1) (.var 1) (.var 0)) (.hz (Data_exclusive.rowsS 0) (.var 3) (.var 2))) (.add (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 5))) 5)) (.div (.nat 31) (.nat 10000000000)))))))))

def T_enc : Tree :=
  .leaf

theorem chk_enc : checkA 64 E_enc T_enc box0 = true := by decide +kernel

theorem reify_enc (ρ t : ℝ) :
    E_enc.eval [ρ, t] =
      (state3 Data_stage2.centerTE).Z (t * chartPmax (3 / 5) ρ) ρ 1 - Data_exclusive.centerS.Z (t * chartPmax (3 / 5) ρ) ρ 0 - (chartθ' (9 / 10000) 4 ρ + Data_stage2.θFTE ρ) := rfl

def E_dis : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.add (.mul (.var 2) (.div (.nat 2) (.div (.nat 19) (.nat 20)))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 2) (.sub (.var 4) (.div (.nat 171) (.nat 200)))) (.sub (.div (.nat 37) (.nat 40)) (.div (.nat 171) (.nat 200)))) .one)
  (.sub (.sub (.hz (Data_exclusive.rowsS 1) (.var 3) (.var 2)) (.hz (Data_stage2.rowsTE 2) (.var 1) (.var 0))) (.add (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 5))) 5)) (.div (.nat 31) (.nat 10000000000)))))))))

def T_dis : Tree :=
  .leaf

theorem chk_dis : checkA 64 E_dis T_dis box0 = true := by decide +kernel

theorem reify_dis (ρ t : ℝ) :
    E_dis.eval [ρ, t] =
      Data_exclusive.centerS.Z (t * chartPmax (3 / 5) ρ) ρ 1 - (state3 Data_stage2.centerTE).Z (t * chartPmax (3 / 5) ρ) ρ 2 - (chartθ' (9 / 10000) 4 ρ + Data_stage2.θFTE ρ) := rfl

/-- **`EncIneq` on `ρ ∈ [43 / 50, 91 / 100]`**, proved by the kernel (affine arithmetic). -/
theorem enc_field :
    EncIneq (Icc (43 / 50) (91 / 100)) Data_exclusive.centerS (state3 Data_stage2.centerTE) (chartθ' (9 / 10000) 4) (Data_stage2.θFTE) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 43 / 50) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 43 / 50) (hi := 91 / 100) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_enc T_enc box0 chk_enc _ henv
  rw [reify_enc, hpt] at key
  linarith

/-- **`DisIneq` on `ρ ∈ [43 / 50, 91 / 100]`**, proved by the kernel (affine arithmetic). -/
theorem dis_field :
    DisIneq (Icc (43 / 50) (91 / 100)) Data_exclusive.centerS (state3 Data_stage2.centerTE) (chartθ' (9 / 10000) 4) (Data_stage2.θFTE) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 43 / 50) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 43 / 50) (hi := 91 / 100) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_dis T_dis box0 chk_dis _ henv
  rw [reify_dis, hpt] at key
  linarith

end RevealingRR.CertCheck.EffCompP4
