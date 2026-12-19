import RevealingRR.CertCheckAA
import RevealingRR.EffCompInterface

set_option linter.style.longLine false

/-!
# Effort comparison on one ρ-piece: `Sex` × `T6A_lo` on `ρ ∈ [1707 / 10000, 43 / 50]`

The two fields `EncIneq`, `DisIneq` of `EffCompInterface.lean` (Section 7.1, after Proposition 9
`prop:NRS`; Figure `fig:effcomp`) on this ρ-piece, proved by the kernel with affine arithmetic
(`CertCheckAA.lean`, `checkA_sound`). Environment `[ρ, t]`, `p = t · (3/5)/(1 + ρ)`,
closed box `ρ ∈ [1707 / 10000, 43 / 50]`, `t ∈ [0, 1]`.

Generated file (witness, reification and glue; enc: 3 leaves, dis: 2 leaves).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.EffCompP3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.EffComp

set_option linter.style.longLine false

def box0 : List Ball :=
  [⟨9506529558386217426, 0, 6357670345003996966, 0⟩, ⟨9223372036854775808, 0, 9223372036854775809, 0⟩]

def E_enc : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.add (.mul (.var 2) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 4)))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.sub (.sub (.hz (Data_orbit.rowsT6A_lo 1) (.var 1) (.var 0)) (.hz (Data_exclusive.rowsS 0) (.var 3) (.var 2))) (.add (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 5))) 5)) (.mul (.div .one (.nat 62500000000)) (.pow (.div .one (.add .one (.var 5))) 1)))))))))

def T_enc : Tree :=
  (.node 0 (.node 0 .leaf .leaf) .leaf)

theorem chk_enc : checkA 64 E_enc T_enc box0 = true := by decide +kernel

theorem reify_enc (ρ t : ℝ) :
    E_enc.eval [ρ, t] =
      Data_orbit.tubeT6A_lo.c.Z (t * chartPmax (3 / 5) ρ) ρ 1 - Data_exclusive.centerS.Z (t * chartPmax (3 / 5) ρ) ρ 0 - (chartθ' (9 / 10000) 4 ρ + chartθ' Data_orbit.θzT6A_lo 0 ρ) := rfl

def E_dis : Ex :=
  (.lett (.mul (.var 1) (.mul (.div (.nat 3) (.nat 5)) (.div .one (.add .one (.var 0)))))
  (.lett (.add (.mul (.var 0) (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) .zero) (.div (.nat 7) (.nat 8))) (.sub (.div (.nat 7) (.nat 8)) .zero))
  (.lett (.add (.mul (.var 2) (.div (.mul (.nat 2) (.add .one (.var 3))) (.div (.nat 3) (.nat 5)))) (.neg .one))
  (.lett (.div (.sub (.sub (.mul (.nat 2) (.div .one (.add .one (.var 4)))) (.div (.nat 50) (.nat 93))) (.div (.nat 5000) (.nat 5853))) (.sub (.div (.nat 5000) (.nat 5853)) (.div (.nat 50) (.nat 93))))
  (.sub (.sub (.hz (Data_exclusive.rowsS 1) (.var 3) (.var 2)) (.hz (Data_orbit.rowsT6A_lo 2) (.var 1) (.var 0))) (.add (.mul (.div (.nat 9) (.nat 10000)) (.pow (.div .one (.add .one (.var 5))) 5)) (.mul (.div .one (.nat 62500000000)) (.pow (.div .one (.add .one (.var 5))) 1)))))))))

def T_dis : Tree :=
  (.node 0 .leaf .leaf)

theorem chk_dis : checkA 64 E_dis T_dis box0 = true := by decide +kernel

theorem reify_dis (ρ t : ℝ) :
    E_dis.eval [ρ, t] =
      Data_exclusive.centerS.Z (t * chartPmax (3 / 5) ρ) ρ 1 - Data_orbit.tubeT6A_lo.c.Z (t * chartPmax (3 / 5) ρ) ρ 2 - (chartθ' (9 / 10000) 4 ρ + chartθ' Data_orbit.θzT6A_lo 0 ρ) := rfl

/-- **`EncIneq` on this ρ-piece**, proved by the kernel (affine arithmetic). -/
theorem enc_field :
    EncIneq (Icc (1707 / 10000) (43 / 50)) Data_exclusive.centerS Data_orbit.tubeT6A_lo.c (chartθ' (9 / 10000) 4) (chartθ' Data_orbit.θzT6A_lo 0) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 1707 / 10000) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 1707 / 10000) (hi := 43 / 50) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_enc T_enc box0 chk_enc _ henv
  rw [reify_enc, hpt] at key
  linarith

/-- **`DisIneq` on this ρ-piece**, proved by the kernel (affine arithmetic). -/
theorem dis_field :
    DisIneq (Icc (1707 / 10000) (43 / 50)) Data_exclusive.centerS Data_orbit.tubeT6A_lo.c (chartθ' (9 / 10000) 4) (chartθ' Data_orbit.θzT6A_lo 0) (chartPmax (3 / 5)) := by
  intro ρ hρ p hp
  obtain ⟨t, ht0, ht1, hpt⟩ := chart_t_of (by norm_num : (0 : ℝ) ≤ 1707 / 10000) hρ.1 hp
  have henv : EnvMem 64 [ρ, t] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
    · exact mem_of_bounds (lo := 1707 / 10000) (hi := 43 / 50) (by norm_num) (by norm_num) hρ.1 hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht0 ht1
  have key := checkA_sound 64 E_dis T_dis box0 chk_dis _ henv
  rw [reify_dis, hpt] at key
  linarith

end RevealingRR.CertCheck.EffCompP3
