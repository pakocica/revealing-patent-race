import RevealingRR.CertCheckAA
import RevealingRR.F234Interface
import RevealingRR.TubeDataF234

/-!
# The field `f2b1` of `F234.Data`, proved in Lean by the kernel with affine arithmetic

`F2bIneq (Ioc 0 (1/7)) Data_thresholds.centerSn (centerT5 rowsT5) (chartθ' (91/10⁸) 0)
(fun _ => θ'T5)` (F2-b on `(0, 1/7]`): on the product cube, (bP) twice, (bD) `bDS < 0` (checked as
`0 < −bDS`) and (bJ). A conjunction (`Goal`); environment `[ρ, p, ηS₀, ηS₁, ηA₀, ηA₁, ηA₂]`,
`δS,ᵢ = θS(ρ) ηS,ᵢ`, `δA,ᵢ = θ′ ηA,ᵢ`; closed box `ρ ∈ [0, 1/7]`.

Generated file (witness, reification and glue): 15 leaf boxes of affine arithmetic
(`CertCheckAA.lean`), one `decide +kernel`. Soundness: `checkA_sound` /
`checkGA_sound`; a wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.AAF2b1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA

set_option linter.style.longLine false

def G : Goal :=
  (.lett (.mul (.div (.nat 91) (.nat 100000000)) (.pow (.div .one (.add .one (.var 0))) 1))
  (.lett (.div (.mul (.nat 2) (.add .one (.var 1))) (.div (.nat 3) (.nat 5)))
  (.lett (.div (.sub (.sub (.div (.nat 2) (.add .one (.var 2))) (.div (.nat 7) (.nat 8))) .one) (.sub .one (.div (.nat 7) (.nat 8))))
  (.lett (.add (.mul (.var 4) (.div (.nat 40) (.nat 19))) (.neg .one))
  (.lett (.sub (.div (.mul (.nat 20000) (.var 4)) (.nat 1707)) .one)
  (.lett (.add (.hz (Tube.Data_thresholds.rowsSn 0) (.add (.mul (.var 6) (.var 3)) (.neg .one)) (.var 2)) (.mul (.var 4) (.var 7)))
  (.lett (.add (.hz (Tube.Data_thresholds.rowsSn 1) (.add (.mul (.var 7) (.var 4)) (.neg .one)) (.var 3)) (.mul (.var 5) (.var 9)))
  (.lett (.add (.hz (F234.Data_F234.rowsT5 0) (.var 3) (.var 2)) (.mul (.div (.nat 9) (.nat 100000)) (.var 11)))
  (.lett (.add (.hz (F234.Data_F234.rowsT5 1) (.var 4) (.var 3)) (.mul (.div (.nat 9) (.nat 100000)) (.var 13)))
  (.lett (.add (.hz (F234.Data_F234.rowsT5 2) (.var 5) (.var 4)) (.mul (.div (.nat 9) (.nat 100000)) (.var 15)))
  (.and (.pos (.sub (.var 3) (.mul (.var 11) (.var 4))))
  (.and (.pos (.sub (.var 0) (.mul (.var 11) (.var 1))))
  (.and (.pos (.neg (.sub (.mul (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 10) (.mul (.var 11) (.var 4))) (.sub .one (.var 4)))) (.sub (.var 0) (.mul (.var 11) (.var 1)))) (.mul (.sub (.mul (.div .one (.nat 2)) (.pow (.var 2) 2)) (.mul (.add (.var 10) (.mul (.var 11) (.var 1))) (.sub .one (.var 2)))) (.sub (.var 3) (.mul (.var 11) (.var 4)))))))
  (.pos (.sub (.sub (.mul (.div .one (.nat 2)) (.pow (.var 4) 2)) (.mul (.add (.var 10) (.mul (.var 11) (.var 4))) (.sub .one (.var 4)))) (.mul (.sub (.var 1) (.var 4)) (.sub (.var 3) (.mul (.var 11) (.var 4)))))))))))))))))))

def box0 : List Ball :=
  [⟨1317624576693539402, 0, 1317624576693539403, 0⟩, ⟨1152921504606846976, 0, 1152921504606846977, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩, ⟨0, 0, 18446744073709551616, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))

theorem chk : checkGA 64 G T box0 = true := by decide +kernel

theorem reify (ρ p e0 e1 a0 a1 a2 : ℝ) :
    G.holds [ρ, p, e0, e1, a0, a1, a2] ↔
      (let x := Data_thresholds.centerSn.Z p ρ + ![chartθ' (91 / 100000000) 0 ρ * e0, chartθ' (91 / 100000000) 0 ρ * e1]
       let y := (centerT5 Data_F234.rowsT5).Z p ρ +
         ![Data_F234.θ'T5 * a0, Data_F234.θ'T5 * a1, Data_F234.θ'T5 * a2]
       0 < x 1 - p * x 0 ∧ 0 < y 2 - p * y 1 ∧ 0 < -bDS ρ p x y ∧ 0 < bJS ρ p x y) := Iff.rfl

/-- **`F234.Data.f2b1`, proved in Lean by affine arithmetic** (no external certificate). -/
theorem f2b1_field :
    F2bIneq (Ioc 0 (1 / 7)) Data_thresholds.centerSn (centerT5 Data_F234.rowsT5)
      (chartθ' (91 / 100000000) 0) (fun _ => Data_F234.θ'T5) := by
  intro ρ hρ p hp δS δA hδS hδA
  have hθS : 0 < chartθ' (91 / 100000000) 0 ρ := by
    unfold chartθ' sChart; have := hρ.1; positivity
  have hθA : 0 < Data_F234.θ'T5 := by unfold Data_F234.θ'T5; norm_num
  set θS := chartθ' (91 / 100000000) 0 ρ with hθSdef
  set θA := Data_F234.θ'T5 with hθAdef
  have hηS : ∀ i, -1 ≤ δS i / θS ∧ δS i / θS ≤ 1 := by
    intro i
    have := hδS i
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hθS]; linarith
    · rw [div_le_iff₀ hθS]; linarith
  have hηA : ∀ i, -1 ≤ δA i / θA ∧ δA i / θA ≤ 1 := by
    intro i
    have := hδA i
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hθA]; linarith
    · rw [div_le_iff₀ hθA]; linarith
  have henv : EnvMem 64 [ρ, p, δS 0 / θS, δS 1 / θS, δA 0 / θA, δA 1 / θA, δA 2 / θA] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
        (List.Forall₂.cons ?_ List.Forall₂.nil))))))
    · exact mem_of_bounds (lo := 0) (hi := 1 / 7) (by norm_num) (by norm_num) hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 0) (hi := 1 / 8) (by norm_num) (by norm_num) hp.1 hp.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hηS 0).1 (hηS 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hηS 1).1 (hηS 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hηA 0).1 (hηA 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hηA 1).1 (hηA 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hηA 2).1 (hηA 2).2
  have key := (reify ρ p _ _ _ _ _).1 (checkGA_sound 64 G T box0 chk _ henv)
  have hyS : (![θS * (δS 0 / θS), θS * (δS 1 / θS)] : Fin 2 → ℝ) = δS := by
    funext i; fin_cases i <;> simp <;> field_simp
  have hyA : (![θA * (δA 0 / θA), θA * (δA 1 / θA), θA * (δA 2 / θA)] : Fin 3 → ℝ) = δA := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [← hθSdef, ← hθAdef, hyS, hyA] at key
  exact ⟨key.1, key.2.1, neg_pos.mp key.2.2.1, key.2.2.2⟩

end RevealingRR.CertCheck.AAF2b1
