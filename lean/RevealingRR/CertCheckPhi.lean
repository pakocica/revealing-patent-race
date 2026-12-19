import RevealingRR.CertCheckPhiPart0
import RevealingRR.CertCheckPhiPart1

/-!
# CertCheck: the field `phi` of `F234.Data`, proved in Lean by the kernel

`PhiIneq (Ioc 0 (1707/10000)) (centerT5 rowsT5) (fun _ => θ'T5) (1/8) (19/20)`: `Φ > 0` on the cube
of the whole-manifold tube T5 for `p ∈ [1/8, 19/20]`. Here: 44,781 leaf boxes of plain
fixed-point balls, in 160 chunk theorems (`CertCheckPhiPart0`, `…Part1`, each `decide +kernel`),
assembled by `check_node` without recomputation. Generated file.
-/

namespace RevealingRR.CertCheck.F234Phi

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck

set_option linter.style.longLine false

def T : Tree :=
  (.node 0 (.node 1 (.node 1 T0 T1) (.node 0 (.node 1 T2 (.node 0 (.node 1 (.node 0 T3 T4) (.node 0 (.node 1 T5 (.node 0 (.node 1 T6 (.node 0 T7 T8)) (.node 1 T9 (.node 0 T10 T11)))) (.node 1 T12 (.node 0 (.node 1 T13 (.node 0 T14 T15)) (.node 1 T16 (.node 0 T17 T18)))))) (.node 1 (.node 0 T19 T20) (.node 0 (.node 1 T21 (.node 0 (.node 1 T22 (.node 0 T23 T24)) (.node 1 T25 (.node 0 T26 T27)))) (.node 1 T28 (.node 0 (.node 1 T29 (.node 0 T30 T31)) (.node 1 T32 (.node 0 T33 T34)))))))) (.node 1 (.node 0 T35 T36) (.node 0 (.node 1 (.node 0 T37 T38) (.node 0 (.node 1 T39 (.node 0 (.node 1 T40 (.node 0 T41 T42)) (.node 1 T43 (.node 0 T44 T45)))) (.node 1 T46 (.node 0 (.node 1 T47 (.node 0 T48 T49)) (.node 1 T50 (.node 0 T51 T52)))))) (.node 1 (.node 0 T53 T54) (.node 0 (.node 1 T55 (.node 0 (.node 1 T56 (.node 0 T57 T58)) (.node 1 T59 (.node 1 T60 (.node 0 T61 T62))))) (.node 1 T63 (.node 0 (.node 1 T64 (.node 1 T65 (.node 0 T66 T67))) (.node 1 T68 (.node 1 T69 (.node 0 T70 T71))))))))))) (.node 1 (.node 0 (.node 1 T72 T73) (.node 1 (.node 1 T74 T75) T76)) (.node 0 (.node 1 (.node 0 T77 T78) (.node 0 (.node 1 (.node 0 T79 T80) (.node 0 (.node 1 T81 (.node 0 (.node 1 T82 (.node 1 T83 (.node 0 T84 T85))) (.node 1 T86 (.node 1 T87 (.node 0 T88 T89))))) (.node 1 T90 (.node 0 (.node 1 T91 (.node 1 T92 (.node 0 T93 T94))) (.node 1 T95 (.node 0 T96 T97)))))) (.node 1 (.node 0 T98 T99) (.node 0 (.node 1 T100 (.node 0 (.node 1 T101 (.node 0 T102 T103)) (.node 1 T104 (.node 0 T105 T106)))) (.node 1 T107 (.node 0 (.node 1 T108 (.node 0 T109 T110)) (.node 1 T111 (.node 0 T112 T113)))))))) (.node 1 (.node 0 T114 T115) (.node 0 (.node 1 (.node 0 T116 T117) (.node 0 (.node 1 (.node 0 T118 T119) (.node 0 (.node 1 T120 (.node 0 T121 T122)) (.node 1 T123 (.node 0 T124 T125)))) (.node 1 (.node 0 T126 T127) (.node 0 (.node 1 T128 (.node 0 T129 T130)) (.node 1 T131 (.node 0 T132 T133)))))) (.node 1 (.node 0 T134 T135) (.node 0 (.node 1 (.node 0 T136 T137) (.node 0 (.node 1 T138 (.node 0 (.node 1 T139 T140) (.node 1 T141 T142))) (.node 1 T143 (.node 0 (.node 1 T144 T145) (.node 1 T146 T147))))) (.node 1 (.node 0 T148 T149) (.node 0 (.node 1 T150 (.node 0 (.node 1 T151 T152) (.node 1 T153 T154))) (.node 1 T155 (.node 0 (.node 1 T156 T157) (.node 1 T158 T159))))))))))))

theorem chk : check 64 E T box0 = true :=
  (check_node (check_node (check_node c0 c1) (check_node (check_node c2 (check_node (check_node (check_node c3 c4) (check_node (check_node c5 (check_node (check_node c6 (check_node c7 c8)) (check_node c9 (check_node c10 c11)))) (check_node c12 (check_node (check_node c13 (check_node c14 c15)) (check_node c16 (check_node c17 c18)))))) (check_node (check_node c19 c20) (check_node (check_node c21 (check_node (check_node c22 (check_node c23 c24)) (check_node c25 (check_node c26 c27)))) (check_node c28 (check_node (check_node c29 (check_node c30 c31)) (check_node c32 (check_node c33 c34)))))))) (check_node (check_node c35 c36) (check_node (check_node (check_node c37 c38) (check_node (check_node c39 (check_node (check_node c40 (check_node c41 c42)) (check_node c43 (check_node c44 c45)))) (check_node c46 (check_node (check_node c47 (check_node c48 c49)) (check_node c50 (check_node c51 c52)))))) (check_node (check_node c53 c54) (check_node (check_node c55 (check_node (check_node c56 (check_node c57 c58)) (check_node c59 (check_node c60 (check_node c61 c62))))) (check_node c63 (check_node (check_node c64 (check_node c65 (check_node c66 c67))) (check_node c68 (check_node c69 (check_node c70 c71))))))))))) (check_node (check_node (check_node c72 c73) (check_node (check_node c74 c75) c76)) (check_node (check_node (check_node c77 c78) (check_node (check_node (check_node c79 c80) (check_node (check_node c81 (check_node (check_node c82 (check_node c83 (check_node c84 c85))) (check_node c86 (check_node c87 (check_node c88 c89))))) (check_node c90 (check_node (check_node c91 (check_node c92 (check_node c93 c94))) (check_node c95 (check_node c96 c97)))))) (check_node (check_node c98 c99) (check_node (check_node c100 (check_node (check_node c101 (check_node c102 c103)) (check_node c104 (check_node c105 c106)))) (check_node c107 (check_node (check_node c108 (check_node c109 c110)) (check_node c111 (check_node c112 c113)))))))) (check_node (check_node c114 c115) (check_node (check_node (check_node c116 c117) (check_node (check_node (check_node c118 c119) (check_node (check_node c120 (check_node c121 c122)) (check_node c123 (check_node c124 c125)))) (check_node (check_node c126 c127) (check_node (check_node c128 (check_node c129 c130)) (check_node c131 (check_node c132 c133)))))) (check_node (check_node c134 c135) (check_node (check_node (check_node c136 c137) (check_node (check_node c138 (check_node (check_node c139 c140) (check_node c141 c142))) (check_node c143 (check_node (check_node c144 c145) (check_node c146 c147))))) (check_node (check_node c148 c149) (check_node (check_node c150 (check_node (check_node c151 c152) (check_node c153 c154))) (check_node c155 (check_node (check_node c156 c157) (check_node c158 c159))))))))))))

theorem reify (ρ p η0 η1 η2 : ℝ) :
    E.eval [ρ, p, η0, η1, η2] =
      (let y := (centerT5 Data_F234.rowsT5).Z p ρ +
          ![Data_F234.θ'T5 * η0, Data_F234.θ'T5 * η1, Data_F234.θ'T5 * η2]
       NumericalReductions.PhiN5 ρ (y 0) (y 1) (y 2) p) := rfl

/-- **`F234.Data.phi`, proved in Lean** (no external certificate). -/
theorem phi_field :
    PhiIneq (Ioc 0 (1707 / 10000)) (centerT5 Data_F234.rowsT5) (fun _ => Data_F234.θ'T5)
      (1 / 8) (19 / 20) := by
  intro ρ hρ p hp δ hδ
  have hθ : 0 < Data_F234.θ'T5 := by unfold Data_F234.θ'T5; norm_num
  set θ := Data_F234.θ'T5 with hθdef
  have hη : ∀ i, -1 ≤ δ i / θ ∧ δ i / θ ≤ 1 := by
    intro i
    have := hδ i
    rw [abs_le] at this
    constructor
    · rw [le_div_iff₀ hθ]; linarith
    · rw [div_le_iff₀ hθ]; linarith
  have henv : EnvMem 64 [ρ, p, δ 0 / θ, δ 1 / θ, δ 2 / θ] box0 := by
    simp only [box0]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_
      (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))))
    · exact mem_of_bounds (lo := 0) (hi := 1707 / 10000) (by norm_num) (by norm_num)
        hρ.1.le hρ.2
    · exact mem_of_bounds (lo := 1 / 8) (hi := 19 / 20) (by norm_num) (by norm_num) hp.1 hp.2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 0).1 (hη 0).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 1).1 (hη 1).2
    · exact mem_of_bounds (lo := -1) (hi := 1) (by norm_num) (by norm_num) (hη 2).1 (hη 2).2
  have key := check_sound 64 E T box0 chk _ henv
  rw [reify, ← hθdef] at key
  have hy : (![θ * (δ 0 / θ), θ * (δ 1 / θ), θ * (δ 2 / θ)] : Fin 3 → ℝ) = δ := by
    funext i; fin_cases i <;> simp <;> field_simp
  rw [hy] at key
  exact key

end RevealingRR.CertCheck.F234Phi
