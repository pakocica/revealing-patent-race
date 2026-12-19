import RevealingRR.CertCheckWelfareEffW3Data
import RevealingRR.CertCheckWelfareEffW3_DLPart0
import RevealingRR.CertCheckWelfareEffW3_DLPart1
import RevealingRR.CertCheckWelfareEffW3_DLPart2
import RevealingRR.CertCheckWelfareEffW3_DLPart3
import RevealingRR.CertCheckWelfareEffW3_DLPart4
import RevealingRR.CertCheckWelfareEffW3_DLPart5
import RevealingRR.CertCheckWelfareEffW3_DUPart0
import RevealingRR.CertCheckWelfareEffW3_DUPart1
import RevealingRR.CertCheckWelfareEffW3_DUPart2
import RevealingRR.CertCheckWelfareEffW3_DUPart3
import RevealingRR.CertCheckWelfareEffW3_DUPart4

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W3: tube `Sex`, `τ = e¹¹_C ∈ [(307 / 400), (1059 / 1250)]`

The fields `BracketFields`, `TubeFields` of `WelfareEffInterface.lean` (Section 7.4, welfare;
Figure `fig:ET`) on this piece, proved by the kernel with affine arithmetic (`checkA_sound`;
chunk theorems in the part modules). `Uf − Lf = 2δ` by hand.

Generated file (leaves: Lpos: 1, Uc: 1, phiL: 3, phiU: 6, DL: 8192, DU: 7314, f4: 2, f1: 85, f2: 2, f3: 96).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.WelfareEffW3.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  .leaf

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW3.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  .leaf

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW3.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 .leaf (.node 0 .leaf .leaf))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW3.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW3.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 (.node 0 T100 T101) (.node 0 T102 T103))) (.node 0 (.node 0 (.node 0 T104 T105) (.node 0 T106 T107)) (.node 0 (.node 0 T108 T109) (.node 0 T110 T111)))) (.node 0 (.node 0 (.node 0 (.node 0 T112 T113) (.node 0 T114 T115)) (.node 0 (.node 0 T116 T117) (.node 0 T118 T119))) (.node 0 (.node 0 (.node 0 T120 T121) (.node 0 T122 T123)) (.node 0 (.node 0 T124 T125) (.node 0 T126 T127)))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node (checkA_node c100 c101) (checkA_node c102 c103))) (checkA_node (checkA_node (checkA_node c104 c105) (checkA_node c106 c107)) (checkA_node (checkA_node c108 c109) (checkA_node c110 c111)))) (checkA_node (checkA_node (checkA_node (checkA_node c112 c113) (checkA_node c114 c115)) (checkA_node (checkA_node c116 c117) (checkA_node c118 c119))) (checkA_node (checkA_node (checkA_node c120 c121) (checkA_node c122 c123)) (checkA_node (checkA_node c124 c125) (checkA_node c126 c127)))))))

end RevealingRR.CertCheck.WelfareEffW3.F_DL

namespace RevealingRR.CertCheck.WelfareEffW3.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 T100 T101)) (.node 0 (.node 0 T102 T103) (.node 0 T104 T105))) (.node 0 (.node 0 (.node 0 T106 T107) (.node 0 T108 T109)) (.node 0 (.node 0 T110 T111) (.node 0 T112 T113))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node c100 c101)) (checkA_node (checkA_node c102 c103) (checkA_node c104 c105))) (checkA_node (checkA_node (checkA_node c106 c107) (checkA_node c108 c109)) (checkA_node (checkA_node c110 c111) (checkA_node c112 c113))))))

end RevealingRR.CertCheck.WelfareEffW3.F_DU

namespace RevealingRR.CertCheck.WelfareEffW3.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_f4

namespace RevealingRR.CertCheck.WelfareEffW3.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_f1

namespace RevealingRR.CertCheck.WelfareEffW3.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_f2

namespace RevealingRR.CertCheck.WelfareEffW3.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW3

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW3.F_f3

namespace RevealingRR.CertCheck.WelfareEffW3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- **The bracket of `e⁰¹_C`** on this piece (`BracketFields`), by the kernel. -/
theorem bracket : BracketFields (Icc (307 / 400) (1059 / 1250)) Lf Uf := by
  intro τ hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ] F_Lpos.box0 := by
      simp only [F_Lpos.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Lpos.E F_Lpos.T F_Lpos.box0 F_Lpos.chk _ henv
    rw [F_Lpos.reify] at key
    linarith
  · unfold Uf Lf; norm_num
  · have henv : EnvMem 128 [τ] F_Uc.box0 := by
      simp only [F_Uc.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Uc.E F_Uc.T F_Uc.box0 F_Uc.chk _ henv
    rw [F_Uc.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiL.box0 := by
      simp only [F_phiL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiL.E F_phiL.T F_phiL.box0 F_phiL.chk _ henv
    rw [F_phiL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiU.box0 := by
      simp only [F_phiU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiU.E F_phiU.T F_phiU.box0 F_phiU.chk _ henv
    rw [F_phiU.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DL.box0 := by
      simp only [F_DL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DL.E F_DL.T F_DL.box0 F_DL.chk _ henv
    rw [F_DL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DU.box0 := by
      simp only [F_DU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DU.E F_DU.T F_DU.box0 F_DU.chk _ henv
    rw [F_DU.reify] at key
    linarith

/-- **The tube fields** on this piece (`TubeFields`), by the kernel. -/
theorem fields : TubeFields (Icc (307 / 400) (1059 / 1250)) Data_exclusive.centerS (chartθ' (9 / 10000) 4) Lf Uf := by
  intro τ hτ t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ, t] F_f4.box0 := by
      simp only [F_f4.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f4.E F_f4.T F_f4.box0 F_f4.chk _ henv
    rw [F_f4.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f1.box0 := by
      simp only [F_f1.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f1.E F_f1.T F_f1.box0 F_f1.chk _ henv
    rw [F_f1.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f2.box0 := by
      simp only [F_f2.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f2.E F_f2.T F_f2.box0 F_f2.chk _ henv
    rw [F_f2.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f3.box0 := by
      simp only [F_f3.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (307 / 400)) (hi := (1059 / 1250)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f3.E F_f3.T F_f3.box0 F_f3.chk _ henv
    rw [F_f3.reify] at key
    linarith

end RevealingRR.CertCheck.WelfareEffW3
