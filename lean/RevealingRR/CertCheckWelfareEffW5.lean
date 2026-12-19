import RevealingRR.CertCheckWelfareEffW5Data
import RevealingRR.CertCheckWelfareEffW5_DLPart0
import RevealingRR.CertCheckWelfareEffW5_DLPart1
import RevealingRR.CertCheckWelfareEffW5_DLPart2
import RevealingRR.CertCheckWelfareEffW5_DLPart3
import RevealingRR.CertCheckWelfareEffW5_DLPart4
import RevealingRR.CertCheckWelfareEffW5_DLPart5
import RevealingRR.CertCheckWelfareEffW5_DLPart6
import RevealingRR.CertCheckWelfareEffW5_DLPart7
import RevealingRR.CertCheckWelfareEffW5_DLPart8
import RevealingRR.CertCheckWelfareEffW5_DLPart9
import RevealingRR.CertCheckWelfareEffW5_DLPart10
import RevealingRR.CertCheckWelfareEffW5_DUPart0
import RevealingRR.CertCheckWelfareEffW5_DUPart1
import RevealingRR.CertCheckWelfareEffW5_DUPart2
import RevealingRR.CertCheckWelfareEffW5_DUPart3
import RevealingRR.CertCheckWelfareEffW5_DUPart4
import RevealingRR.CertCheckWelfareEffW5_DUPart5
import RevealingRR.CertCheckWelfareEffW5_DUPart6
import RevealingRR.CertCheckWelfareEffW5_DUPart7
import RevealingRR.CertCheckWelfareEffW5_DUPart8
import RevealingRR.CertCheckWelfareEffW5_DUPart9
import RevealingRR.CertCheckWelfareEffW5_DUPart10
import RevealingRR.CertCheckWelfareEffW5_f1Part0
import RevealingRR.CertCheckWelfareEffW5_f3Part0

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W5: tube `Sex`, `τ = e¹¹_C ∈ [(1121 / 1250), (371 / 400)]`

The fields `BracketFields`, `TubeFields` of `WelfareEffInterface.lean` (Section 7.4, welfare;
Figure `fig:ET`) on this piece, proved by the kernel with affine arithmetic (`checkA_sound`;
chunk theorems in the part modules). `Uf − Lf = 2δ` by hand.

Generated file (leaves: Lpos: 1, Uc: 1, phiL: 4, phiU: 13, DL: 16384, DU: 16384, f4: 2, f1: 683, f2: 2, f3: 701).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.WelfareEffW5.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  .leaf

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW5.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  .leaf

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW5.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW5.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW5.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 (.node 0 T100 T101) (.node 0 T102 T103))) (.node 0 (.node 0 (.node 0 T104 T105) (.node 0 T106 T107)) (.node 0 (.node 0 T108 T109) (.node 0 T110 T111)))) (.node 0 (.node 0 (.node 0 (.node 0 T112 T113) (.node 0 T114 T115)) (.node 0 (.node 0 T116 T117) (.node 0 T118 T119))) (.node 0 (.node 0 (.node 0 T120 T121) (.node 0 T122 T123)) (.node 0 (.node 0 T124 T125) (.node 0 T126 T127))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T128 T129) (.node 0 T130 T131)) (.node 0 (.node 0 T132 T133) (.node 0 T134 T135))) (.node 0 (.node 0 (.node 0 T136 T137) (.node 0 T138 T139)) (.node 0 (.node 0 T140 T141) (.node 0 T142 T143)))) (.node 0 (.node 0 (.node 0 (.node 0 T144 T145) (.node 0 T146 T147)) (.node 0 (.node 0 T148 T149) (.node 0 T150 T151))) (.node 0 (.node 0 (.node 0 T152 T153) (.node 0 T154 T155)) (.node 0 (.node 0 T156 T157) (.node 0 T158 T159))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T160 T161) (.node 0 T162 T163)) (.node 0 (.node 0 T164 T165) (.node 0 T166 T167))) (.node 0 (.node 0 (.node 0 T168 T169) (.node 0 T170 T171)) (.node 0 (.node 0 T172 T173) (.node 0 T174 T175)))) (.node 0 (.node 0 (.node 0 (.node 0 T176 T177) (.node 0 T178 T179)) (.node 0 (.node 0 T180 T181) (.node 0 T182 T183))) (.node 0 (.node 0 (.node 0 T184 T185) (.node 0 T186 T187)) (.node 0 (.node 0 T188 T189) (.node 0 T190 T191)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T192 T193) (.node 0 T194 T195)) (.node 0 (.node 0 T196 T197) (.node 0 T198 T199))) (.node 0 (.node 0 (.node 0 T200 T201) (.node 0 T202 T203)) (.node 0 (.node 0 T204 T205) (.node 0 T206 T207)))) (.node 0 (.node 0 (.node 0 (.node 0 T208 T209) (.node 0 T210 T211)) (.node 0 (.node 0 T212 T213) (.node 0 T214 T215))) (.node 0 (.node 0 (.node 0 T216 T217) (.node 0 T218 T219)) (.node 0 (.node 0 T220 T221) (.node 0 T222 T223))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T224 T225) (.node 0 T226 T227)) (.node 0 (.node 0 T228 T229) (.node 0 T230 T231))) (.node 0 (.node 0 (.node 0 T232 T233) (.node 0 T234 T235)) (.node 0 (.node 0 T236 T237) (.node 0 T238 T239)))) (.node 0 (.node 0 (.node 0 (.node 0 T240 T241) (.node 0 T242 T243)) (.node 0 (.node 0 T244 T245) (.node 0 T246 T247))) (.node 0 (.node 0 (.node 0 T248 T249) (.node 0 T250 T251)) (.node 0 (.node 0 T252 T253) (.node 0 T254 T255))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node (checkA_node c100 c101) (checkA_node c102 c103))) (checkA_node (checkA_node (checkA_node c104 c105) (checkA_node c106 c107)) (checkA_node (checkA_node c108 c109) (checkA_node c110 c111)))) (checkA_node (checkA_node (checkA_node (checkA_node c112 c113) (checkA_node c114 c115)) (checkA_node (checkA_node c116 c117) (checkA_node c118 c119))) (checkA_node (checkA_node (checkA_node c120 c121) (checkA_node c122 c123)) (checkA_node (checkA_node c124 c125) (checkA_node c126 c127))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c128 c129) (checkA_node c130 c131)) (checkA_node (checkA_node c132 c133) (checkA_node c134 c135))) (checkA_node (checkA_node (checkA_node c136 c137) (checkA_node c138 c139)) (checkA_node (checkA_node c140 c141) (checkA_node c142 c143)))) (checkA_node (checkA_node (checkA_node (checkA_node c144 c145) (checkA_node c146 c147)) (checkA_node (checkA_node c148 c149) (checkA_node c150 c151))) (checkA_node (checkA_node (checkA_node c152 c153) (checkA_node c154 c155)) (checkA_node (checkA_node c156 c157) (checkA_node c158 c159))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c160 c161) (checkA_node c162 c163)) (checkA_node (checkA_node c164 c165) (checkA_node c166 c167))) (checkA_node (checkA_node (checkA_node c168 c169) (checkA_node c170 c171)) (checkA_node (checkA_node c172 c173) (checkA_node c174 c175)))) (checkA_node (checkA_node (checkA_node (checkA_node c176 c177) (checkA_node c178 c179)) (checkA_node (checkA_node c180 c181) (checkA_node c182 c183))) (checkA_node (checkA_node (checkA_node c184 c185) (checkA_node c186 c187)) (checkA_node (checkA_node c188 c189) (checkA_node c190 c191)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c192 c193) (checkA_node c194 c195)) (checkA_node (checkA_node c196 c197) (checkA_node c198 c199))) (checkA_node (checkA_node (checkA_node c200 c201) (checkA_node c202 c203)) (checkA_node (checkA_node c204 c205) (checkA_node c206 c207)))) (checkA_node (checkA_node (checkA_node (checkA_node c208 c209) (checkA_node c210 c211)) (checkA_node (checkA_node c212 c213) (checkA_node c214 c215))) (checkA_node (checkA_node (checkA_node c216 c217) (checkA_node c218 c219)) (checkA_node (checkA_node c220 c221) (checkA_node c222 c223))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c224 c225) (checkA_node c226 c227)) (checkA_node (checkA_node c228 c229) (checkA_node c230 c231))) (checkA_node (checkA_node (checkA_node c232 c233) (checkA_node c234 c235)) (checkA_node (checkA_node c236 c237) (checkA_node c238 c239)))) (checkA_node (checkA_node (checkA_node (checkA_node c240 c241) (checkA_node c242 c243)) (checkA_node (checkA_node c244 c245) (checkA_node c246 c247))) (checkA_node (checkA_node (checkA_node c248 c249) (checkA_node c250 c251)) (checkA_node (checkA_node c252 c253) (checkA_node c254 c255))))))))

end RevealingRR.CertCheck.WelfareEffW5.F_DL

namespace RevealingRR.CertCheck.WelfareEffW5.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 (.node 0 T100 T101) (.node 0 T102 T103))) (.node 0 (.node 0 (.node 0 T104 T105) (.node 0 T106 T107)) (.node 0 (.node 0 T108 T109) (.node 0 T110 T111)))) (.node 0 (.node 0 (.node 0 (.node 0 T112 T113) (.node 0 T114 T115)) (.node 0 (.node 0 T116 T117) (.node 0 T118 T119))) (.node 0 (.node 0 (.node 0 T120 T121) (.node 0 T122 T123)) (.node 0 (.node 0 T124 T125) (.node 0 T126 T127))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T128 T129) (.node 0 T130 T131)) (.node 0 (.node 0 T132 T133) (.node 0 T134 T135))) (.node 0 (.node 0 (.node 0 T136 T137) (.node 0 T138 T139)) (.node 0 (.node 0 T140 T141) (.node 0 T142 T143)))) (.node 0 (.node 0 (.node 0 (.node 0 T144 T145) (.node 0 T146 T147)) (.node 0 (.node 0 T148 T149) (.node 0 T150 T151))) (.node 0 (.node 0 (.node 0 T152 T153) (.node 0 T154 T155)) (.node 0 (.node 0 T156 T157) (.node 0 T158 T159))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T160 T161) (.node 0 T162 T163)) (.node 0 (.node 0 T164 T165) (.node 0 T166 T167))) (.node 0 (.node 0 (.node 0 T168 T169) (.node 0 T170 T171)) (.node 0 (.node 0 T172 T173) (.node 0 T174 T175)))) (.node 0 (.node 0 (.node 0 (.node 0 T176 T177) (.node 0 T178 T179)) (.node 0 (.node 0 T180 T181) (.node 0 T182 T183))) (.node 0 (.node 0 (.node 0 T184 T185) (.node 0 T186 T187)) (.node 0 (.node 0 T188 T189) (.node 0 T190 T191)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T192 T193) (.node 0 T194 T195)) (.node 0 (.node 0 T196 T197) (.node 0 T198 T199))) (.node 0 (.node 0 (.node 0 T200 T201) (.node 0 T202 T203)) (.node 0 (.node 0 T204 T205) (.node 0 T206 T207)))) (.node 0 (.node 0 (.node 0 (.node 0 T208 T209) (.node 0 T210 T211)) (.node 0 (.node 0 T212 T213) (.node 0 T214 T215))) (.node 0 (.node 0 (.node 0 T216 T217) (.node 0 T218 T219)) (.node 0 (.node 0 T220 T221) (.node 0 T222 T223))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T224 T225) (.node 0 T226 T227)) (.node 0 (.node 0 T228 T229) (.node 0 T230 T231))) (.node 0 (.node 0 (.node 0 T232 T233) (.node 0 T234 T235)) (.node 0 (.node 0 T236 T237) (.node 0 T238 T239)))) (.node 0 (.node 0 (.node 0 (.node 0 T240 T241) (.node 0 T242 T243)) (.node 0 (.node 0 T244 T245) (.node 0 T246 T247))) (.node 0 (.node 0 (.node 0 T248 T249) (.node 0 T250 T251)) (.node 0 (.node 0 T252 T253) (.node 0 T254 T255))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node (checkA_node c100 c101) (checkA_node c102 c103))) (checkA_node (checkA_node (checkA_node c104 c105) (checkA_node c106 c107)) (checkA_node (checkA_node c108 c109) (checkA_node c110 c111)))) (checkA_node (checkA_node (checkA_node (checkA_node c112 c113) (checkA_node c114 c115)) (checkA_node (checkA_node c116 c117) (checkA_node c118 c119))) (checkA_node (checkA_node (checkA_node c120 c121) (checkA_node c122 c123)) (checkA_node (checkA_node c124 c125) (checkA_node c126 c127))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c128 c129) (checkA_node c130 c131)) (checkA_node (checkA_node c132 c133) (checkA_node c134 c135))) (checkA_node (checkA_node (checkA_node c136 c137) (checkA_node c138 c139)) (checkA_node (checkA_node c140 c141) (checkA_node c142 c143)))) (checkA_node (checkA_node (checkA_node (checkA_node c144 c145) (checkA_node c146 c147)) (checkA_node (checkA_node c148 c149) (checkA_node c150 c151))) (checkA_node (checkA_node (checkA_node c152 c153) (checkA_node c154 c155)) (checkA_node (checkA_node c156 c157) (checkA_node c158 c159))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c160 c161) (checkA_node c162 c163)) (checkA_node (checkA_node c164 c165) (checkA_node c166 c167))) (checkA_node (checkA_node (checkA_node c168 c169) (checkA_node c170 c171)) (checkA_node (checkA_node c172 c173) (checkA_node c174 c175)))) (checkA_node (checkA_node (checkA_node (checkA_node c176 c177) (checkA_node c178 c179)) (checkA_node (checkA_node c180 c181) (checkA_node c182 c183))) (checkA_node (checkA_node (checkA_node c184 c185) (checkA_node c186 c187)) (checkA_node (checkA_node c188 c189) (checkA_node c190 c191)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c192 c193) (checkA_node c194 c195)) (checkA_node (checkA_node c196 c197) (checkA_node c198 c199))) (checkA_node (checkA_node (checkA_node c200 c201) (checkA_node c202 c203)) (checkA_node (checkA_node c204 c205) (checkA_node c206 c207)))) (checkA_node (checkA_node (checkA_node (checkA_node c208 c209) (checkA_node c210 c211)) (checkA_node (checkA_node c212 c213) (checkA_node c214 c215))) (checkA_node (checkA_node (checkA_node c216 c217) (checkA_node c218 c219)) (checkA_node (checkA_node c220 c221) (checkA_node c222 c223))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c224 c225) (checkA_node c226 c227)) (checkA_node (checkA_node c228 c229) (checkA_node c230 c231))) (checkA_node (checkA_node (checkA_node c232 c233) (checkA_node c234 c235)) (checkA_node (checkA_node c236 c237) (checkA_node c238 c239)))) (checkA_node (checkA_node (checkA_node (checkA_node c240 c241) (checkA_node c242 c243)) (checkA_node (checkA_node c244 c245) (checkA_node c246 c247))) (checkA_node (checkA_node (checkA_node c248 c249) (checkA_node c250 c251)) (checkA_node (checkA_node c252 c253) (checkA_node c254 c255))))))))

end RevealingRR.CertCheck.WelfareEffW5.F_DU

namespace RevealingRR.CertCheck.WelfareEffW5.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_f4

namespace RevealingRR.CertCheck.WelfareEffW5.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 (.node 0 T5 T6)) (.node 0 (.node 0 T7 T8) (.node 0 T9 T10))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 (checkA_node c5 c6)) (checkA_node (checkA_node c7 c8) (checkA_node c9 c10))))

end RevealingRR.CertCheck.WelfareEffW5.F_f1

namespace RevealingRR.CertCheck.WelfareEffW5.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW5.F_f2

namespace RevealingRR.CertCheck.WelfareEffW5.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW5

def T : Tree :=
  (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 (.node 0 T5 T6)) (.node 0 (.node 0 T7 T8) (.node 0 T9 T10))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 (checkA_node c5 c6)) (checkA_node (checkA_node c7 c8) (checkA_node c9 c10))))

end RevealingRR.CertCheck.WelfareEffW5.F_f3

namespace RevealingRR.CertCheck.WelfareEffW5

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- **The bracket of `e⁰¹_C`** on this piece (`BracketFields`), by the kernel. -/
theorem bracket : BracketFields (Icc (1121 / 1250) (371 / 400)) Lf Uf := by
  intro τ hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ] F_Lpos.box0 := by
      simp only [F_Lpos.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Lpos.E F_Lpos.T F_Lpos.box0 F_Lpos.chk _ henv
    rw [F_Lpos.reify] at key
    linarith
  · unfold Uf Lf; norm_num
  · have henv : EnvMem 128 [τ] F_Uc.box0 := by
      simp only [F_Uc.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Uc.E F_Uc.T F_Uc.box0 F_Uc.chk _ henv
    rw [F_Uc.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiL.box0 := by
      simp only [F_phiL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiL.E F_phiL.T F_phiL.box0 F_phiL.chk _ henv
    rw [F_phiL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiU.box0 := by
      simp only [F_phiU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiU.E F_phiU.T F_phiU.box0 F_phiU.chk _ henv
    rw [F_phiU.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DL.box0 := by
      simp only [F_DL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DL.E F_DL.T F_DL.box0 F_DL.chk _ henv
    rw [F_DL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DU.box0 := by
      simp only [F_DU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DU.E F_DU.T F_DU.box0 F_DU.chk _ henv
    rw [F_DU.reify] at key
    linarith

/-- **The tube fields** on this piece (`TubeFields`), by the kernel. -/
theorem fields : TubeFields (Icc (1121 / 1250) (371 / 400)) Data_exclusive.centerS (chartθ' (9 / 10000) 4) Lf Uf := by
  intro τ hτ t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ, t] F_f4.box0 := by
      simp only [F_f4.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f4.E F_f4.T F_f4.box0 F_f4.chk _ henv
    rw [F_f4.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f1.box0 := by
      simp only [F_f1.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f1.E F_f1.T F_f1.box0 F_f1.chk _ henv
    rw [F_f1.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f2.box0 := by
      simp only [F_f2.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f2.E F_f2.T F_f2.box0 F_f2.chk _ henv
    rw [F_f2.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f3.box0 := by
      simp only [F_f3.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (1121 / 1250)) (hi := (371 / 400)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f3.E F_f3.T F_f3.box0 F_f3.chk _ henv
    rw [F_f3.reify] at key
    linarith

end RevealingRR.CertCheck.WelfareEffW5
