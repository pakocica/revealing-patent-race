import RevealingRR.CertCheckWelfareEffW6Data
import RevealingRR.CertCheckWelfareEffW6_DLPart0
import RevealingRR.CertCheckWelfareEffW6_DLPart1
import RevealingRR.CertCheckWelfareEffW6_DLPart2
import RevealingRR.CertCheckWelfareEffW6_DLPart3
import RevealingRR.CertCheckWelfareEffW6_DLPart4
import RevealingRR.CertCheckWelfareEffW6_DLPart5
import RevealingRR.CertCheckWelfareEffW6_DLPart6
import RevealingRR.CertCheckWelfareEffW6_DLPart7
import RevealingRR.CertCheckWelfareEffW6_DLPart8
import RevealingRR.CertCheckWelfareEffW6_DLPart9
import RevealingRR.CertCheckWelfareEffW6_DLPart10
import RevealingRR.CertCheckWelfareEffW6_DLPart11
import RevealingRR.CertCheckWelfareEffW6_DLPart12
import RevealingRR.CertCheckWelfareEffW6_DLPart13
import RevealingRR.CertCheckWelfareEffW6_DLPart14
import RevealingRR.CertCheckWelfareEffW6_DLPart15
import RevealingRR.CertCheckWelfareEffW6_DLPart16
import RevealingRR.CertCheckWelfareEffW6_DLPart17
import RevealingRR.CertCheckWelfareEffW6_DLPart18
import RevealingRR.CertCheckWelfareEffW6_DLPart19
import RevealingRR.CertCheckWelfareEffW6_DLPart20
import RevealingRR.CertCheckWelfareEffW6_DLPart21
import RevealingRR.CertCheckWelfareEffW6_DLPart22
import RevealingRR.CertCheckWelfareEffW6_DLPart23
import RevealingRR.CertCheckWelfareEffW6_DLPart24
import RevealingRR.CertCheckWelfareEffW6_DLPart25
import RevealingRR.CertCheckWelfareEffW6_DUPart0
import RevealingRR.CertCheckWelfareEffW6_DUPart1
import RevealingRR.CertCheckWelfareEffW6_DUPart2
import RevealingRR.CertCheckWelfareEffW6_DUPart3
import RevealingRR.CertCheckWelfareEffW6_DUPart4
import RevealingRR.CertCheckWelfareEffW6_DUPart5
import RevealingRR.CertCheckWelfareEffW6_DUPart6
import RevealingRR.CertCheckWelfareEffW6_DUPart7
import RevealingRR.CertCheckWelfareEffW6_DUPart8
import RevealingRR.CertCheckWelfareEffW6_DUPart9
import RevealingRR.CertCheckWelfareEffW6_DUPart10
import RevealingRR.CertCheckWelfareEffW6_DUPart11
import RevealingRR.CertCheckWelfareEffW6_DUPart12
import RevealingRR.CertCheckWelfareEffW6_DUPart13
import RevealingRR.CertCheckWelfareEffW6_DUPart14
import RevealingRR.CertCheckWelfareEffW6_DUPart15
import RevealingRR.CertCheckWelfareEffW6_DUPart16
import RevealingRR.CertCheckWelfareEffW6_DUPart17
import RevealingRR.CertCheckWelfareEffW6_DUPart18
import RevealingRR.CertCheckWelfareEffW6_DUPart19
import RevealingRR.CertCheckWelfareEffW6_DUPart20
import RevealingRR.CertCheckWelfareEffW6_DUPart21
import RevealingRR.CertCheckWelfareEffW6_f1Part0
import RevealingRR.CertCheckWelfareEffW6_f1Part1
import RevealingRR.CertCheckWelfareEffW6_f1Part2
import RevealingRR.CertCheckWelfareEffW6_f1Part3
import RevealingRR.CertCheckWelfareEffW6_f3Part0
import RevealingRR.CertCheckWelfareEffW6_f3Part1
import RevealingRR.CertCheckWelfareEffW6_f3Part2
import RevealingRR.CertCheckWelfareEffW6_f3Part3

set_option linter.style.longLine false
set_option maxRecDepth 100000

/-!
# Welfare effort comparisons, piece W6: tube `Sex`, `τ = e¹¹_C ∈ [(4637 / 5000), (4791 / 5000)]`

The fields `BracketFields`, `TubeFields` of `WelfareEffInterface.lean` (Section 7.4, welfare;
Figure `fig:ET`) on this piece, proved by the kernel with affine arithmetic (`checkA_sound`;
chunk theorems in the part modules). `Uf − Lf = 2δ` by hand.

Generated file (leaves: Lpos: 1, Uc: 2, phiL: 7, phiU: 36, DL: 38235, DU: 32768, f4: 3, f1: 4729, f2: 3, f3: 4803).
Do not edit. A wrong tree or transcription can only make the kernel check fail.
-/

namespace RevealingRR.CertCheck.WelfareEffW6.F_Lpos

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  .leaf

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_Lpos

namespace RevealingRR.CertCheck.WelfareEffW6.F_Uc

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 .leaf .leaf)

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_Uc

namespace RevealingRR.CertCheck.WelfareEffW6.F_phiL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 .leaf (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_phiL

namespace RevealingRR.CertCheck.WelfareEffW6.F_phiU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_phiU

namespace RevealingRR.CertCheck.WelfareEffW6.F_DL

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 (.node 0 T100 T101) (.node 0 T102 T103))) (.node 0 (.node 0 (.node 0 T104 T105) (.node 0 T106 T107)) (.node 0 (.node 0 T108 T109) (.node 0 T110 T111)))) (.node 0 (.node 0 (.node 0 (.node 0 T112 T113) (.node 0 T114 T115)) (.node 0 (.node 0 T116 T117) (.node 0 T118 T119))) (.node 0 (.node 0 (.node 0 T120 T121) (.node 0 T122 T123)) (.node 0 (.node 0 T124 T125) (.node 0 T126 T127))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T128 T129) (.node 0 T130 T131)) (.node 0 (.node 0 T132 T133) (.node 0 T134 T135))) (.node 0 (.node 0 (.node 0 T136 T137) (.node 0 T138 T139)) (.node 0 (.node 0 T140 T141) (.node 0 T142 T143)))) (.node 0 (.node 0 (.node 0 (.node 0 T144 T145) (.node 0 T146 T147)) (.node 0 (.node 0 T148 T149) (.node 0 T150 T151))) (.node 0 (.node 0 (.node 0 T152 T153) (.node 0 T154 T155)) (.node 0 (.node 0 T156 T157) (.node 0 T158 T159))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T160 T161) (.node 0 T162 T163)) (.node 0 (.node 0 T164 T165) (.node 0 T166 T167))) (.node 0 (.node 0 (.node 0 T168 T169) T170) (.node 0 T171 T172))) (.node 0 (.node 0 (.node 0 T173 T174) (.node 0 T175 T176)) (.node 0 (.node 0 T177 T178) (.node 0 T179 T180))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T181 T182) (.node 0 T183 T184)) (.node 0 (.node 0 T185 T186) (.node 0 T187 T188))) (.node 0 (.node 0 (.node 0 T189 T190) (.node 0 T191 T192)) (.node 0 (.node 0 T193 T194) (.node 0 T195 T196)))) (.node 0 (.node 0 (.node 0 (.node 0 T197 T198) (.node 0 T199 T200)) (.node 0 (.node 0 T201 T202) (.node 0 T203 T204))) (.node 0 (.node 0 (.node 0 T205 T206) (.node 0 T207 T208)) (.node 0 (.node 0 T209 T210) (.node 0 T211 T212))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T213 T214) (.node 0 T215 T216)) (.node 0 (.node 0 T217 T218) (.node 0 T219 T220))) (.node 0 (.node 0 (.node 0 T221 T222) (.node 0 T223 T224)) (.node 0 (.node 0 T225 T226) (.node 0 T227 T228)))) (.node 0 (.node 0 (.node 0 (.node 0 T229 T230) (.node 0 T231 T232)) (.node 0 (.node 0 T233 T234) (.node 0 T235 T236))) (.node 0 (.node 0 (.node 0 T237 T238) (.node 0 T239 T240)) (.node 0 (.node 0 T241 T242) (.node 0 T243 T244))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T245 T246) (.node 0 T247 T248)) (.node 0 (.node 0 T249 T250) (.node 0 T251 T252))) (.node 0 (.node 0 (.node 0 T253 T254) (.node 0 T255 T256)) (.node 0 (.node 0 T257 T258) (.node 0 T259 T260)))) (.node 0 (.node 0 (.node 0 (.node 0 T261 T262) (.node 0 T263 T264)) (.node 0 (.node 0 T265 T266) (.node 0 T267 T268))) (.node 0 (.node 0 (.node 0 T269 T270) (.node 0 T271 T272)) (.node 0 (.node 0 T273 T274) (.node 0 T275 T276)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T277 T278) (.node 0 T279 T280)) (.node 0 (.node 0 T281 T282) (.node 0 T283 T284))) (.node 0 (.node 0 (.node 0 T285 T286) (.node 0 T287 T288)) (.node 0 (.node 0 T289 T290) (.node 0 T291 T292)))) (.node 0 (.node 0 (.node 0 (.node 0 T293 T294) (.node 0 T295 T296)) (.node 0 (.node 0 T297 T298) (.node 0 T299 T300))) (.node 0 (.node 0 (.node 0 T301 T302) (.node 0 T303 T304)) (.node 0 (.node 0 T305 T306) (.node 0 T307 T308))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T309 T310) (.node 0 T311 T312)) (.node 0 (.node 0 T313 T314) (.node 0 T315 T316))) (.node 0 (.node 0 (.node 0 T317 T318) (.node 0 T319 T320)) (.node 0 (.node 0 T321 T322) (.node 0 T323 T324)))) (.node 0 (.node 0 (.node 0 (.node 0 T325 T326) (.node 0 T327 T328)) (.node 0 (.node 0 T329 T330) (.node 0 T331 T332))) (.node 0 (.node 0 (.node 0 T333 T334) (.node 0 T335 T336)) (.node 0 (.node 0 T337 T338) (.node 0 T339 T340)))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T341 T342) (.node 0 T343 T344)) (.node 0 (.node 0 T345 T346) (.node 0 T347 T348))) (.node 0 (.node 0 (.node 0 T349 T350) (.node 0 T351 T352)) (.node 0 (.node 0 T353 T354) (.node 0 T355 T356)))) (.node 0 (.node 0 (.node 0 (.node 0 T357 T358) (.node 0 T359 T360)) (.node 0 (.node 0 T361 T362) (.node 0 T363 T364))) (.node 0 (.node 0 (.node 0 T365 T366) (.node 0 T367 T368)) (.node 0 (.node 0 T369 T370) (.node 0 T371 T372))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T373 T374) (.node 0 T375 T376)) (.node 0 (.node 0 T377 T378) (.node 0 T379 T380))) (.node 0 (.node 0 (.node 0 T381 T382) (.node 0 T383 T384)) (.node 0 (.node 0 T385 T386) (.node 0 T387 T388)))) (.node 0 (.node 0 (.node 0 (.node 0 T389 T390) (.node 0 T391 T392)) (.node 0 (.node 0 T393 T394) (.node 0 T395 T396))) (.node 0 (.node 0 (.node 0 T397 T398) (.node 0 T399 T400)) (.node 0 (.node 0 T401 T402) (.node 0 T403 T404)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T405 T406) (.node 0 T407 T408)) (.node 0 (.node 0 T409 T410) (.node 0 T411 T412))) (.node 0 (.node 0 (.node 0 T413 T414) (.node 0 T415 T416)) (.node 0 (.node 0 T417 T418) (.node 0 T419 T420)))) (.node 0 (.node 0 (.node 0 (.node 0 T421 T422) (.node 0 T423 T424)) (.node 0 (.node 0 T425 T426) (.node 0 T427 T428))) (.node 0 (.node 0 (.node 0 T429 T430) (.node 0 T431 T432)) (.node 0 (.node 0 T433 T434) (.node 0 T435 T436))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T437 T438) (.node 0 T439 T440)) (.node 0 (.node 0 T441 T442) (.node 0 T443 T444))) (.node 0 (.node 0 (.node 0 T445 T446) (.node 0 T447 T448)) (.node 0 (.node 0 T449 T450) (.node 0 T451 T452)))) (.node 0 (.node 0 (.node 0 (.node 0 T453 T454) (.node 0 T455 T456)) (.node 0 (.node 0 T457 T458) (.node 0 T459 T460))) (.node 0 (.node 0 (.node 0 T461 T462) (.node 0 T463 T464)) (.node 0 (.node 0 T465 T466) (.node 0 T467 T468))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T469 T470) (.node 0 T471 T472)) (.node 0 (.node 0 T473 T474) (.node 0 T475 T476))) (.node 0 (.node 0 (.node 0 T477 T478) (.node 0 T479 T480)) (.node 0 (.node 0 T481 T482) (.node 0 T483 T484)))) (.node 0 (.node 0 (.node 0 (.node 0 T485 T486) (.node 0 T487 T488)) (.node 0 (.node 0 T489 T490) (.node 0 T491 T492))) (.node 0 (.node 0 (.node 0 T493 T494) (.node 0 T495 T496)) (.node 0 (.node 0 T497 T498) (.node 0 T499 T500))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T501 T502) (.node 0 T503 T504)) (.node 0 (.node 0 T505 T506) (.node 0 T507 T508))) (.node 0 (.node 0 (.node 0 T509 T510) (.node 0 T511 T512)) (.node 0 (.node 0 T513 T514) (.node 0 T515 T516)))) (.node 0 (.node 0 (.node 0 (.node 0 T517 T518) (.node 0 T519 T520)) (.node 0 (.node 0 T521 T522) (.node 0 T523 T524))) (.node 0 (.node 0 (.node 0 T525 T526) (.node 0 T527 T528)) (.node 0 (.node 0 T529 T530) (.node 0 T531 T532)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T533 T534) (.node 0 T535 T536)) (.node 0 (.node 0 T537 T538) (.node 0 T539 T540))) (.node 0 (.node 0 (.node 0 T541 T542) (.node 0 T543 T544)) (.node 0 (.node 0 T545 T546) (.node 0 T547 T548)))) (.node 0 (.node 0 (.node 0 (.node 0 T549 T550) (.node 0 T551 T552)) (.node 0 (.node 0 T553 T554) (.node 0 T555 T556))) (.node 0 (.node 0 (.node 0 T557 T558) (.node 0 T559 T560)) (.node 0 (.node 0 T561 T562) (.node 0 T563 T564))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T565 T566) (.node 0 T567 T568)) (.node 0 (.node 0 T569 T570) (.node 0 T571 T572))) (.node 0 (.node 0 (.node 0 T573 T574) (.node 0 T575 T576)) (.node 0 (.node 0 T577 T578) (.node 0 T579 T580)))) (.node 0 (.node 0 (.node 0 (.node 0 T581 T582) (.node 0 T583 T584)) (.node 0 (.node 0 T585 T586) (.node 0 T587 T588))) (.node 0 (.node 0 (.node 0 T589 T590) (.node 0 T591 T592)) (.node 0 (.node 0 T593 T594) (.node 0 T595 T596)))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node (checkA_node c100 c101) (checkA_node c102 c103))) (checkA_node (checkA_node (checkA_node c104 c105) (checkA_node c106 c107)) (checkA_node (checkA_node c108 c109) (checkA_node c110 c111)))) (checkA_node (checkA_node (checkA_node (checkA_node c112 c113) (checkA_node c114 c115)) (checkA_node (checkA_node c116 c117) (checkA_node c118 c119))) (checkA_node (checkA_node (checkA_node c120 c121) (checkA_node c122 c123)) (checkA_node (checkA_node c124 c125) (checkA_node c126 c127))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c128 c129) (checkA_node c130 c131)) (checkA_node (checkA_node c132 c133) (checkA_node c134 c135))) (checkA_node (checkA_node (checkA_node c136 c137) (checkA_node c138 c139)) (checkA_node (checkA_node c140 c141) (checkA_node c142 c143)))) (checkA_node (checkA_node (checkA_node (checkA_node c144 c145) (checkA_node c146 c147)) (checkA_node (checkA_node c148 c149) (checkA_node c150 c151))) (checkA_node (checkA_node (checkA_node c152 c153) (checkA_node c154 c155)) (checkA_node (checkA_node c156 c157) (checkA_node c158 c159))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c160 c161) (checkA_node c162 c163)) (checkA_node (checkA_node c164 c165) (checkA_node c166 c167))) (checkA_node (checkA_node (checkA_node c168 c169) c170) (checkA_node c171 c172))) (checkA_node (checkA_node (checkA_node c173 c174) (checkA_node c175 c176)) (checkA_node (checkA_node c177 c178) (checkA_node c179 c180))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c181 c182) (checkA_node c183 c184)) (checkA_node (checkA_node c185 c186) (checkA_node c187 c188))) (checkA_node (checkA_node (checkA_node c189 c190) (checkA_node c191 c192)) (checkA_node (checkA_node c193 c194) (checkA_node c195 c196)))) (checkA_node (checkA_node (checkA_node (checkA_node c197 c198) (checkA_node c199 c200)) (checkA_node (checkA_node c201 c202) (checkA_node c203 c204))) (checkA_node (checkA_node (checkA_node c205 c206) (checkA_node c207 c208)) (checkA_node (checkA_node c209 c210) (checkA_node c211 c212))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c213 c214) (checkA_node c215 c216)) (checkA_node (checkA_node c217 c218) (checkA_node c219 c220))) (checkA_node (checkA_node (checkA_node c221 c222) (checkA_node c223 c224)) (checkA_node (checkA_node c225 c226) (checkA_node c227 c228)))) (checkA_node (checkA_node (checkA_node (checkA_node c229 c230) (checkA_node c231 c232)) (checkA_node (checkA_node c233 c234) (checkA_node c235 c236))) (checkA_node (checkA_node (checkA_node c237 c238) (checkA_node c239 c240)) (checkA_node (checkA_node c241 c242) (checkA_node c243 c244))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c245 c246) (checkA_node c247 c248)) (checkA_node (checkA_node c249 c250) (checkA_node c251 c252))) (checkA_node (checkA_node (checkA_node c253 c254) (checkA_node c255 c256)) (checkA_node (checkA_node c257 c258) (checkA_node c259 c260)))) (checkA_node (checkA_node (checkA_node (checkA_node c261 c262) (checkA_node c263 c264)) (checkA_node (checkA_node c265 c266) (checkA_node c267 c268))) (checkA_node (checkA_node (checkA_node c269 c270) (checkA_node c271 c272)) (checkA_node (checkA_node c273 c274) (checkA_node c275 c276)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c277 c278) (checkA_node c279 c280)) (checkA_node (checkA_node c281 c282) (checkA_node c283 c284))) (checkA_node (checkA_node (checkA_node c285 c286) (checkA_node c287 c288)) (checkA_node (checkA_node c289 c290) (checkA_node c291 c292)))) (checkA_node (checkA_node (checkA_node (checkA_node c293 c294) (checkA_node c295 c296)) (checkA_node (checkA_node c297 c298) (checkA_node c299 c300))) (checkA_node (checkA_node (checkA_node c301 c302) (checkA_node c303 c304)) (checkA_node (checkA_node c305 c306) (checkA_node c307 c308))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c309 c310) (checkA_node c311 c312)) (checkA_node (checkA_node c313 c314) (checkA_node c315 c316))) (checkA_node (checkA_node (checkA_node c317 c318) (checkA_node c319 c320)) (checkA_node (checkA_node c321 c322) (checkA_node c323 c324)))) (checkA_node (checkA_node (checkA_node (checkA_node c325 c326) (checkA_node c327 c328)) (checkA_node (checkA_node c329 c330) (checkA_node c331 c332))) (checkA_node (checkA_node (checkA_node c333 c334) (checkA_node c335 c336)) (checkA_node (checkA_node c337 c338) (checkA_node c339 c340)))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c341 c342) (checkA_node c343 c344)) (checkA_node (checkA_node c345 c346) (checkA_node c347 c348))) (checkA_node (checkA_node (checkA_node c349 c350) (checkA_node c351 c352)) (checkA_node (checkA_node c353 c354) (checkA_node c355 c356)))) (checkA_node (checkA_node (checkA_node (checkA_node c357 c358) (checkA_node c359 c360)) (checkA_node (checkA_node c361 c362) (checkA_node c363 c364))) (checkA_node (checkA_node (checkA_node c365 c366) (checkA_node c367 c368)) (checkA_node (checkA_node c369 c370) (checkA_node c371 c372))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c373 c374) (checkA_node c375 c376)) (checkA_node (checkA_node c377 c378) (checkA_node c379 c380))) (checkA_node (checkA_node (checkA_node c381 c382) (checkA_node c383 c384)) (checkA_node (checkA_node c385 c386) (checkA_node c387 c388)))) (checkA_node (checkA_node (checkA_node (checkA_node c389 c390) (checkA_node c391 c392)) (checkA_node (checkA_node c393 c394) (checkA_node c395 c396))) (checkA_node (checkA_node (checkA_node c397 c398) (checkA_node c399 c400)) (checkA_node (checkA_node c401 c402) (checkA_node c403 c404)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c405 c406) (checkA_node c407 c408)) (checkA_node (checkA_node c409 c410) (checkA_node c411 c412))) (checkA_node (checkA_node (checkA_node c413 c414) (checkA_node c415 c416)) (checkA_node (checkA_node c417 c418) (checkA_node c419 c420)))) (checkA_node (checkA_node (checkA_node (checkA_node c421 c422) (checkA_node c423 c424)) (checkA_node (checkA_node c425 c426) (checkA_node c427 c428))) (checkA_node (checkA_node (checkA_node c429 c430) (checkA_node c431 c432)) (checkA_node (checkA_node c433 c434) (checkA_node c435 c436))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c437 c438) (checkA_node c439 c440)) (checkA_node (checkA_node c441 c442) (checkA_node c443 c444))) (checkA_node (checkA_node (checkA_node c445 c446) (checkA_node c447 c448)) (checkA_node (checkA_node c449 c450) (checkA_node c451 c452)))) (checkA_node (checkA_node (checkA_node (checkA_node c453 c454) (checkA_node c455 c456)) (checkA_node (checkA_node c457 c458) (checkA_node c459 c460))) (checkA_node (checkA_node (checkA_node c461 c462) (checkA_node c463 c464)) (checkA_node (checkA_node c465 c466) (checkA_node c467 c468))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c469 c470) (checkA_node c471 c472)) (checkA_node (checkA_node c473 c474) (checkA_node c475 c476))) (checkA_node (checkA_node (checkA_node c477 c478) (checkA_node c479 c480)) (checkA_node (checkA_node c481 c482) (checkA_node c483 c484)))) (checkA_node (checkA_node (checkA_node (checkA_node c485 c486) (checkA_node c487 c488)) (checkA_node (checkA_node c489 c490) (checkA_node c491 c492))) (checkA_node (checkA_node (checkA_node c493 c494) (checkA_node c495 c496)) (checkA_node (checkA_node c497 c498) (checkA_node c499 c500))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c501 c502) (checkA_node c503 c504)) (checkA_node (checkA_node c505 c506) (checkA_node c507 c508))) (checkA_node (checkA_node (checkA_node c509 c510) (checkA_node c511 c512)) (checkA_node (checkA_node c513 c514) (checkA_node c515 c516)))) (checkA_node (checkA_node (checkA_node (checkA_node c517 c518) (checkA_node c519 c520)) (checkA_node (checkA_node c521 c522) (checkA_node c523 c524))) (checkA_node (checkA_node (checkA_node c525 c526) (checkA_node c527 c528)) (checkA_node (checkA_node c529 c530) (checkA_node c531 c532)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c533 c534) (checkA_node c535 c536)) (checkA_node (checkA_node c537 c538) (checkA_node c539 c540))) (checkA_node (checkA_node (checkA_node c541 c542) (checkA_node c543 c544)) (checkA_node (checkA_node c545 c546) (checkA_node c547 c548)))) (checkA_node (checkA_node (checkA_node (checkA_node c549 c550) (checkA_node c551 c552)) (checkA_node (checkA_node c553 c554) (checkA_node c555 c556))) (checkA_node (checkA_node (checkA_node c557 c558) (checkA_node c559 c560)) (checkA_node (checkA_node c561 c562) (checkA_node c563 c564))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c565 c566) (checkA_node c567 c568)) (checkA_node (checkA_node c569 c570) (checkA_node c571 c572))) (checkA_node (checkA_node (checkA_node c573 c574) (checkA_node c575 c576)) (checkA_node (checkA_node c577 c578) (checkA_node c579 c580)))) (checkA_node (checkA_node (checkA_node (checkA_node c581 c582) (checkA_node c583 c584)) (checkA_node (checkA_node c585 c586) (checkA_node c587 c588))) (checkA_node (checkA_node (checkA_node c589 c590) (checkA_node c591 c592)) (checkA_node (checkA_node c593 c594) (checkA_node c595 c596)))))))))

end RevealingRR.CertCheck.WelfareEffW6.F_DL

namespace RevealingRR.CertCheck.WelfareEffW6.F_DU

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T0 T1) (.node 0 T2 T3)) (.node 0 (.node 0 T4 T5) (.node 0 T6 T7))) (.node 0 (.node 0 (.node 0 T8 T9) (.node 0 T10 T11)) (.node 0 (.node 0 T12 T13) (.node 0 T14 T15)))) (.node 0 (.node 0 (.node 0 (.node 0 T16 T17) (.node 0 T18 T19)) (.node 0 (.node 0 T20 T21) (.node 0 T22 T23))) (.node 0 (.node 0 (.node 0 T24 T25) (.node 0 T26 T27)) (.node 0 (.node 0 T28 T29) (.node 0 T30 T31))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T32 T33) (.node 0 T34 T35)) (.node 0 (.node 0 T36 T37) (.node 0 T38 T39))) (.node 0 (.node 0 (.node 0 T40 T41) (.node 0 T42 T43)) (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)))) (.node 0 (.node 0 (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)) (.node 0 (.node 0 T52 T53) (.node 0 T54 T55))) (.node 0 (.node 0 (.node 0 T56 T57) (.node 0 T58 T59)) (.node 0 (.node 0 T60 T61) (.node 0 T62 T63)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T64 T65) (.node 0 T66 T67)) (.node 0 (.node 0 T68 T69) (.node 0 T70 T71))) (.node 0 (.node 0 (.node 0 T72 T73) (.node 0 T74 T75)) (.node 0 (.node 0 T76 T77) (.node 0 T78 T79)))) (.node 0 (.node 0 (.node 0 (.node 0 T80 T81) (.node 0 T82 T83)) (.node 0 (.node 0 T84 T85) (.node 0 T86 T87))) (.node 0 (.node 0 (.node 0 T88 T89) (.node 0 T90 T91)) (.node 0 (.node 0 T92 T93) (.node 0 T94 T95))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T96 T97) (.node 0 T98 T99)) (.node 0 (.node 0 T100 T101) (.node 0 T102 T103))) (.node 0 (.node 0 (.node 0 T104 T105) (.node 0 T106 T107)) (.node 0 (.node 0 T108 T109) (.node 0 T110 T111)))) (.node 0 (.node 0 (.node 0 (.node 0 T112 T113) (.node 0 T114 T115)) (.node 0 (.node 0 T116 T117) (.node 0 T118 T119))) (.node 0 (.node 0 (.node 0 T120 T121) (.node 0 T122 T123)) (.node 0 (.node 0 T124 T125) (.node 0 T126 T127))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T128 T129) (.node 0 T130 T131)) (.node 0 (.node 0 T132 T133) (.node 0 T134 T135))) (.node 0 (.node 0 (.node 0 T136 T137) (.node 0 T138 T139)) (.node 0 (.node 0 T140 T141) (.node 0 T142 T143)))) (.node 0 (.node 0 (.node 0 (.node 0 T144 T145) (.node 0 T146 T147)) (.node 0 (.node 0 T148 T149) (.node 0 T150 T151))) (.node 0 (.node 0 (.node 0 T152 T153) (.node 0 T154 T155)) (.node 0 (.node 0 T156 T157) (.node 0 T158 T159))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T160 T161) (.node 0 T162 T163)) (.node 0 (.node 0 T164 T165) (.node 0 T166 T167))) (.node 0 (.node 0 (.node 0 T168 T169) (.node 0 T170 T171)) (.node 0 (.node 0 T172 T173) (.node 0 T174 T175)))) (.node 0 (.node 0 (.node 0 (.node 0 T176 T177) (.node 0 T178 T179)) (.node 0 (.node 0 T180 T181) (.node 0 T182 T183))) (.node 0 (.node 0 (.node 0 T184 T185) (.node 0 T186 T187)) (.node 0 (.node 0 T188 T189) (.node 0 T190 T191)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T192 T193) (.node 0 T194 T195)) (.node 0 (.node 0 T196 T197) (.node 0 T198 T199))) (.node 0 (.node 0 (.node 0 T200 T201) (.node 0 T202 T203)) (.node 0 (.node 0 T204 T205) (.node 0 T206 T207)))) (.node 0 (.node 0 (.node 0 (.node 0 T208 T209) (.node 0 T210 T211)) (.node 0 (.node 0 T212 T213) (.node 0 T214 T215))) (.node 0 (.node 0 (.node 0 T216 T217) (.node 0 T218 T219)) (.node 0 (.node 0 T220 T221) (.node 0 T222 T223))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T224 T225) (.node 0 T226 T227)) (.node 0 (.node 0 T228 T229) (.node 0 T230 T231))) (.node 0 (.node 0 (.node 0 T232 T233) (.node 0 T234 T235)) (.node 0 (.node 0 T236 T237) (.node 0 T238 T239)))) (.node 0 (.node 0 (.node 0 (.node 0 T240 T241) (.node 0 T242 T243)) (.node 0 (.node 0 T244 T245) (.node 0 T246 T247))) (.node 0 (.node 0 (.node 0 T248 T249) (.node 0 T250 T251)) (.node 0 (.node 0 T252 T253) (.node 0 T254 T255)))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T256 T257) (.node 0 T258 T259)) (.node 0 (.node 0 T260 T261) (.node 0 T262 T263))) (.node 0 (.node 0 (.node 0 T264 T265) (.node 0 T266 T267)) (.node 0 (.node 0 T268 T269) (.node 0 T270 T271)))) (.node 0 (.node 0 (.node 0 (.node 0 T272 T273) (.node 0 T274 T275)) (.node 0 (.node 0 T276 T277) (.node 0 T278 T279))) (.node 0 (.node 0 (.node 0 T280 T281) (.node 0 T282 T283)) (.node 0 (.node 0 T284 T285) (.node 0 T286 T287))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T288 T289) (.node 0 T290 T291)) (.node 0 (.node 0 T292 T293) (.node 0 T294 T295))) (.node 0 (.node 0 (.node 0 T296 T297) (.node 0 T298 T299)) (.node 0 (.node 0 T300 T301) (.node 0 T302 T303)))) (.node 0 (.node 0 (.node 0 (.node 0 T304 T305) (.node 0 T306 T307)) (.node 0 (.node 0 T308 T309) (.node 0 T310 T311))) (.node 0 (.node 0 (.node 0 T312 T313) (.node 0 T314 T315)) (.node 0 (.node 0 T316 T317) (.node 0 T318 T319)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T320 T321) (.node 0 T322 T323)) (.node 0 (.node 0 T324 T325) (.node 0 T326 T327))) (.node 0 (.node 0 (.node 0 T328 T329) (.node 0 T330 T331)) (.node 0 (.node 0 T332 T333) (.node 0 T334 T335)))) (.node 0 (.node 0 (.node 0 (.node 0 T336 T337) (.node 0 T338 T339)) (.node 0 (.node 0 T340 T341) (.node 0 T342 T343))) (.node 0 (.node 0 (.node 0 T344 T345) (.node 0 T346 T347)) (.node 0 (.node 0 T348 T349) (.node 0 T350 T351))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T352 T353) (.node 0 T354 T355)) (.node 0 (.node 0 T356 T357) (.node 0 T358 T359))) (.node 0 (.node 0 (.node 0 T360 T361) (.node 0 T362 T363)) (.node 0 (.node 0 T364 T365) (.node 0 T366 T367)))) (.node 0 (.node 0 (.node 0 (.node 0 T368 T369) (.node 0 T370 T371)) (.node 0 (.node 0 T372 T373) (.node 0 T374 T375))) (.node 0 (.node 0 (.node 0 T376 T377) (.node 0 T378 T379)) (.node 0 (.node 0 T380 T381) (.node 0 T382 T383))))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T384 T385) (.node 0 T386 T387)) (.node 0 (.node 0 T388 T389) (.node 0 T390 T391))) (.node 0 (.node 0 (.node 0 T392 T393) (.node 0 T394 T395)) (.node 0 (.node 0 T396 T397) (.node 0 T398 T399)))) (.node 0 (.node 0 (.node 0 (.node 0 T400 T401) (.node 0 T402 T403)) (.node 0 (.node 0 T404 T405) (.node 0 T406 T407))) (.node 0 (.node 0 (.node 0 T408 T409) (.node 0 T410 T411)) (.node 0 (.node 0 T412 T413) (.node 0 T414 T415))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T416 T417) (.node 0 T418 T419)) (.node 0 (.node 0 T420 T421) (.node 0 T422 T423))) (.node 0 (.node 0 (.node 0 T424 T425) (.node 0 T426 T427)) (.node 0 (.node 0 T428 T429) (.node 0 T430 T431)))) (.node 0 (.node 0 (.node 0 (.node 0 T432 T433) (.node 0 T434 T435)) (.node 0 (.node 0 T436 T437) (.node 0 T438 T439))) (.node 0 (.node 0 (.node 0 T440 T441) (.node 0 T442 T443)) (.node 0 (.node 0 T444 T445) (.node 0 T446 T447)))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T448 T449) (.node 0 T450 T451)) (.node 0 (.node 0 T452 T453) (.node 0 T454 T455))) (.node 0 (.node 0 (.node 0 T456 T457) (.node 0 T458 T459)) (.node 0 (.node 0 T460 T461) (.node 0 T462 T463)))) (.node 0 (.node 0 (.node 0 (.node 0 T464 T465) (.node 0 T466 T467)) (.node 0 (.node 0 T468 T469) (.node 0 T470 T471))) (.node 0 (.node 0 (.node 0 T472 T473) (.node 0 T474 T475)) (.node 0 (.node 0 T476 T477) (.node 0 T478 T479))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T480 T481) (.node 0 T482 T483)) (.node 0 (.node 0 T484 T485) (.node 0 T486 T487))) (.node 0 (.node 0 (.node 0 T488 T489) (.node 0 T490 T491)) (.node 0 (.node 0 T492 T493) (.node 0 T494 T495)))) (.node 0 (.node 0 (.node 0 (.node 0 T496 T497) (.node 0 T498 T499)) (.node 0 (.node 0 T500 T501) (.node 0 T502 T503))) (.node 0 (.node 0 (.node 0 T504 T505) (.node 0 T506 T507)) (.node 0 (.node 0 T508 T509) (.node 0 T510 T511)))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c0 c1) (checkA_node c2 c3)) (checkA_node (checkA_node c4 c5) (checkA_node c6 c7))) (checkA_node (checkA_node (checkA_node c8 c9) (checkA_node c10 c11)) (checkA_node (checkA_node c12 c13) (checkA_node c14 c15)))) (checkA_node (checkA_node (checkA_node (checkA_node c16 c17) (checkA_node c18 c19)) (checkA_node (checkA_node c20 c21) (checkA_node c22 c23))) (checkA_node (checkA_node (checkA_node c24 c25) (checkA_node c26 c27)) (checkA_node (checkA_node c28 c29) (checkA_node c30 c31))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c32 c33) (checkA_node c34 c35)) (checkA_node (checkA_node c36 c37) (checkA_node c38 c39))) (checkA_node (checkA_node (checkA_node c40 c41) (checkA_node c42 c43)) (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)))) (checkA_node (checkA_node (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)) (checkA_node (checkA_node c52 c53) (checkA_node c54 c55))) (checkA_node (checkA_node (checkA_node c56 c57) (checkA_node c58 c59)) (checkA_node (checkA_node c60 c61) (checkA_node c62 c63)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c64 c65) (checkA_node c66 c67)) (checkA_node (checkA_node c68 c69) (checkA_node c70 c71))) (checkA_node (checkA_node (checkA_node c72 c73) (checkA_node c74 c75)) (checkA_node (checkA_node c76 c77) (checkA_node c78 c79)))) (checkA_node (checkA_node (checkA_node (checkA_node c80 c81) (checkA_node c82 c83)) (checkA_node (checkA_node c84 c85) (checkA_node c86 c87))) (checkA_node (checkA_node (checkA_node c88 c89) (checkA_node c90 c91)) (checkA_node (checkA_node c92 c93) (checkA_node c94 c95))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c96 c97) (checkA_node c98 c99)) (checkA_node (checkA_node c100 c101) (checkA_node c102 c103))) (checkA_node (checkA_node (checkA_node c104 c105) (checkA_node c106 c107)) (checkA_node (checkA_node c108 c109) (checkA_node c110 c111)))) (checkA_node (checkA_node (checkA_node (checkA_node c112 c113) (checkA_node c114 c115)) (checkA_node (checkA_node c116 c117) (checkA_node c118 c119))) (checkA_node (checkA_node (checkA_node c120 c121) (checkA_node c122 c123)) (checkA_node (checkA_node c124 c125) (checkA_node c126 c127))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c128 c129) (checkA_node c130 c131)) (checkA_node (checkA_node c132 c133) (checkA_node c134 c135))) (checkA_node (checkA_node (checkA_node c136 c137) (checkA_node c138 c139)) (checkA_node (checkA_node c140 c141) (checkA_node c142 c143)))) (checkA_node (checkA_node (checkA_node (checkA_node c144 c145) (checkA_node c146 c147)) (checkA_node (checkA_node c148 c149) (checkA_node c150 c151))) (checkA_node (checkA_node (checkA_node c152 c153) (checkA_node c154 c155)) (checkA_node (checkA_node c156 c157) (checkA_node c158 c159))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c160 c161) (checkA_node c162 c163)) (checkA_node (checkA_node c164 c165) (checkA_node c166 c167))) (checkA_node (checkA_node (checkA_node c168 c169) (checkA_node c170 c171)) (checkA_node (checkA_node c172 c173) (checkA_node c174 c175)))) (checkA_node (checkA_node (checkA_node (checkA_node c176 c177) (checkA_node c178 c179)) (checkA_node (checkA_node c180 c181) (checkA_node c182 c183))) (checkA_node (checkA_node (checkA_node c184 c185) (checkA_node c186 c187)) (checkA_node (checkA_node c188 c189) (checkA_node c190 c191)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c192 c193) (checkA_node c194 c195)) (checkA_node (checkA_node c196 c197) (checkA_node c198 c199))) (checkA_node (checkA_node (checkA_node c200 c201) (checkA_node c202 c203)) (checkA_node (checkA_node c204 c205) (checkA_node c206 c207)))) (checkA_node (checkA_node (checkA_node (checkA_node c208 c209) (checkA_node c210 c211)) (checkA_node (checkA_node c212 c213) (checkA_node c214 c215))) (checkA_node (checkA_node (checkA_node c216 c217) (checkA_node c218 c219)) (checkA_node (checkA_node c220 c221) (checkA_node c222 c223))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c224 c225) (checkA_node c226 c227)) (checkA_node (checkA_node c228 c229) (checkA_node c230 c231))) (checkA_node (checkA_node (checkA_node c232 c233) (checkA_node c234 c235)) (checkA_node (checkA_node c236 c237) (checkA_node c238 c239)))) (checkA_node (checkA_node (checkA_node (checkA_node c240 c241) (checkA_node c242 c243)) (checkA_node (checkA_node c244 c245) (checkA_node c246 c247))) (checkA_node (checkA_node (checkA_node c248 c249) (checkA_node c250 c251)) (checkA_node (checkA_node c252 c253) (checkA_node c254 c255)))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c256 c257) (checkA_node c258 c259)) (checkA_node (checkA_node c260 c261) (checkA_node c262 c263))) (checkA_node (checkA_node (checkA_node c264 c265) (checkA_node c266 c267)) (checkA_node (checkA_node c268 c269) (checkA_node c270 c271)))) (checkA_node (checkA_node (checkA_node (checkA_node c272 c273) (checkA_node c274 c275)) (checkA_node (checkA_node c276 c277) (checkA_node c278 c279))) (checkA_node (checkA_node (checkA_node c280 c281) (checkA_node c282 c283)) (checkA_node (checkA_node c284 c285) (checkA_node c286 c287))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c288 c289) (checkA_node c290 c291)) (checkA_node (checkA_node c292 c293) (checkA_node c294 c295))) (checkA_node (checkA_node (checkA_node c296 c297) (checkA_node c298 c299)) (checkA_node (checkA_node c300 c301) (checkA_node c302 c303)))) (checkA_node (checkA_node (checkA_node (checkA_node c304 c305) (checkA_node c306 c307)) (checkA_node (checkA_node c308 c309) (checkA_node c310 c311))) (checkA_node (checkA_node (checkA_node c312 c313) (checkA_node c314 c315)) (checkA_node (checkA_node c316 c317) (checkA_node c318 c319)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c320 c321) (checkA_node c322 c323)) (checkA_node (checkA_node c324 c325) (checkA_node c326 c327))) (checkA_node (checkA_node (checkA_node c328 c329) (checkA_node c330 c331)) (checkA_node (checkA_node c332 c333) (checkA_node c334 c335)))) (checkA_node (checkA_node (checkA_node (checkA_node c336 c337) (checkA_node c338 c339)) (checkA_node (checkA_node c340 c341) (checkA_node c342 c343))) (checkA_node (checkA_node (checkA_node c344 c345) (checkA_node c346 c347)) (checkA_node (checkA_node c348 c349) (checkA_node c350 c351))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c352 c353) (checkA_node c354 c355)) (checkA_node (checkA_node c356 c357) (checkA_node c358 c359))) (checkA_node (checkA_node (checkA_node c360 c361) (checkA_node c362 c363)) (checkA_node (checkA_node c364 c365) (checkA_node c366 c367)))) (checkA_node (checkA_node (checkA_node (checkA_node c368 c369) (checkA_node c370 c371)) (checkA_node (checkA_node c372 c373) (checkA_node c374 c375))) (checkA_node (checkA_node (checkA_node c376 c377) (checkA_node c378 c379)) (checkA_node (checkA_node c380 c381) (checkA_node c382 c383))))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c384 c385) (checkA_node c386 c387)) (checkA_node (checkA_node c388 c389) (checkA_node c390 c391))) (checkA_node (checkA_node (checkA_node c392 c393) (checkA_node c394 c395)) (checkA_node (checkA_node c396 c397) (checkA_node c398 c399)))) (checkA_node (checkA_node (checkA_node (checkA_node c400 c401) (checkA_node c402 c403)) (checkA_node (checkA_node c404 c405) (checkA_node c406 c407))) (checkA_node (checkA_node (checkA_node c408 c409) (checkA_node c410 c411)) (checkA_node (checkA_node c412 c413) (checkA_node c414 c415))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c416 c417) (checkA_node c418 c419)) (checkA_node (checkA_node c420 c421) (checkA_node c422 c423))) (checkA_node (checkA_node (checkA_node c424 c425) (checkA_node c426 c427)) (checkA_node (checkA_node c428 c429) (checkA_node c430 c431)))) (checkA_node (checkA_node (checkA_node (checkA_node c432 c433) (checkA_node c434 c435)) (checkA_node (checkA_node c436 c437) (checkA_node c438 c439))) (checkA_node (checkA_node (checkA_node c440 c441) (checkA_node c442 c443)) (checkA_node (checkA_node c444 c445) (checkA_node c446 c447)))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c448 c449) (checkA_node c450 c451)) (checkA_node (checkA_node c452 c453) (checkA_node c454 c455))) (checkA_node (checkA_node (checkA_node c456 c457) (checkA_node c458 c459)) (checkA_node (checkA_node c460 c461) (checkA_node c462 c463)))) (checkA_node (checkA_node (checkA_node (checkA_node c464 c465) (checkA_node c466 c467)) (checkA_node (checkA_node c468 c469) (checkA_node c470 c471))) (checkA_node (checkA_node (checkA_node c472 c473) (checkA_node c474 c475)) (checkA_node (checkA_node c476 c477) (checkA_node c478 c479))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c480 c481) (checkA_node c482 c483)) (checkA_node (checkA_node c484 c485) (checkA_node c486 c487))) (checkA_node (checkA_node (checkA_node c488 c489) (checkA_node c490 c491)) (checkA_node (checkA_node c492 c493) (checkA_node c494 c495)))) (checkA_node (checkA_node (checkA_node (checkA_node c496 c497) (checkA_node c498 c499)) (checkA_node (checkA_node c500 c501) (checkA_node c502 c503))) (checkA_node (checkA_node (checkA_node c504 c505) (checkA_node c506 c507)) (checkA_node (checkA_node c508 c509) (checkA_node c510 c511)))))))))

end RevealingRR.CertCheck.WelfareEffW6.F_DU

namespace RevealingRR.CertCheck.WelfareEffW6.F_f4

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 .leaf (.node 0 .leaf .leaf))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_f4

namespace RevealingRR.CertCheck.WelfareEffW6.F_f1

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 T0 (.node 0 T1 T2)) (.node 0 (.node 0 T3 T4) (.node 0 T5 T6))) (.node 0 (.node 0 (.node 0 T7 T8) (.node 0 T9 T10)) (.node 0 (.node 0 T11 (.node 0 T12 T13)) (.node 0 (.node 0 T14 T15) (.node 0 T16 T17))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T18 T19) (.node 0 T20 T21)) (.node 0 (.node 0 T22 T23) (.node 0 T24 T25))) (.node 0 (.node 0 (.node 0 T26 T27) (.node 0 T28 T29)) (.node 0 (.node 0 T30 T31) (.node 0 (.node 0 T32 T33) (.node 0 T34 T35))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T36 T37) (.node 0 T38 T39)) (.node 0 (.node 0 T40 T41) (.node 0 T42 T43))) (.node 0 (.node 0 (.node 0 T44 T45) (.node 0 T46 T47)) (.node 0 (.node 0 T48 T49) (.node 0 T50 T51)))) (.node 0 (.node 0 (.node 0 (.node 0 T52 T53) (.node 0 T54 T55)) (.node 0 (.node 0 T56 T57) (.node 0 T58 T59))) (.node 0 (.node 0 (.node 0 T60 T61) (.node 0 T62 (.node 0 T63 T64))) (.node 0 (.node 0 (.node 0 T65 T66) (.node 0 T67 T68)) (.node 0 (.node 0 T69 T70) (.node 0 T71 T72))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node c0 (checkA_node c1 c2)) (checkA_node (checkA_node c3 c4) (checkA_node c5 c6))) (checkA_node (checkA_node (checkA_node c7 c8) (checkA_node c9 c10)) (checkA_node (checkA_node c11 (checkA_node c12 c13)) (checkA_node (checkA_node c14 c15) (checkA_node c16 c17))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c18 c19) (checkA_node c20 c21)) (checkA_node (checkA_node c22 c23) (checkA_node c24 c25))) (checkA_node (checkA_node (checkA_node c26 c27) (checkA_node c28 c29)) (checkA_node (checkA_node c30 c31) (checkA_node (checkA_node c32 c33) (checkA_node c34 c35))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c36 c37) (checkA_node c38 c39)) (checkA_node (checkA_node c40 c41) (checkA_node c42 c43))) (checkA_node (checkA_node (checkA_node c44 c45) (checkA_node c46 c47)) (checkA_node (checkA_node c48 c49) (checkA_node c50 c51)))) (checkA_node (checkA_node (checkA_node (checkA_node c52 c53) (checkA_node c54 c55)) (checkA_node (checkA_node c56 c57) (checkA_node c58 c59))) (checkA_node (checkA_node (checkA_node c60 c61) (checkA_node c62 (checkA_node c63 c64))) (checkA_node (checkA_node (checkA_node c65 c66) (checkA_node c67 c68)) (checkA_node (checkA_node c69 c70) (checkA_node c71 c72))))))))

end RevealingRR.CertCheck.WelfareEffW6.F_f1

namespace RevealingRR.CertCheck.WelfareEffW6.F_f2

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 .leaf (.node 0 .leaf .leaf))

theorem chk : checkA 128 E T box0 = true := by decide +kernel

end RevealingRR.CertCheck.WelfareEffW6.F_f2

namespace RevealingRR.CertCheck.WelfareEffW6.F_f3

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff RevealingRR.CertCheck.WelfareEffW6

def T : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 T0 (.node 0 T1 T2)) (.node 0 (.node 0 T3 T4) (.node 0 T5 T6))) (.node 0 (.node 0 (.node 0 T7 T8) (.node 0 T9 T10)) (.node 0 (.node 0 T11 (.node 0 T12 T13)) (.node 0 (.node 0 T14 T15) (.node 0 T16 T17))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T18 T19) (.node 0 T20 T21)) (.node 0 (.node 0 T22 T23) (.node 0 T24 T25))) (.node 0 (.node 0 (.node 0 T26 T27) (.node 0 T28 T29)) (.node 0 (.node 0 T30 (.node 0 T31 T32)) (.node 0 (.node 0 T33 T34) (.node 0 T35 T36))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 T37 T38) (.node 0 T39 T40)) (.node 0 (.node 0 T41 T42) (.node 0 T43 T44))) (.node 0 (.node 0 (.node 0 T45 T46) (.node 0 T47 T48)) (.node 0 (.node 0 T49 T50) (.node 0 T51 T52)))) (.node 0 (.node 0 (.node 0 (.node 0 T53 T54) (.node 0 T55 T56)) (.node 0 (.node 0 T57 T58) (.node 0 T59 T60))) (.node 0 (.node 0 (.node 0 T61 T62) (.node 0 (.node 0 T63 T64) (.node 0 T65 T66))) (.node 0 (.node 0 (.node 0 T67 T68) (.node 0 T69 T70)) (.node 0 (.node 0 T71 T72) (.node 0 T73 T74))))))))

theorem chk : checkA 128 E T box0 = true :=
  (checkA_node (checkA_node (checkA_node (checkA_node c0 (checkA_node c1 c2)) (checkA_node (checkA_node c3 c4) (checkA_node c5 c6))) (checkA_node (checkA_node (checkA_node c7 c8) (checkA_node c9 c10)) (checkA_node (checkA_node c11 (checkA_node c12 c13)) (checkA_node (checkA_node c14 c15) (checkA_node c16 c17))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c18 c19) (checkA_node c20 c21)) (checkA_node (checkA_node c22 c23) (checkA_node c24 c25))) (checkA_node (checkA_node (checkA_node c26 c27) (checkA_node c28 c29)) (checkA_node (checkA_node c30 (checkA_node c31 c32)) (checkA_node (checkA_node c33 c34) (checkA_node c35 c36))))) (checkA_node (checkA_node (checkA_node (checkA_node (checkA_node c37 c38) (checkA_node c39 c40)) (checkA_node (checkA_node c41 c42) (checkA_node c43 c44))) (checkA_node (checkA_node (checkA_node c45 c46) (checkA_node c47 c48)) (checkA_node (checkA_node c49 c50) (checkA_node c51 c52)))) (checkA_node (checkA_node (checkA_node (checkA_node c53 c54) (checkA_node c55 c56)) (checkA_node (checkA_node c57 c58) (checkA_node c59 c60))) (checkA_node (checkA_node (checkA_node c61 c62) (checkA_node (checkA_node c63 c64) (checkA_node c65 c66))) (checkA_node (checkA_node (checkA_node c67 c68) (checkA_node c69 c70)) (checkA_node (checkA_node c71 c72) (checkA_node c73 c74))))))))

end RevealingRR.CertCheck.WelfareEffW6.F_f3

namespace RevealingRR.CertCheck.WelfareEffW6

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.WelfareEff

/-- **The bracket of `e⁰¹_C`** on this piece (`BracketFields`), by the kernel. -/
theorem bracket : BracketFields (Icc (4637 / 5000) (4791 / 5000)) Lf Uf := by
  intro τ hτ
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ] F_Lpos.box0 := by
      simp only [F_Lpos.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Lpos.E F_Lpos.T F_Lpos.box0 F_Lpos.chk _ henv
    rw [F_Lpos.reify] at key
    linarith
  · unfold Uf Lf; norm_num
  · have henv : EnvMem 128 [τ] F_Uc.box0 := by
      simp only [F_Uc.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_Uc.E F_Uc.T F_Uc.box0 F_Uc.chk _ henv
    rw [F_Uc.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiL.box0 := by
      simp only [F_phiL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiL.E F_phiL.T F_phiL.box0 F_phiL.chk _ henv
    rw [F_phiL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_phiU.box0 := by
      simp only [F_phiU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_phiU.E F_phiU.T F_phiU.box0 F_phiU.chk _ henv
    rw [F_phiU.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DL.box0 := by
      simp only [F_DL.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DL.E F_DL.T F_DL.box0 F_DL.chk _ henv
    rw [F_DL.reify] at key
    linarith
  · have henv : EnvMem 128 [τ] F_DU.box0 := by
      simp only [F_DU.box0]
      refine List.Forall₂.cons ?_ List.Forall₂.nil
      exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
    have key := checkA_sound 128 F_DU.E F_DU.T F_DU.box0 F_DU.chk _ henv
    rw [F_DU.reify] at key
    linarith

/-- **The tube fields** on this piece (`TubeFields`), by the kernel. -/
theorem fields : TubeFields (Icc (4637 / 5000) (4791 / 5000)) Data_exclusive.centerS (chartθ' (9 / 10000) 4) Lf Uf := by
  intro τ hτ t ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · have henv : EnvMem 128 [τ, t] F_f4.box0 := by
      simp only [F_f4.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f4.E F_f4.T F_f4.box0 F_f4.chk _ henv
    rw [F_f4.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f1.box0 := by
      simp only [F_f1.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f1.E F_f1.T F_f1.box0 F_f1.chk _ henv
    rw [F_f1.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f2.box0 := by
      simp only [F_f2.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f2.E F_f2.T F_f2.box0 F_f2.chk _ henv
    rw [F_f2.reify] at key
    linarith
  · have henv : EnvMem 128 [τ, t] F_f3.box0 := by
      simp only [F_f3.box0]
      refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil)
      · exact mem_of_bounds (lo := (4637 / 5000)) (hi := (4791 / 5000)) (by norm_num) (by norm_num) hτ.1 hτ.2
      · exact mem_of_bounds (lo := 0) (hi := 1) (by norm_num) (by norm_num) ht.1 ht.2
    have key := checkA_sound 128 F_f3.E F_f3.T F_f3.box0 F_f3.chk _ henv
    rw [F_f3.reify] at key
    linarith

end RevealingRR.CertCheck.WelfareEffW6
