import RevealingRR.CertCheckFamINegChart
import RevealingRR.CertCheckAA

/-!
# `Tube.Data_thresholds.Certificate.iNeg2` in Lean (chart, `ρ ∈ Ici (19/100)`)

Generated file; do not edit.
`INegIneq (Ici (19/100)) Data_exclusive.centerA (chartθ' (49/100000) 4)` (`Δ_I < 0` on `[0.19, ∞)`)
by `FamINegChart.iNeg2_of`: the exact divisions `σ(q) = s S`, `q₁ − q₀ = s D`,
`PiS(q) = s⁵ F₀` (kernel `polyIdChk`) and the bounded goal `iNegChart` on `s ∈ [0, 100/119]`,
`η ∈ [−1, 1]³` (affine arithmetic in the kernel).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertInLean.ThresholdsINeg2

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamChart RevealingRR.CertCheck.FamINegChart

/-- `σ(q) / s` (exact). -/
def SS : List (List ℚ) :=
  [[(1946821284577/70368744177664 : ℚ), (2897765760779/70368744177664 : ℚ), (645649854125/70368744177664 : ℚ), (32633472887/70368744177664 : ℚ), (188222684669/70368744177664 : ℚ), (-68595428793/70368744177664 : ℚ), (13573893849/70368744177664 : ℚ), (3630482395/70368744177664 : ℚ), (100488064611/70368744177664 : ℚ), (5864010761/70368744177664 : ℚ), (-53323767353/70368744177664 : ℚ), (-18933469467/70368744177664 : ℚ), (16372152783/70368744177664 : ℚ), (6256746013/70368744177664 : ℚ), (1163634307/70368744177664 : ℚ), (471098553/70368744177664 : ℚ), (12592411/4398046511104 : ℚ), (18496649/8796093022208 : ℚ), (7316831/4398046511104 : ℚ), (3017717/4398046511104 : ℚ), (-71725/549755813888 : ℚ), (-22813/137438953472 : ℚ), (1019/8589934592 : ℚ), (13001/68719476736 : ℚ), (93/1073741824 : ℚ), (1/67108864 : ℚ)]]

/-- `(q₁ − q₀) / s` (exact). -/
def DD : List (List ℚ) :=
  [[(597903/2097152 : ℚ), (-518083/4194304 : ℚ), (27045/524288 : ℚ), (-24423/1048576 : ℚ), (10213/1048576 : ℚ), (-19441/4194304 : ℚ), (-993/2097152 : ℚ), (-1/1024 : ℚ), (1555/524288 : ℚ), (143/131072 : ℚ), (-153/131072 : ℚ), (-15/16384 : ℚ)]]

/-- `PiS(q) / s⁵` (exact). -/
def F0 : List (List ℚ) :=
  [[(-5843651654779512850151505/618970019642690137449562112 : ℚ), (60488218063410910392187775/2475880078570760549798248448 : ℚ), (-32532728306909456473695157/1237940039285380274899124224 : ℚ), (56168047885547266022730669/2475880078570760549798248448 : ℚ), (-5051832953675882940954539/309485009821345068724781056 : ℚ), (26393088052004467070355545/2475880078570760549798248448 : ℚ), (-1805788178209453268256939/309485009821345068724781056 : ℚ), (8756729891039428967879917/2475880078570760549798248448 : ℚ), (-1763947961974907377271143/618970019642690137449562112 : ℚ), (2369516593657552021051507/1237940039285380274899124224 : ℚ), (-881078477935933585772337/1237940039285380274899124224 : ℚ), (57700662152422180998447/309485009821345068724781056 : ℚ), (-12216015023238489502203/154742504910672534362390528 : ℚ), (47867294051261797482201/1237940039285380274899124224 : ℚ), (589924315301171168645/77371252455336267181195264 : ℚ), (13794624577442076214789/1237940039285380274899124224 : ℚ), (-16287544743110409896311/618970019642690137449562112 : ℚ), (-4408497873958225470309/2475880078570760549798248448 : ℚ), (18439984249457299462217/1237940039285380274899124224 : ℚ), (6897360669703010989677/2475880078570760549798248448 : ℚ), (-1715191414604072231695/309485009821345068724781056 : ℚ), (-2178583213858353594523/2475880078570760549798248448 : ℚ), (222905213747751555559/309485009821345068724781056 : ℚ), (269372467845773299129/2475880078570760549798248448 : ℚ), (81023408891495510735/618970019642690137449562112 : ℚ), (3578497195570905961/154742504910672534362390528 : ℚ), (-29356596987323861603/1237940039285380274899124224 : ℚ), (-29132564506163906625/1237940039285380274899124224 : ℚ), (80985456933203191/4835703278458516698824704 : ℚ), (174439104079962049/9671406556917033397649408 : ℚ), (104928659781067/19342813113834066795298816 : ℚ), (-237925061359865871/38685626227668133590597632 : ℚ), (-12850355311894463/9671406556917033397649408 : ℚ), (5091626611538555/4835703278458516698824704 : ℚ), (2729068370978057/4835703278458516698824704 : ℚ), (398166143238143/4835703278458516698824704 : ℚ), (878705585335/75557863725914323419136 : ℚ), (-513759813909/302231454903657293676544 : ℚ), (20540466631/151115727451828646838272 : ℚ), (9073898931/2361183241434822606848 : ℚ), (108722483851/37778931862957161709568 : ℚ), (1051566283/4722366482869645213696 : ℚ), (-1673234255/2361183241434822606848 : ℚ), (-313259533/1180591620717411303424 : ℚ), (70099971/590295810358705651712 : ℚ), (9229573/73786976294838206464 : ℚ), (46407/1152921504606846976 : ℚ), (357/72057594037927936 : ℚ)]]

theorem hSS : polyIdChk (.add (.add (.div .one (.nat 2)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 1) 2)) (.pow (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) 2)))
    [X2, Dpoly (1 / 2) (1 / 2)] (Dpoly (1 / 2) (1 / 2)) 1 SS = true := by
  decide +kernel

theorem hDD : polyIdChk (.sub (.hz (CertCheck.ChartProp5b.Q1) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)))
    [X2, Dpoly (1 / 2) (1 / 2)] (Dpoly (1 / 2) (1 / 2)) 1 DD = true := by
  decide +kernel

theorem hF0 : polyIdChk (.add (.add (.mul (.div (.nat 3) (.nat 2)) (.pow (.add (.add (.div .one (.nat 2)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 1) 2)) (.pow (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) 2))) 2)) (.mul (.mul (.add (.add (.div .one (.nat 2)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 1) 2)) (.pow (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) 2))) (.sub (.hz (CertCheck.ChartProp5b.Q1) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)))) (.sub (.add (.mul (.pow (.var 1) 2) (.sub (.sub (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) (.hz (CertCheck.ChartProp5b.Q1) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) (.hz (CertCheck.ChartProp5b.Q2) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)))) .one) (.var 1)))) (.mul (.mul (.mul (.sub .one (.var 1)) (.pow (.var 1) 2)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) (.pow (.sub (.hz (CertCheck.ChartProp5b.Q1) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one)) (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.sub (.mul (.nat 2) (.var 1)) .one))) 2)))
    [X2, Dpoly (1 / 2) (1 / 2)] (Dpoly (1 / 2) (1 / 2)) 5 F0 = true := by
  decide +kernel

def box0 : List Ball :=
  [⟨142975784420562379606459919088978240108, 0, 142975784420562379606459919088978240109, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- The bounded goal (`iNegChart`, shared subterms as `let`s). -/
def G : Goal :=
  (.lett (.sub (.mul (.nat 2) (.var 0)) .one)
  (.lett (.hz (DD) (.neg .one) (.var 0))
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.var 4))
  (.lett (.mul (.div (.nat 49) (.nat 100000)) (.var 4))
  (.lett (.sub (.var 1) (.var 0))
  (.lett (.hz (SS) (.neg .one) (.var 4))
  (.lett (.hz (CertCheck.ChartProp5b.Q0) (.neg .one) (.var 5))
  (.lett (.add (.mul (.var 3) (.add .one (.mul (.pow (.var 7) 2) (.var 0)))) (.mul (.mul (.div .one (.nat 2)) (.pow (.var 7) 6)) (.pow (.var 3) 2)))
  (.lett (.mul (.pow (.var 8) 2) (.sub (.sub (.var 4) (.var 5)) (.mul (.div (.nat 49) (.nat 100000)) (.var 11))))
  (.lett (.sub (.add (.mul (.pow (.var 9) 2) (.sub (.sub (.var 2) (.hz (CertCheck.ChartProp5b.Q1) (.neg .one) (.var 8))) (.hz (CertCheck.ChartProp5b.Q2) (.neg .one) (.var 8)))) .one) (.var 9))
  (.lett (.pow (.var 5) 2)
  (.and (.pos (.add (.var 9) (.mul (.pow (.var 11) 3) (.var 6))))
  (.pos (.neg (.add (.hz (F0) (.neg .one) (.var 10)) (.add (.add (.add (.mul (.mul (.nat 3) (.var 5)) (.var 3)) (.mul (.mul (.div (.nat 3) (.nat 2)) (.pow (.var 11) 3)) (.pow (.var 3) 2))) (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.var 11) (.var 5)) (.var 9)) (.var 2)) (.mul (.mul (.var 5) (.var 6)) (.var 1))) (.mul (.mul (.mul (.pow (.var 11) 4) (.var 5)) (.var 6)) (.var 2))) (.mul (.mul (.var 3) (.var 9)) (.var 1))) (.mul (.mul (.mul (.pow (.var 11) 4) (.var 3)) (.var 9)) (.var 2))) (.mul (.mul (.mul (.pow (.var 11) 3) (.var 3)) (.var 6)) (.var 1))) (.mul (.mul (.mul (.pow (.var 11) 7) (.var 3)) (.var 6)) (.var 2)))) (.mul (.sub .one (.var 11)) (.add (.add (.add (.add (.mul (.mul (.mul (.mul (.nat 2) (.var 4)) (.pow (.var 11) 2)) (.var 9)) (.var 6)) (.mul (.mul (.var 4) (.pow (.var 11) 5)) (.var 0))) (.mul (.mul (.pow (.var 11) 3) (.var 7)) (.pow (.var 9) 2))) (.mul (.mul (.mul (.mul (.nat 2) (.pow (.var 11) 6)) (.var 7)) (.var 9)) (.var 6))) (.mul (.mul (.pow (.var 11) 9) (.var 7)) (.var 0))))))))))))))))))))

/-- The tree (6 leaves). -/
def T : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))

theorem chk : checkGA 128 G T box0 = true := by decide +kernel

set_option maxHeartbeats 4000000 in
-- the reification (`rfl`) of the goal with many shared `let`s needs more than the default budget
/-- **`Data_thresholds.Certificate.iNeg2`, proved in Lean** (`Δ_I < 0` on `[0.19, ∞)`, chart; the
kernel checks the exact divisions and the bounded goal; no external certificate). -/
theorem iNeg2_field :
    INegIneq (Ici (19 / 100)) Data_exclusive.centerA (chartθ' (49 / 100000) 4) :=
  iNeg2_of SS DD F0 (ident_of hSS) (ident_of hDD) (ident_of hF0)
    (fun s e0 e1 e2 hs h0 h1 h2 => checkGA_sound 128 G T box0 chk [s, e0, e1, e2]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h2.1 h2.2) <| .nil))

end RevealingRR.CertInLean.ThresholdsINeg2
