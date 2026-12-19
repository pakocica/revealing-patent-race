import RevealingRR.CertCheckFamChart
import RevealingRR.CertCheckAA
import RevealingRR.N7bTubeDataSrcNc

/-!
# `Data_srcnc.Certificate.dposN1` in Lean (chart, unbounded `ρ`)

Generated file.
Do not edit. `DPosIneq (Ici (291/200)) …` (field 9, piece N1; Proposition 8 `nprop:alleq`)
from `FamChart.dPos_chart_of`: the exact division `Z_S,0 − Z_A,0 = s⁵ Q` (`hQDposN1`,
kernel) and the affine check of `(t > 0 ∧ g < 0) ∨ Q(2t − 1, v) > θ_S,z + θ_A,z` on
`s ∈ [0, 200/491]`, `t ∈ [0, 1]` (`chk`, kernel).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.ChartDposN1

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamChart RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc

/-- The exact quotient (checked by `hQDposN1`). -/
def QDposN1 : List (List ℚ) :=
  [[(1069193571345/17592186044416 : ℚ), (-599106991379/8796093022208 : ℚ), (4157083637/137438953472 : ℚ), (-2823292337/274877906944 : ℚ), (963036237/274877906944 : ℚ), (-46603217/34359738368 : ℚ), (135070423/274877906944 : ℚ), (-44257191/274877906944 : ℚ), (3634391/68719476736 : ℚ), (-1194259/68719476736 : ℚ), (113763/17179869184 : ℚ), (-73473/17179869184 : ℚ), (6735/4294967296 : ℚ)],
  [(-813277763303/17592186044416 : ℚ), (192716951779/8796093022208 : ℚ), (-41208876209/8796093022208 : ℚ), (5335187185/4398046511104 : ℚ), (-627818457/1099511627776 : ℚ), (144206905/549755813888 : ℚ), (-22924477/274877906944 : ℚ), (1816413/68719476736 : ℚ), (-1568709/137438953472 : ℚ), (76925/17179869184 : ℚ), (-65277/34359738368 : ℚ), (13563/8589934592 : ℚ), (-1359/2147483648 : ℚ)],
  [(3101610045/1099511627776 : ℚ), (10891738373/8796093022208 : ℚ), (-3853058549/4398046511104 : ℚ), (228619203/549755813888 : ℚ), (-44301867/274877906944 : ℚ), (20012939/274877906944 : ℚ), (-9307563/274877906944 : ℚ), (60351/4294967296 : ℚ), (-343915/68719476736 : ℚ), (17789/8589934592 : ℚ), (-20589/17179869184 : ℚ), (2075/4294967296 : ℚ), (-35/536870912 : ℚ)],
  [(136085155/4398046511104 : ℚ), (277805349/4398046511104 : ℚ), (52023533/2199023255552 : ℚ), (-5638097/549755813888 : ℚ), (350337/274877906944 : ℚ), (216521/274877906944 : ℚ), (-98921/137438953472 : ℚ), (49027/68719476736 : ℚ), (-1153/2147483648 : ℚ), (3/4294967296 : ℚ), (361/4294967296 : ℚ), (737/4294967296 : ℚ), (-127/1073741824 : ℚ)],
  [(5305/8589934592 : ℚ), (4929511/2199023255552 : ℚ), (749971/274877906944 : ℚ), (71445/68719476736 : ℚ), (-35919/137438953472 : ℚ), (-40237/137438953472 : ℚ), (1973/4294967296 : ℚ), (5307/8589934592 : ℚ), (-8337/8589934592 : ℚ), (-5445/8589934592 : ℚ), (4161/4294967296 : ℚ), (121/536870912 : ℚ), (-185/536870912 : ℚ)],
  [(17759/1099511627776 : ℚ), (45793/549755813888 : ℚ), (22947/137438953472 : ℚ), (43207/274877906944 : ℚ), (3581/68719476736 : ℚ), (-997/68719476736 : ℚ), (393/17179869184 : ℚ), (31/1073741824 : ℚ), (-213/4294967296 : ℚ), (-107/4294967296 : ℚ), (3/67108864 : ℚ), (9/1073741824 : ℚ), (-1/67108864 : ℚ)],
  [(139/274877906944 : ℚ), (581/137438953472 : ℚ), (535/68719476736 : ℚ), (-1255/137438953472 : ℚ), (389/8589934592 : ℚ), (4975/34359738368 : ℚ), (-3757/17179869184 : ℚ), (-2835/8589934592 : ℚ), (2197/4294967296 : ℚ), (175/536870912 : ℚ), (-271/536870912 : ℚ), (-31/268435456 : ℚ), (3/16777216 : ℚ)]]

/-- The exact division, by the kernel (`polyIdChk_sound`). -/
theorem hQDposN1 :
    polyIdChk (.sub (.hz (rowsT7S 0) (.var 0) (.var 1)) (.hz (rowsT7A 0) (.var 0) (.var 1))) [X2, Y2] (Dpoly (1 / 4 : ℚ) (1 / 4 : ℚ)) (4 + 1) QDposN1 = true := by
  decide +kernel

/-- The bounded goal (3 shared lets; variables s, t). -/
def G : Goal :=
  (.lett (.mul (.div (.nat 3) (.nat 5)) (.var 1))
  (.lett (.pow (.var 0) 2)
  (.lett (.mul (.pow (.var 2) 2) (.var 0))
  (.or (.and (.pos (.var 4))
  (.pos (.neg (.sub (.mul (.sub .one (.var 0)) (.sub .one (.mul (.mul (.nat 3) (.pow (.var 3) 2)) (.var 1)))) (.mul (.mul (.mul (.nat 2) (.sub .one (.var 3))) (.var 2)) (.sub (.add .one (.mul (.var 3) (.var 2))) (.var 0)))))))
  (.pos (.sub (.hz (QDposN1) (.sub (.mul (.nat 2) (.var 4)) .one) (.div (.sub (.sub (.mul (.nat 2) (.var 3)) .zero) (.div .one (.nat 2))) (.sub (.div .one (.nat 2)) .zero))) (.add (.div (.nat 83) (.nat 10000000000)) (.div (.nat 41) (.nat 5000000000)))))))))

def box0 : List Ball :=
  [⟨3756974353097668354, 0, 3756974353097668355, 0⟩, ⟨9223372036854775808, 0, 9223372036854775810, 0⟩]

def T : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 1 (.node 1 (.node 0 .leaf (.node 0 .leaf (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 (.node 0 (.node 0 .leaf (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 (.node 1 .leaf (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf)) .leaf)))) .leaf))))) .leaf) .leaf))))))))))

theorem chk : checkGA 64 G T box0 = true := by decide +kernel

/-- The certificate field, proved in Lean (chart glue `FamChart`, exact division and affine
checker in the kernel). -/
theorem dposN1_field :
    DPosIneq (Ici (291 / 200 : ℝ)) tubeT7S.c tubeT7A.c tubeT7S.θ' tubeT7A.θ' tubeT7S.pmax :=
  dPos_chart_of (K := Ici (291 / 200 : ℝ)) (a := (291 / 200 : ℝ)) (sK := (200 / 491 : ℝ)) (qmax := (3 / 5)) (sa := 0) (sb := (1 / 2)) (θSz := θ'zT7S) (θAz := θ'zT7A) (k := 4) (d0 := (1 / 4 : ℚ)) (d1 := (1 / 4 : ℚ))
    (fun _ h => h) (by norm_num) (by norm_num [sChart]) (by norm_num) (by norm_num) rowsT7S rowsT7A QDposN1
    (fun s => by push_cast; ring) hQDposN1
    (fun s t hs ht => checkGA_sound 64 G T box0 chk [s, t]
      (by simp only [box0]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) ht.1 ht.2) <| .nil))

end RevealingRR.CertCheck.ChartDposN1
