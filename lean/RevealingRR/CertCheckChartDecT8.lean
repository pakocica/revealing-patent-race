import RevealingRR.CertCheckChartDecT8Id
import RevealingRR.CertCheckAA

set_option linter.style.longLine false

/-!
# `N7bT.Data_srcnc.Certificate.decT8` in Lean (field 11, piece `S_T8`; chart, `ρ ∈ Ici 10`)

The last unbounded field of the source/no-candidate certificate (Proposition 8 `nprop:alleq`):
`SourceDecIneq (Ici 10) tubeT8.c tubeT8.θ′ (fun _ => 0) (fun _ => 19/20)`, from the chart glue
`ChartDecT8.decT8_of` (`CertCheckChartDecT8Glue.lean`: the rescaled forms (L1)–(L4) as Lean
theorems), the kernel identities (I1), (I2)
(`CertCheckChartDecT8Id.lean`) and the three bounded rescaled goals below, each checked by affine
arithmetic in the kernel (`checkGA 128`, `decide +kernel`) on its closed box: T1 4 leaves (margin 6.33e-04); A 3 leaves (margin 5.30e-03); B 1 leaves (margin 1.45e-01).
Generated file. Do not edit.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.ChartDecT8

open Set RevealingRR.Tube RevealingRR.N7bT RevealingRR.N7bT.Data_srcnc RevealingRR.CertCheck
open RevealingRR.CertCheck.AA RevealingRR.CertCheck.Poly RevealingRR.CertCheck.TubeT8Crit

set_option maxRecDepth 20000

/-- The bounded goal of region T1 (variables s, q, e0, e1, e2; 15 shared lets); its `holds` is
`PropT1` by `rfl`. -/
def GoalT1 : Goal :=
  (.lett (.sub (.mul (.div (.nat 40) (.nat 19)) (.mul (.var 0) (.var 1))) .one)
  (.lett (.sub (.mul (.nat 22) (.var 1)) .one)
  (.lett (.hz (McT8) (.var 1) (.var 0))
  (.lett (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 3) 4))
  (.lett (.add (.var 1) (.mul (.var 0) (.sub (.var 7) (.var 6))))
  (.lett (.neg (.hz (Q0) (.var 4) (.var 3)))
  (.lett (.sub .one (.mul (.var 6) (.var 7)))
  (.lett (.hz (VT8) (.var 6) (.var 5))
  (.lett (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 8) 5))
  (.lett (.mul (.mul (.var 9) (.var 10)) (.pow (.var 9) 2))
  (.lett (.neg (.hz (Q1) (.var 9) (.var 8)))
  (.lett (.add (.sub (.add (.add (.sub (.var 13) (.mul (.mul (.pow (.var 11) 2) (.var 13)) (.var 5))) (.mul (.mul (.div (.pow (.var 11) 2) (.nat 2)) (.var 2)) (.pow (.var 13) 2))) (.mul (.mul (.mul (.var 11) (.var 12)) (.var 11)) (.var 14))) (.mul (.var 1) (.add (.mul (.var 13) (.var 0)) (.mul (.var 5) (.var 14))))) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 13) (.var 14))))
  (.lett (.add (.sub (.sub (.mul (.var 6) (.var 9)) (.neg (.div (.mul (.mul (.var 12) (.var 13)) (.var 5)) (.nat 4)))) (.mul (.mul (.nat 22) (.var 12)) (.var 4))) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 12) 2)) (.var 0)))
  (.lett (.sub (.var 0) (.mul (.mul (.var 14) (.sub .one (.mul (.var 13) (.sub (.var 7) (.mul (.var 4) (.var 15)))))) (.var 8)))
  (.lett (.sub (.add (.div (.mul (.var 14) (.pow (.var 1) 2)) (.nat 2)) (.mul (.mul (.mul (.var 14) (.var 0)) (.sub (.sub (.var 3) (.mul (.var 5) (.var 17))) (.add (.hz (Q2) (.var 13) (.var 12)) (.mul (.var 5) (.var 18))))) (.var 9))) (.mul (.add (.mul (.sub .one (.var 14)) (.var 9)) (.mul (.pow (.var 14) 2) (.var 1))) (.sub (.add (.sub (.sub (.sub (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 14) 3)) (.mul (.var 8) (.sub (.var 17) (.var 16)))) (.mul (.var 10) (.mul (.var 16) (.var 11)))) (.mul (.mul (.pow (.div (.nat 7) (.nat 5000000)) 2) (.pow (.var 14) 8)) (.mul (.var 16) (.sub (.var 17) (.var 16))))) (.div (.mul (.var 15) (.var 7)) (.nat 4))) (.mul (.nat 22) (.var 6))) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.var 14)) (.var 2)))))
  (.and (.pos (.var 10))
  (.or (.pos (.var 0))
  (.or (.pos (.neg (.var 0)))
  (.pos (.neg (.var 1)))))))))))))))))))))

def boxT1 : List Ball :=
  [⟨15467380314588111975607936701444009612, 0, 15467380314588111975607936701444009613, 0⟩, ⟨255211775190703847597530955573826158592, 0, 255211775190703847597530955573826158594, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- The affine-arithmetic tree of region T1 (4 leaves). -/
def TreeT1 : Tree :=
  (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)

theorem chkT1 : checkGA 128 GoalT1 TreeT1 boxT1 = true := by decide +kernel

/-- The bounded goal of region A (variables s, p, e0, e1; 7 shared lets); its `holds` is
`PropA` by `rfl`. -/
def GoalA : Goal :=
  (.lett (.sub (.mul (.div (.nat 40) (.nat 19)) (.var 1)) .one)
  (.lett (.sub (.mul (.nat 22) (.var 1)) .one)
  (.lett (.hz (McT8) (.var 1) (.var 0))
  (.lett (.add (.var 0) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 3) 4)) (.sub (.var 6) (.var 5))))
  (.lett (.neg (.hz (Q0) (.var 3) (.var 2)))
  (.lett (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 5) 5))
  (.lett (.mul (.var 7) (.pow (.var 6) 2))
  (.and (.pos (.var 3))
  (.pos (.neg (.sub (.mul (.var 7) (.add (.sub (.sub (.mul (.var 2) (.var 4)) (.neg (.div (.mul (.var 8) (.sub .one (.var 8))) (.nat 4)))) (.mul (.mul (.nat 22) (.var 7)) (.hz (VT8) (.var 6) (.var 5)))) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.var 7) 2)) (.add (.sub (.add (.add (.sub (.var 9) (.mul (.mul (.pow (.var 7) 2) (.var 9)) (.var 2))) (.mul (.mul (.div (.pow (.var 7) 2) (.nat 2)) (.var 1)) (.pow (.var 9) 2))) (.mul (.mul (.var 8) (.var 7)) (.var 10))) (.mul (.var 0) (.add (.mul (.var 9) (.neg (.hz (Q1) (.var 6) (.var 5)))) (.mul (.var 2) (.var 10))))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 9) (.var 10))))))) (.mul (.mul (.var 8) (.sub .one (.mul (.var 7) (.sub (.var 2) (.mul (.var 1) (.var 9)))))) (.var 3)))))))))))))

def boxA : List Ball :=
  [⟨15467380314588111975607936701444009612, 0, 15467380314588111975607936701444009613, 0⟩, ⟨184835194759327938108514843582255914860, 0, 138433053815563602181691033477923886026, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- The affine-arithmetic tree of region A (3 leaves). -/
def TreeA : Tree :=
  (.node 1 .leaf (.node 0 .leaf .leaf))

theorem chkA : checkGA 128 GoalA TreeA boxA = true := by decide +kernel

/-- The bounded goal of region B (variables p, w, e0, e1; 9 shared lets); its `holds` is
`PropB` by `rfl`. -/
def GoalB : Goal :=
  (.lett (.sub (.mul (.div (.nat 40) (.nat 19)) (.var 0)) .one)
  (.lett (.mul (.nat 22) (.mul (.var 2) (.var 1)))
  (.lett (.sub (.var 0) .one)
  (.lett (.hz (McT8) (.var 2) (.var 0))
  (.lett (.add (.var 0) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.mul (.var 5) (.var 4)) 4)) (.sub (.var 7) (.var 6))))
  (.lett (.neg (.hz (Q0) (.var 4) (.var 2)))
  (.lett (.pow (.mul (.var 7) (.var 6)) 2)
  (.lett (.mul (.div (.nat 7) (.nat 5000000)) (.pow (.mul (.var 8) (.var 7)) 5))
  (.lett (.mul (.var 8) (.var 1))
  (.and (.pos (.var 4))
  (.pos (.neg (.sub (.mul (.var 10) (.add (.sub (.sub (.mul (.var 3) (.var 5)) (.neg (.div (.mul (.var 9) (.sub .one (.var 9))) (.nat 4)))) (.mul (.var 7) (.hz (VT8) (.var 8) (.var 6)))) (.mul (.mul (.div (.nat 7) (.nat 5000000)) (.var 2)) (.add (.sub (.add (.add (.sub (.var 11) (.mul (.mul (.var 2) (.var 11)) (.var 3))) (.mul (.mul (.div (.var 2) (.nat 2)) (.var 1)) (.pow (.var 11) 2))) (.mul (.mul (.var 9) (.mul (.var 10) (.var 9))) (.var 12))) (.mul (.var 0) (.add (.mul (.var 11) (.neg (.hz (Q1) (.var 8) (.var 6)))) (.mul (.var 3) (.var 12))))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 11) (.var 12))))))) (.mul (.sub .one (.mul (.mul (.var 10) (.var 9)) (.sub (.var 3) (.mul (.var 1) (.var 11))))) (.var 4)))))))))))))))

def boxB : List Ball :=
  [⟨23201070471882167963411905052166014418, 0, 23201070471882167963411905052166014419, 0⟩, ⟨113427455640312821154458202477256070486, 0, 113427455640312821154458202477256070487, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩, ⟨0, 0, 340282366920938463463374607431768211458, 0⟩]

/-- The affine-arithmetic tree of region B (1 leaves). -/
def TreeB : Tree :=
  .leaf

theorem chkB : checkGA 128 GoalB TreeB boxB = true := by decide +kernel

/-- **`N7bT.Data_srcnc.Certificate.decT8`, proved in Lean** (no external certificate; Proposition 8,
`nprop:alleq`). -/
theorem decT8_field :
    SourceDecIneq (Ici (10 : ℝ)) tubeT8.c tubeT8.θ' (fun _ => 0) (fun _ => 19 / 20) :=
  decT8_of idM idN
    (fun s q e0 e1 e2 hs hq h0 h1 h2 => checkGA_sound 128 GoalT1 TreeT1 boxT1 chkT1 [s, q, e0, e1, e2]
      (by simp only [boxT1]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hq.1 hq.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h2.1 h2.2) <| .nil))
    (fun s p e0 e1 hs hp h0 h1 => checkGA_sound 128 GoalA TreeA boxA chkA [s, p, e0, e1]
      (by simp only [boxA]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hs.1 hs.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hp.1 hp.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <| .nil))
    (fun p w e0 e1 hp hw h0 h1 => checkGA_sound 128 GoalB TreeB boxB chkB [p, w, e0, e1]
      (by simp only [boxB]; exact .cons (mem_of_bounds (by norm_num) (by norm_num) hp.1 hp.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) hw.1 hw.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h0.1 h0.2) <|
        .cons (mem_of_bounds (by norm_num) (by norm_num) h1.1 h1.2) <| .nil))

end RevealingRR.CertCheck.ChartDecT8
