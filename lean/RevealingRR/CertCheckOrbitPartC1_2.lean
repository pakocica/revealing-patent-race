import RevealingRR.CertCheckOrbitDataC1

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C1: chunk theorems, part 2

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepC09_1_12 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf)

theorem csepC09_1_12 : checkGA 128 GsepC09_1 TsepC09_1_12 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC09_1)))) = true := by
  decide +kernel

def TsepC09_1_13 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf)) .leaf))

theorem csepC09_1_13 : checkGA 128 GsepC09_1 TsepC09_1_13 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepC09_1))) = true := by
  decide +kernel

def TsepC09_1_14 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf))

theorem csepC09_1_14 : checkGA 128 GsepC09_1 TsepC09_1_14 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepC09_1))) = true := by
  decide +kernel

def TjuncC09_0_0 : Tree :=
  (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))

theorem cjuncC09_0_0 : checkGA 128 GjuncC09_0 TjuncC09_0_0 boxjuncC09_0 = true := by
  decide +kernel

def TregionC09_0_0 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))))))))

theorem cregionC09_0_0 : checkGA 128 GregionC09_0 TregionC09_0_0 (modifyAt Ball.halfL 0 boxregionC09_0) = true := by
  decide +kernel

def TregionC09_0_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))))))))

theorem cregionC09_0_1 : checkGA 128 GregionC09_0 TregionC09_0_1 (modifyAt Ball.halfR 0 boxregionC09_0) = true := by
  decide +kernel

def TsepC10_0_0 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))))))))

theorem csepC10_0_0 : checkGA 128 GsepC10_0 TsepC10_0_0 (modifyAt Ball.halfL 0 boxsepC10_0) = true := by
  decide +kernel

def TsepC10_0_1 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))))))))))))

theorem csepC10_0_1 : checkGA 128 GsepC10_0 TsepC10_0_1 (modifyAt Ball.halfR 0 boxsepC10_0) = true := by
  decide +kernel

def TsepC10_1_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))) .leaf))

theorem csepC10_1_0 : checkGA 128 GsepC10_1 TsepC10_1_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC10_1))) = true := by
  decide +kernel

def TsepC10_1_1 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf))) .leaf))

theorem csepC10_1_1 : checkGA 128 GsepC10_1 TsepC10_1_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC10_1))) = true := by
  decide +kernel

def TsepC10_1_2 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf))) .leaf)

theorem csepC10_1_2 : checkGA 128 GsepC10_1 TsepC10_1_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))) = true := by
  decide +kernel

def TsepC10_1_3 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf))) .leaf)

theorem csepC10_1_3 : checkGA 128 GsepC10_1 TsepC10_1_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))) = true := by
  decide +kernel

def TsepC10_1_4 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_4 : checkGA 128 GsepC10_1 TsepC10_1_4 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_5 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_5 : checkGA 128 GsepC10_1 TsepC10_1_5 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_6 : Tree :=
  .leaf

theorem csepC10_1_6 : checkGA 128 GsepC10_1 TsepC10_1_6 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1))))) = true := by
  decide +kernel

def TsepC10_1_7 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_7 : checkGA 128 GsepC10_1 TsepC10_1_7 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_8 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_8 : checkGA 128 GsepC10_1 TsepC10_1_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_9 : Tree :=
  .leaf

theorem csepC10_1_9 : checkGA 128 GsepC10_1 TsepC10_1_9 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC10_1))))) = true := by
  decide +kernel

def TsepC10_1_10 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_10 : checkGA 128 GsepC10_1 TsepC10_1_10 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_11 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC10_1_11 : checkGA 128 GsepC10_1 TsepC10_1_11 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC10_1)))))) = true := by
  decide +kernel

def TsepC10_1_12 : Tree :=
  .leaf

theorem csepC10_1_12 : checkGA 128 GsepC10_1 TsepC10_1_12 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC10_1))))) = true := by
  decide +kernel

def TsepC10_1_13 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf)

theorem csepC10_1_13 : checkGA 128 GsepC10_1 TsepC10_1_13 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC10_1)))) = true := by
  decide +kernel

def TsepC10_1_14 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf))) .leaf)

theorem csepC10_1_14 : checkGA 128 GsepC10_1 TsepC10_1_14 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC10_1)))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
