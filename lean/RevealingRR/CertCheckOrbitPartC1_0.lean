import RevealingRR.CertCheckOrbitDataC1

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C1: chunk theorems, part 0

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepC07_0_0 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepC07_0_0 : checkGA 128 GsepC07_0 TsepC07_0_0 (modifyAt Ball.halfL 0 boxsepC07_0) = true := by
  decide +kernel

def TsepC07_0_1 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf .leaf)))))))))))))

theorem csepC07_0_1 : checkGA 128 GsepC07_0 TsepC07_0_1 (modifyAt Ball.halfR 0 boxsepC07_0) = true := by
  decide +kernel

def TsepC07_1_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf))) .leaf))

theorem csepC07_1_0 : checkGA 128 GsepC07_1 TsepC07_1_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC07_1)) = true := by
  decide +kernel

def TsepC07_1_1 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf))) .leaf)

theorem csepC07_1_1 : checkGA 128 GsepC07_1 TsepC07_1_1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC07_1))) = true := by
  decide +kernel

def TsepC07_1_2 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf))

theorem csepC07_1_2 : checkGA 128 GsepC07_1 TsepC07_1_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC07_1))))) = true := by
  decide +kernel

def TsepC07_1_3 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf))

theorem csepC07_1_3 : checkGA 128 GsepC07_1 TsepC07_1_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC07_1))))) = true := by
  decide +kernel

def TsepC07_1_4 : Tree :=
  .leaf

theorem csepC07_1_4 : checkGA 128 GsepC07_1 TsepC07_1_4 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC07_1)))) = true := by
  decide +kernel

def TsepC07_1_5 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf))

theorem csepC07_1_5 : checkGA 128 GsepC07_1 TsepC07_1_5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC07_1))))) = true := by
  decide +kernel

def TsepC07_1_6 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 1 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf))

theorem csepC07_1_6 : checkGA 128 GsepC07_1 TsepC07_1_6 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC07_1))))) = true := by
  decide +kernel

def TsepC07_1_7 : Tree :=
  .leaf

theorem csepC07_1_7 : checkGA 128 GsepC07_1 TsepC07_1_7 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC07_1)))) = true := by
  decide +kernel

def TsepC07_1_8 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf)

theorem csepC07_1_8 : checkGA 128 GsepC07_1 TsepC07_1_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC07_1))) = true := by
  decide +kernel

def TsepC07_1_9 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf))) .leaf))

theorem csepC07_1_9 : checkGA 128 GsepC07_1 TsepC07_1_9 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepC07_1)) = true := by
  decide +kernel

def TjuncC07_0_0 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))

theorem cjuncC07_0_0 : checkGA 128 GjuncC07_0 TjuncC07_0_0 boxjuncC07_0 = true := by
  decide +kernel

def TregionC07_0_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))) (.node 1 (.node 0 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem cregionC07_0_0 : checkGA 128 GregionC07_0 TregionC07_0_0 boxregionC07_0 = true := by
  decide +kernel

def TsepC08_0_0 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepC08_0_0 : checkGA 128 GsepC08_0 TsepC08_0_0 (modifyAt Ball.halfL 0 boxsepC08_0) = true := by
  decide +kernel

def TsepC08_0_1 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))))))

theorem csepC08_0_1 : checkGA 128 GsepC08_0 TsepC08_0_1 (modifyAt Ball.halfR 0 boxsepC08_0) = true := by
  decide +kernel

def TsepC08_1_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf))

theorem csepC08_1_0 : checkGA 128 GsepC08_1 TsepC08_1_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC08_1))) = true := by
  decide +kernel

def TsepC08_1_1 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf)) .leaf))

theorem csepC08_1_1 : checkGA 128 GsepC08_1 TsepC08_1_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC08_1))) = true := by
  decide +kernel

def TsepC08_1_2 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)

theorem csepC08_1_2 : checkGA 128 GsepC08_1 TsepC08_1_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC08_1)))) = true := by
  decide +kernel

def TsepC08_1_3 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf))) .leaf)) .leaf)

theorem csepC08_1_3 : checkGA 128 GsepC08_1 TsepC08_1_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC08_1)))) = true := by
  decide +kernel

def TsepC08_1_4 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf))) .leaf)) .leaf)

theorem csepC08_1_4 : checkGA 128 GsepC08_1 TsepC08_1_4 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC08_1)))) = true := by
  decide +kernel

def TsepC08_1_5 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) .leaf)) .leaf))) .leaf)) .leaf)

theorem csepC08_1_5 : checkGA 128 GsepC08_1 TsepC08_1_5 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC08_1)))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
