import RevealingRR.CertCheckOrbitDataV1

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V1: chunk theorems, part 8

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TregionV11_0_8 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cregionV11_0_8 : checkGA 128 GregionV11_0 TregionV11_0_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxregionV11_0))))) = true := by
  decide +kernel

def TregionV11_0_9 : Tree :=
  (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))

theorem cregionV11_0_9 : checkGA 128 GregionV11_0 TregionV11_0_9 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxregionV11_0)))) = true := by
  decide +kernel

def TregionV11_0_10 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cregionV11_0_10 : checkGA 128 GregionV11_0 TregionV11_0_10 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxregionV11_0))))) = true := by
  decide +kernel

def TregionV11_0_11 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf)) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))

theorem cregionV11_0_11 : checkGA 128 GregionV11_0 TregionV11_0_11 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxregionV11_0))))) = true := by
  decide +kernel

def TregionV11_0_12 : Tree :=
  (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))

theorem cregionV11_0_12 : checkGA 128 GregionV11_0 TregionV11_0_12 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 boxregionV11_0)))) = true := by
  decide +kernel

def TregionV11_0_13 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 1 .leaf (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))

theorem cregionV11_0_13 : checkGA 128 GregionV11_0 TregionV11_0_13 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxregionV11_0)) = true := by
  decide +kernel

def TsepV12_0_0 : Tree :=
  .leaf

theorem csepV12_0_0 : checkGA 128 GsepV12_0 TsepV12_0_0 (modifyAt Ball.halfL 1 boxsepV12_0) = true := by
  decide +kernel

def TsepV12_0_1 : Tree :=
  .leaf

theorem csepV12_0_1 : checkGA 128 GsepV12_0 TsepV12_0_1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV12_0))) = true := by
  decide +kernel

def TsepV12_0_2 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))))))))

theorem csepV12_0_2 : checkGA 128 GsepV12_0 TsepV12_0_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV12_0)))) = true := by
  decide +kernel

def TsepV12_0_3 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepV12_0_3 : checkGA 128 GsepV12_0 TsepV12_0_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV12_0)))) = true := by
  decide +kernel

def TsepV12_0_4 : Tree :=
  .leaf

theorem csepV12_0_4 : checkGA 128 GsepV12_0 TsepV12_0_4 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 boxsepV12_0))) = true := by
  decide +kernel

def TsepV12_0_5 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))))))))

theorem csepV12_0_5 : checkGA 128 GsepV12_0 TsepV12_0_5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 boxsepV12_0)))) = true := by
  decide +kernel

def TsepV12_0_6 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf))))))))))

theorem csepV12_0_6 : checkGA 128 GsepV12_0 TsepV12_0_6 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 boxsepV12_0)))) = true := by
  decide +kernel

def TsepV12_1_0 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))

theorem csepV12_1_0 : checkGA 128 GsepV12_1 TsepV12_1_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepV12_1)))) = true := by
  decide +kernel

def TsepV12_1_1 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))

theorem csepV12_1_1 : checkGA 128 GsepV12_1 TsepV12_1_1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepV12_1)))) = true := by
  decide +kernel

def TsepV12_1_2 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))

theorem csepV12_1_2 : checkGA 128 GsepV12_1 TsepV12_1_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepV12_1)))) = true := by
  decide +kernel

def TsepV12_1_3 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))

theorem csepV12_1_3 : checkGA 128 GsepV12_1 TsepV12_1_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepV12_1)))) = true := by
  decide +kernel

def TsepV12_1_4 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))) (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))))))

theorem csepV12_1_4 : checkGA 128 GsepV12_1 TsepV12_1_4 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV12_1)))) = true := by
  decide +kernel

def TsepV12_1_5 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)))) (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)))))

theorem csepV12_1_5 : checkGA 128 GsepV12_1 TsepV12_1_5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV12_1))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
