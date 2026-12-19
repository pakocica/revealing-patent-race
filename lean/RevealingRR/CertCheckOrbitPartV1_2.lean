import RevealingRR.CertCheckOrbitDataV1

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group V1: chunk theorems, part 2

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepV08_1_10 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_10 : checkGA 128 GsepV08_1 TsepV08_1_10 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_11 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_11 : checkGA 128 GsepV08_1 TsepV08_1_11 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_12 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_12 : checkGA 128 GsepV08_1 TsepV08_1_12 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_13 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_13 : checkGA 128 GsepV08_1 TsepV08_1_13 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_14 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_14 : checkGA 128 GsepV08_1 TsepV08_1_14 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_15 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_15 : checkGA 128 GsepV08_1 TsepV08_1_15 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_16 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_16 : checkGA 128 GsepV08_1 TsepV08_1_16 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_17 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_17 : checkGA 128 GsepV08_1 TsepV08_1_17 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_18 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_18 : checkGA 128 GsepV08_1 TsepV08_1_18 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_19 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_19 : checkGA 128 GsepV08_1 TsepV08_1_19 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_20 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_20 : checkGA 128 GsepV08_1 TsepV08_1_20 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_21 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_21 : checkGA 128 GsepV08_1 TsepV08_1_21 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_22 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_22 : checkGA 128 GsepV08_1 TsepV08_1_22 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_23 : Tree :=
  (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)))

theorem csepV08_1_23 : checkGA 128 GsepV08_1 TsepV08_1_23 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepV08_1))))) = true := by
  decide +kernel

def TsepV08_1_24 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))))

theorem csepV08_1_24 : checkGA 128 GsepV08_1 TsepV08_1_24 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepV08_1)))) = true := by
  decide +kernel

def TsepV08_1_25 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))))

theorem csepV08_1_25 : checkGA 128 GsepV08_1 TsepV08_1_25 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepV08_1)))) = true := by
  decide +kernel

def TsepV08_1_26 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))) (.node 0 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf)) (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) .leaf))))

theorem csepV08_1_26 : checkGA 128 GsepV08_1 TsepV08_1_26 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepV08_1)))) = true := by
  decide +kernel

def TjuncV08_0_0 : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 0 (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))

theorem cjuncV08_0_0 : checkGA 128 GjuncV08_0 TjuncV08_0_0 boxjuncV08_0 = true := by
  decide +kernel

def TregionV08_0_0 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem cregionV08_0_0 : checkGA 128 GregionV08_0 TregionV08_0_0 (modifyAt Ball.halfL 0 boxregionV08_0) = true := by
  decide +kernel

def TregionV08_0_1 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))))

theorem cregionV08_0_1 : checkGA 128 GregionV08_0 TregionV08_0_1 (modifyAt Ball.halfR 0 boxregionV08_0) = true := by
  decide +kernel

def TsepV09_0_0 : Tree :=
  .leaf

theorem csepV09_0_0 : checkGA 128 GsepV09_0 TsepV09_0_0 (modifyAt Ball.halfL 1 boxsepV09_0) = true := by
  decide +kernel

def TsepV09_0_1 : Tree :=
  .leaf

theorem csepV09_0_1 : checkGA 128 GsepV09_0 TsepV09_0_1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV09_0))) = true := by
  decide +kernel

def TsepV09_0_2 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepV09_0_2 : checkGA 128 GsepV09_0 TsepV09_0_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV09_0)))) = true := by
  decide +kernel

def TsepV09_0_3 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepV09_0_3 : checkGA 128 GsepV09_0 TsepV09_0_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 boxsepV09_0)))) = true := by
  decide +kernel

def TsepV09_0_4 : Tree :=
  .leaf

theorem csepV09_0_4 : checkGA 128 GsepV09_0 TsepV09_0_4 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 boxsepV09_0))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
