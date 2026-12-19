import RevealingRR.CertCheckOrbitDataC0

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group C0: chunk theorems, part 2

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TsepC05_1_8 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf)

theorem csepC05_1_8 : checkGA 128 GsepC05_1 TsepC05_1_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepC05_1)) = true := by
  decide +kernel

def TjuncC05_0_0 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))

theorem cjuncC05_0_0 : checkGA 128 GjuncC05_0 TjuncC05_0_0 boxjuncC05_0 = true := by
  decide +kernel

def TregionC05_0_0 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 1 .leaf .leaf)))))))

theorem cregionC05_0_0 : checkGA 128 GregionC05_0 TregionC05_0_0 boxregionC05_0 = true := by
  decide +kernel

def TsepC06_0_0 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))))))

theorem csepC06_0_0 : checkGA 128 GsepC06_0 TsepC06_0_0 (modifyAt Ball.halfL 0 boxsepC06_0) = true := by
  decide +kernel

def TsepC06_0_1 : Tree :=
  (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf .leaf))))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 .leaf (.node 0 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 .leaf (.node 0 .leaf (.node 1 .leaf .leaf)))))))))))))

theorem csepC06_0_1 : checkGA 128 GsepC06_0 TsepC06_0_1 (modifyAt Ball.halfR 0 boxsepC06_0) = true := by
  decide +kernel

def TsepC06_1_0 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf))

theorem csepC06_1_0 : checkGA 128 GsepC06_1 TsepC06_1_0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 boxsepC06_1)) = true := by
  decide +kernel

def TsepC06_1_1 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf))) .leaf)

theorem csepC06_1_1 : checkGA 128 GsepC06_1 TsepC06_1_1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC06_1))) = true := by
  decide +kernel

def TsepC06_1_2 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf))

theorem csepC06_1_2 : checkGA 128 GsepC06_1 TsepC06_1_2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC06_1))))) = true := by
  decide +kernel

def TsepC06_1_3 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) .leaf))

theorem csepC06_1_3 : checkGA 128 GsepC06_1 TsepC06_1_3 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC06_1))))) = true := by
  decide +kernel

def TsepC06_1_4 : Tree :=
  .leaf

theorem csepC06_1_4 : checkGA 128 GsepC06_1 TsepC06_1_4 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 boxsepC06_1)))) = true := by
  decide +kernel

def TsepC06_1_5 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 .leaf .leaf) .leaf) (.node 1 (.node 0 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf))) .leaf)

theorem csepC06_1_5 : checkGA 128 GsepC06_1 TsepC06_1_5 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC06_1))))) = true := by
  decide +kernel

def TsepC06_1_6 : Tree :=
  (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf))) .leaf)

theorem csepC06_1_6 : checkGA 128 GsepC06_1 TsepC06_1_6 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC06_1))))) = true := by
  decide +kernel

def TsepC06_1_7 : Tree :=
  .leaf

theorem csepC06_1_7 : checkGA 128 GsepC06_1 TsepC06_1_7 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC06_1)))) = true := by
  decide +kernel

def TsepC06_1_8 : Tree :=
  (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf)) (.node 0 (.node 1 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) .leaf) (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) .leaf))) .leaf)) .leaf)

theorem csepC06_1_8 : checkGA 128 GsepC06_1 TsepC06_1_8 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 0 boxsepC06_1))) = true := by
  decide +kernel

def TsepC06_1_9 : Tree :=
  (.node 0 (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf))) .leaf)) .leaf) (.node 1 (.node 0 (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf) (.node 1 (.node 1 (.node 0 .leaf .leaf) .leaf) .leaf)) (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf))) .leaf) (.node 1 (.node 0 (.node 0 (.node 1 (.node 1 .leaf .leaf) .leaf) (.node 1 (.node 1 .leaf .leaf) .leaf)) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) .leaf)) .leaf)) .leaf))

theorem csepC06_1_9 : checkGA 128 GsepC06_1 TsepC06_1_9 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 0 boxsepC06_1)) = true := by
  decide +kernel

def TjuncC06_0_0 : Tree :=
  (.node 0 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))

theorem cjuncC06_0_0 : checkGA 128 GjuncC06_0 TjuncC06_0_0 boxjuncC06_0 = true := by
  decide +kernel

def TregionC06_0_0 : Tree :=
  (.node 0 (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))))) (.node 1 (.node 1 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 0 (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 1 (.node 1 .leaf (.node 1 .leaf .leaf)) (.node 1 (.node 1 .leaf .leaf) (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))))

theorem cregionC06_0_0 : checkGA 128 GregionC06_0 TregionC06_0_0 boxregionC06_0 = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
