import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 0

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_0 : Tree :=
  (.node 1 (.node 1 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_0 : checkGA 128 GmvtQ00_0 TmvtQ00_0_0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))) = true := by
  decide +kernel

def TmvtQ00_0_1 : Tree :=
  (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 2 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 2 .leaf .leaf) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_1 : checkGA 128 GmvtQ00_0 TmvtQ00_0_1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_2 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 .leaf (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_2 : checkGA 128 GmvtQ00_0 TmvtQ00_0_2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_3 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_3 : checkGA 128 GmvtQ00_0 TmvtQ00_0_3 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_4 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_4 : checkGA 128 GmvtQ00_0 TmvtQ00_0_4 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_5 : Tree :=
  (.node 1 (.node 1 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_5 : checkGA 128 GmvtQ00_0 TmvtQ00_0_5 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))) = true := by
  decide +kernel

def TmvtQ00_0_6 : Tree :=
  (.node 1 (.node 1 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_6 : checkGA 128 GmvtQ00_0 TmvtQ00_0_6 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))) = true := by
  decide +kernel

def TmvtQ00_0_7 : Tree :=
  (.node 1 (.node 0 (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_7 : checkGA 128 GmvtQ00_0 TmvtQ00_0_7 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_8 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_8 : checkGA 128 GmvtQ00_0 TmvtQ00_0_8 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_9 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_9 : checkGA 128 GmvtQ00_0 TmvtQ00_0_9 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_10 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf)) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_10 : checkGA 128 GmvtQ00_0 TmvtQ00_0_10 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_11 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_11 : checkGA 128 GmvtQ00_0 TmvtQ00_0_11 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
