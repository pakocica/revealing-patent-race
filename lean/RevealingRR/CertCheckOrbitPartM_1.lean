import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 1

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_12 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_12 : checkGA 128 GmvtQ00_0 TmvtQ00_0_12 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))) = true := by
  decide +kernel

def TmvtQ00_0_13 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_13 : checkGA 128 GmvtQ00_0 TmvtQ00_0_13 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_14 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_14 : checkGA 128 GmvtQ00_0 TmvtQ00_0_14 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_15 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_15 : checkGA 128 GmvtQ00_0 TmvtQ00_0_15 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_16 : Tree :=
  (.node 0 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_16 : checkGA 128 GmvtQ00_0 TmvtQ00_0_16 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_17 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_17 : checkGA 128 GmvtQ00_0 TmvtQ00_0_17 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_18 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 2 .leaf .leaf) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 1 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_18 : checkGA 128 GmvtQ00_0 TmvtQ00_0_18 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_19 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_19 : checkGA 128 GmvtQ00_0 TmvtQ00_0_19 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_20 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 .leaf (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 .leaf .leaf) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_20 : checkGA 128 GmvtQ00_0 TmvtQ00_0_20 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_21 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_21 : checkGA 128 GmvtQ00_0 TmvtQ00_0_21 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_22 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 0 .leaf .leaf))) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf)) (.node 0 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_22 : checkGA 128 GmvtQ00_0 TmvtQ00_0_22 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_23 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_23 : checkGA 128 GmvtQ00_0 TmvtQ00_0_23 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
