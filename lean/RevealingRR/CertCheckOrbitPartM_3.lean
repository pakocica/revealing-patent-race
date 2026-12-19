import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 3

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_35 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_35 : checkGA 128 GmvtQ00_0 TmvtQ00_0_35 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_36 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_36 : checkGA 128 GmvtQ00_0 TmvtQ00_0_36 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_37 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 (.node 1 .leaf .leaf) .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_37 : checkGA 128 GmvtQ00_0 TmvtQ00_0_37 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_38 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 .leaf .leaf) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_38 : checkGA 128 GmvtQ00_0 TmvtQ00_0_38 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_39 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_39 : checkGA 128 GmvtQ00_0 TmvtQ00_0_39 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_40 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_40 : checkGA 128 GmvtQ00_0 TmvtQ00_0_40 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_41 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_41 : checkGA 128 GmvtQ00_0 TmvtQ00_0_41 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_42 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_42 : checkGA 128 GmvtQ00_0 TmvtQ00_0_42 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_43 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_43 : checkGA 128 GmvtQ00_0 TmvtQ00_0_43 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_44 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 2 (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_44 : checkGA 128 GmvtQ00_0 TmvtQ00_0_44 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_45 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_45 : checkGA 128 GmvtQ00_0 TmvtQ00_0_45 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
