import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 9

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_102 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 .leaf (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_102 : checkGA 128 GmvtQ00_0 TmvtQ00_0_102 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_103 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_103 : checkGA 128 GmvtQ00_0 TmvtQ00_0_103 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_104 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_104 : checkGA 128 GmvtQ00_0 TmvtQ00_0_104 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_105 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_105 : checkGA 128 GmvtQ00_0 TmvtQ00_0_105 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_106 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_106 : checkGA 128 GmvtQ00_0 TmvtQ00_0_106 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))) = true := by
  decide +kernel

def TmvtQ00_0_107 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_107 : checkGA 128 GmvtQ00_0 TmvtQ00_0_107 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_108 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 .leaf (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_108 : checkGA 128 GmvtQ00_0 TmvtQ00_0_108 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_109 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_109 : checkGA 128 GmvtQ00_0 TmvtQ00_0_109 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_110 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_110 : checkGA 128 GmvtQ00_0 TmvtQ00_0_110 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_111 : Tree :=
  (.node 2 (.node 0 (.node 1 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 1 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_111 : checkGA 128 GmvtQ00_0 TmvtQ00_0_111 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_112 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_112 : checkGA 128 GmvtQ00_0 TmvtQ00_0_112 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_113 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_113 : checkGA 128 GmvtQ00_0 TmvtQ00_0_113 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
