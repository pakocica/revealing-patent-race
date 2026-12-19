import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 12

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_137 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_137 : checkGA 128 GmvtQ00_0 TmvtQ00_0_137 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_138 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_138 : checkGA 128 GmvtQ00_0 TmvtQ00_0_138 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_139 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_139 : checkGA 128 GmvtQ00_0 TmvtQ00_0_139 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_140 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_140 : checkGA 128 GmvtQ00_0 TmvtQ00_0_140 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_141 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_141 : checkGA 128 GmvtQ00_0 TmvtQ00_0_141 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_142 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cmvtQ00_0_142 : checkGA 128 GmvtQ00_0 TmvtQ00_0_142 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_143 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_143 : checkGA 128 GmvtQ00_0 TmvtQ00_0_143 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_144 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf)))) (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cmvtQ00_0_144 : checkGA 128 GmvtQ00_0 TmvtQ00_0_144 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_145 : Tree :=
  (.node 2 (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 0 (.node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))) (.node 1 (.node 0 (.node 2 (.node 1 .leaf .leaf) (.node 1 .leaf (.node 0 .leaf .leaf))) (.node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))))))

theorem cmvtQ00_0_145 : checkGA 128 GmvtQ00_0 TmvtQ00_0_145 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))) = true := by
  decide +kernel

def TmvtQ00_0_146 : Tree :=
  (.node 1 (.node 0 (.node 2 (.node 1 .leaf (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))) (.node 0 (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf))) (.node 2 (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)) (.node 1 (.node 0 .leaf .leaf) (.node 0 .leaf .leaf)))))

theorem cmvtQ00_0_146 : checkGA 128 GmvtQ00_0 TmvtQ00_0_146 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
