import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 6

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_68 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_68 : checkGA 128 GmvtQ00_0 TmvtQ00_0_68 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_69 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf)) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_69 : checkGA 128 GmvtQ00_0 TmvtQ00_0_69 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_70 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_70 : checkGA 128 GmvtQ00_0 TmvtQ00_0_70 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_71 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_71 : checkGA 128 GmvtQ00_0 TmvtQ00_0_71 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_72 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf)))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)))))

theorem cmvtQ00_0_72 : checkGA 128 GmvtQ00_0 TmvtQ00_0_72 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_73 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))))))

theorem cmvtQ00_0_73 : checkGA 128 GmvtQ00_0 TmvtQ00_0_73 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_74 : Tree :=
  (.node 0 (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))))) (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))))))

theorem cmvtQ00_0_74 : checkGA 128 GmvtQ00_0 TmvtQ00_0_74 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0))))))))) = true := by
  decide +kernel

def TmvtQ00_0_75 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_75 : checkGA 128 GmvtQ00_0 TmvtQ00_0_75 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_76 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 .leaf .leaf) (.node 1 .leaf .leaf)) (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf .leaf))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_76 : checkGA 128 GmvtQ00_0 TmvtQ00_0_76 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_77 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_77 : checkGA 128 GmvtQ00_0 TmvtQ00_0_77 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_78 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_78 : checkGA 128 GmvtQ00_0 TmvtQ00_0_78 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
