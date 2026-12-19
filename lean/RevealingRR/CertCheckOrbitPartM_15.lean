import RevealingRR.CertCheckOrbitDataM

set_option linter.style.longLine false

/-!
# The orbit fields in Lean, group M: chunk theorems, part 15

The pointwise fields of `N7bT.Data_orbit.Certificate`
(`N7bTubeDataOrbit.lean`) proved by the kernel with affine arithmetic (`CertCheckAA.lean`,
`checkGA_sound`, P = 128) through the glue of `CertCheckFam.lean`. Generated file; do not edit.

Each `c…` is one `decide +kernel` run of the affine checker on a sub-box.
-/

namespace RevealingRR.CertInLean.Orbit

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT RevealingRR.N7bT.Data_orbit RevealingRR.CertCheck RevealingRR.CertCheck.AA

def TmvtQ00_0_168 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_168 : checkGA 128 GmvtQ00_0 TmvtQ00_0_168 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_169 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 .leaf (.node 2 .leaf .leaf)) (.node 1 .leaf (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_169 : checkGA 128 GmvtQ00_0 TmvtQ00_0_169 (modifyAt Ball.halfL 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_170 : Tree :=
  (.node 1 (.node 2 (.node 1 (.node 0 .leaf (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_170 : checkGA 128 GmvtQ00_0 TmvtQ00_0_170 (modifyAt Ball.halfR 0 (modifyAt Ball.halfL 2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_171 : Tree :=
  (.node 1 (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 0 (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 1 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_171 : checkGA 128 GmvtQ00_0 TmvtQ00_0_171 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_172 : Tree :=
  (.node 1 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_172 : checkGA 128 GmvtQ00_0 TmvtQ00_0_172 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 2 (modifyAt Ball.halfL 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_173 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_173 : checkGA 128 GmvtQ00_0 TmvtQ00_0_173 (modifyAt Ball.halfL 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_174 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_174 : checkGA 128 GmvtQ00_0 TmvtQ00_0_174 (modifyAt Ball.halfR 1 (modifyAt Ball.halfL 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_175 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))))

theorem cmvtQ00_0_175 : checkGA 128 GmvtQ00_0 TmvtQ00_0_175 (modifyAt Ball.halfL 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

def TmvtQ00_0_176 : Tree :=
  (.node 0 (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)))) (.node 2 (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf))) (.node 1 (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf .leaf)) (.node 0 (.node 2 .leaf .leaf) (.node 2 .leaf (.node 1 .leaf .leaf))))))

theorem cmvtQ00_0_176 : checkGA 128 GmvtQ00_0 TmvtQ00_0_176 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 0 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 2 (modifyAt Ball.halfR 1 (modifyAt Ball.halfR 0 boxmvtQ00_0)))))))))) = true := by
  decide +kernel

end RevealingRR.CertInLean.Orbit
