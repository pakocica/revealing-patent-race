import RevealingRR.CertCheckRBBridge

/-!
# The limit-gap fields of the root-box certificate in Lean

`SN_critPair`, `AN_critPair`, `AI_critPair`.

Generated file. Do not edit.
The fields `SN_critPair : CritPairQS …`, `AN_critPair`, `AI_critPair : CritPairQA …` of
`RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`;
the limit gap at `v = 1` of N1, N3, `nlem:singleCrossing`; Proposition 8 `nprop:alleq`), proved by
`RBBridgeLib.critPairQS_of`, `critPairQA_of`: every summand is the exact divided difference
`[DD e*ᵢ − (2/p_max) ddUᵢ − (2/(ρ_b − ρ_a)) ddVᵢ · Dρ]/Dρ` (`gapEx`), checked by affine
arithmetic in the kernel on `[q_lo, q_hi]²` (A: with `[−ε, ε]²` for the localised root,
`RBBridge.locAN`, `RBBridge.locAI`), scale `P = 128`.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBCritPair

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA
  RevealingRR.CertCheck.RBBridgeLib RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-! ## Tube SN -/

/-- Tube SN: the goal of the limit gap (exact divided differences). -/
def GCPSN : Goal :=
  critPairGoalS (rowsSN 0) (rowsSN 1) (5174917 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1 / 100000 : ℚ)

def boxCPSN : List Ball :=
  [⟨176085218831725838764542358189771861258, 0, 8081706214372288507255146926504497, 0⟩, ⟨176085218831725838764542358189771861258, 0, 8081706214372288507255146926504497, 0⟩]

def TCPSN : Tree :=
  .leaf

theorem chkCPSN : checkGA 128 GCPSN TCPSN boxCPSN = true := by decide +kernel

/-- **`SN_critPair`** (`RootBox.Data_rootbox.Certificate`; the limit gap of N1,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.critPairQS_of` and the kernel check `chkCPSN`). -/
theorem critPairSN : CritPairQS (1113 / 10000) (1114 / 10000) qloSN qhiSN cSN θSN :=
  critPairQS_of rowsSN (5174917 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1 / 100000 : ℚ)
    (by norm_num [pmaxSN]) (by norm_num [ρaSN]) (by norm_num [ρbSN])
    (by norm_num [θSN]) (by norm_num) (by norm_num) (by norm_num [qloSN]) (by norm_num [qhiSN])
    (fun q₁ q₂ h₁ h₂ => checkGA_sound 128 GCPSN TCPSN boxCPSN chkCPSN [q₁, q₂]
      (by simp only [boxCPSN]; exact .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) h₂.1 h₂.2) <|
        .nil))

/-! ## Tube AN -/

/-- Tube AN: the goal of the limit gap (exact divided differences). -/
def GCPAN : Goal :=
  critPairGoalA (rowsAN 0) (rowsAN 1) (rowsAN 2) (4083547 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1 / 100000 : ℚ) (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ)

def boxCPAN : List Ball :=
  [⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩, ⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩]

def TCPAN : Tree :=
  .leaf

theorem chkCPAN : checkGA 128 GCPAN TCPAN boxCPAN = true := by decide +kernel

/-- **`AN_critPair`** (`RootBox.Data_rootbox.Certificate`; the limit gap of N1, N3,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.critPairQA_of`, the localisation `RBBridge.locAN` and the kernel
check `chkCPAN`). -/
theorem critPairAN : CritPairQA (1113 / 10000) (1114 / 10000) qloAN qhiAN cAN θAN :=
  critPairQA_of rowsAN (4083547 / 10000000 : ℚ) (1113 / 10000 : ℚ) (223 / 2000 : ℚ) (1 / 100000 : ℚ) (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)
    (by norm_num [pmaxAN]) (by norm_num [ρaAN]) (by norm_num [ρbAN])
    (by norm_num [θAN]) (by norm_num) (by norm_num) (by norm_num [qloAN]) (by norm_num [qhiAN])
    RBBridge.locAN
    (fun q₁ s₁ q₂ s₂ h₁ i₁ h₂ i₂ => checkGA_sound 128 GCPAN TCPAN boxCPAN chkCPAN
      [q₁, s₁, q₂, s₂]
      (by simp only [boxCPAN]; exact .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) i₁.1 i₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) h₂.1 h₂.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) i₂.1 i₂.2) <|
        .nil))

/-! ## Tube AI -/

/-- Tube AI: the goal of the limit gap (exact divided differences). -/
def GCPAI : Goal :=
  critPairGoalA (rowsAI 0) (rowsAI 1) (rowsAI 2) (960293 / 2500000 : ℚ) (853 / 5000 : ℚ) (427 / 2500 : ℚ) (1 / 100000 : ℚ) (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ)

def boxCPAI : List Ball :=
  [⟨130701776569598621939355259965327306484, 0, 6533421444882018498496792462689951, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩, ⟨130701776569598621939355259965327306484, 0, 6533421444882018498496792462689951, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩]

def TCPAI : Tree :=
  .leaf

theorem chkCPAI : checkGA 128 GCPAI TCPAI boxCPAI = true := by decide +kernel

/-- **`AI_critPair`** (`RootBox.Data_rootbox.Certificate`; the limit gap of N1, N3,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.critPairQA_of`, the localisation `RBBridge.locAI` and the kernel
check `chkCPAI`). -/
theorem critPairAI : CritPairQA (1706 / 10000) (1707 / 10000) qloAI qhiAI cAI θAI :=
  critPairQA_of rowsAI (960293 / 2500000 : ℚ) (853 / 5000 : ℚ) (427 / 2500 : ℚ) (1 / 100000 : ℚ) (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)
    (by norm_num [pmaxAI]) (by norm_num [ρaAI]) (by norm_num [ρbAI])
    (by norm_num [θAI]) (by norm_num) (by norm_num) (by norm_num [qloAI]) (by norm_num [qhiAI])
    RBBridge.locAI
    (fun q₁ s₁ q₂ s₂ h₁ i₁ h₂ i₂ => checkGA_sound 128 GCPAI TCPAI boxCPAI chkCPAI
      [q₁, s₁, q₂, s₂]
      (by simp only [boxCPAI]; exact .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) i₁.1 i₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) h₂.1 h₂.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) i₂.1 i₂.2) <|
        .nil))

end RevealingRR.CertCheck.RBCritPair
