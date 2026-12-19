import RevealingRR.CertCheckRBBridgeLib
import RevealingRR.TubeDataRootBox

/-!
# The bridge fields of the root-box certificate in Lean (`SN_bridge`, `AN_bridge`, `AI_bridge`)

Generated file. Do not edit.
The fields `SN_bridge : BridgeQS …`, `AN_bridge`, `AI_bridge : BridgeQA …` of
`RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`;
the closed form in `q`; the thresholds of Proposition 8 `nprop:alleq`, N1, N3, `nlem:singleCrossing`),
proved by `RBBridgeLib.bridgeQS_of`, `bridgeQA_of` from affine checks in the kernel
(`decide +kernel`, scale `P = 128`): the polynomial signs of bridge (i) on `[0, q_lo]` and
`[q_hi, 1]`, the localisation of the asymmetric root on `[q_lo, q_hi]` (`locGoal`; `locAN`, `locAI`
are also used by `CertCheckRBCritPair.lean`) and the exact divided difference of bridge (ii).
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBBridge

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.AA
  RevealingRR.CertCheck.RBBridgeLib RevealingRR.RootBox RevealingRR.RootBox.Data_rootbox

/-! ## Tube SN -/

/-- Tube SN: the goal of bridge (i) on `[0, q_lo]`. -/
def GLoSN : Goal :=
  lowGoalS (557 / 5000 : ℚ)

def boxLoSN : List Ball :=
  [⟨88038568562755733238017551521422678382, 0, 88038568562755733238017551521422678383, 0⟩]

def TLoSN : Tree :=
  (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))))))))

theorem chkLoSN : checkGA 128 GLoSN TLoSN boxLoSN = true := by decide +kernel

/-- Tube SN: the goal of bridge (i) on `[q_hi, 1]`. -/
def GHiSN : Goal :=
  highGoalS (1113 / 10000 : ℚ)

def boxHiSN : List Ball :=
  [⟨258187833729439337258212110384233288605, 0, 82094533191499126205162497047534922853, 0⟩]

def THiSN : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)

theorem chkHiSN : checkGA 128 GHiSN THiSN boxHiSN = true := by decide +kernel

/-- Tube SN: the goal of bridge (ii) (exact divided difference). -/
def GIISN : Goal :=
  bridgeIIGoalS (-47017 / 100000 : ℚ) (-23501 / 50000 : ℚ)

def boxIISN : List Ball :=
  [⟨176085218831725838764542358189771861258, 0, 8081706214372288507255146926504497, 0⟩, ⟨176085218831725838764542358189771861258, 0, 8081706214372288507255146926504497, 0⟩]

def TIISN : Tree :=
  .leaf

theorem chkIISN : checkGA 128 GIISN TIISN boxIISN = true := by decide +kernel

/-- **`SN_bridge`** (`RootBox.Data_rootbox.Certificate`; the closed form in `q`, N1,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.bridgeQS_of` and the kernel checks `chkLoSN`, `chkHiSN`,
`chkIISN`). -/
theorem bridgeSN : BridgeQS (1113 / 10000) (1114 / 10000) qloSN qhiSN πloSN πhiSN :=
  bridgeQS_of (1113 / 10000 : ℚ) (557 / 5000 : ℚ) (-47017 / 100000 : ℚ) (-23501 / 50000 : ℚ) (by norm_num) (by norm_num)
    (by norm_num [πloSN]) (by norm_num [πhiSN]) (by norm_num [qloSN]) (by norm_num [qhiSN])
    (fun q hq => checkGA_sound 128 GLoSN TLoSN boxLoSN chkLoSN [q]
      (by simp only [boxLoSN]; exact .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) hq.1 hq.2) <|
        .nil))
    (fun q hq => checkGA_sound 128 GHiSN THiSN boxHiSN chkHiSN [q]
      (by simp only [boxHiSN]; exact .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) hq.1 hq.2) <|
        .nil))
    (fun q₁ q₂ h₁ h₂ => checkGA_sound 128 GIISN TIISN boxIISN chkIISN [q₁, q₂]
      (by simp only [boxIISN]; exact .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloSN, qhiSN]) (by norm_num [qloSN, qhiSN]) h₂.1 h₂.2) <|
        .nil))

/-! ## Tube AN -/

/-- Tube AN: the goal of bridge (i) on `[0, q_lo]`. -/
def GLoAN : Goal :=
  lowGoalA (557 / 5000 : ℚ)

def boxLoAN : List Ball :=
  [⟨69470363632862538055288416148963010799, 0, 69470363632862538055288416148963010800, 0⟩]

def TLoAN : Tree :=
  (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))))))))

theorem chkLoAN : checkGA 128 GLoAN TLoAN boxLoAN = true := by decide +kernel

/-- Tube AN: the goal of bridge (i) on `[q_hi, 1]`. -/
def GHiAN : Goal :=
  highGoalA (1113 / 10000 : ℚ)

def boxHiAN : List Ball :=
  [⟨239619135390114106714710953118592844958, 0, 100663231530824356748663654313175366500, 0⟩]

def THiAN : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)

theorem chkHiAN : checkGA 128 GHiAN THiAN boxHiAN = true := by decide +kernel

/-- Tube AN: the goal of the localisation of the asymmetric root on `[q_lo, q_hi]`. -/
def GLocAN : Goal :=
  locGoal (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)

def boxLocAN : List Ball :=
  [⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩]

def TLocAN : Tree :=
  (.node 0 .leaf .leaf)

theorem chkLocAN : checkGA 128 GLocAN TLocAN boxLocAN = true := by decide +kernel

/-- Tube AN: the goal of bridge (ii) (exact divided difference). -/
def GIIAN : Goal :=
  bridgeIIGoalA (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ) (-44041 / 100000 : ℚ) (-1761 / 4000 : ℚ)

def boxIIAN : List Ball :=
  [⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩, ⟨138948315562507413038312065551671750028, 0, 7588296782336927735233253745728433, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩]

def TIIAN : Tree :=
  .leaf

theorem chkIIAN : checkGA 128 GIIAN TIIAN boxIIAN = true := by decide +kernel

/-- Tube AN: the localisation of the asymmetric root on `[q_lo, q_hi]` (the hypothesis of
`RBBridgeLib.locA_of`; the closed form in `q`). -/
theorem locAN : ∀ q : ℝ, q ∈ Icc qloAN qhiAN →
    (locGoal (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)).holds [q] :=
  fun q hq => checkGA_sound 128 GLocAN TLocAN boxLocAN chkLocAN [q]
    (by simp only [boxLocAN]; exact .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) hq.1 hq.2) <|
        .nil)

/-- **`AN_bridge`** (`RootBox.Data_rootbox.Certificate`; the closed form in `q`, N1, N3,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.bridgeQA_of` and the kernel checks `chkLoAN`, `chkHiAN`,
`chkLocAN`, `chkIIAN`). -/
theorem bridgeAN : BridgeQA (1113 / 10000) (1114 / 10000) qloAN qhiAN πloAN πhiAN :=
  bridgeQA_of (1113 / 10000 : ℚ) (557 / 5000 : ℚ) (-44041 / 100000 : ℚ) (-1761 / 4000 : ℚ) (2300544188927 / 2500000000000 : ℚ) (-849315151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num [πloAN]) (by norm_num [πhiAN]) (by norm_num)
    (by norm_num [qloAN]) (by norm_num [qhiAN])
    (fun q hq => checkGA_sound 128 GLoAN TLoAN boxLoAN chkLoAN [q]
      (by simp only [boxLoAN]; exact .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) hq.1 hq.2) <|
        .nil))
    (fun q hq => checkGA_sound 128 GHiAN THiAN boxHiAN chkHiAN [q]
      (by simp only [boxHiAN]; exact .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) hq.1 hq.2) <|
        .nil))
    locAN
    (fun q₁ s₁ q₂ s₂ h₁ i₁ h₂ i₂ => checkGA_sound 128 GIIAN TIIAN boxIIAN chkIIAN
      [q₁, s₁, q₂, s₂]
      (by simp only [boxIIAN]; exact .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) i₁.1 i₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) h₂.1 h₂.2) <|
        .cons (mem_of_bounds (by norm_num [qloAN, qhiAN]) (by norm_num [qloAN, qhiAN]) i₂.1 i₂.2) <|
        .nil))

/-! ## Tube AI -/

/-- Tube AI: the goal of bridge (i) on `[0, q_lo]`. -/
def GLoAI : Goal :=
  lowGoalA (1707 / 10000 : ℚ)

def boxLoAI : List Ball :=
  [⟨65347621574076869960428381586432308268, 0, 65347621574076869960428381586432308269, 0⟩]

def TLoAI : Tree :=
  (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf (.node 0 .leaf .leaf))))))))))

theorem chkLoAI : checkGA 128 GLoAI TLoAI boxLoAI = true := by decide +kernel

/-- Tube AI: the goal of bridge (i) on `[q_hi, 1]`. -/
def GHiAI : Goal :=
  highGoalA (853 / 5000 : ℚ)

def boxHiAI : List Ball :=
  [⟨235495338455990983710614182094779103945, 0, 104787028464947479752760425336989107513, 0⟩]

def THiAI : Tree :=
  (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf) .leaf)

theorem chkHiAI : checkGA 128 GHiAI THiAI boxHiAI = true := by decide +kernel

/-- Tube AI: the goal of the localisation of the asymmetric root on `[q_lo, q_hi]`. -/
def GLocAI : Goal :=
  locGoal (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)

def boxLocAI : List Ball :=
  [⟨130701776569598621939355259965327306484, 0, 6533421444882018498496792462689951, 0⟩]

def TLocAI : Tree :=
  (.node 0 .leaf .leaf)

theorem chkLocAI : checkGA 128 GLocAI TLocAI boxLocAI = true := by decide +kernel

/-- Tube AI: the goal of bridge (ii) (exact divided difference). -/
def GIIAI : Goal :=
  bridgeIIGoalA (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ) (-2373 / 6250 : ℚ) (-18977 / 50000 : ℚ)

def boxIIAI : List Ball :=
  [⟨130701776569598621939355259965327306484, 0, 6533421444882018498496792462689951, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩, ⟨130701776569598621939355259965327306484, 0, 6533421444882018498496792462689951, 0⟩, ⟨0, 0, 3402823669209384634633746074319, 0⟩]

def TIIAI : Tree :=
  .leaf

theorem chkIIAI : checkGA 128 GIIAI TIIAI boxIIAI = true := by decide +kernel

/-- Tube AI: the localisation of the asymmetric root on `[q_lo, q_hi]` (the hypothesis of
`RBBridgeLib.locA_of`; the closed form in `q`). -/
theorem locAI : ∀ q : ℝ, q ∈ Icc qloAI qhiAI →
    (locGoal (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)).holds [q] :=
  fun q hq => checkGA_sound 128 GLocAI TLocAI boxLocAI chkLocAI [q]
    (by simp only [boxLocAI]; exact .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) hq.1 hq.2) <|
        .nil)

/-- **`AI_bridge`** (`RootBox.Data_rootbox.Certificate`; the closed form in `q`, N1, N3,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`), the certificate field verbatim, proved in
Lean (`RBBridgeLib.bridgeQA_of` and the kernel checks `chkLoAI`, `chkHiAI`,
`chkLocAI`, `chkIIAI`). -/
theorem bridgeAI : BridgeQA (1706 / 10000) (1707 / 10000) qloAI qhiAI πloAI πhiAI :=
  bridgeQA_of (853 / 5000 : ℚ) (1707 / 10000 : ℚ) (-2373 / 6250 : ℚ) (-18977 / 50000 : ℚ) (9322237329127 / 10000000000000 : ℚ) (-879628151 / 1000000000 : ℚ) (1 / 100000000 : ℚ)
    (by norm_num) (by norm_num) (by norm_num [πloAI]) (by norm_num [πhiAI]) (by norm_num)
    (by norm_num [qloAI]) (by norm_num [qhiAI])
    (fun q hq => checkGA_sound 128 GLoAI TLoAI boxLoAI chkLoAI [q]
      (by simp only [boxLoAI]; exact .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) hq.1 hq.2) <|
        .nil))
    (fun q hq => checkGA_sound 128 GHiAI THiAI boxHiAI chkHiAI [q]
      (by simp only [boxHiAI]; exact .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) hq.1 hq.2) <|
        .nil))
    locAI
    (fun q₁ s₁ q₂ s₂ h₁ i₁ h₂ i₂ => checkGA_sound 128 GIIAI TIIAI boxIIAI chkIIAI
      [q₁, s₁, q₂, s₂]
      (by simp only [boxIIAI]; exact .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) h₁.1 h₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) i₁.1 i₁.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) h₂.1 h₂.2) <|
        .cons (mem_of_bounds (by norm_num [qloAI, qhiAI]) (by norm_num [qloAI, qhiAI]) i₂.1 i₂.2) <|
        .nil))

end RevealingRR.CertCheck.RBBridge
