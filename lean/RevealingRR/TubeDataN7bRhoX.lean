import RevealingRR.N7bRhoXTube
import RevealingRR.TubeDataN7bSrcNc

/-!
# N7(b) near `ρ_x`: the certificate data of the C¹ symmetric tube and the pieces X00–X04

The exact rational centre and constants of the C¹ symmetric tube `SE` (system `symSE`,
coordinates `(e¹, e⁰, S¹, S⁰)`, `centerPlain rowsSE (1/4) (7/5) (3/2)`) and the functions and
constants of the five `RhoXPiece`s `X00`–`X04` on `[7/5, 3/2] ⊇ [36/25, 291/200]` (the A side is
the stage-1 tube `Data_srcnc.tubeW3`; Proposition 8 `nprop:alleq`; Lemma F.3 `nlem:mixing` (iv)),
in namespace `RevealingRR.N7bT.Data_rhox`. Generated file; do not edit the data by hand. The
certificate structure is `N7bT.Data_rhox.Certificate` (`N7bTubeDataRhoX.lean`).
-/

set_option linter.style.longLine false

/- Generated file.  Do not edit.
   The ρ_x certificate (`N7bRhoXTube.lean`, `RhoXPiece`): the C¹ symmetric tube `tubeSE`
   (`symSE`, piece E1-S) and the pieces X00-X04 on [7/5, 3/2] with the C⁰ asymmetric tube
   `Data_srcnc.tubeW3`. -/

namespace RevealingRR.N7bT.Data_rhox

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.N7bT

noncomputable section

/-- The C¹ symmetric tube centre (system `symSE`, coordinates `(e¹, e⁰, S¹, S⁰)`), `centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)`: u = 2p/pmax - 1, v = 2(ρ - ρa)/(ρb - ρa) - 1; degree (10, 5); J = Icc (7 / 5 : ℝ) (3 / 2). -/
def rowsSE : Fin 4 → List (List ℚ) := ![
    [[(14029116739445/17592186044416 : ℚ), (74348462193/17592186044416 : ℚ), (-795903683/8796093022208 : ℚ), (8760903/4398046511104 : ℚ), (-49873/1099511627776 : ℚ), (589/549755813888 : ℚ)],
     [(112824227975/17592186044416 : ℚ), (-3703278219/17592186044416 : ℚ), (46724265/8796093022208 : ℚ), (-136191/1099511627776 : ℚ), (3153/1099511627776 : ℚ), (-75/1099511627776 : ℚ)],
     [(310872615/8796093022208 : ℚ), (-19757987/8796093022208 : ℚ), (398279/4398046511104 : ℚ), (-6559/2199023255552 : ℚ), (49/549755813888 : ℚ), (-1/549755813888 : ℚ)],
     [(1950825/2199023255552 : ℚ), (-283631/4398046511104 : ℚ), (389/137438953472 : ℚ), (-27/274877906944 : ℚ), (1/274877906944 : ℚ), 0],
     [(5533/137438953472 : ℚ), (-3649/1099511627776 : ℚ), (179/1099511627776 : ℚ), (-3/549755813888 : ℚ), 0, 0],
     [(315/137438953472 : ℚ), (-115/549755813888 : ℚ), (3/274877906944 : ℚ), 0, 0, 0],
     [(85/549755813888 : ℚ), (-1/68719476736 : ℚ), 0, 0, 0, 0],
     [(3/274877906944 : ℚ), 0, 0, 0, 0, 0]],
    [[(3362413340959/17592186044416 : ℚ), (-30530763079/8796093022208 : ℚ), (506506201/8796093022208 : ℚ), (-1784039/2199023255552 : ℚ), (2055/274877906944 : ℚ), (65/1099511627776 : ℚ)],
     [(-96612521635/17592186044416 : ℚ), (1253971903/8796093022208 : ℚ), (-9695511/4398046511104 : ℚ), (47357/4398046511104 : ℚ), (1617/2199023255552 : ℚ), (-41/1099511627776 : ℚ)],
     [(-77380515/2199023255552 : ℚ), (18158459/8796093022208 : ℚ), (-9991/137438953472 : ℚ), (4263/2199023255552 : ℚ), (-23/549755813888 : ℚ), 0],
     [(-3856203/4398046511104 : ℚ), (128959/2199023255552 : ℚ), (-4909/2199023255552 : ℚ), (67/1099511627776 : ℚ), (-1/549755813888 : ℚ), 0],
     [(-85961/2199023255552 : ℚ), (6489/2199023255552 : ℚ), (-137/1099511627776 : ℚ), (1/274877906944 : ℚ), 0, 0],
     [(-1199/549755813888 : ℚ), (25/137438953472 : ℚ), (-1/137438953472 : ℚ), 0, 0, 0],
     [(-79/549755813888 : ℚ), (7/549755813888 : ℚ), 0, 0, 0, 0],
     [(-3/274877906944 : ℚ), 0, 0, 0, 0, 0]],
    [[(451296911909/8796093022208 : ℚ), (-14813112855/8796093022208 : ℚ), (93448517/2199023255552 : ℚ), (-2179057/2199023255552 : ℚ), (25229/1099511627776 : ℚ), (-301/549755813888 : ℚ)],
     [(9947923401/17592186044416 : ℚ), (-632255787/17592186044416 : ℚ), (3186273/2199023255552 : ℚ), (-209787/4398046511104 : ℚ), (3115/2199023255552 : ℚ), (-11/274877906944 : ℚ)],
     [(23409903/1099511627776 : ℚ), (-3403643/2199023255552 : ℚ), (149423/2199023255552 : ℚ), (-321/137438953472 : ℚ), (77/1099511627776 : ℚ), (-1/549755813888 : ℚ)],
     [(5666233/4398046511104 : ℚ), (-116739/1099511627776 : ℚ), (11341/2199023255552 : ℚ), (-215/1099511627776 : ℚ), (3/549755813888 : ℚ), 0],
     [(201553/2199023255552 : ℚ), (-18217/2199023255552 : ℚ), (239/549755813888 : ℚ), (-5/274877906944 : ℚ), 0, 0],
     [(7995/1099511627776 : ℚ), (-389/549755813888 : ℚ), (11/274877906944 : ℚ), 0, 0, 0],
     [(341/549755813888 : ℚ), (-9/137438953472 : ℚ), (1/274877906944 : ℚ), 0, 0, 0],
     [(1/17179869184 : ℚ), (-1/137438953472 : ℚ), 0, 0, 0, 0],
     [(1/137438953472 : ℚ), 0, 0, 0, 0, 0]],
    [[(-772900173067/17592186044416 : ℚ), (5015887605/4398046511104 : ℚ), (-155128161/8796093022208 : ℚ), (378847/4398046511104 : ℚ), (12927/2199023255552 : ℚ), (-325/1099511627776 : ℚ)],
     [(-4952352919/8796093022208 : ℚ), (581070731/17592186044416 : ℚ), (-10230781/8796093022208 : ℚ), (4261/137438953472 : ℚ), (-23/34359738368 : ℚ), (13/1099511627776 : ℚ)],
     [(-185097741/8796093022208 : ℚ), (6190213/4398046511104 : ℚ), (-235579/4398046511104 : ℚ), (1593/1099511627776 : ℚ), (-31/1099511627776 : ℚ), 0],
     [(-2750883/2199023255552 : ℚ), (103831/1099511627776 : ℚ), (-8731/2199023255552 : ℚ), (65/549755813888 : ℚ), (-1/549755813888 : ℚ), 0],
     [(-191913/2199023255552 : ℚ), (15797/2199023255552 : ℚ), (-355/1099511627776 : ℚ), (3/274877906944 : ℚ), 0, 0],
     [(-7457/1099511627776 : ℚ), (661/1099511627776 : ℚ), (-1/34359738368 : ℚ), 0, 0, 0],
     [(-155/274877906944 : ℚ), (15/274877906944 : ℚ), (-1/274877906944 : ℚ), 0, 0, 0],
     [(-7/137438953472 : ℚ), (1/274877906944 : ℚ), 0, 0, 0, 0],
     [(-1/137438953472 : ℚ), 0, 0, 0, 0, 0]]]
/-- SE (H1) residual bound. -/
noncomputable def θ₀SE : ℝ := 7 / 500000000000
/-- SE (H2′) repulsion constant. -/
noncomputable def μSE : ℝ := 4 / 5
/-- SE tube radius. -/
noncomputable def θ'SE : ℝ := 11 / 500000000000
/-- SE outer radius. -/
noncomputable def RSE : ℝ := 1 / 1000
/-- The centre of SE. -/
noncomputable def cSE : TubeCenter 4 := centerPlain rowsSE (1 / 4) (7 / 5) (3 / 2)

/-! ### Piece X00: K = [7/5, 71/50] -/
/-- u0, piece X00 (affine in ρ). -/
noncomputable def u0X00 : ℝ → ℝ := fun ρ => 361466349 / 1000000000 + (-2060773) / 20000000 * ρ
/-- u, piece X00 (affine in ρ). -/
noncomputable def uX00 : ℝ → ℝ := fun ρ => 371466349 / 1000000000 + (-2060773) / 20000000 * ρ
/-- pK, piece X00 (affine in ρ). -/
noncomputable def pKX00 : ℝ → ℝ := fun ρ => 366466349 / 1000000000 + (-2060773) / 20000000 * ρ
/-- plo, piece X00 (affine in ρ). -/
noncomputable def ploX00 : ℝ → ℝ := fun ρ => 381466349 / 1000000000 + (-2060773) / 20000000 * ρ
/-- phi, piece X00 (affine in ρ). -/
noncomputable def phiX00 : ℝ → ℝ := fun ρ => 95370753 / 250000000 + (-2060773) / 20000000 * ρ
noncomputable def XLX00 : ℝ := (-487)
noncomputable def XtlX00 : ℝ := (-437)
noncomputable def XRX00 : ℝ := (-307)
noncomputable def hX00 : ℝ := 150
noncomputable def ℓX00 : ℝ := 3
noncomputable def klX00 : ℝ := 16535440091 / 1000000000
noncomputable def khX00 : ℝ := 16971551309 / 1000000000
noncomputable def flX00 : ℝ := 68294131 / 250000000
noncomputable def fhX00 : ℝ := 4310009 / 15625000
noncomputable def glX00 : ℝ := (-708453639) / 1000000000
noncomputable def ghX00 : ℝ := (-703290207) / 1000000000
noncomputable def HlX00 : ℝ := 746727241 / 200000000
noncomputable def HhX00 : ℝ := 237687257 / 62500000
noncomputable def φlX00 : ℝ := 103804195451 / 1000000000
noncomputable def φhX00 : ℝ := 54211978507 / 500000000
noncomputable def γlX00 : ℝ := 28728688257 / 500000000
noncomputable def γhX00 : ℝ := 7405866617 / 125000000
noncomputable def dlX00 : ℝ := (-225107) / 80000000
noncomputable def dhX00 : ℝ := (-3305317) / 1250000000
noncomputable def σlX00 : ℝ := (-42929719) / 50000000
noncomputable def σhX00 : ℝ := (-85603741) / 100000000
noncomputable def QlX00 : ℝ := 25900177 / 200000000
noncomputable def QhX00 : ℝ := 142659163 / 1000000000

/-! ### Piece X01: K = [71/50, 36/25] -/
/-- u0, piece X01 (affine in ρ). -/
noncomputable def u0X01 : ℝ → ℝ := fun ρ => 359096941 / 1000000000 + (-2027399) / 20000000 * ρ
/-- u, piece X01 (affine in ρ). -/
noncomputable def uX01 : ℝ → ℝ := fun ρ => 369096941 / 1000000000 + (-2027399) / 20000000 * ρ
/-- pK, piece X01 (affine in ρ). -/
noncomputable def pKX01 : ℝ → ℝ := fun ρ => 364096941 / 1000000000 + (-2027399) / 20000000 * ρ
/-- plo, piece X01 (affine in ρ). -/
noncomputable def ploX01 : ℝ → ℝ := fun ρ => 379096941 / 1000000000 + (-2027399) / 20000000 * ρ
/-- phi, piece X01 (affine in ρ). -/
noncomputable def phiX01 : ℝ → ℝ := fun ρ => 11847291 / 31250000 + (-2027399) / 20000000 * ρ
noncomputable def XLX01 : ℝ := (-496)
noncomputable def XtlX01 : ℝ := (-446)
noncomputable def XRX01 : ℝ := (-316)
noncomputable def hX01 : ℝ := 150
noncomputable def ℓX01 : ℝ := 3
noncomputable def klX01 : ℝ := 8394404123 / 500000000
noncomputable def khX01 : ℝ := 3445532501 / 200000000
noncomputable def flX01 : ℝ := 13711229 / 50000000
noncomputable def fhX01 : ℝ := 13844629 / 50000000
noncomputable def glX01 : ℝ := (-71002747) / 100000000
noncomputable def ghX01 : ℝ := (-704906187) / 1000000000
noncomputable def HlX01 : ℝ := 3770229963 / 1000000000
noncomputable def HhX01 : ℝ := 1919776143 / 500000000
noncomputable def φlX01 : ℝ := 53468004067 / 500000000
noncomputable def φhX01 : ℝ := 55701100349 / 500000000
noncomputable def γlX01 : ℝ := 58611867989 / 1000000000
noncomputable def γhX01 : ℝ := 15093552221 / 250000000
noncomputable def dlX01 : ℝ := (-1373771) / 500000000
noncomputable def dhX01 : ℝ := (-25816643) / 10000000000
noncomputable def σlX01 : ℝ := (-429686669) / 500000000
noncomputable def σhX01 : ℝ := (-171368899) / 200000000
noncomputable def QlX01 : ℝ := 127430957 / 1000000000
noncomputable def QhX01 : ℝ := 35139759 / 250000000

/-! ### Piece X02: K = [36/25, 73/50] -/
/-- u0, piece X02 (affine in ρ). -/
noncomputable def u0X02 : ℝ → ℝ := fun ρ => 361749523 / 1000000000 + (-997397) / 10000000 * ρ
/-- u, piece X02 (affine in ρ). -/
noncomputable def uX02 : ℝ → ℝ := fun ρ => 371749523 / 1000000000 + (-997397) / 10000000 * ρ
/-- pK, piece X02 (affine in ρ). -/
noncomputable def pKX02 : ℝ → ℝ := fun ρ => 369249523 / 1000000000 + (-997397) / 10000000 * ρ
/-- plo, piece X02 (affine in ρ). -/
noncomputable def ploX02 : ℝ → ℝ := fun ρ => 376749523 / 1000000000 + (-997397) / 10000000 * ρ
/-- phi, piece X02 (affine in ρ). -/
noncomputable def phiX02 : ℝ → ℝ := fun ρ => 37676561 / 100000000 + (-997397) / 10000000 * ρ
noncomputable def XLX02 : ℝ := (-506)
noncomputable def XtlX02 : ℝ := (-456)
noncomputable def XRX02 : ℝ := (-326)
noncomputable def hX02 : ℝ := 150
noncomputable def ℓX02 : ℝ := 3
noncomputable def klX02 : ℝ := 4261172773 / 250000000
noncomputable def khX02 : ℝ := 17466367997 / 1000000000
noncomputable def flX02 : ℝ := 275377479 / 1000000000
noncomputable def fhX02 : ℝ := 13896457 / 50000000
noncomputable def glX02 : ℝ := (-355764743) / 500000000
noncomputable def ghX02 : ℝ := (-141507801) / 200000000
noncomputable def HlX02 : ℝ := 952390151 / 250000000
noncomputable def HhX02 : ℝ := 242177629 / 62500000
noncomputable def φlX02 : ℝ := 110136338541 / 1000000000
noncomputable def φhX02 : ℝ := 57224968183 / 500000000
noncomputable def γlX02 : ℝ := 29890403851 / 500000000
noncomputable def γhX02 : ℝ := 12303355291 / 200000000
noncomputable def dlX02 : ℝ := (-1658833) / 625000000
noncomputable def dhX02 : ℝ := (-3153037) / 1250000000
noncomputable def σlX02 : ℝ := (-172022119) / 200000000
noncomputable def σhX02 : ℝ := (-214556597) / 250000000
noncomputable def QlX02 : ℝ := 32378583 / 250000000
noncomputable def QhX02 : ℝ := 138269091 / 1000000000

/-! ### Piece X03: K = [73/50, 37/25] -/
/-- u0, piece X03 (affine in ρ). -/
noncomputable def u0X03 : ℝ → ℝ := fun ρ => 179711977 / 500000000 + (-392587) / 4000000 * ρ
/-- u, piece X03 (affine in ρ). -/
noncomputable def uX03 : ℝ → ℝ := fun ρ => 184711977 / 500000000 + (-392587) / 4000000 * ρ
/-- pK, piece X03 (affine in ρ). -/
noncomputable def pKX03 : ℝ → ℝ := fun ρ => 183461977 / 500000000 + (-392587) / 4000000 * ρ
/-- plo, piece X03 (affine in ρ). -/
noncomputable def ploX03 : ℝ → ℝ := fun ρ => 187211977 / 500000000 + (-392587) / 4000000 * ρ
/-- phi, piece X03 (affine in ρ). -/
noncomputable def phiX03 : ℝ → ℝ := fun ρ => 74887953 / 200000000 + (-392587) / 4000000 * ρ
noncomputable def XLX03 : ℝ := (-516)
noncomputable def XtlX03 : ℝ := (-466)
noncomputable def XRX03 : ℝ := (-336)
noncomputable def hX03 : ℝ := 150
noncomputable def ℓX03 : ℝ := 3
noncomputable def klX03 : ℝ := 8650495781 / 500000000
noncomputable def khX03 : ℝ := 17725425503 / 1000000000
noncomputable def flX03 : ℝ := 138204429 / 500000000
noncomputable def fhX03 : ℝ := 139481123 / 500000000
noncomputable def glX03 : ℝ := (-178269457) / 250000000
noncomputable def ghX03 : ℝ := (-709111483) / 1000000000
noncomputable def HlX03 : ℝ := 1923100381 / 500000000
noncomputable def HhX03 : ℝ := 3911503873 / 1000000000
noncomputable def φlX03 : ℝ := 56621658653 / 500000000
noncomputable def φhX03 : ℝ := 117736809833 / 1000000000
noncomputable def γlX03 : ℝ := 30467226293 / 500000000
noncomputable def γhX03 : ℝ := 62705371303 / 1000000000
noncomputable def dlX03 : ℝ := (-12961159) / 5000000000
noncomputable def dhX03 : ℝ := (-12315849) / 5000000000
noncomputable def σlX03 : ℝ := (-86087289) / 100000000
noncomputable def σhX03 : ℝ := (-859006971) / 1000000000
noncomputable def QlX03 : ℝ := 127534521 / 1000000000
noncomputable def QhX03 : ℝ := 136253561 / 1000000000

/-! ### Piece X04: K = [37/25, 3/2] -/
/-- u0, piece X04 (affine in ρ). -/
noncomputable def u0X04 : ℝ → ℝ := fun ρ => 178560049 / 500000000 + (-9659) / 100000 * ρ
/-- u, piece X04 (affine in ρ). -/
noncomputable def uX04 : ℝ → ℝ := fun ρ => 183560049 / 500000000 + (-9659) / 100000 * ρ
/-- pK, piece X04 (affine in ρ). -/
noncomputable def pKX04 : ℝ → ℝ := fun ρ => 182310049 / 500000000 + (-9659) / 100000 * ρ
/-- plo, piece X04 (affine in ρ). -/
noncomputable def ploX04 : ℝ → ℝ := fun ρ => 186060049 / 500000000 + (-9659) / 100000 * ρ
/-- phi, piece X04 (affine in ρ). -/
noncomputable def phiX04 : ℝ → ℝ := fun ρ => 372135641 / 1000000000 + (-9659) / 100000 * ρ
noncomputable def XLX04 : ℝ := (-526)
noncomputable def XtlX04 : ℝ := (-476)
noncomputable def XRX04 : ℝ := (-346)
noncomputable def hX04 : ℝ := 150
noncomputable def ℓX04 : ℝ := 3
noncomputable def klX04 : ℝ := 17558820807 / 1000000000
noncomputable def khX04 : ℝ := 2248266909 / 125000000
noncomputable def flX04 : ℝ := 55486021 / 200000000
noncomputable def fhX04 : ℝ := 34998083 / 125000000
noncomputable def glX04 : ℝ := (-714613853) / 1000000000
noncomputable def ghX04 : ℝ := (-355335201) / 500000000
noncomputable def HlX04 : ℝ := 3882894009 / 1000000000
noncomputable def HhX04 : ℝ := 3948218773 / 1000000000
noncomputable def φlX04 : ℝ := 3636339423 / 31250000
noncomputable def φhX04 : ℝ := 60577588813 / 500000000
noncomputable def γlX04 : ℝ := 7761592111 / 125000000
noncomputable def γhX04 : ℝ := 15979925901 / 250000000
noncomputable def dlX04 : ℝ := (-25320257) / 10000000000
noncomputable def dhX04 : ℝ := (-24055123) / 10000000000
noncomputable def σlX04 : ℝ := (-861626839) / 1000000000
noncomputable def σhX04 : ℝ := (-214944711) / 250000000
noncomputable def QlX04 : ℝ := 62797657 / 500000000
noncomputable def QhX04 : ℝ := 13427939 / 100000000

end

end RevealingRR.N7bT.Data_rhox
