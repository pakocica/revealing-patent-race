import RevealingRR.TubeThresholds
import RevealingRR.Unconditional

-- statement copied from `MainTheoremN7a.prop_alleq_SM'''`; long lines kept for diffability
set_option linter.style.longLine false

/-!
# Proposition 8 `nprop:alleq` with the thresholds from polynomial tubes (`Unconditional.prop_alleq_tube`)

`Unconditional.prop_alleq'''` (Proposition 8 `nprop:alleq`, no `hSM`, N7(a) derived) takes the threshold
facts N1 and N3 (`nlem:singleCrossing`, `prop:NR`, `prop:IR`) as the numerical
hypotheses `hN1`, `hN1_tail`, `hN3`, `hN3_tail`.
Here every **sign** conjunct of these four hypotheses is a Lean theorem
(`TubeThresholds.lean`) from two certificates whose fields are polynomial inequalities with
rational coefficients on boxes:

* `Tube.Data_exclusive.Certificate` (design (a), Theorem S; `TubeMain.lean`), and
* `Tube.Data_thresholds.Certificate` (design (d)).

What remains of N1 and N3 as hypotheses are the two `C¹` root conjuncts `hN1.2.2` and `hN3.2.2`
(`Δ_N′ > 0` on `[0.1113, 0.1114]`, `Δ_I′ < 0` on `[0.1706, 0.1707]`), unchanged:
a zeroth-order tube cannot give them. They are replaced by root-box certificates checked in Lean in
`MainTheoremRootBox.lean` and `MainTheoremPoly.lean`.
Theorem T (the `ρ ≥ 6` tails) is no longer used: the design-(a) A tube reaches `ρ = ∞` in the
chart `s = 1/(1 + ρ)`.
-/

namespace RevealingRR.Unconditional

open Set Filter Topology RevealingRR.MainTheorem RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq`, thresholds from polynomial tubes.**
`Unconditional.prop_alleq'''` (`MainTheorem.prop_alleq_SM'''` without `hSM`) with the hypotheses
`hN1`, `hN1_tail`, `hN3`, `hN3_tail` (N1, N3; `nlem:singleCrossing`, `prop:NR`, `prop:IR`)
replaced by the certificates `hex` (design (a), Theorem S) and `hth` (design (d)) and the two `C¹`
root conjuncts `hN1_root` (= `hN1.2.2`), `hN3_root` (= `hN3.2.2`). The sign conjuncts are
`Tube.Data_thresholds.Certificate.hN1_signs`, `Tube.Data_exclusive.Certificate.hN1_tail`,
`Tube.Data_thresholds.Certificate.hN3_signs` and `hN3_tail` (`TubeThresholds.lean`). Every other hypothesis and the
conclusion are those of `prop_alleq'''`, verbatim. -/
theorem prop_alleq_tube
    -- Theorem S, design (a)
    (hex : Tube.Data_exclusive.Certificate)
    -- design (d), the thresholds
    (hth : Tube.Data_thresholds.Certificate)
    -- N1, the `C¹` root box (`hN1.2.2` of `prop_alleq_SM'''`)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    -- N2 (`ρ ∈ [0, 0.1707]`)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3, the `C¹` root box (`hN3.2.2` of `prop_alleq_SM'''`): as `hN1_root`
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    -- N4 (lower branch, `ρ ∈ [0, 3]`)
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5 (`ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N2P (every zero of `D` lies below `1/8`)
    (hN2P : N7a.N2PCert)
    -- H_g (`etaP > 0` on `[0, 1/8]`)
    (hEta : N7a.EtaCert)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]`
    -- (in two pieces, `[0.181465, 0.42]` and `[0.42, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 (i) `nlem:mixing` above `ρ_I`, the source property
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- N5 above `p*_S` (input of Lemma F.3 (i) `nlem:mixing`, `hD4ii`)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) :=
  prop_alleq''' ⟨(hth.hN1_signs hex).1, (hth.hN1_signs hex).2, hN1_root⟩ hex.hN1_tail hN2
    ⟨(hth.hN3_signs hex).1, (hth.hN3_signs hex).2, hN3_root⟩ (hth.hN3_tail hex) hN4 hN5 hN5_low
    hN7_J2 hN2P hEta hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox hN7b_source hN5_hi

/-- **Proposition 8 `nprop:alleq`, thresholds from polynomial tubes, N4 only where used.**
`prop_alleq_tube` with `hN4` (N4 on `(0, 3]` × lower branch) weakened to N4 at `p ≤ 1/8` for
`ρ ∈ [0.1113, 0.1707]` (the type `F234.HN4u`), i.e. `MainTheorem.prop_alleq_SM'''_N4u` with `hSM`
instantiated by `oneDimStableManifoldStatement` and `hN1`, `hN1_tail`, `hN3`, `hN3_tail` replaced
as in `prop_alleq_tube` (`Tube.Data_thresholds.Certificate.hN1_signs`, `hN3_signs`, `hN3_tail`,
`Tube.Data_exclusive.Certificate.hN1_tail`). N2P (`hN2P`) puts every zero of `D` below `1/8`
(`N7a.N4z_of_N4u`), so N4 is used only there. Every other
hypothesis and the conclusion are those of `prop_alleq_tube`, verbatim. -/
theorem prop_alleq_tube_N4u
    -- Theorem S, design (a)
    (hex : Tube.Data_exclusive.Certificate)
    -- design (d), the thresholds
    (hth : Tube.Data_thresholds.Certificate)
    -- N1, the `C¹` root box (`hN1.2.2` of `prop_alleq_SM'''`)
    (hN1_root : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    -- N2 (`ρ ∈ [0, 0.1707]`)
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3, the `C¹` root box (`hN3.2.2` of `prop_alleq_SM'''`): as `hN1_root`
    (hN3_root : ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    -- N4 where it is used, `ρ ∈ [0.1113, 0.1707]`, `p ≤ 1/8` (`F234.HN4u`; with `hN2P`, N4 below
    -- the zeros of `D`, `N7a.N4z_of_N4u`): from F3 of the F2–F4 certificate (`F234.HN4w`), or
    -- from N4 on the lower branch by restriction
    (hN4 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), p ≤ 1 / 8 →
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5 (`ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`)
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N2P (every zero of `D` lies below `1/8`)
    (hN2P : N7a.N2PCert)
    -- H_g (`etaP > 0` on `[0, 1/8]`)
    (hEta : N7a.EtaCert)
    -- N7(b), "no junction candidate" on `[1.46, 6]` and `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]`
    -- (in two pieces, `[0.181465, 0.42]` and `[0.42, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 (i) `nlem:mixing` above `ρ_I`, the source property
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- N5 above `p*_S` (input of Lemma F.3 (i) `nlem:mixing`, `hD4ii`)
    (hN5_hi : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Icc (pStarS ρ) (19 / 20), 0 < PhiA ρ p) :
    ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
      (∀ ρ, 0 < ρ → (ΔN ρ < 0 ↔ ρ < ρN) ∧ (ΔN ρ = 0 ↔ ρ = ρN) ∧ (0 < ΔN ρ ↔ ρN < ρ)) ∧
      (∀ ρ, 0 < ρ → (0 < ΔI ρ ↔ ρ < ρI) ∧ (ΔI ρ = 0 ↔ ρ = ρI) ∧ (ΔI ρ < 0 ↔ ρI < ρ)) ∧
      ∀ ρ, 0 < ρ →
        -- no revelation (`prop:NR`): exists iff `ρ ≤ ρ_N`
        (IsNoRevEq (pS ρ) (V1S ρ) (V1A ρ) ↔ ρ ≤ ρN) ∧
        -- instant revelation (`prop:IR`): exists iff `ρ ≥ ρ_I`, and is unique
        ((∃ e0 v0, IsIREq ρ e0 v0) ↔ ρI ≤ ρ) ∧
        (∀ e0 v0 e0' v0', IsIREq ρ e0 v0 → IsIREq ρ e0' v0' → e0 = e0' ∧ v0 = v0') ∧
        -- every other equilibrium, along its path
        (∀ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1 →
          (ρ ≤ ρN → ∀ t, 0 ≤ t → G (p t) = 0 ∧ p t = pS ρ t ∧
            v1 t = 1 - (solS ρ 0).1 t ∧ v0 t = 1 - (solS ρ 0).1 t - (solS ρ 0).2.1 t) ∧
          (ρN < ρ → ρ < ρI → Randomizes p G ∧ 0 < revEnd (fun t => G (p t)) ∧
            p (revEnd fun t => G (p t)) ∈ Ioo 0 (pStarA ρ) ∧
            D ρ (p (revEnd fun t => G (p t))) = 0 ∧
            (∀ t, revEnd (fun t => G (p t)) ≤ t → G (p t) = 0) ∧
            ∀ t ∈ Ico 0 (revEnd fun t => G (p t)),
              (∀ s ∈ Ico t (revEnd fun t => G (p t)), 0 < G (p s)) → G (p t) = GM ρ (p t) (v0 t)) ∧
          (ρI ≤ ρ → False)) ∧
        -- mixed revelation for `ρ_N < ρ < ρ_I`: the crossing `p̄_M` is unique; an equilibrium
        -- exists and is unique
        (ρN < ρ → ρ < ρI →
          (∃! pb, pb ∈ Ioo 0 (pStarS ρ) ∧ D ρ pb = 0) ∧
          (∃ p E0 E1 G v0 v1 : ℝ → ℝ, IsEqPath ρ p E0 E1 G v0 v1) ∧
          ∀ p E0 E1 G v0 v1 p' E0' E1' G' v0' v1' : ℝ → ℝ,
            IsEqPath ρ p E0 E1 G v0 v1 → IsEqPath ρ p' E0' E1' G' v0' v1' →
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) :=
  prop_alleq_SM'''_N4u oneDimStableManifoldStatement
    ⟨(hth.hN1_signs hex).1, (hth.hN1_signs hex).2, hN1_root⟩ hex.hN1_tail hN2
    ⟨(hth.hN3_signs hex).1, (hth.hN3_signs hex).2, hN3_root⟩ (hth.hN3_tail hex) hN4 hN5 hN5_low
    hN7_J2 hN2P hEta hN7b_nocand hN7b_strip hN7b_cone hN7b_rhox hN7b_source hN5_hi

end RevealingRR.Unconditional
