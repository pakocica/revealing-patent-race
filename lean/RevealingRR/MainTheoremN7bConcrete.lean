import RevealingRR.MainTheoremN7b

-- statement copied from `MainTheoremN7b.prop_alleq_SM'`; long lines kept for diffability
set_option linter.style.longLine false

/-!
# Proposition 8 `nprop:alleq` with the N7(b) ranges as concrete sets (`prop_alleq_SM''`)

`prop_alleq_SM'` takes the four N7(b) ranges `Snc`, `Sst`, `Scone`, `Srhox` as free sets and their
coverage of `{ρ > 0 : Δ_I(ρ) ≤ 0}` as the hypothesis `hN7b_cover`. Here the sets are the
exact-rational interval unions on which the certificates hold, and the coverage is proved (`n7b_cover`) from `hN3` alone (`Δ_I > 0` on
`(0, 0.1706]`, so `Δ_I(ρ) ≤ 0` forces `ρ > 0.1706`). The only N7(b) inputs left are the
certificate hypotheses `∀ ρ ∈ S, Cert ρ` and `hN7b_source`.

| set | range |
|---|---|
| `Snc` | `[73/50, 6] ∪ [6, ∞)` |
| `Sst` | `[36293/200000, 145477/100000] ∪ [232769/160000, 73/50]` |
| `Scone` | `[853/5000, 1827/10000]` |
| `Srhox` | `[36369/25000, 145481/100000]` |

In decimals: `[1.46, ∞)`, `[0.181465, 1.45477] ∪ [1.45480625, 1.46]`, `[0.1706, 0.1827]`,
`[1.45476, 1.45481]`.
-/

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

/-- **`hN7b_cover` for the certified ranges** (`nprop:alleq`, N7(b) coverage). Every `ρ > 0` with
`Δ_I(ρ) ≤ 0` lies in one of the four certified ranges: by `hN3`, `ρ > 0.1706`, and cone
`[0.1706, 0.1827]`, strip `[0.181465, 1.45477]`, `ρ_x` window `[1.45476, 1.45481]`, strip
`[1.45480625, 1.46]`, no candidate `[1.46, ∞)` follow each other with overlaps. -/
theorem n7b_cover (hN3 : ∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) :
    ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 →
      ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6 ∨
      ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪ Icc (232769 / 160000) (73 / 50) ∨
      ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000) ∨
      ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000) := by
  intro ρ hρ hI
  have h0 : 853 / 5000 < ρ := by
    rcases le_or_gt ρ (853 / 5000) with h | h
    · exact absurd (hN3 ρ ⟨hρ, by linarith⟩) (not_lt.2 hI)
    · exact h
  simp only [mem_union, mem_Icc, mem_Ici]
  rcases le_or_gt ρ (1827 / 10000) with h1 | h1
  · exact Or.inr (Or.inr (Or.inl ⟨h0.le, h1⟩))
  rcases le_or_gt ρ (145477 / 100000) with h2 | h2
  · exact Or.inr (Or.inl (Or.inl ⟨by linarith, h2⟩))
  rcases le_or_gt ρ (145481 / 100000) with h3 | h3
  · exact Or.inr (Or.inr (Or.inr ⟨by linarith, h3⟩))
  rcases le_or_gt ρ (73 / 50) with h4 | h4
  · exact Or.inr (Or.inl (Or.inr ⟨by linarith, h4⟩))
  rcases le_or_gt ρ 6 with h5 | h5
  · exact Or.inl (Or.inl ⟨h4.le, h5⟩)
  · exact Or.inl (Or.inr h5.le)

/-- **Proposition 8 `nprop:alleq`, N7(b) on the certified ranges.** `prop_alleq_SM'` with
`Snc`, `Sst`, `Scone`, `Srhox` replaced by the exact-rational ranges of the certificates and
`hN7b_cover` proved (`n7b_cover`, from `hN3`). Hypotheses: `hSM` (proved:
`oneDimStableManifoldStatement`) and the numerical facts, each on the range stated here and taken
as a hypothesis in this theorem (later modules replace them by polynomial certificates checked in
Lean); `Unconditional.prop_alleq_inLean` (`MainTheoremInLean.lean`) is Proposition 8 with no hypothesis. -/
theorem prop_alleq_SM'' (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]` and for `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4: on the lower branch, `ρ ∈ [0, 3]`
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: on `[0, 0.1113]`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b), "no junction candidate" on `[1.46, 6]` and
    -- `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` (in two parts,
    -- on `[0.181465, 0.42]` and on `[0.42, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I`, the source property (on
    -- `[0.17, 10]` and for `ρ ≥ 10`)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- N5 above `p*_S` (input of Lemma F.3 `nlem:mixing` (i), `hD4ii`)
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
  prop_alleq_SM' hSM hN1 hN1_tail hN2 hN3 hN3_tail hN4 hN5 hN5_low hN7_J2 hN7a _ _ hN7b_nocand
    hN7b_strip _ hN7b_cone _ hN7b_rhox (n7b_cover hN3.1) hN7b_source hN5_hi

/-- **Proposition 8 `nprop:alleq`, N7(b) on the certified ranges, N4 only where used**:
`prop_alleq_SM''` with `hN4` weakened to N4 on `[0, p̄]` below the zeros `p̄ ∈ (0, p*_{BA})` of `D`
for `ρ ∈ (0.1113, 0.1707)` (`prop_alleq_SM'_N4z`). -/
theorem prop_alleq_SM''_N4z (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]` and for `ρ ≥ 6`
    (hN1 : (∀ ρ ∈ Ioc (0 : ℝ) (1113 / 10000), ΔN ρ < 0) ∧
      (∀ ρ ∈ Icc (1114 / 10000 : ℝ) 10, 0 < ΔN ρ) ∧
      ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1114 / 10000), ∃ d, 0 < d ∧ HasDerivAt ΔN d ρ)
    (hN1_tail : ∀ ρ : ℝ, 6 ≤ ρ → 0 < ΔN ρ)
    -- N2: on `ρ ∈ [0, 0.1707]`
    (hN2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000),
      (∀ p ∈ Icc (pStarA ρ) (pStarS ρ), D ρ p < 0) ∧
      ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 → slopeS ρ p - slopeA ρ p < 0)
    -- N3: as N1
    (hN3 : (∀ ρ ∈ Ioc (0 : ℝ) (1706 / 10000), 0 < ΔI ρ) ∧
      (∀ ρ ∈ Icc (1707 / 10000 : ℝ) 10, ΔI ρ < 0) ∧
      ∀ ρ ∈ Icc (1706 / 10000 : ℝ) (1707 / 10000), ∃ d, d < 0 ∧ HasDerivAt ΔI d ρ)
    (hN3_tail : ∀ ρ : ℝ, 6 ≤ ρ → ΔI ρ < 0)
    -- N4 on `[0, p̄]` below every zero `p̄ ∈ (0, p*_{BA})` of `D`, `ρ ∈ (0.1113, 0.1707)`
    -- (`prop_alleq_N4z`): `N4z_of_N4` or `N7a.N4z_of_N4u`
    (hN4 : ∀ ρ ∈ Ioo (1113 / 10000 : ℝ) (1707 / 10000), ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∀ p ∈ Icc 0 pb, E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: on `[0, 0.1113]`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2), `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b), "no junction candidate" on `[1.46, 6]` and
    -- `[6, ∞)` ...
    (hN7b_nocand : ∀ ρ ∈ Icc (73 / 50 : ℝ) 6 ∪ Ici 6, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `[0.181465, 1.45477] ∪ [1.45480625, 1.46]` (in two parts,
    -- on `[0.181465, 0.42]` and on `[0.42, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Icc (36293 / 200000 : ℝ) (145477 / 100000) ∪
      Icc (232769 / 160000) (73 / 50), N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `[0.1706, 0.1827]` ...
    (hN7b_cone : ∀ ρ ∈ Icc (853 / 5000 : ℝ) (1827 / 10000), N7b.ConeCert ρ)
    -- ... the window around `ρ_x` on `[1.45476, 1.45481]` ...
    (hN7b_rhox : ∀ ρ ∈ Icc (36369 / 25000 : ℝ) (145481 / 100000), N7b.RhoXCert ρ)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I`, the source property (on
    -- `[0.17, 10]` and for `ρ ≥ 10`)
    (hN7b_source : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ∀ P ∈ Ioc (0 : ℝ) (19 / 20), PhiA ρ P = 0 →
      0 < NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P →
      ∀ a1 b1 c1, N7b.TrueSlopes ρ P a1 b1 c1 → N7b.SourceCertG ρ P a1 b1 c1)
    -- N5 above `p*_S` (input of Lemma F.3 `nlem:mixing` (i), `hD4ii`)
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
  prop_alleq_SM'_N4z hSM hN1 hN1_tail hN2 hN3 hN3_tail hN4 hN5 hN5_low hN7_J2 hN7a _ _ hN7b_nocand
    hN7b_strip _ hN7b_cone _ hN7b_rhox (n7b_cover hN3.1) hN7b_source hN5_hi

end RevealingRR.MainTheorem
