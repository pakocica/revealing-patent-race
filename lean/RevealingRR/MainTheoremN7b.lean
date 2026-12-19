import RevealingRR.MainTheoremSM
import RevealingRR.N7bCone
import RevealingRR.N7bCross
import RevealingRR.N7bStrip3
import RevealingRR.N7bRhoX
import RevealingRR.N7bX0

-- statement copied from `MainTheoremSM.prop_alleq_SM`; long lines kept for diffability
set_option linter.style.longLine false

/-!
# Proposition 8 `nprop:alleq` with N7(b) split into certificates (`prop_alleq_SM'`)

`prop_alleq_SM` takes N7(b) as `hN7b` ("for `ρ ≥ ρ_I` every randomizing path has
`G(0) ≥ E⁰(0)`"), the numerical fact together with the analytic step from it to non-existence.
`prop_alleq_SM'` replaces it by the two numerical hypotheses in the form the certificates check
(`hN7b_nocand`, `hN7b_strip`), their coverage of `[ρ_I, ∞)` (`hN7b_cover`), and the pointwise
source condition `hN7b_source` for Lemma F.3 `nlem:mixing` (i) above `ρ_I`. The analytic steps are
`N7bJunction.lean` (Proposition 12 `prop:charmix` (i) for every `ρ`, no candidate ⇒ no randomizing
path, Lemma F.3 `nlem:mixing` (i) up to convergence to a critical point), `N7bStrip.lean` (barrier
strip ⇒ no randomizing path) and `N7bSource.lean` (no equilibrium path converges to a source), `N7bCone.lean` (cone near `ρ_I` ⇒ no
randomizing path), `N7bX0.lean` (`D(p*_S) = 0`, from the ρ_x certificate).
-/

namespace RevealingRR.MainTheorem

open Set Filter Topology RevealingRR.Revelation

/-- **Proposition 8 `nprop:alleq` with N7(b) split into numerical hypotheses in the form
of the certificates.** `prop_alleq_SM` with `hN7b` replaced by
* `hN7b_nocand`: `D ≠ 0` on `[0, p*_S]` for `ρ ∈ Snc` (no junction candidate;
  `D > 0` for `ρ ≥ 6`);
* `hN7b_strip`: the barrier-strip certificate `N7b.StripCert3 ρ` for `ρ ∈ Sst`
  (junctions on either side of `p*_BA`; the earlier `N7b.StripCert` implies it, `StripCert.toV3`);
* `hN7b_cone`: the cone certificate `N7b.ConeCert ρ` for `ρ ∈ Scone` (just above
  `ρ_I`, where the strip fails);
* `hN7b_rhox`: the ρ_x certificate `N7b.RhoXCert ρ` for `ρ ∈ Srhox` (the zero of `D`
  near `p*_S`, case `D(p*_S) ≠ 0`);
* `hN7b_cover`: `Snc ∪ Sst ∪ Scone ∪ Srhox ⊇ {ρ > 0 : Δ_I(ρ) ≤ 0} = [ρ_I, ∞)`;
* `hN7b_source`: for Lemma F.3 `nlem:mixing` (i) above `ρ_I`, which neither certificate addresses
  (both take that mixing stops as given): every zero `P ∈ (0, 19/20]` of `Φ` with
  `G_crit(P) > 0` is a source of the planar mixing system with the true branch slopes
  (`N7b.TrueSlopes`, `N7b.SourceCertG`; `N7b.no_steady`, and `N7b.no_steady_cross` at `p*_BA`).
`hN7b` is derived: a randomizing path with `G(0) < E⁰(0)` is an `IsEqPath`. If `D(p*_S) = 0`
(numerically only at `ρ_x`), `ρ` lies in the ρ_x window (the other certificates have
`D(p*_S) ≠ 0`) and `N7b.RhoXData.no_rand_x0` excludes the path. Otherwise it stops revealing
(`N7b.stops_of_noSteady`, with `N7b.no_steady` for the limits with `g > 0`), so it has a junction at
a zero of `D` (`N7b.junction`), which `N7b.no_rand_of_noZero`, `N7b.no_rand_of_strip3`,
`N7b.no_rand_of_cone` resp. `N7b.RhoXData.no_rand` exclude.

`hN4` is N4 only where it is used (`prop_alleq_N4z`);
`prop_alleq_SM'` is this theorem with N4 on its full range. -/
theorem prop_alleq_SM'_N4z (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, and for `ρ ≥ 6` (`hN1_tail`)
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
    -- N7 junction (J2): on `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b), split (`N7bJunction`, `N7bStrip`): "no junction candidate" on `Snc`
    -- (`ρ ≥ 6`) ...
    (Snc Sst : Set ℝ)
    (hN7b_nocand : ∀ ρ ∈ Snc, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `Sst` (every
    -- field of `StripData3` incl. `GM_curve`, `GM_strip`: `[0.181465, 1.45477] ∪ [1.45480625, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Sst, N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `Scone`
    -- (`[0.1706, 0.1827]`) ...
    (Scone : Set ℝ) (hN7b_cone : ∀ ρ ∈ Scone, N7b.ConeCert ρ)
    -- ... the window around `ρ_x` (zero of `D` at `p*_S`) on `Srhox`
    -- (`[1.45476, 1.45481]`) ...
    (Srhox : Set ℝ) (hN7b_rhox : ∀ ρ ∈ Srhox, N7b.RhoXCert ρ)
    -- ... which together cover `[ρ_I, ∞)` (for the concrete sets
    -- proved from `hN3` in `MainTheoremN7bConcrete.lean`, `prop_alleq_SM''`) ...
    (hN7b_cover : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ρ ∈ Snc ∨ ρ ∈ Sst ∨ ρ ∈ Scone ∨ ρ ∈ Srhox)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I` (no permanent mixing): every critical
    -- point of the planar mixing system with positive hazard (`Φ(P) = 0`, `G_crit(P) > 0`,
    -- `P ∈ (0, 19/20]`) is a source, with the true branch slopes (`N7b.TrueSlopes`: `F/F^p`, or the
    -- stable eigenvector at `p*_BA`): `Z > 0`, `trJ > 0`, `detJ > 0`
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
            ∀ t, 0 ≤ t → p t = p' t ∧ G (p t) = G' (p' t) ∧ v0 t = v0' t ∧ v1 t = v1' t) := by
  refine prop_alleq_SM_N4z hSM hN1 hN1_tail hN2 hN3 hN3_tail hN4 hN5 hN5_low hN7_J2 hN7a ?_ hN5_hi
  intro ρ hρ hI p E0 E1 G v0 v1 hM hv0c hcons hpw hrand
  by_contra hlt
  push Not at hlt
  have hP : IsEqPath ρ p E0 E1 G v0 v1 :=
    ⟨hM, hv0c, hcons, by rwa [hM.belief.init] at hlt, hpw⟩
  -- Lemma F.3 `nlem:mixing` (i) for limits with positive hazard: they are sources (`hN7b_source`)
  have hsteady : ∀ P g : ℝ, 0 < g → 0 < P → P ≤ 19 / 20 → PhiA ρ P = 0 →
      NumericalReductions.Gcrit ρ (E1A ρ P) (E1B ρ P) P = g →
      Tendsto p atTop (𝓝 P) → Tendsto (fun t => G (p t)) atTop (𝓝 g) →
      Tendsto (fun t => E0 (p t) - p t * E1 (p t) - G (p t)) atTop (𝓝 0) → False :=
    fun P g hg hP0 hPX hΦ hGc hpP hG hs => by
      by_cases hPA : P = pStarA ρ
      · subst hPA
        exact N7b.no_steady_cross hSM hρ hP hg hpP hG hs hΦ hGc
          (hN7b_source ρ hρ hI _ ⟨hP0, hPX⟩ hΦ (hGc ▸ hg))
      · exact N7b.no_steady hSM hρ hP hg hP0 (by linarith) hPA hΦ
          (N7b.sourceCert_of_G (hN7b_source ρ hρ hI P ⟨hP0, hPX⟩ hΦ (hGc ▸ hg) _ _ _
            (Or.inl ⟨hPA, rfl, rfl, rfl⟩))) hpP hG hs
  by_cases hδ0 : D ρ (pStarS ρ) = 0
  · -- `D(p*_S) = 0`: only in the ρ_x window, whose certificate gives the facts at `p*_S`
    rcases hN7b_cover ρ hρ hI with h | h | h | h
    · exact hN7b_nocand ρ h _ ⟨(pStarS_pos hρ).le, le_rfl⟩ hδ0
    · exact (hN7b_strip ρ h).1 hδ0
    · exact ((hN7b_cone ρ h).1 _ ⟨(pStarA_lt_pStarS hρ).le, le_rfl⟩).ne hδ0
    · obtain ⟨u0, u, pK, XL, Xtl, XR, h', ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl,
        dh, σl, σh, Ql, Qh, hd⟩ := hN7b_rhox ρ h
      exact hd.no_rand_x0 hSM hρ hδ0 hP hsteady hrand
  have hDS : D ρ (pStarS ρ) ≠ 0 := hδ0
  have hstop := N7b.stops_of_noSteady hSM hρ hDS hP hsteady
  rcases hN7b_cover ρ hρ hI with h | h | h | h
  · exact N7b.no_rand_of_noZero hSM hρ (hN7b_nocand ρ h) hP hrand hstop
  · exact N7b.no_rand_of_strip3 hSM hρ (hN7b_strip ρ h) hP hrand hstop
  · exact N7b.no_rand_of_cone hSM hρ hI (hN7b_cone ρ h) hP hrand hstop
  · obtain ⟨u0, u, pK, XL, Xtl, XR, h', ℓ, kl, kh, fl, fh, gl, gh, Hl, Hh, φl, φh, γl, γh, dl, dh,
      σl, σh, Ql, Qh, hd⟩ := hN7b_rhox ρ h
    exact hd.no_rand hSM hρ hDS hP hrand hstop

/-- **Proposition 8 `nprop:alleq` with N7(b) split into numerical hypotheses in the form
of the certificates**, with N4 on its full range (`hN4`: the lower branch for `ρ ∈ (0, 3]`):
`prop_alleq_SM'_N4z` (whose docstring describes the hypotheses and the derivation of `hN7b`) with
`hN4` restricted by `N4z_of_N4`. -/
theorem prop_alleq_SM' (hSM : OneDimStableManifoldStatement)
    -- N1: on `ρ ∈ (0, 10]`, and for `ρ ≥ 6` (`hN1_tail`)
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
    -- N4: lower branch, `ρ ∈ [0, 3]`
    (hN4 : ∀ ρ ∈ Ioc (0 : ℝ) 3, ∀ p ∈ Ico 0 (pStarA ρ),
      E1B ρ p - E1A ρ p < (1 - p) * slopeA ρ p)
    -- N5: on `ρ ∈ [0.1113, 0.1707]`, `ρ < ρ_I`
    (hN5 : ∀ ρ ∈ Icc (1113 / 10000 : ℝ) (1707 / 10000), 0 < ΔI ρ →
      ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N5 below `0.1113`: on `[0, 0.1113]`
    (hN5_low : ∀ ρ ∈ Ioo (0 : ℝ) (1113 / 10000), ∀ p ∈ Ioo 0 (pStarS ρ), 0 < PhiA ρ p)
    -- N7 junction (J2): on `ρ ∈ [0, 0.1707]`
    (hN7_J2 : ∀ ρ ∈ Ioc (0 : ℝ) (1707 / 10000), ∀ p ∈ Ico 0 (pStarA ρ), D ρ p = 0 →
      E1B ρ p - E1S ρ p < (1 - p) * slopeS ρ p)
    -- N7(a): a hypothesis here; proved in `MainTheoremN7a.lean` (`N7a.n7a_of_certs`)
    (hN7a : ∀ ρ, 0 < ρ → 0 < ΔN ρ → 0 < ΔI ρ → ∀ pb ∈ Ioo 0 (pStarA ρ), D ρ pb = 0 →
      ∃ V0M : ℝ → ℝ, V0M pb = V0S ρ pb ∧
        (∀ p ∈ Icc 0 pb, HasDerivWithinAt V0M (mixRHS ρ p (V0M p)) (Icc 0 pb) p) ∧
        (∀ p ∈ Ico 0 pb, 0 < GM ρ p (V0M p) ∧ 0 < slackM ρ p (V0M p) ∧ 0 < V0M p ∧
          V0M p < V1A ρ p) ∧
        GM ρ 0 (V0M 0) < e0M ρ 0 (V0M 0))
    -- N7(b), split (`N7bJunction`, `N7bStrip`): "no junction candidate" on `Snc`
    -- (`ρ ≥ 6`) ...
    (Snc Sst : Set ℝ)
    (hN7b_nocand : ∀ ρ ∈ Snc, ∀ p ∈ Icc 0 (pStarS ρ), D ρ p ≠ 0)
    -- ... the barrier strip on `Sst` (every
    -- field of `StripData3` incl. `GM_curve`, `GM_strip`: `[0.181465, 1.45477] ∪ [1.45480625, 1.46]`) ...
    (hN7b_strip : ∀ ρ ∈ Sst, N7b.StripCert3 ρ)
    -- ... the cone near `ρ_I` on `Scone`
    -- (`[0.1706, 0.1827]`) ...
    (Scone : Set ℝ) (hN7b_cone : ∀ ρ ∈ Scone, N7b.ConeCert ρ)
    -- ... the window around `ρ_x` (zero of `D` at `p*_S`) on `Srhox`
    -- (`[1.45476, 1.45481]`) ...
    (Srhox : Set ℝ) (hN7b_rhox : ∀ ρ ∈ Srhox, N7b.RhoXCert ρ)
    -- ... which together cover `[ρ_I, ∞)` (for the concrete sets
    -- proved from `hN3` in `MainTheoremN7bConcrete.lean`, `prop_alleq_SM''`) ...
    (hN7b_cover : ∀ ρ, 0 < ρ → ΔI ρ ≤ 0 → ρ ∈ Snc ∨ ρ ∈ Sst ∨ ρ ∈ Scone ∨ ρ ∈ Srhox)
    -- ... and, for Lemma F.3 `nlem:mixing` (i) above `ρ_I` (no permanent mixing): every critical
    -- point of the planar mixing system with positive hazard (`Φ(P) = 0`, `G_crit(P) > 0`,
    -- `P ∈ (0, 19/20]`) is a source, with the true branch slopes (`N7b.TrueSlopes`: `F/F^p`, or the
    -- stable eigenvector at `p*_BA`): `Z > 0`, `trJ > 0`, `detJ > 0`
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
  prop_alleq_SM'_N4z hSM hN1 hN1_tail hN2 hN3 hN3_tail (N4z_of_N4 hN4) hN5 hN5_low hN7_J2 hN7a Snc
    Sst hN7b_nocand hN7b_strip Scone hN7b_cone Srhox hN7b_rhox hN7b_cover hN7b_source hN5_hi

end RevealingRR.MainTheorem
