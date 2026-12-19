import RevealingRR.MainTheorem

/-!
# Theorem S in Lean ("level 1"): the shared interface

Lemma T′ (the repelling tube) and the signs at `p = 0`, with Lemma C **replaced** by an exact
statement about the critical point (field `crit` of `TubeIneqs`, or its closed form in the long-run
belief `q`): no Krawczyk test, no end-of-tube check (E), no continuity of the
critical point in `ρ`.

Goal: derive the signs of `Δ_N = ΔN ρ` (N1, `nlem:singleCrossing`, Proposition 10 `prop:NR`) and
`Δ_I = ΔI ρ` (N3, Proposition 11 `prop:IR`, `eq:revinstant`, `eq:e0bullet`) on a `ρ`-box from
hypotheses that are only finitely many explicit inequalities about explicit polynomials (rational
coefficients, rational boxes), checkable by any CAS and checked by the Lean kernel
(`CertCheckExclusive.lean`, `CertCheckThresholds.lean`). In `MainTheorem.prop_alleq` (Proposition 8
`nprop:alleq`), `hN1`, `hN3` are hypotheses about ODE solutions.

The argument (one system, one box `J`, one `ρ ∈ J`): `Z(p, ρ)` is an explicit polynomial tube
centre,
`h(e; p) = F_e(e, p) − Z_p(p) F_p(e, p)` (`TubeSystem.h`). Along the equilibrium path from `p̂ = 0`
(Problem 1 `prob:ODEsyme` / Problem S1 `prob:ODE1pe`, Propositions 2 `prop:uniqeq` and 4
`prop:uniqeq1p`; convergence Lemma D.3 `lem:SalltoSS`, Lemma SE.2 `lem:convSS1p`) the distance
`d = e − Z(p)` satisfies `ḋ = h(e; p)`. On the tube boundary `|d| = θ′` the radial speed is
`d · h(Z + d) = d · r + dᵀ J(Z + d/2) d ≥ −θ′θ₀ + μθ′² > 0`
(exact midpoint identity, `MidpointProp`: `J` is affine in `e`), and the limit (the critical point)
is strictly inside (`crit` + `CritInTubeStatement`). A last-exit argument (downward induction in
`t`) keeps the whole path in the tube, in particular its starting efforts `E¹_S(0), E⁰_S(0)`
resp. `E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0)`, which are exactly the Lean objects in `ΔN`, `ΔI`.

Everything here is a definition or a `Prop`; there is no `sorry`. The pieces are proved in
`TubeLemma`, `TubeBoundary`, `TubeAtZero`, `TubeMain` (all imported by `RevealingRR.lean`).
`SignStatement` is false as stated (it needs `0 ≤ θ`); `TubeMain.signStatement_of_nonneg` proves
the corrected form.
-/

namespace RevealingRR.Tube

open Set Filter Topology RevealingRR.MainTheorem

noncomputable section

/-! ## 0. Finite-dimensional helpers (no norms: explicit sums, so that every statement is a
polynomial statement) -/

/-- Squared Euclidean distance on `ℝᵐ = Fin m → ℝ`. -/
def sqDist {m : ℕ} (x y : Fin m → ℝ) : ℝ := ∑ i, (x i - y i) ^ 2

/-- The quadratic form `dᵀ M d`. -/
def quadForm {m : ℕ} (M : Fin m → Fin m → ℝ) (d : Fin m → ℝ) : ℝ := ∑ i, ∑ j, d i * M i j * d j

/-- `M ⪰ μ I` as a quadratic form (the conclusion of every positivity test). -/
def QuadLB {m : ℕ} (M : Fin m → Fin m → ℝ) (μ : ℝ) : Prop :=
  ∀ d : Fin m → ℝ, μ * ∑ i, d i ^ 2 ≤ quadForm M d

/-- Gershgorin's row test for a symmetric matrix: `M_ii − Σ_{j ≠ i} |M_ij| ≥ μ` for every row.
(Equivalent to `2^{m−1}` polynomial inequalities per row, one per sign pattern.) -/
def GershTest {m : ℕ} (M : Fin m → Fin m → ℝ) (μ : ℝ) : Prop :=
  ∀ i, μ + ∑ j ∈ Finset.univ.erase i, |M i j| ≤ M i i

/-- Sylvester's criterion for `M − μ I`, `2 × 2` symmetric (upper triangle used). -/
def Sylv2 (M : Fin 2 → Fin 2 → ℝ) (μ : ℝ) : Prop :=
  0 < M 0 0 - μ ∧ 0 < (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2

/-- Determinant of the symmetric matrix `[[a, b, c], [b, d, e], [c, e, f]]`. -/
def det3 (a b c d e f : ℝ) : ℝ :=
  a * (d * f - e ^ 2) - b * (b * f - e * c) + c * (b * e - d * c)

/-- Sylvester's criterion for `M − μ I`, `3 × 3` symmetric (upper triangle used). -/
def Sylv3 (M : Fin 3 → Fin 3 → ℝ) (μ : ℝ) : Prop :=
  0 < M 0 0 - μ ∧ 0 < (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2 ∧
    0 < det3 (M 0 0 - μ) (M 0 1) (M 0 2) (M 1 1 - μ) (M 1 2) (M 2 2 - μ)

/-! ## 1. The two systems in tube form -/

/-- A system `ė = F_e(e, p)`, `ṗ = F_p(e, p)` (parameter `ρ`) with the data Lemma T′ needs:
`J ρ e p zp` is the symmetric part of `D_e h` for `h = F_e − zp · F_p` (affine in `e`), `pdTest`
the accepted positivity test for it, `crit` the Lean predicate of the critical point (with the
bounds of Lemma D.1 `lem:uniqueSSpp` / Lemma E.1 `lem:uniqueSS1p`). -/
structure TubeSystem (m : ℕ) where
  Fe : ℝ → (Fin m → ℝ) → ℝ → Fin m → ℝ
  Fp : ℝ → (Fin m → ℝ) → ℝ → ℝ
  J : ℝ → (Fin m → ℝ) → ℝ → (Fin m → ℝ) → Fin m → Fin m → ℝ
  pdTest : (Fin m → Fin m → ℝ) → ℝ → Prop
  crit : ℝ → (Fin m → ℝ) → ℝ → Prop

/-- `h(e; p) = F_e(e, p) − Z_p · F_p(e, p)`, with `zp` standing for `Z_p(p, ρ)`;
along a solution `d/dt (e − Z(p)) = h(e; p)`. -/
def TubeSystem.h {m : ℕ} (S : TubeSystem m) (ρ : ℝ) (e : Fin m → ℝ) (p : ℝ) (zp : Fin m → ℝ) :
    Fin m → ℝ :=
  fun i => S.Fe ρ e p i - zp i * S.Fp ρ e p

/-- **The symmetric system** (Problem 1 `prob:ODEsyme`, equations (32)–(34)), `e = (e¹, e⁰)`: the
paper's `Symmetric.F1`, `F0`, `Fp`; critical point as in `critS_spec` (Lemma D.1 `lem:uniqueSSpp`).
`J` = symmetric part of `D_e h`:
`[[e¹ + ρ − p + 2pe¹ + p(1−p)z₀, ½(−(1−p)z₀ − e¹ + pe⁰ + p(1−p)z₁)],
  [·, e⁰ + ρ + pe¹ − (1−p)z₁]]`. -/
def symS : TubeSystem 2 where
  Fe ρ e p := ![Symmetric.F1 ρ (e 0) (e 1) p, Symmetric.F0 ρ (e 0) (e 1) p]
  Fp ρ e p := Symmetric.Fp ρ (e 0) (e 1) p
  J ρ e p z := !![e 0 + ρ - p + 2 * p * e 0 + p * (1 - p) * z 0,
      (-(1 - p) * z 0 - e 0 + p * e 1 + p * (1 - p) * z 1) / 2;
    (-(1 - p) * z 0 - e 0 + p * e 1 + p * (1 - p) * z 1) / 2,
      e 1 + ρ + p * e 0 - (1 - p) * z 1]
  pdTest M μ := GershTest M μ ∨ Sylv2 M μ
  crit ρ e p := Symmetric.IsCritical ρ (e 0) (e 1) p ∧ 0 < e 0 ∧ e 0 < 1 ∧ 0 < e 1 ∧ e 1 < e 0 ∧
    0 < p ∧ p < 1

/-- **The asymmetric system** (Problem S1 `prob:ODE1pe`), `e = (a, b, c) = (e^{1,A}, e^{1,B},
e^{0,B})`: the paper's `Asymmetric.F1A`, `F1B`, `F0B`, `Fp`; critical point `Asymmetric.IsCrit`
(Lemma E.1 `lem:uniqueSS1p`). `J` = symmetric part of `D_e h`. -/
def symA : TubeSystem 3 where
  Fe ρ e p := ![Asymmetric.F1A ρ (e 0) (e 1) (e 2) p, Asymmetric.F1B ρ (e 0) (e 1) (e 2) p,
    Asymmetric.F0B ρ (e 0) (e 1) (e 2) p]
  Fp ρ e p := Asymmetric.Fp ρ (e 0) (e 1) (e 2) p
  J ρ e p z := !![e 0 + ρ + p * e 1,
      (-p * (1 - e 0) + p * (1 - p) * z 0 - (1 - e 1)) / 2,
      (-(1 - p) * z 0 + e 2) / 2;
    (-p * (1 - e 0) + p * (1 - p) * z 0 - (1 - e 1)) / 2,
      e 1 + ρ + e 0 + p * (1 - p) * z 1,
      (-(1 - p) * z 1 - e 1 + p * (1 - p) * z 2) / 2;
    (-(1 - p) * z 0 + e 2) / 2,
      (-(1 - p) * z 1 - e 1 + p * (1 - p) * z 2) / 2,
      e 2 + ρ + e 0 - (1 - p) * z 2]
  pdTest M μ := GershTest M μ ∨ Sylv3 M μ
  crit ρ e p := Asymmetric.IsCrit ρ (e 0) (e 1) (e 2) p

/-! ## 2. Tube centre and the certificate's inequalities -/

/-- A tube centre `Z(p, ρ) ∈ ℝᵐ` with its `p`-derivative `Z_p` (data; the derivative relation is
`TubeCenter.IsDeriv`, proved once for the polynomial representation `ofPoly2`). -/
structure TubeCenter (m : ℕ) where
  Z : ℝ → ℝ → Fin m → ℝ
  Zp : ℝ → ℝ → Fin m → ℝ

/-- `Z_p` is the `p`-derivative of `Z` (for every `ρ`, every `p`). -/
def TubeCenter.IsDeriv {m : ℕ} (c : TubeCenter m) : Prop :=
  ∀ ρ p : ℝ, ∀ i, HasDerivAt (fun q => c.Z q ρ i) (c.Zp p ρ i) p

/-- **The inequalities of Lemma T′ for one system on one `ρ`-box `J`** ((H1),
(H2′), (H4), and a coarse (H3′) in place of Lemma C). Two radii: the tube `|e − Z| < θ′` and an
outer radius `R ≥ θ′` on which (H2′) is checked; the critical point need only be within `R` of the
centre (field `crit`), and the contraction `μ|d|² ≤ d·(h(e*) − h(Z)) = −d·r ≤ θ₀|d|` puts it within
`θ₀/μ < θ′` (`CritInTubeStatement`). `R = θ′` is allowed. All of `pmax`, `θ₀`, `μ`, `θ′`, `R` may
depend on `ρ` (constants on a bounded box; powers of `s = 1/(1 + ρ)` in a chart reaching `ρ = ∞`).
With `Z` from `ofPoly2`, each field is an explicit polynomial inequality on a box, except `crit`, an
explicit polynomial implication (`F = 0` with the bounds of `crit` ⇒ inequality; `CritQS`,
`CritQA` are its closed forms in the long-run belief `q`). -/
structure TubeIneqs {m : ℕ} (S : TubeSystem m) (J : Set ℝ) (c : TubeCenter m)
    (pmax θ₀ μ θ' R : ℝ → ℝ) : Prop where
  /-- (H1) residual: `|r(p, ρ)|² ≤ θ₀²`, `r = h(Z; p) = F_e(Z) − Z_p F_p(Z)`. -/
  residual : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ),
    ∑ i, S.h ρ (c.Z p ρ) p (c.Zp p ρ) i ^ 2 ≤ θ₀ ρ ^ 2
  /-- (H2′) repulsion at the points `Z + δ`, `|δ_i| ≤ R/2` (this cube contains the midpoint
  `Z + d/2` of every chord with `|d| ≤ R`): `J(Z + δ) ⪰ μ I` by Gershgorin or Sylvester. -/
  repulsion : ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∀ δ : Fin m → ℝ, (∀ i, |δ i| ≤ R ρ / 2) →
    S.pdTest (S.J ρ (c.Z p ρ + δ) p (c.Zp p ρ)) (μ ρ)
  /-- (H4) `θ₀/μ < θ′ ≤ R`. -/
  consts : ∀ ρ ∈ J, 0 < θ' ρ ∧ θ' ρ ≤ R ρ ∧ 0 ≤ θ₀ ρ ∧ θ₀ ρ < μ ρ * θ' ρ
  /-- (H3′, coarse) the critical point is within `R` of the centre and `p* ≤ p_max`. -/
  crit : ∀ ρ ∈ J, ∀ (e : Fin m → ℝ) (p : ℝ), S.crit ρ e p →
    p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) ≤ R ρ ^ 2

/-! ## 3. Piece A — Lemma T′ (repelling tube), generic -/

/-- **Lemma T′**, for one fixed `ρ` (absorbed into
`Fe`, `Fp`, `Z`): if the radial speed is positive on the tube boundary over `[0, p_max]`, a solution
with `p(t) ∈ [0, p_max]` that converges to a point strictly inside the tube stays strictly inside
for all `t ≥ 0`. (Last exit = `MixedPhase.backward_induction` on `[0, T]`.) -/
def TubeLemmaStatement : Prop :=
  ∀ (m : ℕ) (Fe : (Fin m → ℝ) → ℝ → Fin m → ℝ) (Fp : (Fin m → ℝ) → ℝ → ℝ)
    (Z Zp : ℝ → Fin m → ℝ) (pmax θ' : ℝ),
    (∀ p i, HasDerivAt (fun q => Z q i) (Zp p i) p) →
    (∀ p ∈ Icc 0 pmax, ∀ e : Fin m → ℝ, sqDist e (Z p) = θ' ^ 2 →
      0 < ∑ i, (e i - Z p i) * (Fe e p i - Zp p i * Fp e p)) →
    ∀ (e : ℝ → Fin m → ℝ) (p : ℝ → ℝ) (estar : Fin m → ℝ) (pstar : ℝ),
    (∀ i, ContinuousOn (fun t => e t i) (Ici 0)) → ContinuousOn p (Ici 0) →
    (∀ t, 0 ≤ t → ∀ i, HasDerivWithinAt (fun s => e s i) (Fe (e t) (p t) i) (Ici t) t) →
    (∀ t, 0 ≤ t → HasDerivWithinAt p (Fp (e t) (p t)) (Ici t) t) →
    (∀ t, 0 ≤ t → p t ∈ Icc 0 pmax) →
    (∀ i, Tendsto (fun t => e t i) atTop (𝓝 (estar i))) → Tendsto p atTop (𝓝 pstar) →
    sqDist estar (Z pstar) < θ' ^ 2 →
    ∀ t, 0 ≤ t → sqDist (e t) (Z (p t)) < θ' ^ 2

/-! ## 4. Piece B — the boundary inequality from (H1), (H2′), (H4) -/

/-- Exact midpoint identity (`h` quadratic in `e`, `J` affine):
`d·(h(e+d) − h(e)) = dᵀ J(e + d/2) d`. -/
def MidpointProp {m : ℕ} (S : TubeSystem m) : Prop :=
  ∀ (ρ p : ℝ) (e d zp : Fin m → ℝ),
    ∑ i, d i * (S.h ρ (e + d) p zp i - S.h ρ e p zp i) =
      quadForm (S.J ρ (fun i => e i + d i / 2) p zp) d

/-- The accepted positivity test is sound for the system's `J`. -/
def PDSoundProp {m : ℕ} (S : TubeSystem m) : Prop :=
  ∀ (ρ p μ : ℝ) (e zp : Fin m → ℝ), S.pdTest (S.J ρ e p zp) μ → QuadLB (S.J ρ e p zp) μ

/-- **Boundary repulsion**: (H1), (H2′), (H4) give `d · h(Z + d) ≥ θ′(μθ′ − θ₀) > 0` on
`|d| = θ′`. -/
def BoundaryStatement {m : ℕ} (S : TubeSystem m) : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter m) (pmax θ₀ μ θ' R : ℝ → ℝ), TubeIneqs S J c pmax θ₀ μ θ' R →
    ∀ ρ ∈ J, ∀ p ∈ Icc 0 (pmax ρ), ∀ e : Fin m → ℝ, sqDist e (c.Z p ρ) = θ' ρ ^ 2 →
      0 < ∑ i, (e i - c.Z p ρ i) * S.h ρ e p (c.Zp p ρ) i

/-- The critical point is a zero of the field (immediate from `IsCritical` / `IsCrit`). -/
def CritZeroProp {m : ℕ} (S : TubeSystem m) : Prop :=
  ∀ (ρ : ℝ) (e : Fin m → ℝ) (p : ℝ), S.crit ρ e p → (∀ i, S.Fe ρ e p i = 0) ∧ S.Fp ρ e p = 0

/-- **Lemma C replaced** (its inner step): within the outer radius `R` the
critical point is pulled into the open tube, `|e* − Z(p*)| ≤ θ₀/μ < θ′`. -/
def CritInTubeStatement {m : ℕ} (S : TubeSystem m) : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter m) (pmax θ₀ μ θ' R : ℝ → ℝ), TubeIneqs S J c pmax θ₀ μ θ' R →
    ∀ ρ ∈ J, ∀ (e : Fin m → ℝ) (p : ℝ), S.crit ρ e p →
      p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) < θ' ρ ^ 2

/-! ## 5. Piece C — the equilibrium path at `p = 0` lies in the tube -/

/-- Symmetric efforts at `p = 0`: `(E¹_S(0), E⁰_S(0))` (initial efforts of Problem 1 `prob:ODEsyme` with
`p̂ = 0`). -/
def eS0 (ρ : ℝ) : Fin 2 → ℝ := ![E1S ρ 0, E0S ρ 0]

/-- Asymmetric efforts at `p = 0`: `(E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0))`. -/
def eA0 (ρ : ℝ) : Fin 3 → ℝ := ![E1A ρ 0, E1B ρ 0, E0B ρ 0]

/-- **The signs at `p = 0`, first half**: by Propositions 2 / 4 (`prop:uniqeq`, `prop:uniqeq1p`;
`solS_spec`, `solA_spec` with the proved `oneDimStableManifoldStatement`) and Lemma D.3
`lem:SalltoSS` / Lemma SE.2 `lem:convSS1p`, Lemma T′ applies to the equilibrium path from `p̂ = 0`; its
starting efforts are in the open tube. -/
def AtZeroStatement {m : ℕ} (S : TubeSystem m) (e0 : ℝ → Fin m → ℝ) : Prop :=
  ∀ (J : Set ℝ) (c : TubeCenter m) (pmax θ₀ μ θ' R : ℝ → ℝ), c.IsDeriv →
    TubeIneqs S J c pmax θ₀ μ θ' R → ∀ ρ ∈ J, 0 < ρ → sqDist (e0 ρ) (c.Z 0 ρ) < θ' ρ ^ 2

/-! ## 6. Piece D — the signs at `p = 0` (second half; opposite signs) -/

/-- `Δ_N > 0` from the two tubes: `Z_{S,1}(0, ρ) − Z_{A,1}(0, ρ) ≥ θ′_S + θ′_A` (polynomial in
`ρ`). -/
def NPosIneq (J : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, θS ρ + θA ρ ≤ cS.Z 0 ρ 0 - cA.Z 0 ρ 0

/-- `Δ_N < 0` from the two tubes. -/
def NNegIneq (J : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, cS.Z 0 ρ 0 - cA.Z 0 ρ 0 + θS ρ + θA ρ ≤ 0

/-- `σ(A) = ė^{1,A}` at `p = 0`: `½A² − ρ(1 − A)` (`Asymmetric.F1A` at `p = 0`). -/
def sigmaI (ρ A B : ℝ) : ℝ := Asymmetric.F1A ρ A B 0 0

/-- The all-polynomial form of `Δ_I`: for `σ > 0`, `B > A`,
`sign Δ_I = sign Π`, `Π = (3/2)σ² + (A − B − C + ρ)σ(B − A) − ρ(1 − A)(B − A)²`
(`= (B − A)² · qIR(σ/(B − A))`, `eq:e0bullet` at `e⁰_Q = σ/(B − A)`;
`NumericalReductions.N5_sign_at_zero`). -/
def PiI (ρ A B C : ℝ) : ℝ :=
  3 / 2 * sigmaI ρ A B ^ 2 + (A - B - C + ρ) * sigmaI ρ A B * (B - A) - ρ * (1 - A) * (B - A) ^ 2

/-- `Δ_I > 0` from the asymmetric tube: on the cube `|δ_i| ≤ θ′_A` around `Z_A(0, ρ)`,
`A < B`, `σ > 0`, `Π > 0` (polynomial in `(ρ, δ)` on a box). -/
def IPosIneq (J : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let x := cA.Z 0 ρ + δ
    x 0 < x 1 ∧ 0 < sigmaI ρ (x 0) (x 1) ∧ 0 < PiI ρ (x 0) (x 1) (x 2)

/-- `Δ_I < 0` from the asymmetric tube: `A < B` and (`σ ≤ 0` or `Π < 0`) on the cube. -/
def INegIneq (J : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ J, ∀ δ : Fin 3 → ℝ, (∀ i, |δ i| ≤ θA ρ) →
    let x := cA.Z 0 ρ + δ
    x 0 < x 1 ∧ (sigmaI ρ (x 0) (x 1) ≤ 0 ∨ PiI ρ (x 0) (x 1) (x 2) < 0)

/-- **The signs**, from the at-zero tube conclusions (the conclusion of
`AtZeroStatement`, taken here as hypotheses so that piece D is independent of piece C). -/
def SignStatement : Prop :=
  (∀ (J : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA : ℝ → ℝ),
    (∀ ρ ∈ J, 0 < ρ → sqDist (eS0 ρ) (cS.Z 0 ρ) < θS ρ ^ 2) →
    (∀ ρ ∈ J, 0 < ρ → sqDist (eA0 ρ) (cA.Z 0 ρ) < θA ρ ^ 2) →
    (NPosIneq J cS cA θS θA → ∀ ρ ∈ J, 0 < ρ → 0 < ΔN ρ) ∧
    (NNegIneq J cS cA θS θA → ∀ ρ ∈ J, 0 < ρ → ΔN ρ < 0)) ∧
  (∀ (J : Set ℝ) (cA : TubeCenter 3) (θA : ℝ → ℝ),
    (∀ ρ ∈ J, 0 < ρ → sqDist (eA0 ρ) (cA.Z 0 ρ) < θA ρ ^ 2) →
    (IPosIneq J cA θA → ∀ ρ ∈ J, 0 < ρ → 0 < ΔI ρ) ∧
    (INegIneq J cA θA → ∀ ρ ∈ J, 0 < ρ → ΔI ρ < 0))

/-! ## 7. Piece E — explicit polynomial centres and the closed forms of the critical points -/

/-- Horner evaluation `[a₀, a₁, …, a_n] ↦ a₀ + x (a₁ + x (… + x a_n))`. -/
def horner : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: as, x => a + x * horner as x

/-- Its derivative in `x`. -/
def hornerD : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _ :: as, x => horner as x + x * hornerD as x

/-- **Polynomial tube centre** from exact rational data: coordinate `i` is
`Σ_j u^j Σ_k c_{ijk} v^k` with `u = p · w(ρ) + u₀(ρ)` (affine in `p`) and `v = vOf ρ`; e.g. on a
bounded box `u = (2p/p_max − 1)`, `v = 2(ρ − ρ_a)/(ρ_b − ρ_a) − 1`; in the chart `s = 1/(1 + ρ)`,
`q = p/s`: `w ρ = 1 + ρ` (times the affine map of `q`), `vOf` = an affine function of `s`.
`rows i = [[c_{i00}, c_{i01}, …], [c_{i10}, …], …]` (rows: powers of `u`). The `p`-derivative is
the formal one times `w(ρ)`. -/
def TubeCenter.ofPoly2 {m : ℕ} (rows : Fin m → List (List ℚ)) (w u0 vOf : ℝ → ℝ) :
    TubeCenter m where
  Z p ρ i := horner ((rows i).map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (vOf ρ))
    (p * w ρ + u0 ρ)
  Zp p ρ i := hornerD ((rows i).map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (vOf ρ))
    (p * w ρ + u0 ρ) * w ρ

/-- The derivative relation for polynomial centres (induction on the Horner list + chain rule). -/
def Poly2DerivStatement : Prop :=
  ∀ (m : ℕ) (rows : Fin m → List (List ℚ)) (w u0 vOf : ℝ → ℝ),
    (TubeCenter.ofPoly2 rows w u0 vOf).IsDeriv

/-- Closed form: `E1(q) = (1 − q²)/(1 + q − q²)`, the state-1 effort on the
stationary curve; `E0(q) = q E1(q)`. -/
def E1q (q : ℝ) : ℝ := (1 - q ^ 2) / (1 + q - q ^ 2)

/-- Closed form: pressure `K(q) = (1 − q²)²/(2q(1 + q − q²))`. -/
def Kq (q : ℝ) : ℝ := (1 - q ^ 2) ^ 2 / (2 * q * (1 + q - q ^ 2))

/-- Closed form: `ρ_S(q) = K(q) − E0(q) = (1 − q²)(1 − 3q²)/(2q(1 + q − q²))`. -/
def rhoSq (q : ℝ) : ℝ := (1 - q ^ 2) * (1 - 3 * q ^ 2) / (2 * q * (1 + q - q ^ 2))

/-- Closed form: `M(q) = K(q) + E0(q) = (1 − q⁴)/(2q(1 + q − q²))`. -/
def Mq (q : ℝ) : ℝ := (1 - q ^ 4) / (2 * q * (1 + q - q ^ 2))

/-- (H3′) for the symmetric system in closed form (univariate in `q = p*_S`): the critical point is
`(E1(q), q E1(q), q)` at `ρ = ρ_S(q)`. -/
def CritQS (J : Set ℝ) (c : TubeCenter 2) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, rhoSq q ∈ J →
    q ≤ pmax (rhoSq q) ∧ sqDist ![E1q q, q * E1q q] (c.Z q (rhoSq q)) ≤ R (rhoSq q) ^ 2

/-- (H3′) for the asymmetric system in closed form: the critical point is `(a, E1(q), q E1(q), q)`
at `ρ = K(q) − a`, where `a ∈ (0, 1)` solves `a² − 2(1 + M(q)) a + 2M(q) = 0`
(i.e. `a = 1 + M − √(1 + M²)`). -/
def CritQA (J : Set ℝ) (c : TubeCenter 3) (pmax R : ℝ → ℝ) : Prop :=
  ∀ q ∈ Ioo (0 : ℝ) 1, ∀ a ∈ Ioo (0 : ℝ) 1, a ^ 2 - 2 * (1 + Mq q) * a + 2 * Mq q = 0 →
    Kq q - a ∈ J →
      q ≤ pmax (Kq q - a) ∧ sqDist ![a, E1q q, q * E1q q] (c.Z q (Kq q - a)) ≤ R (Kq q - a) ^ 2

/-- The closed forms give the `crit` field (the closed form in `q`; the certificate checks `CritQS`,
`CritQA`). -/
def CritQStatement : Prop :=
  (∀ (J : Set ℝ) (c : TubeCenter 2) (pmax R : ℝ → ℝ), CritQS J c pmax R →
    ∀ ρ ∈ J, ∀ (e : Fin 2 → ℝ) (p : ℝ), symS.crit ρ e p →
      p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) ≤ R ρ ^ 2) ∧
  (∀ (J : Set ℝ) (c : TubeCenter 3) (pmax R : ℝ → ℝ), CritQA J c pmax R →
    ∀ ρ ∈ J, ∀ (e : Fin 3 → ℝ) (p : ℝ), symA.crit ρ e p →
      p ≤ pmax ρ ∧ sqDist e (c.Z p ρ) ≤ R ρ ^ 2)

end

end RevealingRR.Tube
