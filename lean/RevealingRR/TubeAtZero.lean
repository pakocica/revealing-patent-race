import RevealingRR.TubeInterface
import RevealingRR.TubeLemma
import RevealingRR.TubeBoundary
import RevealingRR.SMProof

/-!
# Theorem S in Lean, piece C: the equilibrium path at `p = 0` lies in the tube

Lemma T′ (piece A, `TubeLemmaStatement`) is applied along the **time** paths of the equilibria with
prior `p̂ = 0`:
* symmetric: `(e¹, e⁰, p) = solS ρ 0`, a solution of Problem 1 (`prob:ODEsyme`) by Proposition 2
  (`prop:uniqeq`, `solS_spec` with the proved `oneDimStableManifoldStatement`), converging to the
  critical point with `p` increasing (Lemma D.3 `lem:SalltoSS`);
* asymmetric: `x = solA ρ 0`, a solution of Problem S1 (`prob:ODE1pe`) by Proposition 4
  (`prop:uniqeq1p`, `solA_spec`), converging to the critical point with `p` increasing (Lemma
  SE.2, `lem:convSS1p`).

The boundary inequality and the position of the limit come from piece B (`BoundaryStatement`,
`CritInTubeStatement`); they enter as hypotheses (`atZeroS_of`, `atZeroA_of`), instantiated
with pieces A and B in `atZero_symS`, `atZero_symA`. Since
`0 ≠ p*_S`, `0 ≠ p*_{BA}`, the starting points of these paths are by definition the Lean objects
`E¹_S(0), E⁰_S(0)` and `E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0)` that enter `ΔN`, `ΔI` (`eS0`,
`eA0`): the identification step is a theorem here.

Main results: `path_in_tube` (generic), `pathS_in_tube`, `pathA_in_tube` (the whole path stays in
the tube), `atZeroS_of`, `atZeroA_of` (`AtZeroStatement symS eS0`, `AtZeroStatement symA eA0` from
pieces A and B).
-/

namespace RevealingRR.Tube

open Set Filter Topology RevealingRR.MainTheorem

/-! ## Generic: Lemma T′ along a path with monotone belief -/

/-- **Lemma T′ along a path**: for one system `S` and one `ρ ∈ J` with
the tube inequalities, a solution `(e, p)` on `[0, ∞)` with `p ≥ 0`, `p` monotone, converging to a
critical point, stays in the open tube `|e − Z(p)| < θ′` for all `t ≥ 0`. The critical point is in
the tube and `p* ≤ p_max` (piece B, `CritInTubeStatement`), so `p(t) ∈ [0, p*] ⊂ [0, p_max]`; the
boundary speed is positive (piece B, `BoundaryStatement`); piece A (`TubeLemmaStatement`) closes. -/
theorem path_in_tube {m : ℕ} {S : TubeSystem m} (hA : TubeLemmaStatement)
    (hB : BoundaryStatement S) (hC : CritInTubeStatement S)
    {J : Set ℝ} {c : TubeCenter m} {pmax θ₀ μ θ' R : ℝ → ℝ} (hc : c.IsDeriv)
    (hT : TubeIneqs S J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    {e : ℝ → Fin m → ℝ} {p : ℝ → ℝ} {estar : Fin m → ℝ} {pstar : ℝ}
    (hce : ∀ i, ContinuousOn (fun t => e t i) (Ici 0)) (hcp : ContinuousOn p (Ici 0))
    (hde : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => e s i) (S.Fe ρ (e t) (p t) i) (Ici t) t)
    (hdp : ∀ t, 0 ≤ t → HasDerivWithinAt p (S.Fp ρ (e t) (p t)) (Ici t) t)
    (hp0 : ∀ t, 0 ≤ t → 0 ≤ p t) (hmono : MonotoneOn p (Ici 0))
    (hel : ∀ i, Tendsto (fun t => e t i) atTop (𝓝 (estar i)))
    (hpl : Tendsto p atTop (𝓝 pstar)) (hcrit : S.crit ρ estar pstar) :
    ∀ t, 0 ≤ t → sqDist (e t) (c.Z (p t) ρ) < θ' ρ ^ 2 := by
  obtain ⟨hpmax, hin⟩ := hC J c pmax θ₀ μ θ' R hT ρ hρJ estar pstar hcrit
  have hle : ∀ t, 0 ≤ t → p t ≤ pstar := fun t ht =>
    ge_of_tendsto hpl (eventually_atTop.2 ⟨t, fun u hu =>
      hmono (mem_Ici.2 ht) (mem_Ici.2 (ht.trans hu)) hu⟩)
  exact hA m (S.Fe ρ) (S.Fp ρ) (fun q => c.Z q ρ) (fun q => c.Zp q ρ) (pmax ρ) (θ' ρ)
    (fun q i => hc ρ q i)
    (fun q hq e' he' => hB J c pmax θ₀ μ θ' R hT ρ hρJ q hq e' he')
    e p estar pstar hce hcp hde hdp (fun t ht => ⟨hp0 t ht, (hle t ht).trans hpmax⟩) hel hpl hin

/-! ## The symmetric system (Problem 1 `prob:ODEsyme`, Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`) -/

/-- The symmetric equilibrium path with prior `p̂ = 0` (Problem 1 `prob:ODEsyme`, Proposition 2
`prop:uniqeq`), efforts `(e¹_t, e⁰_t)` as a curve in `ℝ²`. -/
noncomputable def pathS (ρ : ℝ) : ℝ → Fin 2 → ℝ := fun t => ![(solS ρ 0).1 t, (solS ρ 0).2.1 t]

/-- **The symmetric path stays in the tube** (Proposition 2 `prop:uniqeq`, Lemma D.3
`lem:SalltoSS`, Lemma D.1 `lem:uniqueSSpp`): for all `t ≥ 0`,
`|(e¹_t, e⁰_t) − Z_S(p_t, ρ)| < θ′(ρ)` along `solS ρ 0`. -/
theorem pathS_in_tube (hA : TubeLemmaStatement) (hB : BoundaryStatement symS)
    (hC : CritInTubeStatement symS) {J : Set ℝ} {c : TubeCenter 2} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symS J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) :
    ∀ t, 0 ≤ t → sqDist (pathS ρ t) (c.Z ((solS ρ 0).2.2 t) ρ) < θ' ρ ^ 2 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have h := solS_spec hSM hρ ⟨le_rfl, pStarS_pos hρ⟩
  have hcs := critS_spec hρ
  obtain ⟨hcr, he1, -, -, -, hps0, hps1⟩ := id hcs
  obtain ⟨he1l, he0l, hpl, hmono⟩ := Symmetric.lem_SalltoSS hρ h hcr he1 hps0.le hps1
  refine path_in_tube (S := symS) (estar := ![(critS ρ).1, (critS ρ).2.1])
    (pstar := (critS ρ).2.2) hA hB hC hc hT hρJ ?_ h.cont_p ?_ ?_
    (fun t ht => (h.cons t ht).2.2.2.2.1) (hmono (pStarS_pos hρ)).monotoneOn ?_ hpl hcs
  · intro i
    fin_cases i
    · exact h.cont_e1
    · exact h.cont_e0
  · intro t ht i
    fin_cases i
    · exact (h.d1 t ht).mono (Ici_subset_Ici.2 ht)
    · exact (h.d0 t ht).mono (Ici_subset_Ici.2 ht)
  · intro t ht
    exact (h.dp t ht).mono (Ici_subset_Ici.2 ht)
  · intro i
    fin_cases i
    · exact he1l
    · exact he0l

/-- **Piece C, symmetric** (Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`):
the starting efforts `(E¹_S(0), E⁰_S(0))` of the equilibrium path from `p̂ = 0` are in the open
tube, given Lemma T′ (piece A) and the boundary / critical-point statements of piece B. -/
theorem atZeroS_of (hA : TubeLemmaStatement) (hB : BoundaryStatement symS)
    (hC : CritInTubeStatement symS) : AtZeroStatement symS eS0 := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ
  have h0 := pathS_in_tube hA hB hC hc hT hρJ hρ 0 le_rfl
  have hinit : (solS ρ 0).2.2 0 = 0 :=
    (solS_spec RevealingRR.oneDimStableManifoldStatement hρ ⟨le_rfl, pStarS_pos hρ⟩).init
  have he : eS0 ρ = pathS ρ 0 := by
    funext i
    fin_cases i <;> simp [eS0, pathS, E1S, E0S, (pStarS_pos hρ).ne]
  rw [he]
  rwa [hinit] at h0

/-! ## The asymmetric system (Problem S1 `prob:ODE1pe`, Proposition 4 `prop:uniqeq1p`, Lemma SE.2 `lem:convSS1p`) -/

/-- The asymmetric equilibrium path with prior `p̂ = 0` (Problem S1 `prob:ODE1pe`, Proposition 4
`prop:uniqeq1p`), efforts `(e^{1,A}_t, e^{1,B}_t, e^{0,B}_t)` as a curve in `ℝ³`. -/
noncomputable def pathA (ρ : ℝ) : ℝ → Fin 3 → ℝ := fun t i => solA ρ 0 t i.castSucc

/-- The first three coordinates of the asymmetric field are `symA.Fe` (`eq:ODE1pe-eq1`–`eq3`). -/
theorem field_castSucc (ρ : ℝ) (y : Fin 4 → ℝ) (i : Fin 3) :
    Asymmetric.field ρ y i.castSucc = symA.Fe ρ (fun j => y j.castSucc) (y 3) i := by
  fin_cases i <;> rfl

/-- The last coordinate of the asymmetric field is `symA.Fp` (`eq:ODE1pe-eq4`). -/
theorem field_three_eq_Fp (ρ : ℝ) (y : Fin 4 → ℝ) :
    Asymmetric.field ρ y 3 = symA.Fp ρ (fun j => y j.castSucc) (y 3) := rfl

/-- **The asymmetric path stays in the tube** (Proposition 4 `prop:uniqeq1p`, Lemma SE.2 `lem:convSS1p`, Lemma E.1 `lem:uniqueSS1p`): for all `t ≥ 0`,
`|(e^{1,A}_t, e^{1,B}_t, e^{0,B}_t) − Z_A(p_t, ρ)| < θ′(ρ)` along `solA ρ 0`. -/
theorem pathA_in_tube (hA : TubeLemmaStatement) (hB : BoundaryStatement symA)
    (hC : CritInTubeStatement symA) {J : Set ℝ} {c : TubeCenter 3} {pmax θ₀ μ θ' R : ℝ → ℝ}
    (hc : c.IsDeriv) (hT : TubeIneqs symA J c pmax θ₀ μ θ' R) {ρ : ℝ} (hρJ : ρ ∈ J)
    (hρ : 0 < ρ) :
    ∀ t, 0 ≤ t → sqDist (pathA ρ t) (c.Z (solA ρ 0 t 3) ρ) < θ' ρ ^ 2 := by
  have hSM := RevealingRR.oneDimStableManifoldStatement
  have hx := solA_spec hSM hρ le_rfl zero_lt_one (pStarA_pos hρ).ne
  have hcs := critA_spec hρ
  have hconv := Asymmetric.lem_convSS1p hρ hcs hx
  have hlim := tendsto_pi_nhds.1 hconv.1
  refine path_in_tube (S := symA)
    (estar := ![(critA ρ).1, (critA ρ).2.1, (critA ρ).2.2.1]) (pstar := (critA ρ).2.2.2)
    hA hB hC hc hT hρJ (fun i => hx.sol.coord_cont i.castSucc) (hx.sol.coord_cont 3) ?_ ?_
    (fun t ht => (hx.adm t ht).p_nonneg) (hconv.2.1 (pStarA_pos hρ)).monotoneOn ?_ (hlim 3) hcs
  · intro t ht i
    have := hx.sol.coord i.castSucc ht
    rwa [field_castSucc] at this
  · intro t ht
    exact hx.sol.coord 3 ht
  · intro i
    fin_cases i
    · exact hlim 0
    · exact hlim 1
    · exact hlim 2

/-- **Piece C, asymmetric** (Proposition 4 `prop:uniqeq1p`, Lemma SE.2
`lem:convSS1p`): the starting efforts `(E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0))` of the
equilibrium path from `p̂ = 0` are in the open tube, given Lemma T′ (piece A) and the boundary /
critical-point statements of piece B. -/
theorem atZeroA_of (hA : TubeLemmaStatement) (hB : BoundaryStatement symA)
    (hC : CritInTubeStatement symA) : AtZeroStatement symA eA0 := by
  intro J c pmax θ₀ μ θ' R hc hT ρ hρJ hρ
  have h0 := pathA_in_tube hA hB hC hc hT hρJ hρ 0 le_rfl
  have hne : (0 : ℝ) ≠ pStarA ρ := (pStarA_pos hρ).ne
  have hinit : solA ρ 0 0 3 = 0 :=
    (solA_spec RevealingRR.oneDimStableManifoldStatement hρ le_rfl zero_lt_one hne).init
  have he : eA0 ρ = pathA ρ 0 := by
    funext i
    fin_cases i <;> simp [eA0, pathA, E1A, E1B, E0B, xA, hne]
  rw [he]
  rwa [hinit] at h0

/-! ## Instantiation with pieces A (`tubeLemma`) and B (`boundary_sym*`, `critInTube_sym*`) -/

/-- **Piece C, symmetric half** (Proposition 2 `prop:uniqeq`, Lemma D.3 `lem:SalltoSS`):
`(E¹_S(0), E⁰_S(0))` lies in the open tube of every certified symmetric tube. -/
theorem atZero_symS : AtZeroStatement symS eS0 :=
  atZeroS_of tubeLemma boundary_symS critInTube_symS

/-- **Piece C, asymmetric half** (Proposition 4 `prop:uniqeq1p`, Lemma SE.2
`lem:convSS1p`): `(E^{1,A}_A(0), E^{1,B}_A(0), E^{0,B}_A(0))` lies in the open tube of every
certified asymmetric tube. -/
theorem atZero_symA : AtZeroStatement symA eA0 :=
  atZeroA_of tubeLemma boundary_symA critInTube_symA

end RevealingRR.Tube
