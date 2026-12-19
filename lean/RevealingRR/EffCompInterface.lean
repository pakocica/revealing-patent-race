import RevealingRR.F234Prior
import RevealingRR.F234Pieces
import RevealingRR.MainTheoremF234
import RevealingRR.N7bTubeDataSrcNc
import RevealingRR.N7bTubeDataOrbit
import RevealingRR.N7bTubeDataStage2

/-!
# Effort comparison after a revelation (Section 7.1; Figure `fig:effcomp`): interface

The paper's sentence (Section 7.1, the paragraph after Proposition 9 `prop:NRS`, illustrated by
Figure `fig:effcomp`): for all `p ∈ [0, p*_S)`,

    E^{0,B}_A(p) < E^0_S(p)   and   E^{1,B}_A(p) > E^1_S(p).

Both are pointwise comparisons of two equilibrium branches at the **same belief** `p`: the symmetric
branch `(E¹_S, E⁰_S)(p)` of Problem 1 `prob:ODEsyme` (Proposition 2 `prop:uniqeq`;
`MainTheorem.E1S`, `E0S`) and the asymmetric branch `(E^{1,A}_A, E^{1,B}_A, E^{0,B}_A)(p)` of
Problem S1 `prob:ODE1pe` (Proposition 4 `prop:uniqeq1p` below `p*_{BA}`, H0 above, the
critical point at `p*_{BA}`; `MainTheorem.E1A`, `E1B`, `E0B`). Every state of both branches lies in
the certified repelling tubes of the project (`F234.priorInTubeS`, `F234.priorInTubeA`; for the C¹
tube `TE`, `Data_stage2.c1PriorTE`), so each inequality follows from a **linear** inequality
between two tube centres plus the two tube radii:

* `EncIneq`: `θ_S + θ_A < Z_{A,1}(p) − Z_{S,0}(p)`
  (then `E¹_S ≤ Z_{S,0} + θ_S < Z_{A,1} − θ_A ≤ E^{1,B}_A`);
* `DisIneq`: `θ_S + θ_A < Z_{S,1}(p) − Z_{A,2}(p)`
  (then `E^{0,B}_A ≤ Z_{A,2} + θ_A < Z_{S,1} − θ_S ≤ E⁰_S`),

on `p ∈ [0, (3/5)/(1 + ρ)]`, which contains `[0, p*_S]` (the `crit` field of every S tube). The
fields are proved by the kernel in `CertCheckEffComp*.lean`; `EffComp.lean` assembles them.

Here: the two predicates, the change of variables `p = t (3/5)/(1 + ρ)` of the bounded pieces
(`chart_t_of`), and the reduction of one ρ-piece to its two fields (`effcomp_of_piece`,
`effcomp_of_pieceTE`).
-/

set_option autoImplicit false

namespace RevealingRR.EffComp

open Set RevealingRR.Tube RevealingRR.F234 RevealingRR.MainTheorem

/-- **Encouragement field** on a ρ-piece `K`: `θ_S + θ_A < Z_{A,1} − Z_{S,0}` for
`p ∈ [0, φ(ρ)]`. -/
def EncIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc 0 (phi ρ), θS ρ + θA ρ < cA.Z p ρ 1 - cS.Z p ρ 0

/-- **Discouragement field** on a ρ-piece `K`: `θ_S + θ_A < Z_{S,1} − Z_{A,2}` for
`p ∈ [0, φ(ρ)]`. -/
def DisIneq (K : Set ℝ) (cS : TubeCenter 2) (cA : TubeCenter 3) (θS θA phi : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ K, ∀ p ∈ Icc 0 (phi ρ), θS ρ + θA ρ < cS.Z p ρ 1 - cA.Z p ρ 2

/-- The conclusion at one `ρ`: both inequalities at every `p ∈ [0, p*_S]`. -/
def EffCompAt (ρ : ℝ) : Prop :=
  ∀ p ∈ Icc 0 (pStarS ρ), E1S ρ p < E1B ρ p ∧ E0B ρ p < E0S ρ p

/-- The change of variables of the bounded pieces: `p ∈ [0, (3/5)/(1 + ρ)]` is `t · (3/5)/(1 + ρ)`
with `t ∈ [0, 1]`. -/
theorem chart_t_of {lo ρ p : ℝ} (hlo : 0 ≤ lo) (hρ : lo ≤ ρ)
    (hp : p ∈ Icc 0 (chartPmax (3 / 5) ρ)) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t * chartPmax (3 / 5) ρ = p := by
  have h1 : 0 < chartPmax (3 / 5) ρ := by
    unfold chartPmax sChart; have : 0 < 1 + ρ := by linarith
    positivity
  refine ⟨p / chartPmax (3 / 5) ρ, div_nonneg hp.1 h1.le, (div_le_one h1).2 hp.2, ?_⟩
  field_simp

/-- **One ρ-piece with two `CTube`s** (`F234` interface): a certified S tube `TS` with
`p_max = (3/5) s`, a certified A tube `TA` with `p_max ≥ (3/5) s`, and the two fields give both
inequalities at every `p ∈ [0, p*_S]` (piece A of F2–F4: `stS_cube`, `stA_cube`). -/
theorem effcomp_of_piece {K : Set ℝ} {TS : CTube 2} {TA : CTube 3} (hS : TS.Valid symS)
    (hA : TA.Valid symA) (hKS : K ⊆ TS.J) (hKA : K ⊆ TA.J)
    (hpS : ∀ ρ ∈ K, TS.pmax ρ = chartPmax (3 / 5) ρ)
    (hpA : ∀ ρ ∈ K, chartPmax (3 / 5) ρ ≤ TA.pmax ρ)
    (henc : EncIneq K TS.c TA.c TS.θ' TA.θ' (chartPmax (3 / 5)))
    (hdis : DisIneq K TS.c TA.c TS.θ' TA.θ' (chartPmax (3 / 5))) :
    ∀ ρ ∈ K, 0 < ρ → EffCompAt ρ := by
  intro ρ hρK hρ p hp
  have hpS' : p ≤ chartPmax (3 / 5) ρ := by
    rw [← hpS ρ hρK]; exact hp.2.trans (pStarS_le_pmax hS (hKS hρK) hρ)
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 (pStarS_lt_one hρ)
  have hcS := stS_cube priorInTubeS hS (hKS hρK) hρ hp
  have hcA := stA_cube priorInTubeA hA (hKA hρK) hρ ⟨hp.1, hpS'.trans (hpA ρ hρK)⟩ hp1
  have e := henc ρ hρK p ⟨hp.1, hpS'⟩
  have d := hdis ρ hρK p ⟨hp.1, hpS'⟩
  have s0 := abs_le.1 (hcS 0)
  have s1 := abs_le.1 (hcS 1)
  have a1 := abs_le.1 (hcA 1)
  have a2 := abs_le.1 (hcA 2)
  simp only [Pi.sub_apply, stS, stA, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at s0 s1 a1 a2
  constructor <;> linarith [s0.1, s0.2, s1.1, s1.2, a1.1, a1.2, a2.1, a2.2]

/-- **The ρ-piece with the C¹ tube `TE`** (`N7bT.Data_stage2`, `J = [171/200, 37/40]`, whole
manifold `p ∈ [0, 19/20]`): its state part contains every asymmetric branch state
(`C1PriorStatement`, `stA6`), so with a certified S tube the two fields give both inequalities. -/
theorem effcomp_of_pieceTE {K : Set ℝ} {TS : CTube 2} (hS : TS.Valid symS) (hKS : K ⊆ TS.J)
    (hKE : K ⊆ N7bT.Data_stage2.JTE)
    (hC1 : N7bT.C1PriorStatement N7bT.Data_stage2.JTE N7bT.Data_stage2.centerTE
      N7bT.Data_stage2.pmaxFTE N7bT.Data_stage2.θFTE)
    (hpS : ∀ ρ ∈ K, TS.pmax ρ = chartPmax (3 / 5) ρ)
    (henc : EncIneq K TS.c (N7bT.state3 N7bT.Data_stage2.centerTE) TS.θ' N7bT.Data_stage2.θFTE
      (chartPmax (3 / 5)))
    (hdis : DisIneq K TS.c (N7bT.state3 N7bT.Data_stage2.centerTE) TS.θ' N7bT.Data_stage2.θFTE
      (chartPmax (3 / 5))) :
    ∀ ρ ∈ K, 0 < ρ → EffCompAt ρ := by
  intro ρ hρK hρ p hp
  have hpS' : p ≤ chartPmax (3 / 5) ρ := by
    rw [← hpS ρ hρK]; exact hp.2.trans (pStarS_le_pmax hS (hKS hρK) hρ)
  have hp1 : p < 1 := lt_of_le_of_lt hp.2 (pStarS_lt_one hρ)
  have hpE : p ≤ N7bT.Data_stage2.pmaxFTE ρ := by
    have h3 : chartPmax (3 / 5) ρ ≤ 3 / 5 := by
      unfold chartPmax sChart
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    simp only [N7bT.Data_stage2.pmaxFTE, N7bT.Data_stage2.pmaxTE]; linarith
  have hcS := stS_cube priorInTubeS hS (hKS hρK) hρ hp
  have hcA := hC1 ρ (hKE hρK) hρ p ⟨hp.1, hpE⟩ hp1
  have e := henc ρ hρK p ⟨hp.1, hpS'⟩
  have d := hdis ρ hρK p ⟨hp.1, hpS'⟩
  have s0 := abs_le.1 (hcS 0)
  have s1 := abs_le.1 (hcS 1)
  have a1 := abs_le.1 (hcA 1)
  have a2 := abs_le.1 (hcA 2)
  simp only [Pi.sub_apply, stS, N7bT.stA6, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at s0 s1 a1 a2
  have h1 : (N7bT.state3 N7bT.Data_stage2.centerTE).Z p ρ 1 =
      N7bT.Data_stage2.centerTE.Z p ρ 1 := rfl
  have h2 : (N7bT.state3 N7bT.Data_stage2.centerTE).Z p ρ 2 =
      N7bT.Data_stage2.centerTE.Z p ρ 2 := rfl
  rw [h1] at e; rw [h2] at d
  constructor <;> linarith [s0.1, s0.2, s1.1, s1.2, a1.1, a1.2, a2.1, a2.2]

end RevealingRR.EffComp
