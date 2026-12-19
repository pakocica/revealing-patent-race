import RevealingRR.CertCheckFamDD
import RevealingRR.CertCheckAA
import RevealingRR.RootBoxDataCert

/-!
# CertCheckRBLib: the pair-tube fields of the root-box certificate as affine goals

Certificate
`RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`; Proposition 8 `nprop:alleq`, N1, N3,
Lemma F.1 `nlem:singleCrossing`).

The fields `pair.repulsion` and `pair.coupling` quantify over `ρ₁ ∈ [a, b]`, `h ∈ (0, h_max]`,
`P₁`, `π`, `v ∈ [0, 1]` and three cubes, and evaluate the generated blocks at the `w` centre
`ZwQS`, `ZwQA` and its `v`-derivative `ZwQS'`, `ZwQA'`, which divide by `h`. Here:

* `derivRows`: the formal `u`-derivative of a row list, with `zp_eq`: the `p`-derivative `Zp` of a
  `centerPlain` centre is `(2/p_max)` times the centre of the derivative rows;
* the `Ex` builders `zwEx` (`ZwQ` coordinate) and `zpEx` (`ZwQ'` coordinate) as **exact divided
  differences** (`FamDD.centerPlain_dd`, `ddUEx`, `ddVEx`), so `h = 0` lies in the checked box,
  and their values `zwEx_eval`, `zpEx_eval` (for `h ≠ 0`);
* the goal shapes `pairGoalS`, `pairGoalA` (the divided differences bound by `lett` in front of a
  per-tube `core`) and the glue `pairS_of`, `pairA_of`: from the kernel check on the box (`h` in
  the closed `[0, h_max]`, cube coordinates `η = δ/(θ/2) ∈ [−1, 1]`) to the field, given that
  `core` reifies (by `rfl`) to the field's body;
* `zaEx` (`ZA0` coordinate, `p = 0`) for the extraction field `ext_I`; the atoms helpers
  `absle_of`, `fin2_all`, `fin3_all`.

No kernel computation here.
-/

set_option autoImplicit false
set_option linter.style.longLine false

namespace RevealingRR.CertCheck.RBLib

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.CertCheck.FamDD
  RevealingRR.CertCheck.Fam RevealingRR.N7bT RevealingRR.RootBox

/-! ## 1. Formal `u`-derivative rows -/

/-- `[r_k, r_{k+1}, …] ↦ [k r_k, (k + 1) r_{k+1}, …]` (rows of a bivariate polynomial). -/
def derivRowsAux : ℕ → List (List ℚ) → List (List ℚ)
  | _, [] => []
  | k, r :: rs => r.map (fun a => (k : ℚ) * a) :: derivRowsAux (k + 1) rs

/-- The formal `u`-derivative of `Σ_j u^j r_j(v)`: `[r₁, 2 r₂, 3 r₃, …]`. -/
def derivRows : List (List ℚ) → List (List ℚ)
  | [] => []
  | _ :: rs => derivRowsAux 1 rs

theorem horner_map_cmul (c x : ℝ) : ∀ L : List ℝ, horner (L.map (fun a => c * a)) x = c * horner L x
  | [] => by simp [horner]
  | a :: L => by
      simp only [List.map_cons, horner]
      rw [horner_map_cmul c x L]; ring

/-- The real version of `derivRowsAux`. -/
noncomputable def dAux : ℝ → List ℝ → List ℝ
  | _, [] => []
  | k, a :: as => k * a :: dAux (k + 1) as

theorem horner_dAux (x : ℝ) : ∀ (L : List ℝ) (k : ℝ),
    horner (dAux k L) x = k * horner L x + x * hornerD L x
  | [], k => by simp [dAux, horner, hornerD]
  | a :: as, k => by
      simp only [dAux, horner, hornerD]
      rw [horner_dAux x as (k + 1)]; ring

/-- The row value map of `TubeCenter.ofPoly2`. -/
noncomputable def rowV (v : ℝ) (r : List ℚ) : ℝ := horner (r.map (fun a : ℚ => (a : ℝ))) v

theorem rowV_cmul (v : ℝ) (k : ℕ) (r : List ℚ) :
    rowV v (r.map (fun a => (k : ℚ) * a)) = (k : ℝ) * rowV v r := by
  rw [rowV, rowV, List.map_map, ← horner_map_cmul, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

theorem map_derivRowsAux (v : ℝ) : ∀ (rows : List (List ℚ)) (k : ℕ),
    (derivRowsAux k rows).map (rowV v) = dAux (k : ℝ) (rows.map (rowV v))
  | [], _ => rfl
  | r :: rs, k => by
      simp only [derivRowsAux, List.map_cons, dAux]
      rw [map_derivRowsAux v rs (k + 1), rowV_cmul]
      push_cast
      rfl

theorem hornerD_rows (u v : ℝ) (rows : List (List ℚ)) :
    hornerD (rows.map (rowV v)) u = horner ((derivRows rows).map (rowV v)) u := by
  cases rows with
  | nil => simp [hornerD, horner, derivRows]
  | cons r rs =>
      simp only [List.map_cons, hornerD, derivRows]
      rw [map_derivRowsAux, horner_dAux]
      push_cast; ring

/-- **`Zp` of a `centerPlain` centre** is `(2/p_max)` times the centre of the derivative rows. -/
theorem zp_eq {m : ℕ} (rows : Fin m → List (List ℚ)) (pmax ρa ρb p ρ : ℝ) (i : Fin m) :
    (centerPlain rows pmax ρa ρb).Zp p ρ i =
      (centerPlain (fun j => derivRows (rows j)) pmax ρa ρb).Z p ρ i * (2 / pmax) := by
  change hornerD ((rows i).map (rowV (2 * (ρ - ρa) / (ρb - ρa) - 1))) (p * (2 / pmax) + -1) *
      (2 / pmax) = horner ((derivRows (rows i)).map (rowV (2 * (ρ - ρa) / (ρb - ρa) - 1)))
      (p * (2 / pmax) + -1) * (2 / pmax)
  rw [hornerD_rows]

/-! ## 2. The divided-difference builders -/

/-- `u = X·(2/p_max) − 1` as an expression. -/
def uEx (pm : ℚ) (X : Ex) : Ex := .add (.mul X (.rat (2 / pm))) (.rat (-1))

theorem uEx_eval (pm : ℚ) (X : Ex) (env : List ℝ) :
    (uEx pm X).eval env = X.eval env * (2 / (pm : ℝ)) + -1 := by
  change X.eval env * ((2 / pm : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) = _
  push_cast; ring

/-- **The `w` centre coordinate** `(Z(v(P₁ + hπ), ρ₁ + h) − Z(vP₁, ρ₁))/h` of `centerPlain rows`
as an exact divided difference (`h = 0` allowed). -/
def zwEx (rows : List (List ℚ)) (pm ρa ρb : ℚ) (R1 H P1 PI V : Ex) : Ex :=
  .add (.mul (.mul (.mul V PI) (.rat (2 / pm)))
      (ddUEx rows (uEx pm (.mul V P1)) (uEx pm (.mul V (.add P1 (.mul H PI))))
        (vPlainEx ρa ρb (.add R1 H))))
    (.mul (.rat (2 / (ρb - ρa)))
      (ddVEx rows (uEx pm (.mul V P1)) (vPlainEx ρa ρb R1) (vPlainEx ρa ρb (.add R1 H))))

/-- **The `w` centre's `v`-derivative coordinate**
`((P₁ + hπ) Zp(v(P₁ + hπ), ρ₁ + h) − P₁ Zp(vP₁, ρ₁))/h` (`= π Zp₂ + P₁ (Zp₂ − Zp₁)/h`). -/
def zpEx (rows : List (List ℚ)) (pm ρa ρb : ℚ) (R1 H P1 PI V : Ex) : Ex :=
  .add (.mul (.mul PI (.rat (2 / pm)))
      (.hz (derivRows rows) (uEx pm (.mul V (.add P1 (.mul H PI)))) (vPlainEx ρa ρb (.add R1 H))))
    (.mul (.mul P1 (.rat (2 / pm))) (zwEx (derivRows rows) pm ρa ρb R1 H P1 PI V))

section Eval

variable {m : ℕ} (rows : Fin m → List (List ℚ)) (i : Fin m) {pmax ρa' ρb' : ℝ} {pm ρa ρb : ℚ}
  {R1 H P1 PI V : Ex} {env : List ℝ} {ρ₁ h P₁ π v : ℝ}

theorem zwEx_eval (hpm : pmax = pm) (ha : ρa' = ρa) (hb : ρb' = ρb) (hpm0 : pm ≠ 0)
    (hab : ρb - ρa ≠ 0) (e1 : R1.eval env = ρ₁) (e2 : H.eval env = h) (e3 : P1.eval env = P₁)
    (e4 : PI.eval env = π) (e5 : V.eval env = v) (hh : h ≠ 0) :
    (zwEx (rows i) pm ρa ρb R1 H P1 PI V).eval env =
      ((centerPlain rows pmax ρa' ρb').Z (v * (P₁ + h * π)) (ρ₁ + h) i -
        (centerPlain rows pmax ρa' ρb').Z (v * P₁) ρ₁ i) / h := by
  subst hpm ha hb
  have hpm' : (pm : ℝ) ≠ 0 := by exact_mod_cast hpm0
  have hab' : (ρb : ℝ) - ρa ≠ 0 := by exact_mod_cast hab
  rw [centerPlain_dd rows pm ρa ρb i (a := v * π) (b := 1) hh hpm' hab' (by ring) (by ring)]
  change V.eval env * PI.eval env * ((2 / pm : ℚ) : ℝ) * (ddUEx (rows i) _ _ _).eval env +
    ((2 / (ρb - ρa) : ℚ) : ℝ) * (ddVEx (rows i) _ _ _).eval env = _
  rw [ddUEx_eval, ddVEx_eval, uEx_eval, uEx_eval, vPlainEx_eval _ _ _ _ hab,
    vPlainEx_eval _ _ _ _ hab]
  simp only [Ex.eval, e1, e2, e3, e4, e5]
  push_cast
  ring

theorem zpEx_eval (hpm : pmax = pm) (ha : ρa' = ρa) (hb : ρb' = ρb) (hpm0 : pm ≠ 0)
    (hab : ρb - ρa ≠ 0) (e1 : R1.eval env = ρ₁) (e2 : H.eval env = h) (e3 : P1.eval env = P₁)
    (e4 : PI.eval env = π) (e5 : V.eval env = v) (hh : h ≠ 0) :
    (zpEx (rows i) pm ρa ρb R1 H P1 PI V).eval env =
      ((P₁ + h * π) * (centerPlain rows pmax ρa' ρb').Zp (v * (P₁ + h * π)) (ρ₁ + h) i -
        P₁ * (centerPlain rows pmax ρa' ρb').Zp (v * P₁) ρ₁ i) / h := by
  have hw := zwEx_eval (fun j => derivRows (rows j)) i hpm ha hb hpm0 hab e1 e2 e3 e4 e5 hh
  rw [zp_eq, zp_eq]
  subst hpm ha hb
  have hab' : (ρb : ℝ) - ρa ≠ 0 := by exact_mod_cast hab
  have hz : (Ex.hz (derivRows (rows i)) (uEx pm (.mul V (.add P1 (.mul H PI))))
      (vPlainEx ρa ρb (.add R1 H))).eval env =
      (centerPlain (fun j => derivRows (rows j)) (pm : ℝ) ρa ρb).Z (v * (P₁ + h * π)) (ρ₁ + h) i := by
    change horner ((derivRows (rows i)).map (rowV ((vPlainEx ρa ρb (.add R1 H)).eval env)))
        ((uEx pm (.mul V (.add P1 (.mul H PI)))).eval env) =
      horner ((derivRows (rows i)).map (rowV (2 * (ρ₁ + h - ρa) / (ρb - ρa) - 1)))
        (v * (P₁ + h * π) * (2 / (pm : ℝ)) + -1)
    rw [uEx_eval, vPlainEx_eval _ _ _ _ hab]
    simp only [Ex.eval, e1, e2, e3, e4, e5]
  change PI.eval env * ((2 / pm : ℚ) : ℝ) * (Ex.hz (derivRows (rows i))
      (uEx pm (.mul V (.add P1 (.mul H PI)))) (vPlainEx ρa ρb (.add R1 H))).eval env +
    P1.eval env * ((2 / pm : ℚ) : ℝ) * (zwEx (derivRows (rows i)) pm ρa ρb R1 H P1 PI V).eval env = _
  rw [hz, hw, e3, e4]
  push_cast
  field_simp
  ring

end Eval

/-- **The `ZA0` coordinate** `(Z(0, ρ₁ + h) − Z(0, ρ₁))/h` of `centerPlain rows` as an exact
divided difference (`h = 0` allowed). -/
def zaEx (rows : List (List ℚ)) (ρa ρb : ℚ) (R1 H : Ex) : Ex :=
  .mul (.rat (2 / (ρb - ρa)))
    (ddVEx rows (.rat (-1)) (vPlainEx ρa ρb R1) (vPlainEx ρa ρb (.add R1 H)))

theorem zaEx_eval {m : ℕ} (rows : Fin m → List (List ℚ)) (i : Fin m) {pmax ρa' ρb' : ℝ} {ρa ρb : ℚ}
    {R1 H : Ex} {env : List ℝ} {ρ₁ h : ℝ} (hpm : pmax ≠ 0) (ha : ρa' = ρa) (hb : ρb' = ρb)
    (hab : ρb - ρa ≠ 0) (e1 : R1.eval env = ρ₁) (e2 : H.eval env = h) (hh : h ≠ 0) :
    (zaEx (rows i) ρa ρb R1 H).eval env =
      ((centerPlain rows pmax ρa' ρb').Z 0 (ρ₁ + h) i - (centerPlain rows pmax ρa' ρb').Z 0 ρ₁ i) / h := by
  subst ha hb
  have hab' : (ρb : ℝ) - ρa ≠ 0 := by exact_mod_cast hab
  rw [centerPlain_dd rows pmax ρa ρb i (a := 0) (b := 1) hh hpm hab' (by ring) (by ring)]
  change ((2 / (ρb - ρa) : ℚ) : ℝ) * (ddVEx (rows i) _ _ _).eval env = _
  rw [ddVEx_eval, vPlainEx_eval _ _ _ _ hab, vPlainEx_eval _ _ _ _ hab]
  have hu : (Ex.rat (-1)).eval env = 0 * (2 / pmax) + -1 := by
    change ((-1 : ℚ) : ℝ) = _; push_cast; ring
  rw [hu]
  simp only [Ex.eval, e1, e2]
  push_cast
  ring

/-! ## 3. Goal shapes and glue -/

/-- The goal of a symmetric pair tube on the box env `[ρ₁, h, P₁, π, v, ηe₀, ηe₁, ηW₀, ηW₁, ηw₀, ηw₁]`:
the two `ZwQS` and the two `ZwQS'` coordinates bound in front of `core`. -/
def pairGoalS (rows : Fin 4 → List (List ℚ)) (pm ρa ρb : ℚ) (core : Goal) : Goal :=
  .lett (zwEx (rows 0) pm ρa ρb (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    (.lett (zwEx (rows 1) pm ρa ρb (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      (.lett (zpEx (rows 0) pm ρa ρb (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
        (.lett (zpEx (rows 1) pm ρa ρb (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) core)))

/-- The goal of an asymmetric pair tube on `[ρ₁, h, P₁, π, v, ηe₀..₂, ηW₀..₂, ηw₀..₂]`. -/
def pairGoalA (rows : Fin 6 → List (List ℚ)) (pm ρa ρb : ℚ) (core : Goal) : Goal :=
  .lett (zwEx (rows 0) pm ρa ρb (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))
    (.lett (zwEx (rows 1) pm ρa ρb (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
      (.lett (zwEx (rows 2) pm ρa ρb (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
        (.lett (zpEx (rows 0) pm ρa ρb (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
          (.lett (zpEx (rows 1) pm ρa ρb (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
            (.lett (zpEx (rows 2) pm ρa ρb (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)) core)))))

/-- **Glue (S)**: the kernel check of `pairGoalS rows … core` on the closed box gives `Q` on the
field's set, provided `core` (with the divided differences in front of the box env) gives `Q`
at the cube points `δ = (θ/2) η`. -/
theorem pairS_of (rows : Fin 4 → List (List ℚ)) {pmax ρa' ρb' : ℝ} {pm ρa ρb : ℚ}
    (hpm : pmax = pm) (ha : ρa' = ρa) (hb : ρb' = ρb) (hpm0 : pm ≠ 0) (hab : ρb - ρa ≠ 0)
    (a b hmax qlo qhi πlo πhi θ₁ θ : ℝ) (core : Goal)
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → (Fin 2 → ℝ) → Prop)
    (hcore : ∀ (ρ₁ h P₁ π v : ℝ) (ηe ηW ηw : Fin 2 → ℝ),
      core.holds [ZwQS' (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 1,
        ZwQS' (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 0,
        ZwQS (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 1,
        ZwQS (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 0,
        ρ₁, h, P₁, π, v, ηe 0, ηe 1, ηW 0, ηW 1, ηw 0, ηw 1] →
      Q ρ₁ h P₁ π v (fun i => θ₁ / 2 * ηe i) (fun i => θ₁ / 2 * ηW i) (fun i => θ / 2 * ηw i))
    (H : ∀ ρ₁ h P₁ π v e0 e1 W0 W1 w0 w1 : ℝ, ρ₁ ∈ Icc a b → h ∈ Icc 0 hmax →
      P₁ ∈ Icc qlo qhi → π ∈ Icc πlo πhi → v ∈ Icc (0 : ℝ) 1 → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → W0 ∈ Icc (-1 : ℝ) 1 → W1 ∈ Icc (-1 : ℝ) 1 → w0 ∈ Icc (-1 : ℝ) 1 →
      w1 ∈ Icc (-1 : ℝ) 1 →
      (pairGoalS rows pm ρa ρb core).holds [ρ₁, h, P₁, π, v, e0, e1, W0, W1, w0, w1]) :
    ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc qlo qhi, ∀ π ∈ Icc πlo πhi,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 2 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) → Q ρ₁ h P₁ π v δe δW δw := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw
  have hh0 : h ≠ 0 := hh.1.ne'
  have key := H ρ₁ h P₁ π v (δe 0 / (θ₁ / 2)) (δe 1 / (θ₁ / 2)) (δW 0 / (θ₁ / 2))
    (δW 1 / (θ₁ / 2)) (δw 0 / (θ / 2)) (δw 1 / (θ / 2)) hρ ⟨hh.1.le, hh.2⟩ hP hπ hv
    (cube_eta (he 0)).1 (cube_eta (he 1)).1 (cube_eta (hW 0)).1 (cube_eta (hW 1)).1
    (cube_eta (hw 0)).1 (cube_eta (hw 1)).1
  set c := centerPlain rows pmax ρa' ρb' with hc
  set env : List ℝ := [ρ₁, h, P₁, π, v, δe 0 / (θ₁ / 2), δe 1 / (θ₁ / 2), δW 0 / (θ₁ / 2),
    δW 1 / (θ₁ / 2), δw 0 / (θ / 2), δw 1 / (θ / 2)] with henv
  have e0 : (zwEx (rows 0) pm ρa ρb (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).eval env =
      ZwQS c ρ₁ h P₁ π v 0 :=
    zwEx_eval rows 0 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e1 : (zwEx (rows 1) pm ρa ρb (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).eval
      (ZwQS c ρ₁ h P₁ π v 0 :: env) = ZwQS c ρ₁ h P₁ π v 1 :=
    zwEx_eval rows 1 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e2 : (zpEx (rows 0) pm ρa ρb (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).eval
      (ZwQS c ρ₁ h P₁ π v 1 :: ZwQS c ρ₁ h P₁ π v 0 :: env) = ZwQS' c ρ₁ h P₁ π v 0 :=
    zpEx_eval rows 0 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e3 : (zpEx (rows 1) pm ρa ρb (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)).eval
      (ZwQS' c ρ₁ h P₁ π v 0 :: ZwQS c ρ₁ h P₁ π v 1 :: ZwQS c ρ₁ h P₁ π v 0 :: env) =
      ZwQS' c ρ₁ h P₁ π v 1 :=
    zpEx_eval rows 1 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have key2 : core.holds (ZwQS' c ρ₁ h P₁ π v 1 :: ZwQS' c ρ₁ h P₁ π v 0 ::
      ZwQS c ρ₁ h P₁ π v 1 :: ZwQS c ρ₁ h P₁ π v 0 :: env) := by
    have k := key
    simp only [pairGoalS, Goal.holds] at k
    rw [e0, e1, e2, e3] at k
    exact k
  have q : Q ρ₁ h P₁ π v (fun i => θ₁ / 2 * (δe i / (θ₁ / 2))) (fun i => θ₁ / 2 * (δW i / (θ₁ / 2)))
      (fun i => θ / 2 * (δw i / (θ / 2))) :=
    hcore ρ₁ h P₁ π v (fun i => δe i / (θ₁ / 2)) (fun i => δW i / (θ₁ / 2))
      (fun i => δw i / (θ / 2)) key2
  have fe : (fun i => θ₁ / 2 * (δe i / (θ₁ / 2))) = δe := funext fun i => (cube_eta (he i)).2
  have fW : (fun i => θ₁ / 2 * (δW i / (θ₁ / 2))) = δW := funext fun i => (cube_eta (hW i)).2
  have fw : (fun i => θ / 2 * (δw i / (θ / 2))) = δw := funext fun i => (cube_eta (hw i)).2
  rwa [fe, fW, fw] at q

/-- **Glue (A)**, as `pairS_of`. -/
theorem pairA_of (rows : Fin 6 → List (List ℚ)) {pmax ρa' ρb' : ℝ} {pm ρa ρb : ℚ}
    (hpm : pmax = pm) (ha : ρa' = ρa) (hb : ρb' = ρb) (hpm0 : pm ≠ 0) (hab : ρb - ρa ≠ 0)
    (a b hmax qlo qhi πlo πhi θ₁ θ : ℝ) (core : Goal)
    (Q : ℝ → ℝ → ℝ → ℝ → ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop)
    (hcore : ∀ (ρ₁ h P₁ π v : ℝ) (ηe ηW ηw : Fin 3 → ℝ),
      core.holds [ZwQA' (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 2,
        ZwQA' (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 1,
        ZwQA' (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 0,
        ZwQA (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 2,
        ZwQA (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 1,
        ZwQA (centerPlain rows pmax ρa' ρb') ρ₁ h P₁ π v 0,
        ρ₁, h, P₁, π, v, ηe 0, ηe 1, ηe 2, ηW 0, ηW 1, ηW 2, ηw 0, ηw 1, ηw 2] →
      Q ρ₁ h P₁ π v (fun i => θ₁ / 2 * ηe i) (fun i => θ₁ / 2 * ηW i) (fun i => θ / 2 * ηw i))
    (H : ∀ ρ₁ h P₁ π v e0 e1 e2 W0 W1 W2 w0 w1 w2 : ℝ, ρ₁ ∈ Icc a b → h ∈ Icc 0 hmax →
      P₁ ∈ Icc qlo qhi → π ∈ Icc πlo πhi → v ∈ Icc (0 : ℝ) 1 → e0 ∈ Icc (-1 : ℝ) 1 →
      e1 ∈ Icc (-1 : ℝ) 1 → e2 ∈ Icc (-1 : ℝ) 1 → W0 ∈ Icc (-1 : ℝ) 1 → W1 ∈ Icc (-1 : ℝ) 1 →
      W2 ∈ Icc (-1 : ℝ) 1 → w0 ∈ Icc (-1 : ℝ) 1 → w1 ∈ Icc (-1 : ℝ) 1 → w2 ∈ Icc (-1 : ℝ) 1 →
      (pairGoalA rows pm ρa ρb core).holds
        [ρ₁, h, P₁, π, v, e0, e1, e2, W0, W1, W2, w0, w1, w2]) :
    ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc 0 hmax, ∀ P₁ ∈ Icc qlo qhi, ∀ π ∈ Icc πlo πhi,
      ∀ v ∈ Icc (0 : ℝ) 1, ∀ δe δW δw : Fin 3 → ℝ, (∀ i, |δe i| ≤ θ₁ / 2) →
      (∀ i, |δW i| ≤ θ₁ / 2) → (∀ i, |δw i| ≤ θ / 2) → Q ρ₁ h P₁ π v δe δW δw := by
  intro ρ₁ hρ h hh P₁ hP π hπ v hv δe δW δw he hW hw
  have hh0 : h ≠ 0 := hh.1.ne'
  have key := H ρ₁ h P₁ π v (δe 0 / (θ₁ / 2)) (δe 1 / (θ₁ / 2)) (δe 2 / (θ₁ / 2))
    (δW 0 / (θ₁ / 2)) (δW 1 / (θ₁ / 2)) (δW 2 / (θ₁ / 2)) (δw 0 / (θ / 2)) (δw 1 / (θ / 2))
    (δw 2 / (θ / 2)) hρ ⟨hh.1.le, hh.2⟩ hP hπ hv
    (cube_eta (he 0)).1 (cube_eta (he 1)).1 (cube_eta (he 2)).1 (cube_eta (hW 0)).1
    (cube_eta (hW 1)).1 (cube_eta (hW 2)).1 (cube_eta (hw 0)).1 (cube_eta (hw 1)).1
    (cube_eta (hw 2)).1
  set c := centerPlain rows pmax ρa' ρb' with hc
  set env : List ℝ := [ρ₁, h, P₁, π, v, δe 0 / (θ₁ / 2), δe 1 / (θ₁ / 2), δe 2 / (θ₁ / 2),
    δW 0 / (θ₁ / 2), δW 1 / (θ₁ / 2), δW 2 / (θ₁ / 2), δw 0 / (θ / 2), δw 1 / (θ / 2),
    δw 2 / (θ / 2)] with henv
  have e0 : (zwEx (rows 0) pm ρa ρb (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).eval env =
      ZwQA c ρ₁ h P₁ π v 0 :=
    zwEx_eval rows 0 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e1 : (zwEx (rows 1) pm ρa ρb (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).eval
      (ZwQA c ρ₁ h P₁ π v 0 :: env) = ZwQA c ρ₁ h P₁ π v 1 :=
    zwEx_eval rows 1 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e2 : (zwEx (rows 2) pm ρa ρb (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).eval
      (ZwQA c ρ₁ h P₁ π v 1 :: ZwQA c ρ₁ h P₁ π v 0 :: env) = ZwQA c ρ₁ h P₁ π v 2 :=
    zwEx_eval rows 2 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e3 : (zpEx (rows 0) pm ρa ρb (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)).eval
      (ZwQA c ρ₁ h P₁ π v 2 :: ZwQA c ρ₁ h P₁ π v 1 :: ZwQA c ρ₁ h P₁ π v 0 :: env) =
      ZwQA' c ρ₁ h P₁ π v 0 :=
    zpEx_eval rows 0 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e4 : (zpEx (rows 1) pm ρa ρb (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)).eval
      (ZwQA' c ρ₁ h P₁ π v 0 :: ZwQA c ρ₁ h P₁ π v 2 :: ZwQA c ρ₁ h P₁ π v 1 ::
        ZwQA c ρ₁ h P₁ π v 0 :: env) = ZwQA' c ρ₁ h P₁ π v 1 :=
    zpEx_eval rows 1 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have e5 : (zpEx (rows 2) pm ρa ρb (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).eval
      (ZwQA' c ρ₁ h P₁ π v 1 :: ZwQA' c ρ₁ h P₁ π v 0 :: ZwQA c ρ₁ h P₁ π v 2 ::
        ZwQA c ρ₁ h P₁ π v 1 :: ZwQA c ρ₁ h P₁ π v 0 :: env) = ZwQA' c ρ₁ h P₁ π v 2 :=
    zpEx_eval rows 2 hpm ha hb hpm0 hab rfl rfl rfl rfl rfl hh0
  have key2 : core.holds (ZwQA' c ρ₁ h P₁ π v 2 :: ZwQA' c ρ₁ h P₁ π v 1 ::
      ZwQA' c ρ₁ h P₁ π v 0 :: ZwQA c ρ₁ h P₁ π v 2 :: ZwQA c ρ₁ h P₁ π v 1 ::
      ZwQA c ρ₁ h P₁ π v 0 :: env) := by
    have k := key
    simp only [pairGoalA, Goal.holds] at k
    rw [e0, e1, e2, e3, e4, e5] at k
    exact k
  have q : Q ρ₁ h P₁ π v (fun i => θ₁ / 2 * (δe i / (θ₁ / 2))) (fun i => θ₁ / 2 * (δW i / (θ₁ / 2)))
      (fun i => θ / 2 * (δw i / (θ / 2))) :=
    hcore ρ₁ h P₁ π v (fun i => δe i / (θ₁ / 2)) (fun i => δW i / (θ₁ / 2))
      (fun i => δw i / (θ / 2)) key2
  have fe : (fun i => θ₁ / 2 * (δe i / (θ₁ / 2))) = δe := funext fun i => (cube_eta (he i)).2
  have fW : (fun i => θ₁ / 2 * (δW i / (θ₁ / 2))) = δW := funext fun i => (cube_eta (hW i)).2
  have fw : (fun i => θ / 2 * (δw i / (θ / 2))) = δw := funext fun i => (cube_eta (hw i)).2
  rwa [fe, fW, fw] at q

/-! ## 4. Atom helpers -/

theorem absle_of {x L : ℝ} (h : 0 < L - x ∧ 0 < L + x) : |x| ≤ L :=
  abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩

theorem fin2_all (P : Fin 2 → Fin 2 → Prop) (h00 : P 0 0) (h01 : P 0 1) (h10 : P 1 0)
    (h11 : P 1 1) : ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem fin3_all (P : Fin 3 → Fin 3 → Prop) (h00 : P 0 0) (h01 : P 0 1) (h02 : P 0 2)
    (h10 : P 1 0) (h11 : P 1 1) (h12 : P 1 2) (h20 : P 2 0) (h21 : P 2 1) (h22 : P 2 2) :
    ∀ i j, P i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end RevealingRR.CertCheck.RBLib
