import RevealingRR.CertCheckFamChart

/-!
# CertCheckFamDD: exact divided differences for the kernel checker (root-box fields)

The root-box certificate
(`RootBoxDataCert.lean`, `RootBox.Data_rootbox.Certificate`) quantifies over pairs `ρ₁ < ρ₁ + h`
with `h ∈ (0, h_max]` and divides by `h`: `ZwQS`, `ZwQA` (the `w` centre), `ZA0`, the extraction
fields `ext_N`, `ext_I` (`PiDD`), the pair residual `hwS`/`hwA`. Ball or affine arithmetic cannot
evaluate `(f(x + h w) − f(x))/h` near `h = 0`. Route chosen here (no new `Ex` node, so
`CertCheck.lean` is unchanged): the **exact divided difference of a Horner polynomial**, as an
`Ex` built from the existing constructors, with `h = 0` included in the checked box.

* `hornerDD L x y` (`horner L y − horner L x = (y − x) · hornerDD L x y`, `horner_sub_dd`);
* bivariate: `ev2 rows u' v' − ev2 rows u v = (u' − u) · ddU + (v' − v) · ddV` (`ev2_sub_dd`);
* the `Ex` builders `ddUEx`, `ddVEx` (by the recursors; `.hz` of the row tails) with
  `ddUEx_eval`, `ddVEx_eval`: their real value is `ddU`, `ddV`;
* `centerPlain_dd`: the divided difference of a `centerPlain` coordinate along `(p, ρ) ↦
  (p + h a, ρ + h b)` is `a (2/p_max) ddU + b (2/(ρ_b − ρ_a)) ddV` (`h ≠ 0`); this covers `ZwQS`,
  `ZwQA` (`a = v π`, `b = 1`), `ZA0` and `ext_N` (`a = 0`, `b = 1`);
* the field `ext_N` of the root-box certificate: the goal builder `extNGoal` (the `Goal` is a
  Lean term, so `checkGA_sound` applies to it verbatim) and the glue `extN_of`.

Divided differences of the model functions (`PiDD`, `hwS`) are polynomial identities with the
Horner values as atoms (`field_simp; ring`, as `midpointS` in `RootBoxDataCert.lean`); their
`w` inputs are `centerPlain_dd`.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.FamDD

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.Poly RevealingRR.N7bT

/-! ## 1. Horner divided differences -/

/-- The divided difference of a Horner polynomial between `x` and `y`. -/
noncomputable def hornerDD : List ℝ → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | _ :: as, x, y => horner as y + x * hornerDD as x y

theorem horner_sub_dd : ∀ (L : List ℝ) (x y : ℝ), horner L y - horner L x = (y - x) * hornerDD L x y
  | [], x, y => by simp [horner, hornerDD]
  | a :: as, x, y => by
      have ih := horner_sub_dd as x y
      simp only [horner, hornerDD]
      rw [show a + y * horner as y - (a + x * horner as x) =
        (y - x) * horner as y + x * (horner as y - horner as x) by ring, ih]
      ring

/-- The row values of a bivariate polynomial at `v`. -/
noncomputable def rowsAt (rows : List (List ℚ)) (v : ℝ) : List ℝ :=
  rows.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) v

theorem ev2_rowsAt (rows : List (List ℚ)) (u v : ℝ) : ev2 rows u v = horner (rowsAt rows v) u := rfl

/-- The `u`-part of the bivariate divided difference. -/
noncomputable def ddU (rows : List (List ℚ)) (u u' v' : ℝ) : ℝ := hornerDD (rowsAt rows v') u u'

/-- The `v`-part of the bivariate divided difference. -/
noncomputable def ddV (rows : List (List ℚ)) (u v v' : ℝ) : ℝ :=
  horner (rows.map fun r => hornerDD (r.map (fun a : ℚ => (a : ℝ))) v v') u

theorem horner_map_sub (f g : List ℚ → ℝ) (u : ℝ) : ∀ rows : List (List ℚ),
    horner (rows.map f) u - horner (rows.map g) u = horner (rows.map fun r => f r - g r) u
  | [] => by simp [horner]
  | r :: rows => by
      have ih := horner_map_sub f g u rows
      simp only [List.map_cons, horner]
      rw [← ih]; ring

theorem horner_map_mul (c : ℝ) (f : List ℚ → ℝ) (u : ℝ) : ∀ rows : List (List ℚ),
    horner (rows.map fun r => c * f r) u = c * horner (rows.map f) u
  | [] => by simp [horner]
  | r :: rows => by
      have ih := horner_map_mul c f u rows
      simp only [List.map_cons, horner]
      rw [ih]; ring

/-- **The bivariate divided-difference identity.** -/
theorem ev2_sub_dd (rows : List (List ℚ)) (u v u' v' : ℝ) :
    ev2 rows u' v' - ev2 rows u v = (u' - u) * ddU rows u u' v' + (v' - v) * ddV rows u v v' := by
  have h1 : ev2 rows u' v' - ev2 rows u v' = (u' - u) * ddU rows u u' v' := by
    rw [ev2_rowsAt, ev2_rowsAt, horner_sub_dd]; rfl
  have h2 : ev2 rows u v' - ev2 rows u v = (v' - v) * ddV rows u v v' := by
    rw [ev2_rowsAt, ev2_rowsAt, rowsAt, rowsAt, horner_map_sub, ddV, ← horner_map_mul]
    congr 1
    congr 1
    funext r
    exact horner_sub_dd _ v v'
  linarith

/-! ## 2. The divided differences as `Ex` (existing constructors) -/

/-- Horner in `U` of a list of expressions. -/
def hornerEx (es : List Ex) (U : Ex) : Ex :=
  List.rec (motive := fun _ => Ex) .zero (fun e _ ih => .add e (.mul U ih)) es

theorem hornerEx_eval (U : Ex) (env : List ℝ) : ∀ es : List Ex,
    (hornerEx es U).eval env = horner (es.map fun e => e.eval env) (U.eval env)
  | [] => rfl
  | e :: es => by
      have ih := hornerEx_eval U env es
      change e.eval env + U.eval env * (hornerEx es U).eval env = _
      rw [ih]; rfl

/-- The divided difference of one row (a `v`-polynomial) between `V` and `V'`. -/
def rowDDEx (r : List ℚ) (V V' : Ex) : Ex :=
  List.rec (motive := fun _ => Ex) .zero (fun _ as ih => .add (.hz [as] .zero V') (.mul V ih)) r

theorem rowDDEx_eval (V V' : Ex) (env : List ℝ) : ∀ r : List ℚ,
    (rowDDEx r V V').eval env = hornerDD (r.map (fun a : ℚ => (a : ℝ))) (V.eval env) (V'.eval env)
  | [] => rfl
  | _ :: as => by
      have ih := rowDDEx_eval V V' env as
      change horner ([as].map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (V'.eval env)) 0 +
        V.eval env * (rowDDEx as V V').eval env = _
      rw [ih]
      simp [horner, hornerDD]

/-- **`ddV` as an expression.** -/
def ddVEx (rows : List (List ℚ)) (U V V' : Ex) : Ex :=
  hornerEx (rows.map fun r => rowDDEx r V V') U

theorem ddVEx_eval (rows : List (List ℚ)) (U V V' : Ex) (env : List ℝ) :
    (ddVEx rows U V V').eval env = ddV rows (U.eval env) (V.eval env) (V'.eval env) := by
  rw [ddVEx, hornerEx_eval, List.map_map, ddV]
  congr 1
  apply List.map_congr_left
  intro r _
  exact rowDDEx_eval V V' env r

/-- **`ddU` as an expression** (the tails of the rows, `.hz` at `(U', V')`). -/
def ddUEx (rows : List (List ℚ)) (U U' V' : Ex) : Ex :=
  List.rec (motive := fun _ => Ex) .zero (fun _ rs ih => .add (.hz rs U' V') (.mul U ih)) rows

theorem ddUEx_eval (U U' V' : Ex) (env : List ℝ) : ∀ rows : List (List ℚ),
    (ddUEx rows U U' V').eval env = ddU rows (U.eval env) (U'.eval env) (V'.eval env)
  | [] => rfl
  | _ :: rs => by
      have ih := ddUEx_eval U U' V' env rs
      change horner (rs.map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (V'.eval env))
        (U'.eval env) + U.eval env * (ddUEx rs U U' V').eval env = _
      rw [ih]; rfl

/-! ## 3. Divided differences of `centerPlain` coordinates -/

/-- **The divided difference of a `centerPlain` coordinate** along `p' − p = h a`,
`ρ' − ρ = h b` (`h ≠ 0`). -/
theorem centerPlain_dd {m : ℕ} (rows : Fin m → List (List ℚ)) (pmax ρa ρb : ℝ) (i : Fin m)
    {p p' ρ ρ' h a b : ℝ} (hh : h ≠ 0) (hpm : pmax ≠ 0) (hab : ρb - ρa ≠ 0)
    (hp : p' - p = h * a) (hρ : ρ' - ρ = h * b) :
    ((centerPlain rows pmax ρa ρb).Z p' ρ' i - (centerPlain rows pmax ρa ρb).Z p ρ i) / h =
      a * (2 / pmax) * ddU (rows i) (p * (2 / pmax) + -1) (p' * (2 / pmax) + -1)
          (2 * (ρ' - ρa) / (ρb - ρa) - 1) +
        b * (2 / (ρb - ρa)) * ddV (rows i) (p * (2 / pmax) + -1)
          (2 * (ρ - ρa) / (ρb - ρa) - 1) (2 * (ρ' - ρa) / (ρb - ρa) - 1) := by
  change (ev2 (rows i) (p' * (2 / pmax) + -1) (2 * (ρ' - ρa) / (ρb - ρa) - 1) -
    ev2 (rows i) (p * (2 / pmax) + -1) (2 * (ρ - ρa) / (ρb - ρa) - 1)) / h = _
  rw [ev2_sub_dd]
  have e1 : p' * (2 / pmax) + -1 - (p * (2 / pmax) + -1) = h * (a * (2 / pmax)) := by
    rw [show p' * (2 / pmax) + -1 - (p * (2 / pmax) + -1) = (p' - p) * (2 / pmax) by ring, hp]
    ring
  have e2 : 2 * (ρ' - ρa) / (ρb - ρa) - 1 - (2 * (ρ - ρa) / (ρb - ρa) - 1) =
      h * (b * (2 / (ρb - ρa))) := by
    rw [show 2 * (ρ' - ρa) / (ρb - ρa) - 1 - (2 * (ρ - ρa) / (ρb - ρa) - 1) =
      (ρ' - ρ) * (2 / (ρb - ρa)) by field_simp; ring, hρ]
    ring
  rw [e1, e2]
  field_simp

/-! ## 4. The field `ext_N` (root boxes) -/

/-- `v = 2(x − ρ_a)/(ρ_b − ρ_a) − 1` as an expression in `x` (affine, rational coefficients). -/
def vPlainEx (ρa ρb : ℚ) (x : Ex) : Ex :=
  .add (.mul (.rat (2 / (ρb - ρa))) x) (.rat (-1 - 2 * ρa / (ρb - ρa)))

/-- The divided difference at `p = 0` of a `centerPlain` coordinate between `ρ₁ = var 0` and
`ρ₁ + h`, `h = t (b − ρ₁)`, `t = var 1`. -/
def dd0Ex (rows : List (List ℚ)) (ρa ρb b : ℚ) : Ex :=
  .mul (.rat (2 / (ρb - ρa)))
    (ddVEx rows (.rat (-1)) (vPlainEx ρa ρb (.var 0))
      (vPlainEx ρa ρb (.add (.var 0) (.mul (.var 1) (.sub (.rat b) (.var 0))))))

/-- **The goal of `ext_N`** on `ρ₁ ∈ [a, b]`, `t ∈ [0, 1]` (`h = t (b − ρ₁)`, `h = 0`
included): `m + θ_S + θ_A < D_S − D_A < M − θ_S − θ_A`. -/
def extNGoal (rowsS rowsA : List (List ℚ)) (ρaS ρbS ρaA ρbA b m M θS θA : ℚ) : Goal :=
  .and (.pos (.sub (.sub (dd0Ex rowsS ρaS ρbS b) (dd0Ex rowsA ρaA ρbA b)) (.rat (m + θS + θA))))
    (.pos (.sub (.rat (M - θS - θA)) (.sub (dd0Ex rowsS ρaS ρbS b) (dd0Ex rowsA ρaA ρbA b))))

theorem vPlainEx_eval (ρa ρb : ℚ) (x : Ex) (env : List ℝ) (hab : ρb - ρa ≠ 0) :
    (vPlainEx ρa ρb x).eval env = 2 * (x.eval env - ρa) / (ρb - ρa) - 1 := by
  have hab' : ((ρb : ℝ) - ρa) ≠ 0 := by exact_mod_cast hab
  change ((2 / (ρb - ρa) : ℚ) : ℝ) * x.eval env + ((-1 - 2 * ρa / (ρb - ρa) : ℚ) : ℝ) = _
  push_cast
  field_simp
  ring

theorem dd0Ex_eval {m : ℕ} (rows : Fin m → List (List ℚ)) (pmax : ℝ) (i : Fin m) (ρa ρb b : ℚ)
    (hpm : pmax ≠ 0) (hab : ρb - ρa ≠ 0) {ρ₁ t : ℝ} (hh : t * (b - ρ₁) ≠ 0) :
    (dd0Ex (rows i) ρa ρb b).eval [ρ₁, t] =
      ((centerPlain rows pmax ρa ρb).Z 0 (ρ₁ + t * (b - ρ₁)) i -
        (centerPlain rows pmax ρa ρb).Z 0 ρ₁ i) / (t * (b - ρ₁)) := by
  have hab' : ((ρb : ℝ) - ρa) ≠ 0 := by exact_mod_cast hab
  rw [centerPlain_dd rows pmax ρa ρb i (a := 0) (b := 1) hh hpm hab' (by ring) (by ring)]
  change ((2 / (ρb - ρa) : ℚ) : ℝ) * (ddVEx (rows i) _ _ _).eval [ρ₁, t] = _
  rw [ddVEx_eval, vPlainEx_eval _ _ _ _ hab, vPlainEx_eval _ _ _ _ hab]
  have hu : (Ex.rat (-1)).eval [ρ₁, t] = 0 * (2 / pmax) + -1 := by
    change ((-1 : ℚ) : ℝ) = _; push_cast; ring
  rw [hu]
  change ((2 / (ρb - ρa) : ℚ) : ℝ) * ddV (rows i) _ (2 * (ρ₁ - ρa) / (ρb - ρa) - 1)
    (2 * (ρ₁ + t * ((b : ℝ) - ρ₁) - ρa) / (ρb - ρa) - 1) = _
  push_cast
  ring

/-- **The field `ext_N`** (`RootBox.Data_rootbox.Certificate.ext_N`; Proposition 8 `nprop:alleq`,
N1) from the kernel-checked goal `extNGoal` on `ρ₁ ∈ [a, b]`, `t ∈ [0, 1]`. -/
theorem extN_of {mS mA : ℕ} (rowsS : Fin mS → List (List ℚ)) (rowsA : Fin mA → List (List ℚ))
    (iS : Fin mS) (iA : Fin mA) (pS pA a b m M θS θA ρaS ρbS ρaA ρbA : ℝ)
    (qρaS qρbS qρaA qρbA qb qm qM qθS qθA : ℚ)
    (hpS : pS ≠ 0) (hpA : pA ≠ 0) (habS : qρbS - qρaS ≠ 0) (habA : qρbA - qρaA ≠ 0)
    (hρaS : ρaS = qρaS) (hρbS : ρbS = qρbS) (hρaA : ρaA = qρaA) (hρbA : ρbA = qρbA)
    (hb : b = qb) (hm : m = qm) (hM : M = qM) (hθS : θS = qθS) (hθA : θA = qθA)
    (H : ∀ ρ₁ t : ℝ, ρ₁ ∈ Icc a b → t ∈ Icc (0 : ℝ) 1 →
      (extNGoal (rowsS iS) (rowsA iA) qρaS qρbS qρaA qρbA qb qm qM qθS qθA).holds [ρ₁, t]) :
    ∀ ρ₁ ∈ Icc a b, ∀ h ∈ Ioc (0 : ℝ) (b - ρ₁),
      m + θS + θA ≤ ((centerPlain rowsS pS ρaS ρbS).Z 0 (ρ₁ + h) iS -
          (centerPlain rowsS pS ρaS ρbS).Z 0 ρ₁ iS) / h -
        ((centerPlain rowsA pA ρaA ρbA).Z 0 (ρ₁ + h) iA -
          (centerPlain rowsA pA ρaA ρbA).Z 0 ρ₁ iA) / h ∧
      ((centerPlain rowsS pS ρaS ρbS).Z 0 (ρ₁ + h) iS -
          (centerPlain rowsS pS ρaS ρbS).Z 0 ρ₁ iS) / h -
        ((centerPlain rowsA pA ρaA ρbA).Z 0 (ρ₁ + h) iA -
          (centerPlain rowsA pA ρaA ρbA).Z 0 ρ₁ iA) / h + θS + θA ≤ M := by
  subst hρaS hρbS hρaA hρbA hm hM hθS hθA
  intro ρ₁ hρ h hh
  have hbρ : 0 < b - ρ₁ := hh.1.trans_le hh.2
  set t := h / (b - ρ₁) with ht_def
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hh.1.le hbρ.le, (div_le_one hbρ).2 hh.2⟩
  have hht : h = t * (b - ρ₁) := by rw [ht_def]; field_simp
  have hne : t * ((qb : ℝ) - ρ₁) ≠ 0 := by rw [← hb, ← hht]; exact hh.1.ne'
  obtain ⟨g1, g2⟩ := H ρ₁ t hρ ht
  change 0 < (dd0Ex (rowsS iS) qρaS qρbS qb).eval [ρ₁, t] -
      (dd0Ex (rowsA iA) qρaA qρbA qb).eval [ρ₁, t] - ((qm + qθS + qθA : ℚ) : ℝ) at g1
  change 0 < ((qM - qθS - qθA : ℚ) : ℝ) - ((dd0Ex (rowsS iS) qρaS qρbS qb).eval [ρ₁, t] -
      (dd0Ex (rowsA iA) qρaA qρbA qb).eval [ρ₁, t]) at g2
  rw [dd0Ex_eval rowsS pS iS _ _ _ hpS habS hne, dd0Ex_eval rowsA pA iA _ _ _ hpA habA hne,
    ← hb, ← hht] at g1 g2
  push_cast at g1 g2
  constructor <;> linarith

end RevealingRR.CertCheck.FamDD
