import RevealingRR.CertCheckFamDD
import RevealingRR.CertCheckAA
import RevealingRR.RootBoxInterface

/-!
# CertCheckRBBridgeLib: the `q`-side fields of the root boxes (bridges, limit gaps) as affine goals

The fields `SN_bridge`, `AN_bridge`,
`AI_bridge` (`RootBox.BridgeQS`, `BridgeQA`) and
`SN_critPair`, `AN_critPair`, `AI_critPair` (`RootBox.CritPairQS`, `CritPairQA`) of
`RootBox.Data_rootbox.Certificate` (`RootBoxDataCert.lean`; closed forms in `q`, Proposition 8 `nprop:alleq`,
N1, N3, `nlem:singleCrossing`).

Instead of Sturm counts and the mean value theorem, everything here is an **exact
divided difference** of a rational function of `q` (`ratDDEx`, with `q₁ = q₂` in the checked box)
and a kernel-checked affine goal:

* **bridge (i)**: on `[0, q_lo]` and `[q_hi, 1]` the sign of a polynomial: `(1 − q²)(1 − 3q²) −
  c · 2q(1 + q − q²)` (S, the sign of `ρ_S(q) − c`), resp. `P_c(q) = D² Q_q(K(q) − c)` (A,
  `Q_q(y) = y² − 2(1 + M)y + 2M`, `D = 2q(1 + q − q²)`); then algebra: `Q_q(y) = (y − x)(y + x − 2 −
  2M)` at a root `x ∈ (0, 1)` (`quad_lt_of_neg`, `quad_gt_of_pos`) and `K ≤ M` (`Kq_le_Mq`);
* **the A curve** on `[q_lo, q_hi]`: the root `x ∈ (0, 1)` is localised to
  `|x − (x₀ + x₁ q)| ≤ ε` by the signs of `Q_q(x₀ + x₁ q ∓ ε)` (`locA_of`); the A goals run over
  `(q₁, s₁, q₂, s₂)` with `x_k = x₀ + x₁ q_k + s_k`, `s_k ∈ [−ε, ε]`;
* **bridge (ii)**: `Dρ = (ρ₂ − ρ₁)/(q₂ − q₁)` exactly (`ratDDEx`; for A, `ρ = K − x` and
  `(x₂ − x₁)/(q₂ − q₁) = 2 DD(M)(x₁ − 1)/(x₁ + x₂ − 2 − 2M₂)`, `dxEx_eval`); the goal
  `1/Dρ ∈ (π_lo, π_hi)` (`piGoal`);
* **`CritPair`**: with `v = 1` the summand `i` is
  `[DD e*ᵢ − (2/p_max) ddUᵢ − (2/(ρ_b − ρ_a)) ddVᵢ · Dρ]/Dρ` (`gapEx_eval`: `FamDD.centerPlain_dd`
  with `h = q₂ − q₁`, `a = 1`, `b = Dρ`); the goal `θ² − Σᵢ (…)² > 0`.

The goals are Lean terms built here (`critPairGoalS`, …), so `checkGA_sound` applies to them
verbatim. The glue theorems `bridgeQS_of`, `bridgeQA_of`, `critPairQS_of`, `critPairQA_of` turn the
kernel checks into the fields. No kernel computation here.
-/

set_option autoImplicit false

namespace RevealingRR.CertCheck.RBBridgeLib

open Set RevealingRR.Tube RevealingRR.CertCheck RevealingRR.CertCheck.FamDD RevealingRR.RootBox

/-- A rational coefficient list evaluated at a real point (Horner). -/
local notation "H[" p "]" => horner (List.map (fun a : ℚ => (a : ℝ)) p)

/-! ## 1. Coefficient lists (closed forms in `q`) -/

/-- `1 − q²`. -/
def cE1 : List ℚ := [1, 0, -1]
/-- `1 + q − q²`. -/
def cD1 : List ℚ := [1, 1, -1]
/-- `q (1 − q²)`. -/
def cE0 : List ℚ := [0, 1, 0, -1]
/-- `(1 − q²)(1 − 3q²)`. -/
def cRho : List ℚ := [1, 0, -4, 0, 3]
/-- `2q (1 + q − q²)`. -/
def cDen : List ℚ := [0, 2, 2, -2]
/-- `(1 − q²)²`. -/
def cK : List ℚ := [1, 0, -2, 0, 1]
/-- `1 − q⁴`. -/
def cM : List ℚ := [1, 0, 0, 0, -1]

theorem H_cE1 (q : ℝ) : H[cE1] q = 1 - q ^ 2 := by
  simp only [cE1, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_zero, Rat.cast_neg]
  ring

theorem H_cD1 (q : ℝ) : H[cD1] q = 1 + q - q ^ 2 := by
  simp only [cD1, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_neg]
  ring

theorem H_cE0 (q : ℝ) : H[cE0] q = q * (1 - q ^ 2) := by
  simp only [cE0, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_zero, Rat.cast_neg]
  ring

theorem H_cRho (q : ℝ) : H[cRho] q = (1 - q ^ 2) * (1 - 3 * q ^ 2) := by
  simp only [cRho, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_zero, Rat.cast_neg,
    Rat.cast_ofNat]
  ring

theorem H_cDen (q : ℝ) : H[cDen] q = 2 * q * (1 + q - q ^ 2) := by
  simp only [cDen, List.map_cons, List.map_nil, horner, Rat.cast_zero, Rat.cast_neg,
    Rat.cast_ofNat]
  ring

theorem H_cK (q : ℝ) : H[cK] q = (1 - q ^ 2) ^ 2 := by
  simp only [cK, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_zero, Rat.cast_neg,
    Rat.cast_ofNat]
  ring

theorem H_cM (q : ℝ) : H[cM] q = 1 - q ^ 4 := by
  simp only [cM, List.map_cons, List.map_nil, horner, Rat.cast_one, Rat.cast_zero, Rat.cast_neg]
  ring

theorem E1q_eq (q : ℝ) : E1q q = H[cE1] q / H[cD1] q := by rw [H_cE1, H_cD1]; rfl

theorem qE1q_eq (q : ℝ) : q * E1q q = H[cE0] q / H[cD1] q := by
  rw [H_cE0, H_cD1]; unfold E1q; ring

theorem rhoSq_eq (q : ℝ) : rhoSq q = H[cRho] q / H[cDen] q := by rw [H_cRho, H_cDen]; rfl

theorem Kq_eq (q : ℝ) : Kq q = H[cK] q / H[cDen] q := by rw [H_cK, H_cDen]; rfl

theorem Mq_eq (q : ℝ) : Mq q = H[cM] q / H[cDen] q := by rw [H_cM, H_cDen]; rfl

theorem d1_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < H[cD1] q := by rw [H_cD1]; nlinarith

theorem den_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < H[cDen] q := by
  rw [H_cDen]; have : 0 < 1 + q - q ^ 2 := by nlinarith
  positivity

theorem Mq_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : 0 < Mq q := by
  rw [Mq_eq, H_cM]
  have : q ^ 4 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  exact div_pos (by linarith) (den_pos h0 h1)

theorem Kq_le_Mq {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : Kq q ≤ Mq q := by
  rw [Kq_eq, Mq_eq, H_cK, H_cM]
  apply div_le_div_of_nonneg_right _ (den_pos h0 h1).le
  have h2 : 0 ≤ q ^ 2 * (1 - q ^ 2) := mul_nonneg (sq_nonneg q) (by nlinarith)
  nlinarith [h2]

/-! ## 2. Builders (all `Ex`/`Goal` terms) -/

/-- `H[p] X`. -/
def polyEx (p : List ℚ) (X : Ex) : Ex := .hz [p] .zero X

/-- `H[N] X / H[D] X`. -/
def ratEx (N D : List ℚ) (X : Ex) : Ex := .div (polyEx N X) (polyEx D X)

/-- **The exact divided difference of `N/D` between `X` and `Y`**:
`(ddN · D(X) − N(X) · ddD)/(D(X) D(Y))` (`FamDD.rowDDEx`; `X = Y` allowed). -/
def ratDDEx (N D : List ℚ) (X Y : Ex) : Ex :=
  .div (.sub (.mul (rowDDEx N X Y) (polyEx D X)) (.mul (polyEx N X) (rowDDEx D X Y)))
    (.mul (polyEx D X) (polyEx D Y))

/-- `u = X · (2/p_max) − 1`. -/
def uEx (qpm : ℚ) (X : Ex) : Ex := .add (.mul X (.rat (2 / qpm))) (.rat (-1))

/-- The divided difference along the curve, over `q₂ − q₁`, of a `centerPlain` coordinate:
`(2/p_max) ddU + (2/(ρ_b − ρ_a)) ddV · Dρ`. -/
def zDDEx (rows : List (List ℚ)) (qpm qρa qρb : ℚ) (X1 X2 R1 R2 Dρ : Ex) : Ex :=
  .add (.mul (.rat (2 / qpm)) (ddUEx rows (uEx qpm X1) (uEx qpm X2) (vPlainEx qρa qρb R2)))
    (.mul (.mul (.rat (2 / (qρb - qρa)))
      (ddVEx rows (uEx qpm X1) (vPlainEx qρa qρb R1) (vPlainEx qρa qρb R2))) Dρ)

/-- One summand of `CritPair`: `(DD e* − zDD)/Dρ`. -/
def gapEx (rows : List (List ℚ)) (qpm qρa qρb : ℚ) (DDe X1 X2 R1 R2 Dρ : Ex) : Ex :=
  .div (.sub DDe (zDDEx rows qpm qρa qρb X1 X2 R1 R2 Dρ)) Dρ

/-- `1/Dρ ∈ (π_lo, π_hi)` (`Dρ` the variable `0`). -/
def piGoal (qπlo qπhi : ℚ) : Goal :=
  .and (.pos (.sub (.div .one (.var 0)) (.rat qπlo))) (.pos (.sub (.rat qπhi) (.div .one (.var 0))))

/-- S, on `[q₁, q₂]`: the `let`s `ρ₁`, `ρ₂`, `Dρ` (the body sees `[Dρ, ρ₂, ρ₁, q₁, q₂]`). -/
def letsS (k : Goal) : Goal :=
  .lett (ratEx cRho cDen (.var 0)) <| .lett (ratEx cRho cDen (.var 2)) <|
    .lett (ratDDEx cRho cDen (.var 2) (.var 3)) k

/-- Bridge (ii), S, on `[q₁, q₂]`. -/
def bridgeIIGoalS (qπlo qπhi : ℚ) : Goal :=
  .lett (ratDDEx cRho cDen (.var 0) (.var 1)) (piGoal qπlo qπhi)

/-- `CritPairQS`, on `[q₁, q₂]`. -/
def critPairGoalS (rows0 rows1 : List (List ℚ)) (qpm qρa qρb qθ : ℚ) : Goal :=
  letsS <| .pos (.sub (.rat (qθ * qθ))
    (.add (.pow (gapEx rows0 qpm qρa qρb (ratDDEx cE1 cD1 (.var 3) (.var 4)) (.var 3) (.var 4)
        (.var 2) (.var 1) (.var 0)) 2)
      (.pow (gapEx rows1 qpm qρa qρb (ratDDEx cE0 cD1 (.var 3) (.var 4)) (.var 3) (.var 4)
        (.var 2) (.var 1) (.var 0)) 2)))

/-- Bridge (i), S, on `[0, q_lo]`: `ρ_S(q) > b`. -/
def lowGoalS (qb : ℚ) : Goal :=
  .pos (.sub (polyEx cRho (.var 0)) (.mul (.rat qb) (polyEx cDen (.var 0))))

/-- Bridge (i), S, on `[q_hi, 1]`: `ρ_S(q) < a`. -/
def highGoalS (qa : ℚ) : Goal :=
  .pos (.sub (.mul (.rat qa) (polyEx cDen (.var 0))) (polyEx cRho (.var 0)))

/-- `x₀ + x₁ Q + S`. -/
def xhatEx (x0 x1 : ℚ) (Q S : Ex) : Ex := .add (.add (.rat x0) (.mul (.rat x1) Q)) S

/-- `(x₂ − x₁)/(q₂ − q₁)` on the curve: `2 DD(M)(x₁ − 1)/(x₁ + x₂ − 2 − 2M(q₂))`. -/
def dxEx (Q1 Q2 X1 X2 : Ex) : Ex :=
  .div (.mul (.mul (.nat 2) (ratDDEx cM cDen Q1 Q2)) (.sub X1 .one))
    (.sub (.sub (.add X1 X2) (.nat 2)) (.mul (.nat 2) (ratEx cM cDen Q2)))

/-- A, on `[q₁, s₁, q₂, s₂]`: the `let`s `x₁`, `x₂`, `ρ₁`, `ρ₂`, `Dx`, `Dρ` (the body sees
`[Dρ, Dx, ρ₂, ρ₁, x₂, x₁, q₁, s₁, q₂, s₂]`). -/
def letsA (x0 x1 : ℚ) (k : Goal) : Goal :=
  .lett (xhatEx x0 x1 (.var 0) (.var 1)) <|
  .lett (xhatEx x0 x1 (.var 3) (.var 4)) <|
  .lett (.sub (ratEx cK cDen (.var 2)) (.var 1)) <|
  .lett (.sub (ratEx cK cDen (.var 5)) (.var 1)) <|
  .lett (dxEx (.var 4) (.var 6) (.var 3) (.var 2)) <|
  .lett (.sub (ratDDEx cK cDen (.var 5) (.var 7)) (.var 0)) k

/-- Bridge (ii), A. -/
def bridgeIIGoalA (x0 x1 qπlo qπhi : ℚ) : Goal := letsA x0 x1 (piGoal qπlo qπhi)

/-- `CritPairQA`, on `[q₁, s₁, q₂, s₂]`. -/
def critPairGoalA (rows0 rows1 rows2 : List (List ℚ)) (qpm qρa qρb qθ x0 x1 : ℚ) : Goal :=
  letsA x0 x1 <| .pos (.sub (.rat (qθ * qθ))
    (.add (.add
      (.pow (gapEx rows0 qpm qρa qρb (.var 1) (.var 6) (.var 8) (.var 3) (.var 2) (.var 0)) 2)
      (.pow (gapEx rows1 qpm qρa qρb (ratDDEx cE1 cD1 (.var 6) (.var 8)) (.var 6) (.var 8)
        (.var 3) (.var 2) (.var 0)) 2))
      (.pow (gapEx rows2 qpm qρa qρb (ratDDEx cE0 cD1 (.var 6) (.var 8)) (.var 6) (.var 8)
        (.var 3) (.var 2) (.var 0)) 2)))

/-- `Q(y) = y² − 2(1 + M) y + 2M`. -/
def qEx (M Y : Ex) : Ex :=
  .add (.sub (.pow Y 2) (.mul (.mul (.nat 2) (.add .one M)) Y)) (.mul (.nat 2) M)

/-- `c + d · X`. -/
def linEx (c d : ℚ) (X : Ex) : Ex := .add (.rat c) (.mul (.rat d) X)

/-- Localisation of the A root on `[q]`: `Q(x̂ − ε) > 0`, `Q(x̂ + ε) < 0`, `x̂ − ε < 1`. -/
def locGoal (x0 x1 ε : ℚ) : Goal :=
  .lett (ratEx cM cDen (.var 0)) <|
    .and (.pos (qEx (.var 0) (linEx (x0 - ε) x1 (.var 1))))
      (.and (.pos (.neg (qEx (.var 0) (linEx (x0 + ε) x1 (.var 1)))))
        (.pos (.sub .one (linEx (x0 - ε) x1 (.var 1)))))

/-- `P_c = D² Q(K − c)` as a polynomial: `Y² − 2(D + Dn) Y + 2 Dn D`, `Y = (1 − q²)² − c D`. -/
def pcEx (c : ℚ) (X : Ex) : Ex :=
  .add (.sub (.pow (.sub (polyEx cK X) (.mul (.rat c) (polyEx cDen X))) 2)
      (.mul (.mul (.nat 2) (.add (polyEx cDen X) (polyEx cM X)))
        (.sub (polyEx cK X) (.mul (.rat c) (polyEx cDen X)))))
    (.mul (.mul (.nat 2) (polyEx cM X)) (polyEx cDen X))

/-- Bridge (i), A, on `[0, q_lo]`: `P_b < 0`. -/
def lowGoalA (qb : ℚ) : Goal := .pos (.neg (pcEx qb (.var 0)))

/-- Bridge (i), A, on `[q_hi, 1]`: `P_a > 0`. -/
def highGoalA (qa : ℚ) : Goal := .pos (pcEx qa (.var 0))

/-! ## 3. Values -/

theorem holds_lett {x : Ex} {g : Goal} {env : List ℝ} {v : ℝ} (hx : x.eval env = v)
    (h : (Goal.lett x g).holds env) : g.holds (v :: env) := by
  rw [← hx]; exact h

theorem polyEx_eval (p : List ℚ) (X : Ex) (env : List ℝ) :
    (polyEx p X).eval env = H[p] (X.eval env) := by
  change horner ([p].map fun r => horner (r.map (fun a : ℚ => (a : ℝ))) (X.eval env)) 0 = _
  simp [horner]

theorem ratEx_eval (N D : List ℚ) (X : Ex) (env : List ℝ) {x : ℝ} (hX : X.eval env = x) :
    (ratEx N D X).eval env = H[N] x / H[D] x := by
  change (polyEx N X).eval env / (polyEx D X).eval env = _
  rw [polyEx_eval, polyEx_eval, hX]

theorem ratDDEx_eval (N D : List ℚ) (X Y : Ex) (env : List ℝ) {x y : ℝ} (hX : X.eval env = x)
    (hY : Y.eval env = y) (hxy : x ≠ y) (hx : H[D] x ≠ 0) (hy : H[D] y ≠ 0) :
    (ratDDEx N D X Y).eval env = (H[N] y / H[D] y - H[N] x / H[D] x) / (y - x) := by
  change ((rowDDEx N X Y).eval env * (polyEx D X).eval env -
      (polyEx N X).eval env * (rowDDEx D X Y).eval env) /
    ((polyEx D X).eval env * (polyEx D Y).eval env) = _
  simp only [rowDDEx_eval, polyEx_eval]
  rw [hX, hY]
  have h1 := horner_sub_dd (N.map (fun a : ℚ => (a : ℝ))) x y
  have h2 := horner_sub_dd (D.map (fun a : ℚ => (a : ℝ))) x y
  have hyx : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  rw [div_sub_div _ _ hy hx, div_div, div_eq_div_iff (mul_ne_zero hx hy)
    (mul_ne_zero (mul_ne_zero hy hx) hyx)]
  linear_combination (-(H[D] x * H[D] y * H[D] x)) * h1 + (H[D] x * H[D] y * H[N] x) * h2

theorem piGoal_holds {qπlo qπhi : ℚ} {D : ℝ} {env : List ℝ}
    (h : (piGoal qπlo qπhi).holds (D :: env)) : 1 / D ∈ Icc (qπlo : ℝ) qπhi := by
  obtain ⟨h1, h2⟩ := h
  change 0 < 1 / D - (qπlo : ℝ) at h1
  change 0 < (qπhi : ℝ) - 1 / D at h2
  exact ⟨by linarith, by linarith⟩

theorem qEx_eval (M Y : Ex) (env : List ℝ) {m y : ℝ} (hM : M.eval env = m) (hY : Y.eval env = y) :
    (qEx M Y).eval env = y ^ 2 - 2 * (1 + m) * y + 2 * m := by
  change Y.eval env ^ 2 - ((2 : ℕ) : ℝ) * (1 + M.eval env) * Y.eval env +
    ((2 : ℕ) : ℝ) * M.eval env = _
  rw [hM, hY]; push_cast; ring

theorem linEx_eval (c d : ℚ) (X : Ex) (env : List ℝ) {x : ℝ} (hX : X.eval env = x) :
    (linEx c d X).eval env = (c : ℝ) + d * x := by
  change (c : ℝ) + (d : ℝ) * X.eval env = _
  rw [hX]

/-! ## 4. The quadratic of the asymmetric critical point -/

theorem quad_factor {M x : ℝ} (hf : x ^ 2 - 2 * (1 + M) * x + 2 * M = 0) (y : ℝ) :
    y ^ 2 - 2 * (1 + M) * y + 2 * M = (y - x) * (y + x - 2 - 2 * M) := by
  linear_combination hf

/-- At a root `x < 1` (`M ≥ 0`), `Q(y) < 0` forces `x < y`. -/
theorem quad_lt_of_neg {M x y : ℝ} (hM : 0 ≤ M) (hx : x < 1)
    (hf : x ^ 2 - 2 * (1 + M) * x + 2 * M = 0) (h : y ^ 2 - 2 * (1 + M) * y + 2 * M < 0) :
    x < y := by
  rw [quad_factor hf] at h
  by_contra hn
  have hn := not_lt.1 hn
  have : 0 ≤ (y - x) * (y + x - 2 - 2 * M) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  linarith

/-- At a root `x`, `Q(y) > 0` with `y + x < 2 + 2M` forces `y < x`. -/
theorem quad_gt_of_pos {M x y : ℝ} (hs : y + x < 2 + 2 * M)
    (hf : x ^ 2 - 2 * (1 + M) * x + 2 * M = 0) (h : 0 < y ^ 2 - 2 * (1 + M) * y + 2 * M) :
    y < x := by
  rw [quad_factor hf] at h
  by_contra hn
  have hn := not_lt.1 hn
  have : (y - x) * (y + x - 2 - 2 * M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  linarith

/-- The root in `(0, 1)` is unique. -/
theorem quad_root_unique {M x₁ x₂ : ℝ} (hM : 0 ≤ M) (h1 : x₁ < 1) (h2 : x₂ < 1)
    (hf₁ : x₁ ^ 2 - 2 * (1 + M) * x₁ + 2 * M = 0) (hf₂ : x₂ ^ 2 - 2 * (1 + M) * x₂ + 2 * M = 0) :
    x₁ = x₂ := by
  have h := quad_factor hf₁ x₂
  rw [hf₂] at h
  have hn : x₂ + x₁ - 2 - 2 * M ≠ 0 := by linarith
  have := (mul_eq_zero.1 h.symm).resolve_right hn
  linarith

/-- **Localisation of the asymmetric root** (the closed form in `q`; `CritQA`): from the kernel check of
`locGoal` on `[q_lo, q_hi]`, every root `x ∈ (0, 1)` of `x² − 2(1 + M(q))x + 2M(q)` satisfies
`|x − (x₀ + x₁ q)| ≤ ε`. -/
theorem locA_of {qlo qhi : ℝ} (x0 x1 ε : ℚ) (hq0 : 0 < qlo) (hq1 : qhi < 1)
    (H : ∀ q : ℝ, q ∈ Icc qlo qhi → (locGoal x0 x1 ε).holds [q]) :
    ∀ q ∈ Icc qlo qhi, ∀ x ∈ Ioo (0 : ℝ) 1, x ^ 2 - 2 * (1 + Mq q) * x + 2 * Mq q = 0 →
      x - ((x0 : ℝ) + x1 * q) ∈ Icc (-(ε : ℝ)) ε := by
  intro q hq x hx hf
  have i0 : 0 < q := by linarith [hq.1]
  have i1 : q < 1 := by linarith [hq.2]
  have eM : (ratEx cM cDen (.var 0)).eval [q] = Mq q := by
    rw [Mq_eq q]; exact ratEx_eval _ _ _ _ rfl
  obtain ⟨h1, h2, h3⟩ := holds_lett eM (H q hq)
  change 0 < (qEx (.var 0) (linEx (x0 - ε) x1 (.var 1))).eval [Mq q, q] at h1
  change 0 < -(qEx (.var 0) (linEx (x0 + ε) x1 (.var 1))).eval [Mq q, q] at h2
  change 0 < 1 - (linEx (x0 - ε) x1 (.var 1)).eval [Mq q, q] at h3
  rw [qEx_eval _ _ _ rfl (linEx_eval _ _ _ _ rfl)] at h1 h2
  rw [linEx_eval _ _ _ _ rfl] at h3
  simp only [show (Ex.var 1).eval [Mq q, q] = q from rfl,
    show (Ex.var 0).eval [Mq q, q] = Mq q from rfl] at h1 h2 h3
  push_cast at h1 h2 h3
  have hM := Mq_pos i0 i1
  have a1 := quad_gt_of_pos (by linarith [hx.2]) hf h1
  have a2 := quad_lt_of_neg (y := (x0 : ℝ) + ε + x1 * q) hM.le hx.2 hf (by linarith)
  constructor <;> linarith

/-! ## 5. The `let` chains -/

theorem letsS_holds {k : Goal} {q₁ q₂ : ℝ} (h1 : q₁ ∈ Ioo (0 : ℝ) 1) (h2 : q₂ ∈ Ioo (0 : ℝ) 1)
    (hne : q₁ ≠ q₂) (h : (letsS k).holds [q₁, q₂]) :
    k.holds [(rhoSq q₂ - rhoSq q₁) / (q₂ - q₁), rhoSq q₂, rhoSq q₁, q₁, q₂] := by
  have e1 : (ratEx cRho cDen (.var 0)).eval [q₁, q₂] = rhoSq q₁ := by
    rw [rhoSq_eq q₁]; exact ratEx_eval _ _ _ _ rfl
  have e2 : (ratEx cRho cDen (.var 2)).eval [rhoSq q₁, q₁, q₂] = rhoSq q₂ := by
    rw [rhoSq_eq q₂]; exact ratEx_eval _ _ _ _ rfl
  have e3 : (ratDDEx cRho cDen (.var 2) (.var 3)).eval [rhoSq q₂, rhoSq q₁, q₁, q₂] =
      (rhoSq q₂ - rhoSq q₁) / (q₂ - q₁) := by
    rw [rhoSq_eq q₁, rhoSq_eq q₂]
    exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (den_pos h1.1 h1.2).ne' (den_pos h2.1 h2.2).ne'
  unfold letsS at h
  exact holds_lett e3 (holds_lett e2 (holds_lett e1 h))

theorem dxEx_eval (Q1 Q2 X1 X2 : Ex) (env : List ℝ) {q₁ q₂ x₁ x₂ : ℝ} (hQ1 : Q1.eval env = q₁)
    (hQ2 : Q2.eval env = q₂) (hX1 : X1.eval env = x₁) (hX2 : X2.eval env = x₂)
    (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ < 1) (hx₂ : x₂ < 1)
    (hf₁ : x₁ ^ 2 - 2 * (1 + Mq q₁) * x₁ + 2 * Mq q₁ = 0)
    (hf₂ : x₂ ^ 2 - 2 * (1 + Mq q₂) * x₂ + 2 * Mq q₂ = 0) (hne : q₁ ≠ q₂) :
    (dxEx Q1 Q2 X1 X2).eval env = (x₂ - x₁) / (q₂ - q₁) := by
  change ((2 : ℕ) : ℝ) * (ratDDEx cM cDen Q1 Q2).eval env * (X1.eval env - 1) /
    (X1.eval env + X2.eval env - ((2 : ℕ) : ℝ) - ((2 : ℕ) : ℝ) * (ratEx cM cDen Q2).eval env) = _
  rw [ratDDEx_eval _ _ _ _ _ hQ1 hQ2 hne (den_pos hq₁.1 hq₁.2).ne' (den_pos hq₂.1 hq₂.2).ne',
    ratEx_eval _ _ _ _ hQ2, hX1, hX2, ← Mq_eq, ← Mq_eq]
  push_cast
  have hM := Mq_pos hq₂.1 hq₂.2
  have hden : x₁ + x₂ - 2 - 2 * Mq q₂ ≠ 0 := by linarith
  have hq' : q₂ - q₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  have hid : (x₂ - x₁) * (x₁ + x₂ - 2 - 2 * Mq q₂) = 2 * (Mq q₂ - Mq q₁) * (x₁ - 1) := by
    linear_combination hf₂ - hf₁
  calc 2 * ((Mq q₂ - Mq q₁) / (q₂ - q₁)) * (x₁ - 1) / (x₁ + x₂ - 2 - 2 * Mq q₂)
      = 2 * (Mq q₂ - Mq q₁) * (x₁ - 1) / (q₂ - q₁) / (x₁ + x₂ - 2 - 2 * Mq q₂) := by ring
    _ = 2 * (Mq q₂ - Mq q₁) * (x₁ - 1) / ((q₂ - q₁) * (x₁ + x₂ - 2 - 2 * Mq q₂)) := by
        rw [div_div]
    _ = (x₂ - x₁) * (x₁ + x₂ - 2 - 2 * Mq q₂) / ((q₂ - q₁) * (x₁ + x₂ - 2 - 2 * Mq q₂)) := by
        rw [hid]
    _ = (x₂ - x₁) / (q₂ - q₁) := mul_div_mul_right _ _ hden

theorem letsA_holds {x0 x1 : ℚ} {k : Goal} {q₁ s₁ q₂ s₂ x₁ x₂ : ℝ}
    (hq₁ : q₁ ∈ Ioo (0 : ℝ) 1) (hq₂ : q₂ ∈ Ioo (0 : ℝ) 1) (hx₁ : x₁ < 1) (hx₂ : x₂ < 1)
    (hf₁ : x₁ ^ 2 - 2 * (1 + Mq q₁) * x₁ + 2 * Mq q₁ = 0)
    (hf₂ : x₂ ^ 2 - 2 * (1 + Mq q₂) * x₂ + 2 * Mq q₂ = 0) (hne : q₁ ≠ q₂)
    (hs₁ : s₁ = x₁ - (x0 + x1 * q₁)) (hs₂ : s₂ = x₂ - (x0 + x1 * q₂))
    (h : (letsA x0 x1 k).holds [q₁, s₁, q₂, s₂]) :
    k.holds [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂,
      Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] := by
  have v1 : (xhatEx x0 x1 (.var 0) (.var 1)).eval [q₁, s₁, q₂, s₂] = x₁ := by
    change (x0 : ℝ) + (x1 : ℝ) * q₁ + s₁ = x₁
    rw [hs₁]; ring
  have v2 : (xhatEx x0 x1 (.var 3) (.var 4)).eval [x₁, q₁, s₁, q₂, s₂] = x₂ := by
    change (x0 : ℝ) + (x1 : ℝ) * q₂ + s₂ = x₂
    rw [hs₂]; ring
  have v3 : (Ex.sub (ratEx cK cDen (.var 2)) (.var 1)).eval [x₂, x₁, q₁, s₁, q₂, s₂] =
      Kq q₁ - x₁ := by
    have w : (ratEx cK cDen (.var 2)).eval [x₂, x₁, q₁, s₁, q₂, s₂] = Kq q₁ := by
      rw [Kq_eq q₁]; exact ratEx_eval _ _ _ _ rfl
    change (ratEx cK cDen (.var 2)).eval [x₂, x₁, q₁, s₁, q₂, s₂] - x₁ = _
    rw [w]
  have v4 : (Ex.sub (ratEx cK cDen (.var 5)) (.var 1)).eval
      [Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] = Kq q₂ - x₂ := by
    have w : (ratEx cK cDen (.var 5)).eval [Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] = Kq q₂ := by
      rw [Kq_eq q₂]; exact ratEx_eval _ _ _ _ rfl
    change (ratEx cK cDen (.var 5)).eval [Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] - x₂ = _
    rw [w]
  have v5 : (dxEx (.var 4) (.var 6) (.var 3) (.var 2)).eval
      [Kq q₂ - x₂, Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] = (x₂ - x₁) / (q₂ - q₁) :=
    dxEx_eval _ _ _ _ _ rfl rfl rfl rfl hq₁ hq₂ hx₁ hx₂ hf₁ hf₂ hne
  have v6 : (Ex.sub (ratDDEx cK cDen (.var 5) (.var 7)) (.var 0)).eval
      [(x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂, Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] =
      ((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁) := by
    change (ratDDEx cK cDen (.var 5) (.var 7)).eval
      [(x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂, Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] -
        (x₂ - x₁) / (q₂ - q₁) = _
    have hK : (ratDDEx cK cDen (.var 5) (.var 7)).eval
        [(x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂, Kq q₁ - x₁, x₂, x₁, q₁, s₁, q₂, s₂] =
        (Kq q₂ - Kq q₁) / (q₂ - q₁) := by
      rw [Kq_eq q₁, Kq_eq q₂]
      exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (den_pos hq₁.1 hq₁.2).ne' (den_pos hq₂.1 hq₂.2).ne'
    rw [hK]
    have hq' : q₂ - q₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    field_simp
    ring
  unfold letsA at h
  exact holds_lett v6 (holds_lett v5 (holds_lett v4 (holds_lett v3 (holds_lett v2
    (holds_lett v1 h)))))

/-! ## 6. One summand of `CritPair` -/

/-- **The summand of `CritPair` from the exact divided differences** (`FamDD.centerPlain_dd` with
`h = q₂ − q₁`, `a = 1`, `b = Dρ`). -/
theorem gapEx_eval {m : ℕ} (rows : Fin m → List (List ℚ)) (i : Fin m) {pm ρa ρb : ℝ}
    {qpm qρa qρb : ℚ} (hpm : pm = qpm) (hρa : ρa = qρa) (hρb : ρb = qρb) (hpm0 : qpm ≠ 0)
    (hab : qρb - qρa ≠ 0) {DDe X1 X2 R1 R2 Dr : Ex} {env : List ℝ} {q₁ q₂ ρ₁ ρ₂ e₁ e₂ : ℝ}
    (hX1 : X1.eval env = q₁) (hX2 : X2.eval env = q₂) (hR1 : R1.eval env = ρ₁)
    (hR2 : R2.eval env = ρ₂) (hD : Dr.eval env = (ρ₂ - ρ₁) / (q₂ - q₁))
    (hE : DDe.eval env = (e₂ - e₁) / (q₂ - q₁)) (hq : q₁ ≠ q₂) (hρ : ρ₁ ≠ ρ₂) :
    (gapEx (rows i) qpm qρa qρb DDe X1 X2 R1 R2 Dr).eval env =
      (e₂ - e₁) / (ρ₂ - ρ₁) - ((N7bT.centerPlain rows pm ρa ρb).Z q₂ ρ₂ i -
        (N7bT.centerPlain rows pm ρa ρb).Z q₁ ρ₁ i) / (ρ₂ - ρ₁) := by
  subst hpm hρa hρb
  have hq' : q₂ - q₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hρ' : ρ₂ - ρ₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have hpm' : (qpm : ℝ) ≠ 0 := by exact_mod_cast hpm0
  have hab' : (qρb : ℝ) - qρa ≠ 0 := by exact_mod_cast hab
  have hz := centerPlain_dd rows (qpm : ℝ) (qρa : ℝ) (qρb : ℝ) i (p := q₁) (p' := q₂) (ρ := ρ₁)
    (ρ' := ρ₂) (h := q₂ - q₁) (a := 1) (b := (ρ₂ - ρ₁) / (q₂ - q₁)) hq' hpm' hab' (by ring)
    (by field_simp)
  have hu : ∀ (X : Ex) (x : ℝ), X.eval env = x →
      (uEx qpm X).eval env = x * (2 / (qpm : ℝ)) + -1 := by
    intro X x hX
    change X.eval env * ((2 / qpm : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) = _
    rw [hX]; push_cast; ring
  have hv : ∀ (R : Ex) (r : ℝ), R.eval env = r →
      (vPlainEx qρa qρb R).eval env = 2 * (r - qρa) / (qρb - qρa) - 1 := by
    intro R r hR
    rw [vPlainEx_eval _ _ _ _ hab, hR]
  change (DDe.eval env - (((2 / qpm : ℚ) : ℝ) *
      (ddUEx (rows i) (uEx qpm X1) (uEx qpm X2) (vPlainEx qρa qρb R2)).eval env +
      ((2 / (qρb - qρa) : ℚ) : ℝ) *
        (ddVEx (rows i) (uEx qpm X1) (vPlainEx qρa qρb R1) (vPlainEx qρa qρb R2)).eval env *
        Dr.eval env)) / Dr.eval env = _
  rw [ddUEx_eval, ddVEx_eval, hu X1 q₁ hX1, hu X2 q₂ hX2, hv R1 ρ₁ hR1, hv R2 ρ₂ hR2, hD, hE]
  rw [show ((N7bT.centerPlain rows (qpm : ℝ) qρa qρb).Z q₂ ρ₂ i -
      (N7bT.centerPlain rows (qpm : ℝ) qρa qρb).Z q₁ ρ₁ i) / (ρ₂ - ρ₁) =
      (((N7bT.centerPlain rows (qpm : ℝ) qρa qρb).Z q₂ ρ₂ i -
        (N7bT.centerPlain rows (qpm : ℝ) qρa qρb).Z q₁ ρ₁ i) / (q₂ - q₁)) /
        ((ρ₂ - ρ₁) / (q₂ - q₁)) by
      field_simp, hz]
  generalize ddU (rows i) (q₁ * (2 / (qpm : ℝ)) + -1) (q₂ * (2 / (qpm : ℝ)) + -1)
    (2 * (ρ₂ - qρa) / (qρb - qρa) - 1) = A
  generalize ddV (rows i) (q₁ * (2 / (qpm : ℝ)) + -1) (2 * (ρ₁ - qρa) / (qρb - qρa) - 1)
    (2 * (ρ₂ - qρa) / (qρb - qρa) - 1) = B
  push_cast
  field_simp

/-! ## 7. The fields -/

/-- **`BridgeQS` from kernel checks** (the closed form in `q`; N1,
`nlem:singleCrossing`): (i) from the polynomial signs `lowGoalS` on `[0, q_lo]`, `highGoalS` on
`[q_hi, 1]`; (ii) from `bridgeIIGoalS` on `[q_lo, q_hi]²` (exact divided difference of `ρ_S`). -/
theorem bridgeQS_of {a b qlo qhi πlo πhi : ℝ} (qa qb qπlo qπhi : ℚ) (ha : a = qa) (hb : b = qb)
    (hπlo : πlo = qπlo) (hπhi : πhi = qπhi) (hq0 : 0 < qlo) (hq1 : qhi < 1)
    (Hlo : ∀ q : ℝ, q ∈ Icc (0 : ℝ) qlo → (lowGoalS qb).holds [q])
    (Hhi : ∀ q : ℝ, q ∈ Icc qhi (1 : ℝ) → (highGoalS qa).holds [q])
    (Hii : ∀ q₁ q₂ : ℝ, q₁ ∈ Icc qlo qhi → q₂ ∈ Icc qlo qhi →
      (bridgeIIGoalS qπlo qπhi).holds [q₁, q₂]) :
    BridgeQS a b qlo qhi πlo πhi := by
  subst ha hb hπlo hπhi
  refine ⟨fun q hq hρ => ?_, fun q₁ hq₁ q₂ hq₂ hne => ?_⟩
  · have hD := den_pos hq.1 hq.2
    have he : rhoSq q * H[cDen] q = H[cRho] q := by rw [rhoSq_eq]; field_simp
    by_contra hn
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have g := Hlo q ⟨hq.1.le, h.le⟩
      change 0 < (polyEx cRho (.var 0)).eval [q] - ((qb : ℚ) : ℝ) * (polyEx cDen (.var 0)).eval [q]
        at g
      rw [polyEx_eval, polyEx_eval] at g
      change 0 < H[cRho] q - (qb : ℝ) * H[cDen] q at g
      have h2 : (qb : ℝ) * H[cDen] q < rhoSq q * H[cDen] q := by rw [he]; linarith
      have := lt_of_mul_lt_mul_right h2 hD.le
      linarith [hρ.2]
    · have g := Hhi q ⟨h.le, hq.2.le⟩
      change 0 < ((qa : ℚ) : ℝ) * (polyEx cDen (.var 0)).eval [q] - (polyEx cRho (.var 0)).eval [q]
        at g
      rw [polyEx_eval, polyEx_eval] at g
      change 0 < (qa : ℝ) * H[cDen] q - H[cRho] q at g
      have h2 : rhoSq q * H[cDen] q < (qa : ℝ) * H[cDen] q := by rw [he]; linarith
      have := lt_of_mul_lt_mul_right h2 hD.le
      linarith [hρ.1]
  · have i1 : 0 < q₁ ∧ q₁ < 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
    have i2 : 0 < q₂ ∧ q₂ < 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
    have e : (ratDDEx cRho cDen (.var 0) (.var 1)).eval [q₁, q₂] =
        (rhoSq q₂ - rhoSq q₁) / (q₂ - q₁) := by
      rw [rhoSq_eq q₁, rhoSq_eq q₂]
      exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (den_pos i1.1 i1.2).ne' (den_pos i2.1 i2.2).ne'
    have g := piGoal_holds (holds_lett e (Hii q₁ q₂ hq₁ hq₂))
    rw [show (q₂ - q₁) / (rhoSq q₂ - rhoSq q₁) = 1 / ((rhoSq q₂ - rhoSq q₁) / (q₂ - q₁)) from
      (one_div_div _ _).symm]
    exact g

/-- **`BridgeQA` from kernel checks** (the closed form in `q`; N1, N3,
`nlem:singleCrossing`): (i) from `P_c = D² Q(K − c)` (`lowGoalA` on `[0, q_lo]`, `highGoalA` on
`[q_hi, 1]`) and the factorisation of `Q` at the root; (ii) from the localisation `locGoal` and
`bridgeIIGoalA` on `[q_lo, q_hi] × [−ε, ε]` twice. -/
theorem bridgeQA_of {a b qlo qhi πlo πhi : ℝ} (qa qb qπlo qπhi x0 x1 ε : ℚ) (ha : a = qa)
    (hb : b = qb) (hπlo : πlo = qπlo) (hπhi : πhi = qπhi) (ha0 : 0 < (qa : ℝ)) (hq0 : 0 < qlo)
    (hq1 : qhi < 1)
    (Hlo : ∀ q : ℝ, q ∈ Icc (0 : ℝ) qlo → (lowGoalA qb).holds [q])
    (Hhi : ∀ q : ℝ, q ∈ Icc qhi (1 : ℝ) → (highGoalA qa).holds [q])
    (Hloc : ∀ q : ℝ, q ∈ Icc qlo qhi → (locGoal x0 x1 ε).holds [q])
    (Hii : ∀ q₁ s₁ q₂ s₂ : ℝ, q₁ ∈ Icc qlo qhi → s₁ ∈ Icc (-(ε : ℝ)) ε → q₂ ∈ Icc qlo qhi →
      s₂ ∈ Icc (-(ε : ℝ)) ε → (bridgeIIGoalA x0 x1 qπlo qπhi).holds [q₁, s₁, q₂, s₂]) :
    BridgeQA a b qlo qhi πlo πhi := by
  subst ha hb hπlo hπhi
  refine ⟨fun q hq x hx hf hρ => ?_, fun q₁ hq₁ x₁ hx₁ q₂ hq₂ x₂ hx₂ hf₁ hf₂ hne => ?_⟩
  · have hD := den_pos hq.1 hq.2
    have hM := Mq_pos hq.1 hq.2
    have hpc : ∀ c : ℚ, (pcEx c (.var 0)).eval [q] =
        ((Kq q - c) ^ 2 - 2 * (1 + Mq q) * (Kq q - c) + 2 * Mq q) * H[cDen] q ^ 2 := by
      intro c
      change ((polyEx cK (.var 0)).eval [q] - (c : ℝ) * (polyEx cDen (.var 0)).eval [q]) ^ 2 -
          ((2 : ℕ) : ℝ) * ((polyEx cDen (.var 0)).eval [q] + (polyEx cM (.var 0)).eval [q]) *
            ((polyEx cK (.var 0)).eval [q] - (c : ℝ) * (polyEx cDen (.var 0)).eval [q]) +
          ((2 : ℕ) : ℝ) * (polyEx cM (.var 0)).eval [q] * (polyEx cDen (.var 0)).eval [q] = _
      rw [polyEx_eval, polyEx_eval, polyEx_eval, Kq_eq, Mq_eq]
      change (H[cK] q - (c : ℝ) * H[cDen] q) ^ 2 -
          ((2 : ℕ) : ℝ) * (H[cDen] q + H[cM] q) * (H[cK] q - (c : ℝ) * H[cDen] q) +
          ((2 : ℕ) : ℝ) * H[cM] q * H[cDen] q = _
      have hD' := hD.ne'
      push_cast
      field_simp
    by_contra hn
    rw [mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with h | h
    · have g := Hlo q ⟨hq.1.le, h.le⟩
      change 0 < -(pcEx qb (.var 0)).eval [q] at g
      rw [hpc] at g
      have hQ : (Kq q - qb) ^ 2 - 2 * (1 + Mq q) * (Kq q - qb) + 2 * Mq q < 0 := by
        by_contra hc
        have := mul_nonneg (not_lt.1 hc) (sq_nonneg (H[cDen] q))
        linarith
      have := quad_lt_of_neg hM.le hx.2 hf hQ
      linarith [hρ.2]
    · have g := Hhi q ⟨h.le, hq.2.le⟩
      change 0 < (pcEx qa (.var 0)).eval [q] at g
      rw [hpc] at g
      have hQ : 0 < (Kq q - qa) ^ 2 - 2 * (1 + Mq q) * (Kq q - qa) + 2 * Mq q := by
        nlinarith [sq_nonneg (H[cDen] q)]
      have hKM := Kq_le_Mq hq.1 hq.2
      have := quad_gt_of_pos (by linarith [hx.2]) hf hQ
      linarith [hρ.1]
  · have i1 : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
    have i2 : q₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
    have hs₁ := locA_of x0 x1 ε hq0 hq1 Hloc q₁ hq₁ x₁ hx₁ hf₁
    have hs₂ := locA_of x0 x1 ε hq0 hq1 Hloc q₂ hq₂ x₂ hx₂ hf₂
    have g := letsA_holds i1 i2 hx₁.2 hx₂.2 hf₁ hf₂ hne rfl rfl
      (Hii q₁ _ q₂ _ hq₁ hs₁ hq₂ hs₂)
    have g' := piGoal_holds g
    rw [show (q₂ - q₁) / ((Kq q₂ - x₂) - (Kq q₁ - x₁)) =
      1 / (((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁)) from (one_div_div _ _).symm]
    exact g'

theorem castLE_one (h : 3 ≤ 6) : Fin.castLE h (1 : Fin 3) = (1 : Fin 6) := rfl
theorem castLE_two (h : 3 ≤ 6) : Fin.castLE h (2 : Fin 3) = (2 : Fin 6) := rfl

/-- **`CritPairQS` from a kernel check** (the limit gap of N1,
`nlem:singleCrossing`; Proposition 8 `nprop:alleq`): the summands are `gapEx` (`gapEx_eval`), the goal
`critPairGoalS` on `[q_lo, q_hi]²`. -/
theorem critPairQS_of (rows : Fin 4 → List (List ℚ)) {a b qlo qhi pm ρa ρb θ : ℝ}
    (qpm qρa qρb qθ : ℚ) (hpm : pm = qpm) (hρa : ρa = qρa) (hρb : ρb = qρb) (hθ : θ = qθ)
    (hpm0 : qpm ≠ 0) (hab : qρb - qρa ≠ 0) (hq0 : 0 < qlo) (hq1 : qhi < 1)
    (H : ∀ q₁ q₂ : ℝ, q₁ ∈ Icc qlo qhi → q₂ ∈ Icc qlo qhi →
      (critPairGoalS (rows 0) (rows 1) qpm qρa qρb qθ).holds [q₁, q₂]) :
    CritPairQS a b qlo qhi (N7bT.centerPlain rows pm ρa ρb) θ := by
  intro q₁ hq₁ q₂ hq₂ _ _ hlt
  have hne : q₁ ≠ q₂ := by rintro rfl; exact lt_irrefl _ hlt
  have hρ : rhoSq q₁ ≠ rhoSq q₂ := hlt.ne
  have i1 : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
  have i2 : q₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
  have g := letsS_holds i1 i2 hne (H q₁ q₂ hq₁ hq₂)
  have hE0 : (ratDDEx cE1 cD1 (.var 3) (.var 4)).eval
      [(rhoSq q₂ - rhoSq q₁) / (q₂ - q₁), rhoSq q₂, rhoSq q₁, q₁, q₂] =
      (E1q q₂ - E1q q₁) / (q₂ - q₁) := by
    rw [E1q_eq q₁, E1q_eq q₂]
    exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (d1_pos i1.1 i1.2).ne' (d1_pos i2.1 i2.2).ne'
  have hE1 : (ratDDEx cE0 cD1 (.var 3) (.var 4)).eval
      [(rhoSq q₂ - rhoSq q₁) / (q₂ - q₁), rhoSq q₂, rhoSq q₁, q₁, q₂] =
      (q₂ * E1q q₂ - q₁ * E1q q₁) / (q₂ - q₁) := by
    rw [qE1q_eq q₁, qE1q_eq q₂]
    exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (d1_pos i1.1 i1.2).ne' (d1_pos i2.1 i2.2).ne'
  have e0 := gapEx_eval rows 0 hpm hρa hρb hpm0 hab (X1 := .var 3) (X2 := .var 4) (R1 := .var 2)
    (R2 := .var 1) (Dr := .var 0) (q₁ := q₁) (q₂ := q₂) (ρ₁ := rhoSq q₁) (ρ₂ := rhoSq q₂)
    rfl rfl rfl rfl rfl hE0 hne hρ
  have e1 := gapEx_eval rows 1 hpm hρa hρb hpm0 hab (X1 := .var 3) (X2 := .var 4) (R1 := .var 2)
    (R2 := .var 1) (Dr := .var 0) (q₁ := q₁) (q₂ := q₂) (ρ₁ := rhoSq q₁) (ρ₂ := rhoSq q₂)
    rfl rfl rfl rfl rfl hE1 hne hρ
  change 0 < ((qθ * qθ : ℚ) : ℝ) -
    ((gapEx (rows 0) qpm qρa qρb (ratDDEx cE1 cD1 (.var 3) (.var 4)) (.var 3) (.var 4) (.var 2)
        (.var 1) (.var 0)).eval
        [(rhoSq q₂ - rhoSq q₁) / (q₂ - q₁), rhoSq q₂, rhoSq q₁, q₁, q₂] ^ 2 +
      (gapEx (rows 1) qpm qρa qρb (ratDDEx cE0 cD1 (.var 3) (.var 4)) (.var 3) (.var 4) (.var 2)
        (.var 1) (.var 0)).eval
        [(rhoSq q₂ - rhoSq q₁) / (q₂ - q₁), rhoSq q₂, rhoSq q₁, q₁, q₂] ^ 2) at g
  rw [e0, e1] at g
  have hρ' : rhoSq q₂ - rhoSq q₁ ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have hq2 : q₁ + (rhoSq q₂ - rhoSq q₁) * ((q₂ - q₁) / (rhoSq q₂ - rhoSq q₁)) = q₂ := by
    field_simp; ring
  rw [Fin.sum_univ_two]
  simp only [ZwQS, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  rw [hq2, add_sub_cancel]
  subst hθ
  push_cast at g
  nlinarith [g]

/-- **`CritPairQA` from kernel checks** (the limit gap of N1,
N3, `nlem:singleCrossing`; Proposition 8 `nprop:alleq`): the localisation `locGoal` and the goal
`critPairGoalA` on `[q_lo, q_hi] × [−ε, ε]` twice. -/
theorem critPairQA_of (rows : Fin 6 → List (List ℚ)) {a b qlo qhi pm ρa ρb θ : ℝ}
    (qpm qρa qρb qθ x0 x1 ε : ℚ) (hpm : pm = qpm) (hρa : ρa = qρa) (hρb : ρb = qρb) (hθ : θ = qθ)
    (hpm0 : qpm ≠ 0) (hab : qρb - qρa ≠ 0) (hq0 : 0 < qlo) (hq1 : qhi < 1)
    (Hloc : ∀ q : ℝ, q ∈ Icc qlo qhi → (locGoal x0 x1 ε).holds [q])
    (H : ∀ q₁ s₁ q₂ s₂ : ℝ, q₁ ∈ Icc qlo qhi → s₁ ∈ Icc (-(ε : ℝ)) ε → q₂ ∈ Icc qlo qhi →
      s₂ ∈ Icc (-(ε : ℝ)) ε →
      (critPairGoalA (rows 0) (rows 1) (rows 2) qpm qρa qρb qθ x0 x1).holds [q₁, s₁, q₂, s₂]) :
    CritPairQA a b qlo qhi (N7bT.centerPlain rows pm ρa ρb) θ := by
  intro q₁ hq₁ x₁ hx₁ q₂ hq₂ x₂ hx₂ hf₁ hf₂ _ _ hlt
  have i1 : q₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₁.1], by linarith [hq₁.2]⟩
  have i2 : q₂ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hq₂.1], by linarith [hq₂.2]⟩
  have hne : q₁ ≠ q₂ := by
    rintro rfl
    have := quad_root_unique (Mq_pos i1.1 i1.2).le hx₁.2 hx₂.2 hf₁ hf₂
    subst this
    exact lt_irrefl _ hlt
  have hρ : Kq q₁ - x₁ ≠ Kq q₂ - x₂ := hlt.ne
  have hs₁ := locA_of x0 x1 ε hq0 hq1 Hloc q₁ hq₁ x₁ hx₁ hf₁
  have hs₂ := locA_of x0 x1 ε hq0 hq1 Hloc q₂ hq₂ x₂ hx₂ hf₂
  have g := letsA_holds i1 i2 hx₁.2 hx₂.2 hf₁ hf₂ hne rfl rfl (H q₁ _ q₂ _ hq₁ hs₁ hq₂ hs₂)
  have hE1 : (ratDDEx cE1 cD1 (.var 6) (.var 8)).eval
      [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂, Kq q₁ - x₁,
        x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)] =
      (E1q q₂ - E1q q₁) / (q₂ - q₁) := by
    rw [E1q_eq q₁, E1q_eq q₂]
    exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (d1_pos i1.1 i1.2).ne' (d1_pos i2.1 i2.2).ne'
  have hE2 : (ratDDEx cE0 cD1 (.var 6) (.var 8)).eval
      [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂, Kq q₁ - x₁,
        x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)] =
      (q₂ * E1q q₂ - q₁ * E1q q₁) / (q₂ - q₁) := by
    rw [qE1q_eq q₁, qE1q_eq q₂]
    exact ratDDEx_eval _ _ _ _ _ rfl rfl hne (d1_pos i1.1 i1.2).ne' (d1_pos i2.1 i2.2).ne'
  have e0 := gapEx_eval rows 0 hpm hρa hρb hpm0 hab (DDe := .var 1) (X1 := .var 6) (X2 := .var 8)
    (R1 := .var 3) (R2 := .var 2) (Dr := .var 0)
    (env := [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂,
      Kq q₁ - x₁, x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)])
    (q₁ := q₁) (q₂ := q₂) (ρ₁ := Kq q₁ - x₁) (ρ₂ := Kq q₂ - x₂) (e₁ := x₁) (e₂ := x₂)
    rfl rfl rfl rfl rfl rfl hne hρ
  have e1 := gapEx_eval rows 1 hpm hρa hρb hpm0 hab (X1 := .var 6) (X2 := .var 8)
    (R1 := .var 3) (R2 := .var 2) (Dr := .var 0)
    (q₁ := q₁) (q₂ := q₂) (ρ₁ := Kq q₁ - x₁) (ρ₂ := Kq q₂ - x₂) rfl rfl rfl rfl rfl hE1 hne hρ
  have e2 := gapEx_eval rows 2 hpm hρa hρb hpm0 hab (X1 := .var 6) (X2 := .var 8)
    (R1 := .var 3) (R2 := .var 2) (Dr := .var 0)
    (q₁ := q₁) (q₂ := q₂) (ρ₁ := Kq q₁ - x₁) (ρ₂ := Kq q₂ - x₂) rfl rfl rfl rfl rfl hE2 hne hρ
  change 0 < ((qθ * qθ : ℚ) : ℝ) -
    ((gapEx (rows 0) qpm qρa qρb (.var 1) (.var 6) (.var 8) (.var 3) (.var 2) (.var 0)).eval
        [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂,
          Kq q₁ - x₁, x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)] ^ 2 +
      (gapEx (rows 1) qpm qρa qρb (ratDDEx cE1 cD1 (.var 6) (.var 8)) (.var 6) (.var 8) (.var 3)
        (.var 2) (.var 0)).eval
        [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂,
          Kq q₁ - x₁, x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)] ^ 2 +
      (gapEx (rows 2) qpm qρa qρb (ratDDEx cE0 cD1 (.var 6) (.var 8)) (.var 6) (.var 8) (.var 3)
        (.var 2) (.var 0)).eval
        [((Kq q₂ - x₂) - (Kq q₁ - x₁)) / (q₂ - q₁), (x₂ - x₁) / (q₂ - q₁), Kq q₂ - x₂,
          Kq q₁ - x₁, x₂, x₁, q₁, x₁ - (x0 + x1 * q₁), q₂, x₂ - (x0 + x1 * q₂)] ^ 2) at g
  rw [e0, e1, e2] at g
  have hρ' : (Kq q₂ - x₂) - (Kq q₁ - x₁) ≠ 0 := sub_ne_zero.2 (Ne.symm hρ)
  have hq2 : q₁ + ((Kq q₂ - x₂) - (Kq q₁ - x₁)) *
      ((q₂ - q₁) / ((Kq q₂ - x₂) - (Kq q₁ - x₁))) = q₂ := by
    field_simp; ring
  rw [Fin.sum_univ_three]
  simp only [ZwQA, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, one_mul, Fin.castLE_zero, castLE_one, castLE_two]
  rw [hq2, add_sub_cancel]
  subst hθ
  push_cast at g
  nlinarith [g]

end RevealingRR.CertCheck.RBBridgeLib
