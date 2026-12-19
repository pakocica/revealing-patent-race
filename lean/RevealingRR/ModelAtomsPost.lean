import RevealingRR.ModelAtoms

/-!
# Atoms of the second revelation (Proposition 9 `prop:NRS` with atoms)

Definitions D‑REV, D‑POST; `ModelAtoms.lean` treats atoms **before** the first revelation
(`lem:instantORnever`). That left one gap: in the
post‑revelation subgame (firm `A` has revealed) `B`'s second revelation was still a finite hazard
`GB(p)` (`PostRevStrategy`), so an atom there ("`B` reveals with positive probability at an
instant") was excluded by the class. Here atoms are added to the post‑revelation class, and Proposition 9 `prop:NRS`
("never reveal second", `prop:NRS`) is proved for the extended class: in every equilibrium no atom
carries mass, `GB = 0`, and `B` strictly prefers withholding.

## The extended subgame (definitions; each a modelling choice, flagged)

* **Strategy** (`PostRevStrategyAtom`, D‑ATOM2): a `PostRevStrategy` `(E^{1,A}, E^{1,B}, E^{0,B},
  GB)` plus `B`'s atom function `AB : [0, 1) → [0, 1]`: when `A`'s belief just before `t` is `x`, a
  `B` holding an unrevealed breakthrough reveals it at the instant `t` with probability `AB(x)`.
  `AB ≡ 0` is the old class (`ofPost`). As in `ModelAtoms`, `π(t) = pm_t · AB(pm_t)`
  (`atomProbB`) is the probability, from `A`'s perspective just before `t`, that `B` reveals at `t`.
* **Bayes** (`BayesPathPostAtom`, D‑BAYES with atoms, as `Atoms.BayesPathAtom` with prior `p̂`):
  `pm_t` the belief just before `t` (left limit), `p_t` the belief at `t`; between atoms the law of
  motion of beliefs (Lemma A.2 `lem:lom`); at an atom `p_t = postAtom(pm_t, AB(pm_t))`; `pm_0 = p̂`.
  An atom at date `0` is `B`'s immediate response to `A`'s revelation.
* **Isolated atoms** (`IsolatedAtoms`, D‑ATOM‑ISO, **new**): along the path the dates with `π ≠ 0`
  (the jump dates of the belief) are isolated: every date has a right and a left neighbourhood free
  of atoms, i.e. finitely many atoms in every bounded time interval. Threshold strategies ("reveal
  when the belief reaches `x̄`") satisfy it. It is what reduces `A`'s payoff between two atoms to
  D‑PAY; accumulating atoms would need the Bellman identity of `Atoms.payoffAt` across countably
  many atoms (a measure‑theoretic statement about the product `Atoms.survAt`), not formalized.
* **Payoffs** (D‑PAY with atoms, `ModelAtoms`' functionals): `A`'s payoff (`payA`) is
  `Atoms.payoffAt` with the hazards of D‑POST (`B` patents at `p E^{1,B}(p)`, reveals at `GB(p)`
  for `v11`) and `B`'s atoms, after which `A` gets `v11`; `payAUpTo` is `Atoms.payoffUpToAt`, and
  `contA T = π(T) v11 + (1 − π(T)) v^{1,A}_T` is `A`'s value just before `T`. `B` faces no rival
  atom (`A` has revealed), so `B`'s payoffs are D‑PAY's, as in `IsPostRevMPBE`.
* **Equilibrium** (`IsPostRevMPBEAtom`): the fields of `IsPostRevMPBE` with `A`'s extended
  payoffs, `B`'s withholding support restricted as in `ModelAtoms` (only when `B` never reveals with
  certainty at a later atom), plus
  - **D‑DP** (finite‑horizon deviations, **new**): "deviate until `T`, then play the equilibrium"
    earns at most the equilibrium value (`optA_upTo` with the payoff `payAUpTo … (contA T)`,
    `optB1_upTo` with `payoffUpTo … (v^{1,B}_T)`), and `A`'s value is time‑consistent
    (`valA_upTo`: the value at `t` is the payoff of equilibrium play up to `T` followed by
    `contA T`);
    where `B` holds a breakthrough with positive probability, withholding for a short while is in
    its support (`suppB_withhold_upTo`). In the atomless class these follow from the global fields
    (P1.3 Bellman, P2.2 verification; `isPostRevMPBE_toAtom`); with atoms they would follow from a
    Bellman identity for `Atoms.payoffAt`, not proved here, so they are part of the definition;
  - **`B`'s choice at an atom** (`atomB_reveal`, `atomB_withhold`, as in `ModelAtoms`): if `B`
    reveals at `t` with positive probability, revealing (`v11`) is a best choice at `t⁻`
    (`v^{1,B}_t ≤ v11`); if it withholds with positive probability, withholding is.

## Results

* `IsPostRevMPBEAtom.noAtom` (**Proposition 9 `prop:NRS` with atoms, the exclusion**): for `a, v, r > 0` and the
  `(1,1)` values `CompleteInfo11`, every atom of an extended post‑revelation equilibrium carries
  zero mass, `π_t = 0`. Proof (the atomless comparison redone with `A`'s extended payoff):
  1. `B`'s hazard of patenting is below `e11` (`hazB_lt`): where `p_t > 0`, `B`'s HJB at `t` from
     `suppB_withhold_upTo`, `optB1_upTo` (`foc_of_upTo`) gives `a e^{1,B} = max(v − v^{1,B}, 0)`.
  2. `A`'s value exceeds `v11` at every date (`v11_lt_v1A`): with `u = v^{1,A} − v11`, working at
     `e11` until a date `T` in the atom‑free gap after `s` gives `u_s > disc(s, T) u_T`
     (`upTo_e11_gt`), and at an atom `u` jumps by the factor `1 − π` (`valA_upTo` and
     `tendsto_payoffUpTo_left`); a function with these two properties that is bounded below is
     positive (`pos_of_bellman_jump`, `A`'s value is `≥ 0`).
  3. At an atom date `t`: `v^{1,B}_t = v11` (`atomB_reveal` and the option to reveal); `A`'s HJB
     at `t` in the gap gives `a e^{1,A}_t = max(v − v^{1,A}_t, 0) < a e11`; then `B`'s deviation
     "work at `e11` until `T`, then reveal" earns more than `v11` (`upTo_e11_gt`): a contradiction.
* `IsPostRevMPBEAtom.toPostRev`: with no atom, the extended equilibrium **is** an `IsPostRevMPBE`
  (same paths and values, `pm = p`); `IsPostRevMPBEAtom.prop8`: in every extended equilibrium `B`
  never reveals (no atom, `GB(p_t) = 0`), strictly prefers withholding (`v11 < v^{1,B}_t`), and the
  profile is an `IsAsymMPBE`.
* `isPostRevMPBE_toAtom`: every `IsPostRevMPBE` embeds (`AB ≡ 0`, `pm = p`).

## Premises

The definitions D‑PAY … D‑POST of `ModelInterface.lean`, D‑ATOM/D‑TIE of `ModelAtoms.lean`, and
D‑ATOM2, D‑ATOM‑ISO, D‑DP above. Proved inputs: `Payoff.hyp_of` and the lemmas of
`ModelPayoff.lean`, `Verif.vproc_*` (`ModelVerification.lean`), `hasDerivWithinAt_shift`,
`hasDerivWithinAt_disc_shift` (`ModelNecessity.lean`), `NRS.foc_max`, `NRS.ci11_facts`; the
embedding adds `Main.nrsNec`, `payoff_bellman`, `verificationUpTo`, `hjbEq_of_opt`. Fields
of `IsPostRevMPBEAtom` used by the exclusion: `admA`, `admB1`, `admG`, `AB_mem`, `bayes` (right
derivative, for right‑continuity and measurability of `p`; bounds),
`isolated`, `optA` (only `e = 0`, for `v^{1,A} ≥ 0`), `valA_upTo`, `optA_upTo`, `optB1_reveal`,
`optB1_upTo`, `suppB_withhold_upTo`, `atomB_reveal`.
-/

namespace RevealingRR.Model.AtomsPost

open Set Filter Topology MeasureTheory
open RevealingRR.Revelation (drift postAtom)
open RevealingRR.Model.Atoms (payoffAt payoffUpToAt survAt)

noncomputable section

/-! ## Generic analysis of D‑PAY over short horizons -/

section Generic

variable {a r : ℝ} {U J h e : ℝ → ℝ}

/-- `payoffUpTo` is affine in the terminal value. -/
theorem payoffUpTo_terminal (a r : ℝ) (U J h e : ℝ → ℝ) (t T V V' : ℝ) :
    payoffUpTo a r U J h e t T V =
      payoffUpTo a r U J h e t T V' + disc (exitRate r h e) t T * (V - V') := by
  simp only [payoffUpTo]; ring

/-- **Left continuity in the start date:** `payoffUpTo x s V → V` as `x ↗ s` (the payoff of a
vanishing interval; via `Payoff.Lam`, `Payoff.gfun`). -/
theorem tendsto_payoffUpTo_left (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {s : ℝ} (hs : 0 < s) (V : ℝ) :
    Tendsto (fun x => payoffUpTo a r U J h e x s V) (𝓝[<] s) (𝓝 V) := by
  have H := Payoff.hyp_of (a := a) hr hU hJ hh he
  set K := exitRate r h e
  set F := flow a U J e
  set G : ℝ → ℝ := fun x => Real.exp (Payoff.Lam K x) * (∫ y in x..s, Payoff.gfun K F y) +
    Real.exp (Payoff.Lam K x - Payoff.Lam K s) * V with hG
  have h1 : Continuous fun x => ∫ y in x..s, Payoff.gfun K F y :=
    (intervalIntegral.continuous_primitive H.g_intInt s).neg.congr fun x => by
      simp only [Pi.neg_apply]; exact (intervalIntegral.integral_symm s x).symm
  have hGc : Continuous G :=
    ((Real.continuous_exp.comp H.lam_cont).mul h1).add
      ((Real.continuous_exp.comp (H.lam_cont.sub continuous_const)).mul continuous_const)
  have hGs : G s = V := by simp [G]
  have hEq : ∀ x, 0 ≤ x → x ≤ s → payoffUpTo a r U J h e x s V = G x := by
    intro x hx hxs
    simp only [payoffUpTo, G]
    congr 1
    · rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hxs] at hy
      exact H.integrand_eq hx hy.1
    · rw [H.disc_eq hx hs.le]
  have hlim : Tendsto G (𝓝[<] s) (𝓝 V) := by
    rw [← hGs]; exact hGc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hs] with x hx
  exact (hEq x hx.1.le hx.2.le).symm

/-- **Working at the `(1,1)` effort for a short while beats `v11`.** If the `(1,1)` values satisfy
`v e11 − a e11²/2 = (r + 2 e11) v11` and, at the date `s`, the exogenous terms favour the firm,
`(e11 − h_s) v11 + J_s > 0`, then for every `T` slightly after `s` the payoff of effort `e11` on
`[s, T)` followed by `v11` exceeds `v11`. Proof: the process `Verif.vproc` with `w ≡ v11` has
right derivative `disc(s, x) · ((e11 − h_x) v11 + J_x)`, right‑continuous and positive at `s`. -/
theorem upTo_e11_gt {v e11 v11 : ℝ} (hr : 0 < r)
    (hfl : v * e11 - a / 2 * e11 ^ 2 = (r + 2 * e11) * v11) (he11 : 0 ≤ e11) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) {s : ℝ} (hs : 0 ≤ s) (hpos : 0 < (e11 - h s) * v11 + J s) :
    ∃ ε, 0 < ε ∧ ∀ T, s < T → T < s + ε →
      v11 < payoffUpTo a r (fun _ => v) J h (fun _ => e11) s T v11 := by
  have hU := NRS.boundedPath_const v
  have he := admissible_const he11
  set g : ℝ → ℝ := fun x => disc (exitRate r h (fun _ => e11)) s x * ((e11 - h x) * v11 + J x)
    with hg
  have hgc : ContinuousWithinAt g (Ici s) s := by
    have hd := ((Payoff.disc_exitRate_continuousOn hr hh he hs) s hs).mono (Ici_subset_Ici.2 hs)
    exact hd.mul (((continuousWithinAt_const.sub (hh.rcont s hs)).mul
      continuousWithinAt_const).add (hJ.rcont s hs))
  have hgs : g s = (e11 - h s) * v11 + J s := by simp [g, Verif.disc_self]
  have hev : ∀ᶠ x in 𝓝[≥] s, g s / 2 < g x :=
    hgc.eventually (Ioi_mem_nhds (half_lt_self (by rw [hgs]; exact hpos)))
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  refine ⟨u - s, sub_pos.2 hu, fun T hsT hTu => ?_⟩
  have hTu' : T < u := by linarith
  have hderiv : ∀ x ∈ Ico s T, HasDerivWithinAt
      (Verif.vproc a r (fun _ => v) J h (fun _ => e11) (fun _ => v11) s) (g x) (Ici x) x := by
    intro x hx
    have := Verif.vproc_hasDerivWithinAt (a := a) (w := fun _ => v11) (wd := fun _ => 0)
      payoff_integrable hr hU hJ hh he (fun t _ => hasDerivWithinAt_const _ _ _) hs hx.1
    convert this using 1
    simp only [g, obj, zero_add]
    congr 1
    linear_combination -hfl
  have key := RevealingRR.ge_of_rderiv_ge (c := g s / 2) hsT.le
    (Verif.vproc_continuousOn payoff_integrable hr hU hJ hh he continuousOn_const hs hsT.le)
    hderiv (fun x hx => (hsub ⟨hx.1, hx.2.trans hTu'⟩).le)
  rw [Verif.vproc_self, Verif.vproc_eq_payoffUpTo] at key
  have hpos' : 0 < g s / 2 * (T - s) := mul_pos (by rw [hgs]; linarith) (sub_pos.2 hsT)
  linarith

/-- **Local HJB from short‑horizon optimality** (the one‑shot argument of P3 for a value that is
only known to satisfy the Bellman identity over horizons `T ∈ (t, t + δ)`): if
`w t = payoffUpTo e t T (w T)` and no constant effort `c ≥ 0` used until `T` does better, for all
`T ∈ (t, t + δ)`, then the first‑order condition `a e_t = max(U_t − w_t, 0)` holds
(`eq:priv:foc`). Proof: `φ(Δ) = I_c(Δ) + D_c(Δ) (w_t − I_e(Δ)) / D_e(Δ)` is the deviation's payoff,
`φ ≤ φ(0) = w_t` on `(0, δ)`, and its right derivative at `0` is `obj(c) − obj(e_t)`. -/
theorem foc_of_upTo (ha : 0 < a) (hr : 0 < r) (hU : BoundedPath U) (hJ : BoundedPath J)
    (hh : AdmissiblePath h) (he : AdmissiblePath e) {w : ℝ → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hδ : 0 < δ) (hval : ∀ T, t < T → T < t + δ → w t = payoffUpTo a r U J h e t T (w T))
    (hopt : ∀ c, 0 ≤ c → ∀ T, t < T → T < t + δ →
      payoffUpTo a r U J h (fun _ => c) t T (w T) ≤ w t) :
    a * e t = max (U t - w t) 0 := by
  have hineq : ∀ c, 0 ≤ c →
      obj a r (U t) (J t) (h t) (w t) c ≤ obj a r (U t) (J t) (h t) (w t) (e t) := by
    intro c hc
    have hcadm := admissible_const hc
    set Ke := exitRate r h e with hKe
    set Kc := exitRate r h (fun _ => c) with hKc
    set Ie : ℝ → ℝ := fun Δ => ∫ y in t..(t + Δ), disc Ke t y * flow a U J e y with hIe
    set Ic : ℝ → ℝ := fun Δ => ∫ y in t..(t + Δ), disc Kc t y * flow a U J (fun _ => c) y
      with hIc
    set De : ℝ → ℝ := fun Δ => disc Ke t (t + Δ) with hDe
    set Dc : ℝ → ℝ := fun Δ => disc Kc t (t + Δ) with hDc
    have dIe : HasDerivWithinAt Ie (flow a U J e t) (Ici 0) 0 := by
      have := hasDerivWithinAt_shift
        (Payoff.integral_upTo_hasDerivWithinAt (a := a) hr hU hJ hh he ht le_rfl)
      simpa [Verif.disc_self] using this
    have dIc : HasDerivWithinAt Ic (flow a U J (fun _ => c) t) (Ici 0) 0 := by
      have := hasDerivWithinAt_shift
        (Payoff.integral_upTo_hasDerivWithinAt (a := a) hr hU hJ hh hcadm ht le_rfl)
      simpa [Verif.disc_self] using this
    have dDe : HasDerivWithinAt De (-Ke t) (Ici 0) 0 :=
      hasDerivWithinAt_disc_shift ht (Payoff.exitRate_meas hh he) (Payoff.exitRate_rcont hh he ht)
    have dDc : HasDerivWithinAt Dc (-Kc t) (Ici 0) 0 :=
      hasDerivWithinAt_disc_shift ht (Payoff.exitRate_meas hh hcadm)
        (Payoff.exitRate_rcont hh hcadm ht)
    have hIe0 : Ie 0 = 0 := by simp [Ie]
    have hIc0 : Ic 0 = 0 := by simp [Ic]
    have hDe0 : De 0 = 1 := by simp [De, disc]
    have hDc0 : Dc 0 = 1 := by simp [Dc, disc]
    have hφ : HasDerivWithinAt (fun Δ => Ic Δ + Dc Δ * ((w t - Ie Δ) / De Δ))
        (flow a U J (fun _ => c) t + (-Kc t * ((w t - Ie 0) / De 0) +
          Dc 0 * ((-flow a U J e t * De 0 - (w t - Ie 0) * -Ke t) / De 0 ^ 2))) (Ici 0) 0 :=
      dIc.add (dDc.mul ((dIe.const_sub (w t)).div dDe (by rw [hDe0]; exact one_ne_zero)))
    have hle := RevealingRR.rderiv_nonpos hφ (by
      filter_upwards [Ioo_mem_nhdsGT hδ] with Δ hΔ
      have hT : t < t + Δ := by linarith [hΔ.1]
      have hT' : t + Δ < t + δ := by linarith [hΔ.2]
      have hv := hval (t + Δ) hT hT'
      have ho := hopt c hc (t + Δ) hT hT'
      have hDpos : 0 < De Δ := Verif.disc_pos _ _ _
      have hw : w (t + Δ) = (w t - Ie Δ) / De Δ := by
        rw [eq_div_iff hDpos.ne']
        simp only [payoffUpTo] at hv
        simp only [Ie, De]
        linarith
      simp only [payoffUpTo] at ho
      simp only [hIe0, hIc0, hDe0, hDc0, sub_zero, div_one, one_mul, zero_add]
      rw [← hw]
      exact ho)
    simp only [hIe0, hDe0, hDc0, sub_zero, div_one, one_mul, one_pow] at hle
    simp only [obj, hKe, hKc, exitRate, flow] at hle ⊢
    linarith
  refine NRS.foc_max (r := r) (J := J t) (h := h t) (wd := -obj a r (U t) (J t) (h t) (w t) (e t))
    ha ⟨he.nonneg t ht, by rw [neg_neg], fun c hc => by rw [neg_neg]; exact hineq c hc⟩

end Generic

/-! ## A comparison lemma for values with downward jumps -/

/-- **Positivity of a value with Bellman inequalities and atoms.** Let `u` be bounded below on
`[0, ∞)`. Suppose that wherever `u_s ≤ 0`, for all `T` slightly after `s`,
`u_T < u_s e^{r (T − s)}` (a non‑positive value is pushed down at least at rate `r`), and that at
every date `s > 0` the left limit of `u` is `θ u_s` with `θ ∈ (0, 1]` (at an atom the value
`u` jumps by the factor `1 − π`, so a negative value does not jump up). Then `u > 0`. Proof: if
`u_{x₁} < 0`, `φ = u e^{−r ·}` stays `≤ φ(x₁)` on `[x₁, ∞)` (the first exit date `x*` contradicts
both properties), so `u_x ≤ −c e^{r x} → −∞`. -/
theorem pos_of_bellman_jump {u : ℝ → ℝ} {r M : ℝ} (hr : 0 < r) (hM : ∀ s, 0 ≤ s → -M ≤ u s)
    (hG : ∀ s, 0 ≤ s → u s ≤ 0 → ∃ δ, 0 < δ ∧ ∀ T, s < T → T < s + δ →
      u T < u s * Real.exp (r * (T - s)))
    (hJ : ∀ s, 0 < s → ∃ θ, 0 < θ ∧ θ ≤ 1 ∧ Tendsto u (𝓝[<] s) (𝓝 (θ * u s))) :
    ∀ s, 0 ≤ s → 0 < u s := by
  intro x₀ hx₀
  by_contra hneg
  push Not at hneg
  -- a date `x₁ ≥ 0` with `u x₁ < 0`
  obtain ⟨x₁, hx₁0, hx₁⟩ : ∃ x₁, 0 ≤ x₁ ∧ u x₁ < 0 := by
    rcases hneg.lt_or_eq with h | h
    · exact ⟨x₀, hx₀, h⟩
    · obtain ⟨δ, hδ, hT⟩ := hG x₀ hx₀ hneg
      refine ⟨x₀ + δ / 2, by linarith, ?_⟩
      have := hT (x₀ + δ / 2) (by linarith) (by linarith)
      rwa [h, zero_mul] at this
  set φ : ℝ → ℝ := fun x => u x * Real.exp (-(r * x)) with hφ
  set c : ℝ := -φ x₁ with hc
  have hcpos : 0 < c := by
    simp only [c, φ]; nlinarith [Real.exp_pos (-(r * x₁))]
  have hu_of : ∀ x, u x = φ x * Real.exp (r * x) := fun x => by
    simp only [φ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  -- the claim: `φ ≤ −c` on `[x₁, ∞)`
  have hclaim : ∀ x, x₁ ≤ x → φ x ≤ -c := by
    by_contra hS
    push Not at hS
    set S := {x | x₁ ≤ x ∧ -c < φ x} with hSdef
    have hne : S.Nonempty := let ⟨x, hx, hφx⟩ := hS; ⟨x, hx, hφx⟩
    have hbdd : BddBelow S := ⟨x₁, fun x hx => hx.1⟩
    set xs := sInf S with hxs
    have hx₁xs : x₁ ≤ xs := le_csInf hne fun x hx => hx.1
    have hbelow : ∀ x, x₁ ≤ x → x < xs → φ x ≤ -c := fun x hx hlt => by
      by_contra h
      push Not at h
      exact absurd (csInf_le hbdd ⟨hx, h⟩) (not_le.2 hlt)
    -- `φ xs ≤ −c`
    have hxs_le : φ xs ≤ -c := by
      rcases hx₁xs.eq_or_lt with h | h
      · rw [← h, hc, neg_neg]
      · have hxs0 : 0 < xs := lt_of_le_of_lt hx₁0 h
        obtain ⟨θ, hθ0, hθ1, hlim⟩ := hJ xs hxs0
        have hlimR : Tendsto (fun x => -c * Real.exp (r * x)) (𝓝[<] xs)
            (𝓝 (-c * Real.exp (r * xs))) :=
          ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
            |>.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
        have hle : θ * u xs ≤ -c * Real.exp (r * xs) := by
          refine le_of_tendsto_of_tendsto hlim hlimR ?_
          filter_upwards [Ioo_mem_nhdsLT h] with x hx
          rw [hu_of x]
          exact mul_le_mul_of_nonneg_right (hbelow x hx.1.le hx.2) (Real.exp_pos _).le
        have hE := Real.exp_pos (r * xs)
        have hu' : u xs ≤ -c * Real.exp (r * xs) := by
          by_contra hgt
          push Not at hgt
          have : θ * (-c * Real.exp (r * xs)) < θ * u xs := mul_lt_mul_of_pos_left hgt hθ0
          nlinarith [mul_pos hcpos hE]
        rw [hu_of xs] at hu'
        exact le_of_mul_le_mul_right (by linarith) hE
    have hxs_neg : u xs ≤ 0 := by
      rw [hu_of xs]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    obtain ⟨δ, hδ, hT⟩ := hG xs (hx₁0.trans hx₁xs) hxs_neg
    -- no point of `S` in `[xs, xs + δ)`
    have hgap : ∀ x ∈ S, xs + δ ≤ x := by
      intro x hx
      by_contra hlt
      push Not at hlt
      have hxsx : xs ≤ x := csInf_le hbdd hx
      rcases hxsx.eq_or_lt with h | h
      · rw [← h] at hx; exact absurd hx.2 (not_lt.2 hxs_le)
      · have h1 := hT x h hlt
        have h2 : φ x < φ xs := by
          simp only [φ]
          have hE : Real.exp (r * (x - xs)) * Real.exp (-(r * x)) = Real.exp (-(r * xs)) := by
            rw [← Real.exp_add]; ring_nf
          calc u x * Real.exp (-(r * x)) < u xs * Real.exp (r * (x - xs)) * Real.exp (-(r * x)) :=
                mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
            _ = u xs * Real.exp (-(r * xs)) := by rw [mul_assoc, hE]
        exact absurd hx.2 (not_lt.2 (h2.le.trans hxs_le))
    have := le_csInf hne hgap
    linarith
  -- `u x ≤ −c e^{r x}` contradicts the lower bound for large `x`
  set X := x₁ + |M| / (c * r) + 1 with hX
  have hX1 : x₁ ≤ X := by
    have : 0 ≤ |M| / (c * r) := div_nonneg (abs_nonneg _) (mul_pos hcpos hr).le
    linarith
  have hX0 : 0 ≤ X := hx₁0.trans hX1
  have h1 := hclaim X hX1
  have h2 := hM X hX0
  have h3 : r * X + 1 ≤ Real.exp (r * X) := by linarith [Real.add_one_le_exp (r * X)]
  have h4 : u X ≤ -c * Real.exp (r * X) := by
    rw [hu_of X]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have h5 : |M| ≤ c * r * X := by
    have hcr : 0 < c * r := mul_pos hcpos hr
    have : c * r * (|M| / (c * r)) = |M| := mul_div_cancel₀ _ hcr.ne'
    nlinarith [mul_nonneg hcr.le hx₁0]
  nlinarith [le_abs_self M, mul_le_mul_of_nonneg_left h3 hcpos.le]

/-! ## The post‑revelation subgame with atoms: definitions -/

/-- **D‑ATOM2.** A Markov strategy of the post‑revelation subgame (firm `A` has revealed) with
atoms of the second revelation: the efforts and `B`'s revelation hazard `GB` of `PostRevStrategy`
(D‑POST), and `B`'s atom function `AB`: a `B` holding an unrevealed breakthrough reveals it at the
instant `t` with probability `AB(x)` when `A`'s belief just before `t` is `x` (`prop:NRS`,
`lem:instantORnever`; D‑POST). -/
structure PostRevStrategyAtom extends PostRevStrategy where
  /-- `B`'s atom: probability of revealing a held breakthrough at an instant. -/
  AB : ℝ → ℝ

/-- An atomless post‑revelation strategy as one with atoms (`AB ≡ 0`). -/
def ofPost (τ : PostRevStrategy) : PostRevStrategyAtom :=
  { toPostRevStrategy := τ, AB := fun _ => 0 }

/-- Probability, from `A`'s perspective just before `s`, that `B` reveals at the instant `s`: `B`
holds an unrevealed breakthrough with probability `pm s` and reveals it with probability
`AB (pm s)`. -/
def atomProbB (τ : PostRevStrategyAtom) (pm : ℝ → ℝ) (s : ℝ) : ℝ := pm s * τ.AB (pm s)

/-- **D‑BAYES with atoms, after a revelation.** `p t`: `A`'s belief at `t` (after `B`'s atom at
`t`), `pm t`: just before `t`; prior `pm 0 = p̂` (an atom at date `0` is `B`'s immediate response).
Between atoms the law of motion of beliefs, Lemma A.2 `lem:lom` (right derivative `drift` with `B`'s
hazards); at an atom Bayes' rule given that the atom did not materialize (`Revelation.postAtom`). As `Atoms.BayesPathAtom`. -/
structure BayesPathPostAtom (ph : ℝ) (τ : PostRevStrategyAtom) (p pm : ℝ → ℝ) : Prop where
  deriv : ∀ t, 0 ≤ t → HasDerivWithinAt p (drift τ.E0B τ.E1B τ.GB (p t)) (Ici t) t
  left_lim : ∀ t, 0 < t → Tendsto p (𝓝[<] t) (𝓝 (pm t))
  init : pm 0 = ph
  jump : ∀ t, 0 ≤ t → p t = postAtom (pm t) (τ.AB (pm t))
  nonneg : ∀ t, 0 ≤ t → 0 ≤ p t
  lt_one : ∀ t, 0 ≤ t → p t < 1
  pm_nonneg : ∀ t, 0 ≤ t → 0 ≤ pm t
  pm_lt_one : ∀ t, 0 ≤ t → pm t < 1

/-- **D‑ATOM‑ISO.** The atom dates (`pa ≠ 0`) are isolated: every date `t ≥ 0` has an atom‑free
right neighbourhood `(t, t + δ)`, every `t > 0` an atom‑free left neighbourhood `(t − δ, t)`
(equivalently, finitely many atoms in every bounded time interval). -/
structure IsolatedAtoms (pa : ℝ → ℝ) : Prop where
  right_gap : ∀ t, 0 ≤ t → ∃ δ, 0 < δ ∧ ∀ u, t < u → u < t + δ → pa u = 0
  left_gap : ∀ t, 0 < t → ∃ δ, 0 < δ ∧ ∀ u, t - δ < u → u < t → pa u = 0

/-- `A`'s exogenous hazard after its revelation: `B` patents (`p E^{1,B}(p)`) or reveals (`GB(p)`).
-/
def hazA (τ : PostRevStrategyAtom) (p : ℝ → ℝ) : ℝ → ℝ := fun s => p s * τ.E1B (p s) + τ.GB (p s)

/-- `A`'s exogenous flow value: `B`'s revelation hazard times the tie value `v11`. -/
def flowA (v11 : ℝ) (τ : PostRevStrategyAtom) (p : ℝ → ℝ) : ℝ → ℝ := fun s => τ.GB (p s) * v11

/-- **D‑PAY with atoms for `A`** (`Atoms.payoffAt`): `A` uses the effort path `e` from `t` (after
`B`'s atom at `t`), against `B`'s hazards of D‑POST and `B`'s atoms, after which `A` gets `v11`. -/
def payA (a v r v11 : ℝ) (τ : PostRevStrategyAtom) (p pm e : ℝ → ℝ) (t : ℝ) : ℝ :=
  payoffAt a r (fun _ => v) (flowA v11 τ p) (hazA τ p) e (atomProbB τ pm) (fun _ => v11) t

/-- `payA` up to the date `T`, with the value `V` received just before `T`
(`Atoms.payoffUpToAt`: `B`'s atoms in `(t, T)` only). -/
def payAUpTo (a v r v11 : ℝ) (τ : PostRevStrategyAtom) (p pm e : ℝ → ℝ) (t T V : ℝ) : ℝ :=
  payoffUpToAt a r (fun _ => v) (flowA v11 τ p) (hazA τ p) e (atomProbB τ pm) (fun _ => v11) t T V

/-- `A`'s value just before `T` when it plays the equilibrium from `T` on: `B`'s atom at `T` gives
`v11` (both breakthroughs public), otherwise `A`'s value `v1A T` at `T`. -/
def contA (v11 : ℝ) (τ : PostRevStrategyAtom) (pm v1A : ℝ → ℝ) (T : ℝ) : ℝ :=
  atomProbB τ pm T * v11 + (1 - atomProbB τ pm T) * v1A T

/-- **MPBE of the post‑revelation subgame with atoms of the second revelation** (`prop:NRS`;
D‑POST, D‑ATOM2, D‑ATOM‑ISO, D‑DP). Prior `p̂`; `p`, `pm`: `A`'s belief
at / just before each date; `v1A`, `v1B`, `v0B`: values at `t` after the atom at `t`.
* regularity: induced paths admissible, `AB ∈ [0, 1]`, Bayes with atoms, isolated atoms;
* `A`: value of the equilibrium effort (`valA`), no deviation (`optA`), both with `A`'s extended
  payoff `payA`; Bellman consistency (`valA_upTo`) and no deviation until `T` followed by
  equilibrium play (`optA_upTo`), with `payAUpTo` and `A`'s value `contA T` just before `T`;
* `B` in state 1 (D‑PAY, no rival atom): no effort deviation (`optB1`), no "work, then reveal at
  `s`" (`optB1_reveal`, value `v11`), no "deviate until `T`, then play the equilibrium"
  (`optB1_upTo`); support of the hazard (`suppB_reveal`), of withholding (`suppB_withhold`, only if
  `B` never reveals with certainty at a later atom, as `Atoms.IsRevMPBEAtom.supp_withhold`), of
  withholding for a short while where `p_t > 0` (`suppB_withhold_upTo`); the held type's choice at
  an atom (`atomB_reveal`, `atomB_withhold`, only where `pm t > 0`);
* `B` in state 0: as in `IsPostRevMPBE`.
With `AB ≡ 0` and `pm = p` an `IsPostRevMPBE` embeds (`isPostRevMPBE_toAtom`); conversely an
equilibrium without atoms is one (`IsPostRevMPBEAtom.toPostRev`). -/
structure IsPostRevMPBEAtom (a v r ph v11 : ℝ) (τ : PostRevStrategyAtom)
    (p pm v1A v1B v0B : ℝ → ℝ) : Prop where
  admA : AdmissiblePath (τ.E1A ∘ p)
  admB1 : AdmissiblePath (τ.E1B ∘ p)
  admB0 : AdmissiblePath (τ.E0B ∘ p)
  admG : AdmissiblePath (τ.GB ∘ p)
  AB_mem : ∀ x ∈ Ico (0 : ℝ) 1, 0 ≤ τ.AB x ∧ τ.AB x ≤ 1
  bayes : BayesPathPostAtom ph τ p pm
  isolated : IsolatedAtoms (atomProbB τ pm)
  valA : ∀ t, 0 ≤ t → v1A t = payA a v r v11 τ p pm (τ.E1A ∘ p) t
  optA : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e → payA a v r v11 τ p pm e t ≤ v1A t
  valA_upTo : ∀ t, 0 ≤ t → ∀ T, t < T →
    v1A t = payAUpTo a v r v11 τ p pm (τ.E1A ∘ p) t T (contA v11 τ pm v1A T)
  optA_upTo : ∀ t, 0 ≤ t → ∀ e T, AdmissiblePath e → t < T →
    payAUpTo a v r v11 τ p pm e t T (contA v11 τ pm v1A T) ≤ v1A t
  optB1 : ∀ t, 0 ≤ t → ∀ e, AdmissiblePath e →
    payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t ≤ v1B t
  optB1_reveal : ∀ t, 0 ≤ t → ∀ e s, AdmissiblePath e → t ≤ s →
    payoffUpTo a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t s v11 ≤ v1B t
  optB1_upTo : ∀ t, 0 ≤ t → ∀ e T, AdmissiblePath e → t < T →
    payoffUpTo a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) e t T (v1B T) ≤ v1B t
  suppB_reveal : ∀ t, 0 ≤ t → 0 < τ.GB (p t) → v11 = v1B t
  suppB_withhold : ∀ t, 0 ≤ t → (τ.GB (p t) < τ.E0B (p t) ∨ 0 < p t) →
    (∀ u, t < u → 0 < pm u → τ.AB (pm u) < 1) → postWithholdB a v r τ.toPostRevStrategy p t = v1B t
  suppB_withhold_upTo : ∀ t, 0 ≤ t → 0 < p t → ∃ δ, 0 < δ ∧ ∀ T, t < T → T < t + δ →
    v1B t = payoffUpTo a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (τ.E1B ∘ p) t T (v1B T)
  atomB_reveal : ∀ t, 0 ≤ t → 0 < pm t → 0 < τ.AB (pm t) → v1B t ≤ v11
  atomB_withhold : ∀ t, 0 ≤ t → 0 < pm t → τ.AB (pm t) < 1 → v11 ≤ v1B t
  valB0 : ∀ t, 0 ≤ t → v0B t = payoff a r v1B (fun _ => 0) (τ.E1A ∘ p) (τ.E0B ∘ p) t
  optB0 : ∀ t, 0 ≤ t → ∀ e W, AdmissiblePath e → BoundedPath W → (∀ s, 0 ≤ s → W s ≤ v1B s) →
    payoff a r W (fun _ => 0) (τ.E1A ∘ p) e t ≤ v0B t

/-! ## Measurability of a right‑continuous path -/

/-- A path right‑continuous at every date `≥ 0` is a.e.‑strongly measurable on `[0, ∞)` (limit of
the step functions `x ↦ f(⌈2ⁿ x⌉ / 2ⁿ)`). Needed because a belief path with atoms is right‑
continuous but not continuous. -/
theorem aestronglyMeasurable_of_rcont {f : ℝ → ℝ}
    (hf : ∀ x, 0 ≤ x → ContinuousWithinAt f (Ici x) x) :
    AEStronglyMeasurable f (volume.restrict (Ici 0)) := by
  set g : ℕ → ℝ → ℝ := fun n x => f ((⌈x * 2 ^ n⌉ : ℝ) / 2 ^ n) with hg
  have hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ici 0)) := by
    intro n
    have h1 : Measurable fun x : ℝ => ⌈x * 2 ^ n⌉ :=
      Int.measurable_ceil.comp (measurable_id.mul_const _)
    have h2 : Measurable fun k : ℤ => f ((k : ℝ) / 2 ^ n) := measurable_of_countable _
    exact (h2.comp h1).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hgm ?_
  refine (ae_restrict_iff' measurableSet_Ici).2 (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := hx
  have hb : ∀ n : ℕ, x ≤ (⌈x * 2 ^ n⌉ : ℝ) / 2 ^ n ∧
      (⌈x * 2 ^ n⌉ : ℝ) / 2 ^ n ≤ x + (1 / 2) ^ n := by
    intro n
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h1 := Int.le_ceil (x * 2 ^ n)
    have h2 := Int.ceil_lt_add_one (x * 2 ^ n)
    constructor
    · rw [le_div_iff₀ hp]; exact h1
    · rw [div_le_iff₀ hp, add_mul, one_div_pow, one_div, inv_mul_cancel₀ hp.ne']
      linarith
  have hy : Tendsto (fun n : ℕ => (⌈x * 2 ^ n⌉ : ℝ) / 2 ^ n) atTop (𝓝[≥] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => (hb n).1⟩
    have hup : Tendsto (fun n : ℕ => x + (1 / 2 : ℝ) ^ n) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => (hb n).1)
      (fun n => (hb n).2)
  exact (hf x hx0).tendsto.comp hy

/-- No atom in `(t, T)`: `Atoms.payoffUpToAt` is D‑PAY's `payoffUpTo` (the survival factor through
the rival's atoms is `1` on `[t, T]` and no atom term is collected). -/
theorem payoffUpToAt_eq_of_gap {a r : ℝ} {U J h e pa Jat : ℝ → ℝ} {t T V : ℝ} (htT : t ≤ T)
    (hpa : ∀ u, t < u → u < T → pa u = 0) :
    payoffUpToAt a r U J h e pa Jat t T V = payoffUpTo a r U J h e t T V := by
  have hS : ∀ s, s ≤ T → survAt pa t s = 1 := fun s hs => by
    have : IsEmpty {u : ℝ // t < u ∧ u < s ∧ pa u ≠ 0} :=
      ⟨fun u => u.2.2.2 (hpa u u.2.1 (lt_of_lt_of_le u.2.2.1 hs))⟩
    unfold survAt
    exact tprod_empty
  have hE : IsEmpty {u : ℝ // t < u ∧ u < T ∧ pa u ≠ 0} :=
    ⟨fun u => u.2.2.2 (hpa u u.2.1 u.2.2.1)⟩
  unfold payoffUpToAt payoffUpTo
  rw [tsum_empty, add_zero, hS T le_rfl, mul_one]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le htT] at hs
  simp only [hS s hs.2, mul_one]

/-! ## The post‑revelation subgame with atoms: Proposition 9 `prop:NRS` -/

section Subgame

variable {a v r ph v11 : ℝ} {τ : PostRevStrategyAtom} {p pm v1A v1B v0B : ℝ → ℝ}

/-- The belief path is right‑continuous (it has right derivatives). -/
theorem p_rcont (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) {s : ℝ} (hs : 0 ≤ s) :
    ContinuousWithinAt p (Ici s) s :=
  (H.bayes.deriv s hs).continuousWithinAt

/-- `A`'s exogenous hazard `p E^{1,B}(p) + GB(p)` is admissible. -/
theorem hazA_adm (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    AdmissiblePath (hazA τ p) where
  meas := ((aestronglyMeasurable_of_rcont fun _ hs => p_rcont H hs).mul H.admB1.meas).add
    H.admG.meas
  nonneg := fun s hs =>
    add_nonneg (mul_nonneg (H.bayes.nonneg s hs) (H.admB1.nonneg s hs)) (H.admG.nonneg s hs)
  bdd := by
    obtain ⟨M1, hM1⟩ := H.admB1.bdd
    obtain ⟨MG, hMG⟩ := H.admG.bdd
    refine ⟨M1 + MG, fun s hs => ?_⟩
    have h1 := H.bayes.nonneg s hs
    have h2 := H.bayes.lt_one s hs
    have h3 : 0 ≤ τ.E1B (p s) := H.admB1.nonneg s hs
    have h4 : τ.E1B (p s) ≤ M1 := hM1 s hs
    have h5 : τ.GB (p s) ≤ MG := hMG s hs
    simp only [hazA]
    nlinarith
  rcont := fun s hs => ((p_rcont H hs).mul (H.admB1.rcont s hs)).add (H.admG.rcont s hs)

/-- `A`'s exogenous flow value `GB(p) v11` is a `BoundedPath`. -/
theorem flowA_bdd (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    BoundedPath (flowA v11 τ p) where
  meas := H.admG.meas.mul_const v11
  bdd := by
    obtain ⟨MG, hMG⟩ := H.admG.bdd
    refine ⟨MG * |v11|, fun s hs => ?_⟩
    have h0 : 0 ≤ τ.GB (p s) := H.admG.nonneg s hs
    have h1 : τ.GB (p s) ≤ MG := hMG s hs
    simp only [flowA]
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  rcont := fun s hs => (H.admG.rcont s hs).mul continuousWithinAt_const

/-- The atom probability lies in `[0, 1)` (`pm < 1`, `AB ∈ [0, 1]`). -/
theorem atomProbB_mem (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ atomProbB τ pm t ∧ atomProbB τ pm t < 1 := by
  have h0 := H.bayes.pm_nonneg t ht
  have h1 := H.bayes.pm_lt_one t ht
  obtain ⟨hA0, hA1⟩ := H.AB_mem (pm t) ⟨h0, h1⟩
  refine ⟨mul_nonneg h0 hA0, ?_⟩
  simp only [atomProbB]
  nlinarith

/-- **`B` never values below `v11`**: revealing at once is a deviation (`optB1_reveal`, `s = t`). -/
theorem w11_le (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    ∀ t, 0 ≤ t → v11 ≤ v1B t := fun t ht => by
  have := H.optB1_reveal t ht (τ.E1B ∘ p) t H.admB1 le_rfl
  rwa [Payoff.payoffUpTo_self] at this

/-- **`B`'s hazard of patenting is below `e11`** (`prop:NRS`, step 2 of `NRS.hazB_lt`, with atoms):
where `p_t > 0`, withholding for a short while is in `B`'s support (`suppB_withhold_upTo`) and no
short deviation pays (`optB1_upTo`), so `a e^{1,B} = max(v − v^{1,B}, 0) ≤ v − v11 = a e11`
(`foc_of_upTo`). -/
theorem hazB_lt {e11 : ℝ} (ha : 0 < a) (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    ∀ t, 0 ≤ t → p t * τ.E1B (p t) < e11 := by
  intro t ht
  rcases (H.bayes.nonneg t ht).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hCI.pos
  obtain ⟨δ, hδ, hval⟩ := H.suppB_withhold_upTo t ht hpos
  have hfoc := foc_of_upTo (U := fun _ => v) (J := fun _ => 0) (h := τ.E1A ∘ p)
    (e := τ.E1B ∘ p) ha hr (NRS.boundedPath_const v) (NRS.boundedPath_const 0) H.admA H.admB1 ht
    hδ hval (fun c hc T hT1 _ => H.optB1_upTo t ht _ T (admissible_const hc) hT1)
  have hw := w11_le H t ht
  have he1 : τ.E1B (p t) ≤ e11 := by
    have : a * τ.E1B (p t) ≤ a * e11 := by
      have h1 : a * τ.E1B (p t) = max (v - v1B t) 0 := hfoc
      rw [h1]
      exact max_le (by linarith [hCI.foc]) (by nlinarith [hCI.pos])
    exact le_of_mul_le_mul_left this ha
  have := H.bayes.lt_one t ht
  have h3 : 0 ≤ τ.E1B (p t) := H.admB1.nonneg t ht
  nlinarith [hCI.pos]

/-- `A`'s value is non‑negative: the zero effort path earns a non‑negative payoff (all flows and
atom terms are `≥ 0`), and it is a deviation (`optA`). -/
theorem v1A_nonneg (hv11 : 0 ≤ v11) (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    ∀ t, 0 ≤ t → 0 ≤ v1A t := by
  intro t ht
  refine le_trans ?_ (H.optA t ht _ (admissible_const le_rfl))
  unfold payA payoffAt
  have hS : ∀ s, 0 ≤ survAt (atomProbB τ pm) t s := fun s => tprod_nonneg fun u => by
    have := (atomProbB_mem H (ht.trans u.2.1.le)).2
    linarith
  refine add_nonneg (setIntegral_nonneg measurableSet_Ioi fun s hs => ?_) (tsum_nonneg fun u => ?_)
  · have hs0 : 0 ≤ s := ht.trans (le_of_lt hs)
    have hg : 0 ≤ τ.GB (p s) := H.admG.nonneg s hs0
    refine mul_nonneg (mul_nonneg (Verif.disc_pos _ _ _).le (hS s)) ?_
    simp only [flow, flowA]
    nlinarith
  · exact mul_nonneg (mul_nonneg (mul_nonneg (Verif.disc_pos _ _ _).le (hS u))
      (atomProbB_mem H (ht.trans u.2.1.le)).1) hv11

/-- **`A`'s value exceeds `v11` at every date** (`prop:NRS`, step 3 of `NRS.effA_lt`, with atoms).
With `u = v^{1,A} − v11`: in the atom‑free gap after `s`, "work at `e11` until `T`, then play the
equilibrium" (`optA_upTo`) gives `u_s > disc(s, T) u_T` (`upTo_e11_gt`, with `B`'s patent hazard
`< e11`, `hazB_lt`); at an atom `u` jumps by the factor `1 − π` (`valA_upTo`,
`tendsto_payoffUpTo_left`); `u ≥ −v11`. Then `pos_of_bellman_jump`. -/
theorem v11_lt_v1A {e11 : ℝ} (ha : 0 < a) (hr : 0 < r) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) : ∀ t, 0 ≤ t → v11 < v1A t := by
  obtain ⟨hv11, -, hfl⟩ := NRS.ci11_facts ha hCI hr
  have hq := hazB_lt ha hr hCI H
  have hhA := hazA_adm H
  have hJA := flowA_bdd H
  have he11 := admissible_const hCI.pos.le
  have hG : ∀ s, 0 ≤ s → v1A s - v11 ≤ 0 → ∃ δ, 0 < δ ∧ ∀ T, s < T → T < s + δ →
      v1A T - v11 < (v1A s - v11) * Real.exp (r * (T - s)) := by
    intro s hs hus
    obtain ⟨δ₁, hδ₁, hgap⟩ := H.isolated.right_gap s hs
    obtain ⟨ε, hε, hgt⟩ := upTo_e11_gt (a := a) (J := flowA v11 τ p) (h := hazA τ p) hr hfl
      hCI.pos.le hJA hhA hs (by
        have := hq s hs
        simp only [hazA, flowA]
        nlinarith)
    refine ⟨min δ₁ ε, lt_min hδ₁ hε, fun T hsT hTd => ?_⟩
    have hT1 : T < s + δ₁ := lt_of_lt_of_le hTd (by linarith [min_le_left δ₁ ε])
    have hT2 : T < s + ε := lt_of_lt_of_le hTd (by linarith [min_le_right δ₁ ε])
    have hopt := H.optA_upTo s hs (fun _ => e11) T he11 hsT
    rw [payAUpTo, payoffUpToAt_eq_of_gap hsT.le (fun u hu1 hu2 => hgap u hu1 (hu2.trans hT1)),
      contA, hgap T hsT hT1, zero_mul, zero_add, sub_zero, one_mul,
      payoffUpTo_terminal _ _ _ _ _ _ s T (v1A T) v11] at hopt
    have h1 := hgt T hsT hT2
    set D := disc (exitRate r (hazA τ p) (fun _ => e11)) s T with hDdef
    have hD : 0 < D := Verif.disc_pos _ _ _
    have hDle : D ≤ Real.exp (-(r * (T - s))) :=
      Payoff.disc_exitRate_le hr hhA he11 hs hsT.le
    have hEpos := Real.exp_pos (r * (T - s))
    have hDE : D * Real.exp (r * (T - s)) ≤ 1 := by
      calc D * Real.exp (r * (T - s)) ≤ Real.exp (-(r * (T - s))) * Real.exp (r * (T - s)) :=
            mul_le_mul_of_nonneg_right hDle hEpos.le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hk : D * (v1A T - v11) < v1A s - v11 := by linarith
    have hneg : v1A T - v11 < 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_nonneg hD.le hc]
    have k1 : (v1A T - v11) ≤ (v1A T - v11) * (D * Real.exp (r * (T - s))) := by
      nlinarith
    have k2 : (v1A T - v11) * (D * Real.exp (r * (T - s))) <
        (v1A s - v11) * Real.exp (r * (T - s)) := by
      have := mul_lt_mul_of_pos_right hk hEpos
      linarith
    linarith
  have hJ : ∀ s, 0 < s → ∃ θ, 0 < θ ∧ θ ≤ 1 ∧
      Tendsto (fun x => v1A x - v11) (𝓝[<] s) (𝓝 (θ * (v1A s - v11))) := by
    intro s hs
    obtain ⟨δ₂, hδ₂, hgap⟩ := H.isolated.left_gap s hs
    obtain ⟨hπ0, hπ1⟩ := atomProbB_mem H hs.le
    refine ⟨1 - atomProbB τ pm s, by linarith, by linarith, ?_⟩
    have hlim := tendsto_payoffUpTo_left (a := a) hr (NRS.boundedPath_const v) hJA hhA H.admA hs
      (contA v11 τ pm v1A s)
    have hc : contA v11 τ pm v1A s - v11 = (1 - atomProbB τ pm s) * (v1A s - v11) := by
      simp only [contA]; ring
    rw [← hc]
    refine (hlim.sub_const v11).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show max 0 (s - δ₂) < s from max_lt hs (by linarith))]
      with x hx
    have hx0 : 0 ≤ x := (le_max_left _ _).trans hx.1.le
    have hxs : x < s := hx.2
    have hv := H.valA_upTo x hx0 s hxs
    rw [payAUpTo, payoffUpToAt_eq_of_gap hxs.le (fun u hu1 hu2 =>
      hgap u (lt_of_le_of_lt (le_max_right _ _) (hx.1.trans hu1)) hu2)] at hv
    rw [hv]
  have hpos := pos_of_bellman_jump (u := fun s => v1A s - v11) (M := v11) hr
    (fun s hs => by have := v1A_nonneg hv11.le H s hs; linarith) hG hJ
  intro t ht
  have := hpos t ht
  linarith

/-- **Proposition 9 `prop:NRS` with atoms: no atom of the second revelation carries mass** (`prop:NRS`,
`lem:instantORnever`; D‑POST). In every MPBE of the post‑revelation subgame
with atoms (`IsPostRevMPBEAtom`), `a, v, r > 0`, with the `(1,1)` values `v11` (`CompleteInfo11`),
`π_t = pm_t AB(pm_t) = 0` at every date. At an atom date `t` (`pm_t > 0`, `AB(pm_t) > 0`), `B`
must be indifferent, `v^{1,B}_t = v11` (`atomB_reveal`, `w11_le`); but `A`'s value exceeds `v11`
(`v11_lt_v1A`), so `A` works less than `e11` at `t` (`A`'s HJB in the atom‑free gap after `t`,
`foc_of_upTo`), and `B`'s deviation "work at `e11` for a short while, then reveal" earns more than
`v11` (`upTo_e11_gt`, `optB1_reveal`). -/
theorem IsPostRevMPBEAtom.noAtom {e11 : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hCI : CompleteInfo11 a v r e11 v11) (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    ∀ t, 0 ≤ t → atomProbB τ pm t = 0 := by
  intro t ht
  have hm0 := H.bayes.pm_nonneg t ht
  have hm1 := H.bayes.pm_lt_one t ht
  obtain ⟨hA0, hA1⟩ := H.AB_mem (pm t) ⟨hm0, hm1⟩
  by_contra hne
  have hpos : 0 < pm t := lt_of_le_of_ne hm0 fun h => hne (by simp [atomProbB, ← h])
  have hApos : 0 < τ.AB (pm t) := lt_of_le_of_ne hA0 fun h => hne (by simp [atomProbB, ← h])
  obtain ⟨hv11, -, hfl⟩ := NRS.ci11_facts ha hCI hr
  -- `B` is indifferent at `t`
  have hB : v1B t = v11 := le_antisymm (H.atomB_reveal t ht hpos hApos) (w11_le H t ht)
  -- `A`'s first‑order condition at `t`, in the atom‑free gap after `t`
  obtain ⟨δ₁, hδ₁, hgap⟩ := H.isolated.right_gap t ht
  have hconv : ∀ (e : ℝ → ℝ) (T : ℝ), t < T → T < t + δ₁ →
      payAUpTo a v r v11 τ p pm e t T (contA v11 τ pm v1A T) =
        payoffUpTo a r (fun _ => v) (flowA v11 τ p) (hazA τ p) e t T (v1A T) := by
    intro e T h1 h2
    rw [payAUpTo, payoffUpToAt_eq_of_gap h1.le (fun u hu1 hu2 => hgap u hu1 (hu2.trans h2)),
      contA, hgap T h1 h2, zero_mul, zero_add, sub_zero, one_mul]
  have hfoc := foc_of_upTo (U := fun _ => v) (J := flowA v11 τ p) (h := hazA τ p)
    (e := τ.E1A ∘ p) (w := v1A) ha hr (NRS.boundedPath_const v) (flowA_bdd H) (hazA_adm H) H.admA
    ht hδ₁ (fun T h1 h2 => (H.valA_upTo t ht T h1).trans (hconv _ T h1 h2))
    (fun c hc T h1 h2 => by
      rw [← hconv _ T h1 h2]; exact H.optA_upTo t ht _ T (admissible_const hc) h1)
  have hA := v11_lt_v1A ha hr hCI H t ht
  have hE1A : τ.E1A (p t) < e11 := by
    have h1 : a * τ.E1A (p t) = max (v - v1A t) 0 := hfoc
    have h2 : a * τ.E1A (p t) < a * e11 := by
      rw [h1, hCI.foc]
      exact max_lt (by linarith) (by nlinarith [hCI.pos])
    exact lt_of_mul_lt_mul_left h2 ha.le
  -- `B`'s deviation: work at `e11` until `T`, then reveal
  obtain ⟨ε, hε, hgt⟩ := upTo_e11_gt (a := a) (J := fun _ => 0) (h := τ.E1A ∘ p) hr hfl
    hCI.pos.le (NRS.boundedPath_const 0) H.admA ht (by
      simp only [Function.comp_apply, add_zero]
      exact mul_pos (by linarith) hv11)
  have h1 := hgt (t + ε / 2) (by linarith) (by linarith)
  have h2 := H.optB1_reveal t ht (fun _ => e11) (t + ε / 2) (admissible_const hCI.pos.le)
    (by linarith)
  linarith

/-- Without an atom at `t` the belief does not jump (`postAtom x 0 = postAtom 0 α = x`). -/
theorem BayesPathPostAtom.jump_of_zero (H : BayesPathPostAtom ph τ p pm) {t : ℝ} (ht : 0 ≤ t)
    (h : atomProbB τ pm t = 0) : pm t = p t := by
  rw [H.jump t ht]
  rcases mul_eq_zero.1 h with h | h
  · rw [h]; simp [postAtom]
  · rw [h]; simp [postAtom]

/-- **Bayes without atoms.** If no atom carries mass, the extended belief path is a `BayesPath`
(continuous: right‑continuous by the right derivative, and its left limits are its values). -/
theorem BayesPathPostAtom.toBayesPath (H : BayesPathPostAtom ph τ p pm)
    (h0 : ∀ s, 0 ≤ s → atomProbB τ pm s = 0) : BayesPath ph τ.E0B τ.E1B τ.GB p := by
  have hpm : ∀ t, 0 ≤ t → pm t = p t := fun t ht => H.jump_of_zero ht (h0 t ht)
  refine ⟨fun t ht => ?_, H.deriv, by rw [← hpm 0 le_rfl, H.init], H.nonneg, H.lt_one⟩
  have hr : ContinuousWithinAt p (Ici t) t := (H.deriv t ht).continuousWithinAt
  rcases eq_or_lt_of_le (mem_Ici.1 ht) with h | h
  · subst h; exact hr
  · have hl : ContinuousWithinAt p (Iio t) t := by
      have := H.left_lim t h
      rwa [hpm t h.le] at this
    exact (continuousAt_iff_continuous_left_right.2
      ⟨continuousWithinAt_Iio_iff_Iic.1 hl, hr⟩).continuousWithinAt

/-- **Reduction.** An extended post‑revelation equilibrium in which no atom carries mass is an
`IsPostRevMPBE` (same strategy without `AB`, same paths and values), and `pm = p`. -/
theorem IsPostRevMPBEAtom.toPostRev (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B)
    (h0 : ∀ s, 0 ≤ s → atomProbB τ pm s = 0) :
    IsPostRevMPBE a v r ph v11 τ.toPostRevStrategy p v1A v1B v0B ∧ ∀ t, 0 ≤ t → pm t = p t := by
  have hpm : ∀ t, 0 ≤ t → pm t = p t := fun t ht => H.bayes.jump_of_zero ht (h0 t ht)
  have hpa : ∀ t, 0 ≤ t → ∀ u, t < u → atomProbB τ pm u = 0 := fun t ht u hu =>
    h0 u (ht.trans hu.le)
  refine ⟨{
    admA := H.admA
    admB1 := H.admB1
    admB0 := H.admB0
    admG := H.admG
    bayes := H.bayes.toBayesPath h0
    valA := fun t ht => by
      rw [H.valA t ht, payA, Atoms.payoffAt_eq_payoff (hpa t ht)]; rfl
    optA := fun t ht e he => by
      have := H.optA t ht e he
      rwa [payA, Atoms.payoffAt_eq_payoff (hpa t ht)] at this
    optB1 := H.optB1
    optB1_reveal := H.optB1_reveal
    suppB_reveal := H.suppB_reveal
    suppB_withhold := fun t ht htr => H.suppB_withhold t ht htr fun u hu hpos => by
      have h := h0 u (ht.trans hu.le)
      unfold atomProbB at h
      rw [(mul_eq_zero.1 h).resolve_left hpos.ne']
      exact zero_lt_one
    valB0 := H.valB0
    optB0 := H.optB0 }, hpm⟩

/-- **Proposition 9 (`prop:NRS`) for the subgame with atoms of the second revelation** (D‑POST):
in every MPBE of the post‑revelation subgame with atoms, `a, v, r > 0`, `B` never
reveals after `A`'s revelation — no atom carries mass and the hazard vanishes (`GB(p_t) = 0`) —,
the belief does not jump (`pm = p`), `B` strictly prefers withholding (`v11 < v^{1,B}_t`), and the
profile is an MPBE of the asymmetric game of Section `sec:ass` (`IsAsymMPBE`). From
`IsPostRevMPBEAtom.noAtom`, the reduction `toPostRev` and `Main.nrsNec`. -/
theorem IsPostRevMPBEAtom.prop8 {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hCI : CompleteInfo11 a v r e11 v11) (H : IsPostRevMPBEAtom a v r ph v11 τ p pm v1A v1B v0B) :
    (∀ t, 0 ≤ t → atomProbB τ pm t = 0 ∧ pm t = p t ∧ τ.GB (p t) = 0 ∧ v11 < v1B t) ∧
      IsAsymMPBE a v r ph τ.toPostRevStrategy.toAsym p v1A v1B v0B := by
  have h0 := H.noAtom ha hr hCI
  obtain ⟨hR, hpm⟩ := H.toPostRev h0
  have hph0 : 0 ≤ ph := by rw [← H.bayes.init]; exact H.bayes.pm_nonneg 0 le_rfl
  have hph1 : ph < 1 := by rw [← H.bayes.init]; exact H.bayes.pm_lt_one 0 le_rfl
  obtain ⟨hG, hA⟩ := Main.nrsNec a v r ph e11 v11 τ.toPostRevStrategy p v1A v1B v0B ha hv hr hph0
    hph1 hCI hR
  exact ⟨fun t ht => ⟨h0 t ht, hpm t ht, (hG t ht).1, (hG t ht).2⟩, hA⟩

end Subgame

/-! ## Atomless equilibria embed -/

section Embedding

variable {a v r ph v11 : ℝ} {τ : PostRevStrategy} {p v1A v1B v0B : ℝ → ℝ}

theorem atomProbB_ofPost (pm : ℝ → ℝ) (s : ℝ) : atomProbB (ofPost τ) pm s = 0 := by
  simp [atomProbB, ofPost]

/-- **Embedding.** Every MPBE of the post‑revelation subgame (`IsPostRevMPBE`) is one of the
extended class (`AB ≡ 0`, `pm = p`). The finite‑horizon fields (D‑DP) are `payoff_bellman`
and `verificationUpTo` for the values `v^{1,A}` and `v^{1,B}`, whose HJB is
`hjbEq_of_opt`; `v^{1,B}` is the withholding payoff by `Main.nrsNec` (`IsAsymMPBE.valB1`).
-/
theorem isPostRevMPBE_toAtom {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r) (hph0 : 0 ≤ ph)
    (hph1 : ph < 1) (hCI : CompleteInfo11 a v r e11 v11)
    (H : IsPostRevMPBE a v r ph v11 τ p v1A v1B v0B) :
    IsPostRevMPBEAtom a v r ph v11 (ofPost τ) p p v1A v1B v0B := by
  have hN := Main.nrsNec a v r ph e11 v11 τ p v1A v1B v0B ha hv hr hph0 hph1 hCI H
  have hπ : ∀ s, atomProbB (ofPost τ) p s = 0 := atomProbB_ofPost p
  have hUv := NRS.boundedPath_const v
  have hAJ := NRS.flowA_bdd H
  have hAh := NRS.hazA_adm H
  have hAhjb := hjbEq_of_opt payoff_bellman payoff_local payoff_deriv oneShot_admissible ha hr hUv
    hAJ hAh H.admA H.valA H.optA
  have hAc : ContinuousOn v1A (Ici 0) :=
    (payoff_deriv a r _ _ _ _ hr hUv hAJ hAh H.admA).1.congr (fun t ht => H.valA t ht)
  have hvB1 : ∀ t, 0 ≤ t →
      v1B t = payoff a r (fun _ => v) (fun _ => 0) (τ.E1A ∘ p) (τ.E1B ∘ p) t := hN.2.valB1
  have hB0 := NRS.boundedPath_const 0
  have hBhjb := hjbEq_of_opt payoff_bellman payoff_local payoff_deriv oneShot_admissible ha hr hUv
    hB0 H.admA H.admB1 hvB1 H.optB1
  have hBc : ContinuousOn v1B (Ici 0) :=
    (payoff_deriv a r _ _ _ _ hr hUv hB0 H.admA H.admB1).1.congr (fun t ht => hvB1 t ht)
  have hpa : ∀ (e : ℝ → ℝ) (t T V : ℝ), payAUpTo a v r v11 (ofPost τ) p p e t T V =
      payoffUpTo a r (fun _ => v) (fun s => τ.GB (p s) * v11)
        (fun s => p s * τ.E1B (p s) + τ.GB (p s)) e t T V :=
    fun _ _ _ _ => Atoms.payoffUpToAt_eq_payoffUpTo (fun u _ => hπ u)
  have hca : ∀ T, contA v11 (ofPost τ) p v1A T = v1A T := fun T => by
    simp only [contA, hπ, zero_mul, zero_add, sub_zero, one_mul]
  have hpay : ∀ (e : ℝ → ℝ) (t : ℝ), payA a v r v11 (ofPost τ) p p e t =
      payoff a r (fun _ => v) (fun s => τ.GB (p s) * v11)
        (fun s => p s * τ.E1B (p s) + τ.GB (p s)) e t :=
    fun _ _ => Atoms.payoffAt_eq_payoff (fun u _ => hπ u)
  exact {
    admA := H.admA
    admB1 := H.admB1
    admB0 := H.admB0
    admG := H.admG
    AB_mem := fun _ _ => ⟨le_rfl, zero_le_one⟩
    bayes := {
      deriv := H.bayes.deriv
      left_lim := fun t ht =>
        ((H.bayes.cont t (mem_Ici.2 ht.le)).continuousAt (Ici_mem_nhds ht)).tendsto.mono_left
          nhdsWithin_le_nhds
      init := H.bayes.init
      jump := fun t _ => by simp [ofPost, postAtom]
      nonneg := H.bayes.nonneg
      lt_one := H.bayes.lt_one
      pm_nonneg := H.bayes.nonneg
      pm_lt_one := H.bayes.lt_one }
    isolated := ⟨fun _ _ => ⟨1, one_pos, fun u _ _ => hπ u⟩,
      fun _ _ => ⟨1, one_pos, fun u _ _ => hπ u⟩⟩
    valA := fun t ht => by rw [hpay]; exact H.valA t ht
    optA := fun t ht e he => by rw [hpay]; exact H.optA t ht e he
    valA_upTo := fun t ht T hT => by
      rw [hpa, hca, H.valA T (ht.trans hT.le), H.valA t ht]
      exact payoff_bellman a r _ _ _ _ hr hUv hAJ hAh H.admA t T ht hT.le
    optA_upTo := fun t ht e T he hT => by
      rw [hpa, hca]
      exact verificationUpTo payoff_integrable a r _ _ _ v1A _ ha hr hUv hAJ hAh hAc
        (fun t ht => (hAhjb t ht).1) (fun t ht => (hAhjb t ht).2.2.2) e he t T (v1A T) ht hT.le
        le_rfl
    optB1 := H.optB1
    optB1_reveal := H.optB1_reveal
    optB1_upTo := fun t ht e T he hT =>
      verificationUpTo payoff_integrable a r _ _ _ v1B _ ha hr hUv hB0 H.admA hBc
        (fun t ht => (hBhjb t ht).1) (fun t ht => (hBhjb t ht).2.2.2) e he t T (v1B T) ht hT.le
        le_rfl
    suppB_reveal := H.suppB_reveal
    suppB_withhold := fun t ht htr _ => H.suppB_withhold t ht htr
    suppB_withhold_upTo := fun t ht _ => ⟨1, one_pos, fun T hT _ => by
      rw [hvB1 T (ht.trans hT.le), hvB1 t ht]
      exact payoff_bellman a r _ _ _ _ hr hUv hB0 H.admA H.admB1 t T ht hT.le⟩
    atomB_reveal := fun _ _ _ h => by simp [ofPost] at h
    atomB_withhold := fun t ht _ _ => (hN.1 t ht).2.le
    valB0 := H.valB0
    optB0 := H.optB0 }

end Embedding

end

end RevealingRR.Model.AtomsPost
