import RevealingRR.ModelAtomsPost

/-!
# Proposition 8 `nprop:alleq` with atoms of revelation in both stages

Builds on `ModelAtoms.lean` (atoms before the first revelation, `lem:instantORnever`) and
`ModelAtomsPost.lean` (atoms of the second revelation, `prop:NRS`). In `ModelAtoms`' whole game (`Atoms.IsRevGameMPBEAtom`) the
post‑revelation subgame was still atomless (`IsPostRevMPBE`). Here both stages allow atoms:

* `PostPathAtom`: the data of one post‑revelation subgame, now with the belief `pm` just before each
  date; `revValA`: `A`'s value at the moment of its revelation, **before** `B`'s possible immediate
  response (an atom at date `0`): `π_0 v11 + (1 − π_0) v^{1,A}_0` (D‑TIE: if `B` responds at once,
  both breakthroughs are public);
* `IsRevGameMPBEAtom2` (D‑POST with atoms in both stages): for every prior an equilibrium of the
  post‑revelation subgame with atoms (`IsPostRevMPBEAtom`, one strategy `τ` with `AB`), and the
  pre‑revelation equilibrium with atoms (`Atoms.IsRevMPBEAtom`) evaluated at `revValA` and at `B`'s
  values at date `0`; `IsFullGameMPBEAtom2` adds the `(1,1)` subgame.

## Results

* `IsRevGameMPBEAtom2.toAtomGame`, `IsFullGameMPBEAtom2.toAtomFull`: every equilibrium of the game
  with atoms in both stages is one of `ModelAtoms`' class (`Atoms.IsRevGameMPBEAtom`, resp.
  `Atoms.IsFullGameMPBEAtom`), and in every subgame no atom carries mass, the belief does not jump,
  `GB = 0` and `B` strictly prefers withholding (`IsPostRevMPBEAtom.prop8`: Proposition 9 `prop:NRS` with atoms);
  conversely `ModelAtoms`' equilibria embed (`isRevGameMPBEAtom_toAtom2`, `…Full…`).
* `gameProp12GeneralAtom2 : Atoms.GameProp12GeneralAtomStatement → GameProp12GeneralAtom2Statement`
  and `gameProp12Atom2 : Atoms.GameProp12AtomStatement → GameProp12Atom2Statement`: **Proposition 8
  (`nprop:alleq`) for the game with atoms of revelation in both stages** (for all `a, v, r > 0`
  with the `(1,1)` subgame; resp. at `a = v = 1` with `v11C`): existence, uniqueness, the
  classification, "no atom carries mass, `pm = p`" before the first revelation, and "no atom, no
  hazard, `pm = p`" after it. Certificate corollaries `gameProp12GeneralAtom2_poly`,
  `gameProp12Atom2_poly`.

The only restriction left on atoms is D‑ATOM‑ISO in the post‑revelation subgame (atoms at isolated
dates, `IsolatedAtoms`), and the finite‑horizon fields D‑DP (`ModelAtomsPost.lean`).

## Premises

The definitions D‑PAY … D‑POST, D‑ATOM, D‑TIE (`ModelAtoms`), D‑ATOM2, D‑ATOM‑ISO, D‑DP
(`ModelAtomsPost`). `gameProp12GeneralAtom2` adds exactly `Atoms.GameProp12GeneralAtomStatement`
(proved from the certificates, `Atoms.gameProp12GeneralAtom_poly`), `gameProp12Atom2` exactly
`Atoms.GameProp12AtomStatement`; the `_poly` corollaries take the eight certificates of
`Unconditional.prop_alleq_poly`.
-/

namespace RevealingRR.Model.AtomsPost

open Set Filter Topology
open RevealingRR.Model.Atoms (RevStrategyAtom IsRevMPBEAtom atomProb revealAt revealAfter)

noncomputable section

/-! ## The whole game with atoms in both stages -/

/-- The equilibrium data of one post‑revelation subgame with atoms: belief path `p`, belief `pm`
just before each date, and the three value paths. -/
structure PostPathAtom extends PostPath where
  /-- `A`'s belief just before each date. -/
  pm : ℝ → ℝ

/-- An atomless subgame path as one with atoms (`pm = p`). -/
def withPm (P : PostPath) : PostPathAtom := { toPostPath := P, pm := P.p }

/-- **D‑TIE for the second revelation.** `A`'s value at the moment of its revelation, just before
`B`'s possible immediate response (`B`'s atom at date `0` of the subgame, probability `π_0`): if `B`
reveals at once both breakthroughs are public (`v11`), otherwise `A`'s value at date `0`. -/
def revValA (v11 : ℝ) (τ : PostRevStrategyAtom) (P : PostPathAtom) : ℝ :=
  contA v11 τ P.pm P.v1A 0

/-- **Symmetric MPBE of the optional‑revelation game with atoms of revelation in both stages**
(D‑POST, D‑ATOM, D‑ATOM2; `lem:instantORnever`, `prop:NRS`): one
post‑revelation strategy `τ` (with atoms) with an equilibrium path `post p̂` of the subgame for
every prior, and the pre‑revelation equilibrium with atoms evaluated at `A`'s value at revelation
`revValA` and at `B`'s values at date `0`, with the tie value `v11`. -/
structure IsRevGameMPBEAtom2 (a v r v11 : ℝ) (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom)
    (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ) : Prop where
  post_eq : ∀ ph, 0 ≤ ph → ph < 1 →
    IsPostRevMPBEAtom a v r ph v11 τ (post ph).p (post ph).pm (post ph).v1A (post ph).v1B
      (post ph).v0B
  pre_eq : IsRevMPBEAtom a v r v11 (fun ph => revValA v11 τ (post ph)) (fun ph => (post ph).v1B 0)
    (fun ph => (post ph).v0B 0) σ p pm v0 v1

/-- **Whole game with the `(1,1)` subgame and atoms of revelation in both stages.** -/
structure IsFullGameMPBEAtom2 (a v r e11 : ℝ) (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom)
    (σ : RevStrategyAtom) (p pm v0 v1 : ℝ → ℝ) : Prop where
  eq11 : IsMPE11 a v r e11 e11
  game : IsRevGameMPBEAtom2 a v r (val11 a v r e11 e11) τ post σ p pm v0 v1

/-! ## Statements -/

/-- **Proposition 8 (`nprop:alleq`) for the game with atoms of revelation in both stages** (`a = v = 1`,
`r = ρ`, `(1,1)` value `v11C ρ`; twin of `Atoms.GameProp12AtomStatement`): existence; uniqueness of
the pre‑revelation path (`p`, `pm`, `G(p)`, `v⁰`, `v¹`) and of the subgame values at date `0`; in
every MPBE no atom carries mass before the first revelation (`pm = p`), and after it `B` never
reveals (no atom, `GB = 0`, `pm = p` in every subgame); the regimes at `ρ_N`, `ρ_I`. -/
def GameProp12Atom2Statement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ ρ, 0 < ρ →
      (∃ (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsRevGameMPBEAtom2 1 1 ρ (v11C ρ) τ post σ p pm v0 v1) ∧
      (∀ (τ τ' : PostRevStrategyAtom) (post post' : ℝ → PostPathAtom) (σ σ' : RevStrategyAtom)
        (p pm v0 v1 p' pm' v0' v1' : ℝ → ℝ),
        IsRevGameMPBEAtom2 1 1 ρ (v11C ρ) τ post σ p pm v0 v1 →
        IsRevGameMPBEAtom2 1 1 ρ (v11C ρ) τ' post' σ' p' pm' v0' v1' →
          (∀ t, 0 ≤ t → p t = p' t ∧ pm t = pm' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧
            v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsRevGameMPBEAtom2 1 1 ρ (v11C ρ) τ post σ p pm v0 v1 →
          (∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t) ∧
          (∀ ph, 0 ≤ ph → ph < 1 → ∀ t, 0 ≤ t → atomProbB τ (post ph).pm t = 0 ∧
            (post ph).pm t = (post ph).p t ∧ τ.GB ((post ph).p t) = 0) ∧
          (ρ ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < ρ → ρ < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ ρ → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

/-- **Proposition 8 (`nprop:alleq`) for all parameters, whole game with the `(1,1)` subgame, atoms of
revelation in both stages** (twin of `Atoms.GameProp12GeneralAtomStatement`): as
`GameProp12Atom2Statement`, for every `a, v, r > 0`, regimes decided by `ρ = a r / v`, with
uniqueness of the `(1,1)` effort. -/
def GameProp12GeneralAtom2Statement : Prop :=
  ∃ ρN ∈ Ioo (1113 / 10000 : ℝ) (1114 / 10000), ∃ ρI ∈ Ioo (1706 / 10000 : ℝ) (1707 / 10000),
    ∀ a v r : ℝ, 0 < a → 0 < v → 0 < r →
      (∃ (e11 : ℝ) (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsFullGameMPBEAtom2 a v r e11 τ post σ p pm v0 v1) ∧
      (∀ (e11 e11' : ℝ) (τ τ' : PostRevStrategyAtom) (post post' : ℝ → PostPathAtom)
        (σ σ' : RevStrategyAtom) (p pm v0 v1 p' pm' v0' v1' : ℝ → ℝ),
        IsFullGameMPBEAtom2 a v r e11 τ post σ p pm v0 v1 →
        IsFullGameMPBEAtom2 a v r e11' τ' post' σ' p' pm' v0' v1' →
          e11 = e11' ∧
          (∀ t, 0 ≤ t → p t = p' t ∧ pm t = pm' t ∧ σ.G (p t) = σ'.G (p' t) ∧ v0 t = v0' t ∧
            v1 t = v1' t) ∧
          ∀ ph, 0 ≤ ph → ph < 1 → (post ph).v1A 0 = (post' ph).v1A 0 ∧
            (post ph).v1B 0 = (post' ph).v1B 0 ∧ (post ph).v0B 0 = (post' ph).v0B 0) ∧
      ∀ (e11 : ℝ) (τ : PostRevStrategyAtom) (post : ℝ → PostPathAtom) (σ : RevStrategyAtom)
        (p pm v0 v1 : ℝ → ℝ), IsFullGameMPBEAtom2 a v r e11 τ post σ p pm v0 v1 →
          (∀ t, 0 ≤ t → atomProb σ pm t = 0 ∧ pm t = p t) ∧
          (∀ ph, 0 ≤ ph → ph < 1 → ∀ t, 0 ≤ t → atomProbB τ (post ph).pm t = 0 ∧
            (post ph).pm t = (post ph).p t ∧ τ.GB ((post ph).p t) = 0) ∧
          (a * r / v ≤ ρN → ∀ t, 0 ≤ t → σ.G (p t) = 0) ∧
          (ρN < a * r / v → a * r / v < ρI → ∃ t, 0 ≤ t ∧ 0 < σ.G (p t)) ∧
          (ρI ≤ a * r / v → (∀ t, 0 ≤ t → p t = 0) ∧ σ.G 0 = σ.E0 0)

/-! ## Congruence in `A`'s value at revelation -/

/-- The pre‑revelation equilibrium with atoms depends on `V^{1,A}_A` only through its values on
`[0, 1)` (it enters at the beliefs `p_t`: the option to reveal, D‑TIE's `revealAt`/`revealAfter`,
the support of revealing). -/
theorem isRevMPBEAtom_congrVA {a v r v11 : ℝ} {VA VA' VB1 VB0 : ℝ → ℝ} {σ : RevStrategyAtom}
    {p pm v0 v1 : ℝ → ℝ} (H : IsRevMPBEAtom a v r v11 VA VB1 VB0 σ p pm v0 v1)
    (hVA : ∀ x ∈ Ico (0 : ℝ) 1, VA x = VA' x) :
    IsRevMPBEAtom a v r v11 VA' VB1 VB0 σ p pm v0 v1 := by
  have hp : ∀ t, 0 ≤ t → VA (p t) = VA' (p t) := fun t ht =>
    hVA (p t) ⟨H.bayes.nonneg t ht, H.bayes.lt_one t ht⟩
  have hrA : ∀ s, 0 ≤ s → revealAt v11 VA σ p pm s = revealAt v11 VA' σ p pm s := fun s hs => by
    simp only [revealAt, hp s hs]
  have hrB : ∀ s, 0 ≤ s → revealAfter VA VB1 σ p pm s = revealAfter VA' VB1 σ p pm s :=
    fun s hs => by simp only [revealAfter, hp s hs]
  exact {
    adm1 := H.adm1
    adm0 := H.adm0
    admG := H.admG
    G_pw := H.G_pw
    lipAtZero := H.lipAtZero
    A_mem := H.A_mem
    bayes := H.bayes
    opt1 := H.opt1
    option := fun t ht => hp t ht ▸ H.option t ht
    opt1_reveal := fun t ht e s he hts => by
      rw [← hrA s (ht.trans hts.le)]; exact H.opt1_reveal t ht e s he hts
    opt1_revealAfter := fun t ht e s he hts => by
      rw [← hrB s (ht.trans hts.le)]; exact H.opt1_revealAfter t ht e s he hts
    atom_reveal := fun t ht h1 h2 => by rw [← hrA t ht]; exact H.atom_reveal t ht h1 h2
    atom_withhold := fun t ht h1 h2 => by rw [← hrA t ht]; exact H.atom_withhold t ht h1 h2
    supp_reveal := fun t ht hG => hp t ht ▸ H.supp_reveal t ht hG
    supp_withhold := H.supp_withhold
    val0 := H.val0
    opt0 := H.opt0 }

/-! ## Reduction to `ModelAtoms`' class, and embedding -/

section Reduction

variable {a v r v11 : ℝ} {τ : PostRevStrategyAtom} {post : ℝ → PostPathAtom} {σ : RevStrategyAtom}
  {p pm v0 v1 : ℝ → ℝ}

/-- **Reduction of the whole game** (`a, v, r > 0`, `(1,1)` values `CompleteInfo11`): every MPBE
with atoms in both stages is an MPBE of `ModelAtoms`' class (atomless post‑revelation subgames,
`Atoms.IsRevGameMPBEAtom`), and in every subgame `B` never reveals: no atom, `pm = p`,
`GB(p_t) = 0`, `v11 < v^{1,B}_t` (`IsPostRevMPBEAtom.prop8`, Proposition 9 `prop:NRS` with atoms). -/
theorem IsRevGameMPBEAtom2.toAtomGame {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hCI : CompleteInfo11 a v r e11 v11) (H : IsRevGameMPBEAtom2 a v r v11 τ post σ p pm v0 v1) :
    Atoms.IsRevGameMPBEAtom a v r v11 τ.toPostRevStrategy (fun ph => (post ph).toPostPath) σ p pm
        v0 v1 ∧
      ∀ ph, 0 ≤ ph → ph < 1 → ∀ t, 0 ≤ t → atomProbB τ (post ph).pm t = 0 ∧
        (post ph).pm t = (post ph).p t ∧ τ.GB ((post ph).p t) = 0 ∧ v11 < (post ph).v1B t := by
  have hP := fun ph (h0 : 0 ≤ ph) (h1 : ph < 1) => (H.post_eq ph h0 h1).prop8 ha hv hr hCI
  refine ⟨⟨fun ph h0 h1 =>
      ((H.post_eq ph h0 h1).toPostRev fun t ht => ((hP ph h0 h1).1 t ht).1).1,
    isRevMPBEAtom_congrVA H.pre_eq fun ph hph => ?_⟩,
    fun ph h0 h1 t ht => (hP ph h0 h1).1 t ht⟩
  have h0 := ((hP ph hph.1 hph.2).1 0 le_rfl).1
  simp only [revValA, contA, h0, zero_mul, zero_add, sub_zero, one_mul]

/-- **Reduction with the `(1,1)` subgame**, all `a, v, r > 0` (`val11` is the
complete‑information value, `val11_eq`, `isMPE11_iff`). -/
theorem IsFullGameMPBEAtom2.toAtomFull {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (H : IsFullGameMPBEAtom2 a v r e11 τ post σ p pm v0 v1) :
    Atoms.IsFullGameMPBEAtom a v r e11 τ.toPostRevStrategy (fun ph => (post ph).toPostPath) σ p pm
        v0 v1 ∧
      ∀ ph, 0 ≤ ph → ph < 1 → ∀ t, 0 ≤ t → atomProbB τ (post ph).pm t = 0 ∧
        (post ph).pm t = (post ph).p t ∧ τ.GB ((post ph).p t) = 0 ∧
          val11 a v r e11 e11 < (post ph).v1B t := by
  have hc : CompleteInfo11 a v r e11 (val11 a v r e11 e11) := by
    rw [val11_eq ha hv hr H.eq11]; exact ((isMPE11_iff ha hv hr).1 H.eq11).2
  obtain ⟨hG, hpost⟩ := H.game.toAtomGame ha hv hr hc
  exact ⟨⟨H.eq11, hG⟩, hpost⟩

end Reduction

section Embedding

variable {a v r v11 : ℝ} {τ : PostRevStrategy} {post : ℝ → PostPath} {σ : RevStrategyAtom}
  {p pm v0 v1 : ℝ → ℝ}

/-- **Embedding of `ModelAtoms`' whole game** (`AB ≡ 0`, `pm = p` in every subgame;
`isPostRevMPBE_toAtom`). -/
theorem isRevGameMPBEAtom_toAtom2 {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (hCI : CompleteInfo11 a v r e11 v11)
    (H : Atoms.IsRevGameMPBEAtom a v r v11 τ post σ p pm v0 v1) :
    IsRevGameMPBEAtom2 a v r v11 (ofPost τ) (fun ph => withPm (post ph)) σ p pm v0 v1 :=
  ⟨fun ph h0 h1 => isPostRevMPBE_toAtom ha hv hr h0 h1 hCI (H.post_eq ph h0 h1),
    isRevMPBEAtom_congrVA H.pre_eq fun ph _ => by
      simp only [revValA, contA, withPm, atomProbB_ofPost, zero_mul, zero_add, sub_zero,
        one_mul]⟩

/-- Embedding of the whole game with the `(1,1)` subgame. -/
theorem isFullGameMPBEAtom_toAtom2 {e11 : ℝ} (ha : 0 < a) (hv : 0 < v) (hr : 0 < r)
    (H : Atoms.IsFullGameMPBEAtom a v r e11 τ post σ p pm v0 v1) :
    IsFullGameMPBEAtom2 a v r e11 (ofPost τ) (fun ph => withPm (post ph)) σ p pm v0 v1 := by
  have hc : CompleteInfo11 a v r e11 (val11 a v r e11 e11) := by
    rw [val11_eq ha hv hr H.eq11]; exact ((isMPE11_iff ha hv hr).1 H.eq11).2
  exact ⟨H.eq11, isRevGameMPBEAtom_toAtom2 ha hv hr hc H.game⟩

end Embedding

/-! ## Proposition 8 `nprop:alleq` with atoms in both stages -/

/-- **Proposition 8 (`nprop:alleq`) for the game with atoms of revelation in both stages** (headline,
`a = v = 1`): existence (`ModelAtoms`' equilibrium embeds, `isRevGameMPBEAtom_toAtom2`),
uniqueness and the classification (every equilibrium reduces to one of `ModelAtoms`' class,
`IsRevGameMPBEAtom2.toAtomGame`, by Proposition 9 `prop:NRS` with atoms), and `B` never reveals after a
revelation. Premises: `Atoms.GameProp12AtomStatement` (proved from the certificates:
`Atoms.gameProp12Atom_poly`). -/
theorem gameProp12Atom2 (h : Atoms.GameProp12AtomStatement) : GameProp12Atom2Statement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun ρ hρ => ?_⟩
  obtain ⟨hex, huniq, hcls⟩ := hmain ρ hρ
  have hCI := Main.completeInfo11 hρ
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨τ, post, σ, p, pm, v0, v1, hG⟩ := hex
    exact ⟨ofPost τ, fun ph => withPm (post ph), σ, p, pm, v0, v1,
      isRevGameMPBEAtom_toAtom2 one_pos one_pos hρ hCI hG⟩
  · intro τ τ' post post' σ σ' p pm v0 v1 p' pm' v0' v1' H H'
    obtain ⟨hR, -⟩ := H.toAtomGame one_pos one_pos hρ hCI
    obtain ⟨hR', -⟩ := H'.toAtomGame one_pos one_pos hρ hCI
    exact huniq _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hR'
  · intro τ post σ p pm v0 v1 H
    obtain ⟨hR, hpost⟩ := H.toAtomGame one_pos one_pos hρ hCI
    obtain ⟨c0, c1, c2, c3⟩ := hcls _ _ _ _ _ _ _ hR
    exact ⟨c0, fun ph h0 h1 t ht =>
      ⟨(hpost ph h0 h1 t ht).1, (hpost ph h0 h1 t ht).2.1, (hpost ph h0 h1 t ht).2.2.1⟩, c1, c2, c3⟩

/-- **Proposition 8 (`nprop:alleq`) for all parameters, whole game with the `(1,1)` subgame, atoms of
revelation in both stages** (headline): from
`Atoms.GameProp12GeneralAtomStatement` by the embedding (`isFullGameMPBEAtom_toAtom2`) and the
reduction (`IsFullGameMPBEAtom2.toAtomFull`: Proposition 9 `prop:NRS` with atoms at
`(a, v, r)`, in every subgame). Premises: `Atoms.GameProp12GeneralAtomStatement` (proved from the certificates:
`Atoms.gameProp12GeneralAtom_poly`). -/
theorem gameProp12GeneralAtom2 (h : Atoms.GameProp12GeneralAtomStatement) :
    GameProp12GeneralAtom2Statement := by
  obtain ⟨ρN, hρN, ρI, hρI, hmain⟩ := h
  refine ⟨ρN, hρN, ρI, hρI, fun a v r ha hv hr => ?_⟩
  obtain ⟨hex, huniq, hcls⟩ := hmain a v r ha hv hr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e11, τ, post, σ, p, pm, v0, v1, hG⟩ := hex
    exact ⟨e11, ofPost τ, fun ph => withPm (post ph), σ, p, pm, v0, v1,
      isFullGameMPBEAtom_toAtom2 ha hv hr hG⟩
  · intro e11 e11' τ τ' post post' σ σ' p pm v0 v1 p' pm' v0' v1' H H'
    obtain ⟨hR, -⟩ := H.toAtomFull ha hv hr
    obtain ⟨hR', -⟩ := H'.toAtomFull ha hv hr
    exact huniq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hR hR'
  · intro e11 τ post σ p pm v0 v1 H
    obtain ⟨hR, hpost⟩ := H.toAtomFull ha hv hr
    obtain ⟨c0, c1, c2, c3⟩ := hcls _ _ _ _ _ _ _ _ hR
    exact ⟨c0, fun ph h0 h1 t ht =>
      ⟨(hpost ph h0 h1 t ht).1, (hpost ph h0 h1 t ht).2.1, (hpost ph h0 h1 t ht).2.2.1⟩, c1, c2, c3⟩

/-- **Headline from the certificates** (`a = v = 1`): Proposition 8 `nprop:alleq` for the game with atoms
of revelation in both stages. Hypotheses: the certificates of `Unconditional.prop_alleq_poly`. -/
theorem gameProp12Atom2_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12Atom2Statement :=
  gameProp12Atom2 (Atoms.gameProp12Atom_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

/-- **Headline from the certificates**: Proposition 8 `nprop:alleq` for all `a, v, r > 0`,
whole game with the `(1,1)` subgame, atoms of revelation in both stages. Hypotheses: the
certificates of `Unconditional.prop_alleq_poly`. -/
theorem gameProp12GeneralAtom2_poly (hex : Tube.Data_exclusive.Certificate)
    (hth : Tube.Data_thresholds.Certificate) (hf234 : F234.Data_F234.Certificate)
    (horbit : N7bT.Data_orbit.Certificate) (hsrcnc : N7bT.Data_srcnc.Certificate)
    (hstage2 : N7bT.Data_stage2.Certificate) (hrhox : N7bT.Data_rhox.Certificate)
    (hrootbox : RootBox.Data_rootbox.Certificate) : GameProp12GeneralAtom2Statement :=
  gameProp12GeneralAtom2
    (Atoms.gameProp12GeneralAtom_poly hex hth hf234 horbit hsrcnc hstage2 hrhox hrootbox)

end

end RevealingRR.Model.AtomsPost
