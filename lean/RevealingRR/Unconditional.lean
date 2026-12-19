import RevealingRR.SMProof
import RevealingRR.SymmetricDynamicsEq
import RevealingRR.Bridge
import RevealingRR.MainTheorem
import RevealingRR.MainTheoremSM
import RevealingRR.MainTheoremN7b
import RevealingRR.MainTheoremN7bConcrete
import RevealingRR.MainTheoremN7a
import RevealingRR.Qualitative

/-!
# The results without `hSM`

Many results of the project were proved with the stable-manifold theorem as a hypothesis
`hSM : OneDimStableManifoldStatement` (`StableManifold.lean`). That statement is now proved,
`oneDimStableManifoldStatement` (`SMProof.lean`), so each such result holds without it. This file
states them so: each theorem below is the original with its `hSM` binder instantiated by
`oneDimStableManifoldStatement`, and with every other hypothesis and the conclusion unchanged.
Names drop the `_SM` / `_of_SM` suffix of the original.

The statements are generated, not retyped: `without_hSM_type% c` is the type of the constant `c`
with its `OneDimStableManifoldStatement` binder removed (binder names and implicitness kept), and
`without_hSM% c` is the matching proof (used under `no_implicit_lambda%`). `#check` shows the
full statement. Other lemmas that take `hSM` (intermediate steps in `Regularity.lean`, `D4ii.lean`,
`N7b*.lean`, ...) can be specialised the same way when needed.
-/

namespace RevealingRR.Unconditional

open Lean Meta Elab Term in
/-- For the constant `c`: its statement and proof with the binder of type
`OneDimStableManifoldStatement` instantiated by `oneDimStableManifoldStatement`. -/
private def withoutSM (c : Ident) : TermElabM (Expr × Expr) := do
  let n ← realizeGlobalConstNoOverloadWithInfo c
  let ci ← getConstInfo n
  unless ci.levelParams.isEmpty do throwError "{n} has universe parameters"
  forallTelescope ci.type fun xs body => do
    let hs ← xs.filterM fun x => return (← inferType x).isConstOf ``OneDimStableManifoldStatement
    let #[h] := hs | throwError "{n}: expected exactly one `OneDimStableManifoldStatement` binder"
    let rest := xs.filter (· != h)
    let pf := Expr.const ``oneDimStableManifoldStatement []
    let ty := (← mkForallFVars rest body).replaceFVar h pf
    let val := (← mkLambdaFVars rest (mkAppN (Expr.const n []) xs)).replaceFVar h pf
    return (ty, val)

/-- `without_hSM_type% c`: the statement of `c` without its `hSM` hypothesis. -/
elab "without_hSM_type% " c:ident : term => return (← withoutSM c).1

/-- `without_hSM% c`: `c` applied to `oneDimStableManifoldStatement`. -/
elab "without_hSM% " c:ident : term => return (← withoutSM c).2

/-! ## Symmetric game (Section 5, Appendix D, Supplementary Appendix SD) -/

/-- **Proposition 2 (`prop:uniqeq`)**: `Symmetric.prop_uniqeq` without `hSM`. -/
theorem prop_uniqeq : without_hSM_type% Symmetric.prop_uniqeq :=
  no_implicit_lambda% (without_hSM% Symmetric.prop_uniqeq)

/-- **Proposition 2 (`prop:uniqeq`) for the game** (`p̂ = 0`): `Symmetric.prop_uniqeq_zero` without
`hSM`. -/
theorem prop_uniqeq_zero : without_hSM_type% Symmetric.prop_uniqeq_zero :=
  no_implicit_lambda% (without_hSM% Symmetric.prop_uniqeq_zero)

/-- **Proposition 3 (`prop:eincdec`)**: `Symmetric.prop_eincdec` without `hSM`. -/
theorem prop_eincdec : without_hSM_type% Symmetric.prop_eincdec :=
  no_implicit_lambda% (without_hSM% Symmetric.prop_eincdec)

/-- **Lemma D.6 (`lem:constraints`)**: `Symmetric.lem_constraints_of_SM` without `hSM`. -/
theorem lem_constraints : without_hSM_type% Symmetric.lem_constraints_of_SM :=
  no_implicit_lambda% (without_hSM% Symmetric.lem_constraints_of_SM)

/-- **Lemma D.5 (`lem:e over time`)**: `Symmetric.lem_e_over_time_of_SM` without `hSM`. -/
theorem lem_e_over_time : without_hSM_type% Symmetric.lem_e_over_time_of_SM :=
  no_implicit_lambda% (without_hSM% Symmetric.lem_e_over_time_of_SM)

/-- **Lemma SD.7 (`lem:e0e1slope`)**: `Symmetric.lem_e0e1slope_of_SM` without `hSM`. -/
theorem lem_e0e1slope : without_hSM_type% Symmetric.lem_e0e1slope_of_SM :=
  no_implicit_lambda% (without_hSM% Symmetric.lem_e0e1slope_of_SM)

/-! ## Asymmetric game (Section 6, Appendix E, Supplementary Appendix SE) -/

/-- **Proposition 4 (`prop:uniqeq1p`)**: `Asymmetric.prop_uniqeq1p_of_SM` without `hSM`. -/
theorem prop_uniqeq1p : without_hSM_type% Asymmetric.prop_uniqeq1p_of_SM :=
  no_implicit_lambda% (without_hSM% Asymmetric.prop_uniqeq1p_of_SM)

/-- **Proposition 5 (`prop:1peff`)**: `Asymmetric.prop_1peff_of_SM` without `hSM`. -/
theorem prop_1peff : without_hSM_type% Asymmetric.prop_1peff_of_SM :=
  no_implicit_lambda% (without_hSM% Asymmetric.prop_1peff_of_SM)

/-- **Proposition 6 (`prop:e1Ae1B`)**: `Asymmetric.prop_e1Ae1B_of_SM` without `hSM`. -/
theorem prop_e1Ae1B : without_hSM_type% Asymmetric.prop_e1Ae1B_of_SM :=
  no_implicit_lambda% (without_hSM% Asymmetric.prop_e1Ae1B_of_SM)

/-- **H0**: `Asymmetric.H0_upper_of_SM` without `hSM`. -/
theorem H0_upper : without_hSM_type% Asymmetric.H0_upper_of_SM :=
  no_implicit_lambda% (without_hSM% Asymmetric.H0_upper_of_SM)

/-- **H0, limit as `p̂ → 1`**: `Asymmetric.H0_limit_of_SM` without `hSM`. -/
theorem H0_limit : without_hSM_type% Asymmetric.H0_limit_of_SM :=
  no_implicit_lambda% (without_hSM% Asymmetric.H0_limit_of_SM)

/-! ## Equilibrium classification (Section 7, Appendix F) -/

/-- **Proposition 10 (`prop:NR`) with Lemma F.1 (`nlem:singleCrossing`), sign form**:
`MainTheorem.isNoRevEq_iff_ΔN` without `hSM`. -/
theorem isNoRevEq_iff_ΔN : without_hSM_type% MainTheorem.isNoRevEq_iff_ΔN :=
  no_implicit_lambda% (without_hSM% MainTheorem.isNoRevEq_iff_ΔN)

/-- **Proposition 11 (`prop:IR`), sign form**: `MainTheorem.isIREq_iff_ΔI` without `hSM`. -/
theorem isIREq_iff_ΔI : without_hSM_type% MainTheorem.isIREq_iff_ΔI :=
  no_implicit_lambda% (without_hSM% MainTheorem.isIREq_iff_ΔI)

/-- **Proposition 11 (`prop:IR`), uniqueness**: `MainTheorem.isIREq_unique` without `hSM`. -/
theorem isIREq_unique : without_hSM_type% MainTheorem.isIREq_unique :=
  no_implicit_lambda% (without_hSM% MainTheorem.isIREq_unique)

/-- **Proposition 12 (`prop:charmix`) (i), (iii)**: `MainTheorem.charmix_main` without `hSM`. -/
theorem charmix_main : without_hSM_type% MainTheorem.charmix_main :=
  no_implicit_lambda% (without_hSM% MainTheorem.charmix_main)

/-- **Proposition 8 (`nprop:alleq`), pure-strategy part**: `MainTheorem.prop_alleq_pure_SM` without
`hSM`. -/
theorem prop_alleq_pure : without_hSM_type% MainTheorem.prop_alleq_pure_SM :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_pure_SM)

/-- **Proposition 8 (`nprop:alleq`)**, N7(b) as one hypothesis `hN7b`: `MainTheorem.prop_alleq_SM`
without `hSM`. -/
theorem prop_alleq : without_hSM_type% MainTheorem.prop_alleq_SM :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_SM)

/-- **Proposition 8 (`nprop:alleq`)**, N7(b) as numerical hypotheses: `MainTheorem.prop_alleq_SM'`
without `hSM`. -/
theorem prop_alleq' : without_hSM_type% MainTheorem.prop_alleq_SM' :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_SM')

/-- **Proposition 8 (`nprop:alleq`)**, N7(b) on the certified ranges (the headline form):
`MainTheorem.prop_alleq_SM''` without `hSM`. -/
theorem prop_alleq'' : without_hSM_type% MainTheorem.prop_alleq_SM'' :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_SM'')

/-- **Proposition 8 (`nprop:alleq`)**, N7(a) derived (N7(b) on the certified ranges as in
`prop_alleq''`; `hN7a` replaced by the certified `hN2P`, `hEta`): `MainTheorem.prop_alleq_SM'''`
without `hSM`. -/
theorem prop_alleq''' : without_hSM_type% MainTheorem.prop_alleq_SM''' :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_SM''')

/-- **Proposition 8 (`nprop:alleq`), weak qualitative form**: `MainTheorem.prop_alleq_weak` without
`hSM`. -/
theorem prop_alleq_weak : without_hSM_type% MainTheorem.prop_alleq_weak :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_weak)

/-- **Proposition 8 (`nprop:alleq`), pure part, qualitative**: `MainTheorem.prop_alleq_pure_qual`
without `hSM`. -/
theorem prop_alleq_pure_qual : without_hSM_type% MainTheorem.prop_alleq_pure_qual :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_pure_qual)

/-- **Proposition 8 (`nprop:alleq`), pure part, qualitative, thresholds constructed**:
`MainTheorem.prop_alleq_pure_qual'` without `hSM`. -/
theorem prop_alleq_pure_qual' : without_hSM_type% MainTheorem.prop_alleq_pure_qual' :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_pure_qual')

/-- **Proposition 8 (`nprop:alleq`), qualitative**: `MainTheorem.prop_alleq_qual` without `hSM`. -/
theorem prop_alleq_qual : without_hSM_type% MainTheorem.prop_alleq_qual :=
  no_implicit_lambda% (without_hSM% MainTheorem.prop_alleq_qual)

end RevealingRR.Unconditional
