import Mathlib

/-!
# Linear data for the proof of the stable-manifold theorem (interface)

Generic file: nothing here refers to the paper.

`OneDimDichotomy L lam μ` packages what the proof of the one-dimensional local stable-manifold
theorem (`OneDimStableManifoldStatement`, `StableManifold.lean`) needs from the linear part `L`
of the field at the critical point:

* a functional `ℓ` with `ℓ μ = 1` and `ℓ ∘ L = lam • ℓ`, so that `ker ℓ` is an `L`-invariant
  complement of `span μ` (the unstable subspace) and `v = ℓ v • μ + (v - ℓ v • μ)` is the
  stable/unstable splitting;
* exponential decay of the backward linear flow `exp(−t L)` on `ker ℓ`:
  `‖exp(−t L) v‖ ≤ K e^{−β t} ‖v‖` for `t ≥ 0`, `ℓ v = 0`.

`SMLinear.lean` constructs it from the eigenvalue hypotheses of the statement;
`SMPerron.lean` derives the conclusions of the statement from it (Lyapunov–Perron method);
`SMProof.lean` combines the two.
-/

noncomputable section

namespace RevealingRR

/-- Linear data at a critical point whose linearization `L` has the simple negative eigenvalue
`lam` with eigenvector `μ` and all other eigenvalues in the open right half-plane. -/
structure OneDimDichotomy {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (lam : ℝ)
    (μ : Fin n → ℝ) where
  /-- The coordinate along `μ`; its kernel is the unstable subspace. -/
  ℓ : (Fin n → ℝ) →L[ℝ] ℝ
  ℓ_μ : ℓ μ = 1
  ℓ_comp : ∀ v, ℓ (L v) = lam * ℓ v
  /-- Decay rate of the backward linear flow on `ker ℓ`. -/
  β : ℝ
  /-- Constant of the decay estimate. -/
  K : ℝ
  β_pos : 0 < β
  K_pos : 0 < K
  decay : ∀ v, ℓ v = 0 → ∀ t : ℝ, 0 ≤ t →
    ‖NormedSpace.exp ((-t) • L) v‖ ≤ K * Real.exp (-(β * t)) * ‖v‖

end RevealingRR

end
