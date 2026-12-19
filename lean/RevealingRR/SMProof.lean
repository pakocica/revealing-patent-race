import RevealingRR.SMLinear
import RevealingRR.SMPerron
import RevealingRR.StableManifold

/-!
# Proof of the one-dimensional local stable-manifold theorem

Generic file: nothing here refers to the paper.

`oneDimStableManifoldStatement` proves `OneDimStableManifoldStatement` (`StableManifold.lean`),
so every result stated with the hypothesis `hSM : OneDimStableManifoldStatement` holds outright.
The proof is the Lyapunov–Perron method (Teschl, *Ordinary Differential Equations and Dynamical
Systems*, AMS 2012, §9.2; Perko, *Differential Equations and Dynamical Systems*, §2.7), in two
parts:

* `OneDimDichotomy.ofCharpoly` (`SMLinear.lean`): from the eigenvalue hypotheses, the stable
  coordinate `ℓ` and exponential decay of the backward linear flow on `ker ℓ`;
* `stableCurve_of_dichotomy` (`SMPerron.lean`): the stable curve as the fixed point of the
  Lyapunov–Perron contraction, with tangency, forward invariance and attraction.
-/

namespace RevealingRR

/-- **The local stable-manifold theorem, one-dimensional stable direction** (the statement
`OneDimStableManifoldStatement`, proved). -/
theorem oneDimStableManifoldStatement : OneDimStableManifoldStatement := by
  intro n f x₀ A lam μ S hf hf0 hF hroots hlam hS hμ heig
  obtain ⟨D⟩ := OneDimDichotomy.ofCharpoly hroots hlam hS hμ heig
  refine stableCurve_of_dichotomy hf hf0 hF hlam hμ ?_ D
  simpa [Matrix.toLin'_apply] using heig

end RevealingRR
