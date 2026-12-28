/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/Index.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import TauCeti.Analysis.Calculus.Morse.Index
public import TauCeti.Geometry.Manifold.Morse.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Holder

/-!
# The Morse index on a smooth manifold

This file defines the preferred-extended-chart Morse index by applying `TauCeti.morseIndex` to a
function's coordinate expression in the preferred extended chart.

Following `TauCeti.IsManifoldNondegenerateCriticalPoint`, the definition itself assumes no
smoothness and no boundarylessness. The results below prove that it depends only on the germ of
the function, and that it is unchanged when the model space is transported through a continuous
linear equivalence. The model-space comparison
theorem makes the construction reduce exactly to the existing calculus definition. This file does
not compare the preferred chart with arbitrary manifold charts.

When the preferred-chart Hessian is nondegenerate, the indices of a function and its negation add
to the dimension of the model space. At an interior local minimum of a `C¹` function,
the index vanishes without a nondegeneracy assumption.

## Main declarations

* `TauCeti.manifoldMorseIndex`: the Morse index in the preferred manifold chart.
* `TauCeti.manifoldMorseIndex_congr_of_eventuallyEq`: the index depends only on the germ of the
  function.
* `TauCeti.manifoldMorseIndex_modelSpace`: comparison with `TauCeti.morseIndex` on a normed
  vector space.
* `ContMDiffAt.hessianQuadraticForm_comp_extChartAt_symm_nonneg`: the preferred-chart Hessian
  quadratic form is nonnegative at an interior local minimum of a `C¹` function.
* `TauCeti.manifoldMorseIndex_const` and `TauCeti.manifoldMorseIndex_eq_zero_of_isLocalMin`: the
  index vanishes for a constant function and at an interior local minimum of a `C¹` function.
* `TauCeti.manifoldMorseIndex_eq_zero_or_eq_finrank_of_finrank_eq_one`: in dimension one every
  Morse index is `0` or `1`.
* `TauCeti.manifoldMorseIndex_transContinuousLinearEquiv`: invariance under an equivalent choice
  of model space.
* `TauCeti.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank`: the complementary-index
  formula under nondegeneracy of the preferred-chart Hessian.
* `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_add_manifoldMorseIndex_eq_finrank`:
  the critical-point specialization.
* `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_eq_add_one_of_eq_add_one`: critical
  points of consecutive index for `f` have consecutive index for `-f`, in the opposite order.
* `IsManifoldNondegenerateCriticalPoint.manifoldMorseIndex_neg_ne_add_one_of_ne_add_one`: the
  same for critical points whose indices for `f` are not consecutive.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Chapter 1.
* J. Milnor, *Morse Theory*, Princeton University Press, 1963, Section 2.
-/

public section

open Filter Function Topology
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E E' H M : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable [TopologicalSpace M] [ChartedSpace H M]
variable {f : M → ℝ} {x : M}

/-- The **Morse index** of a real-valued function at a point of a smooth manifold: the negative
index of inertia of the Hessian of its expression in the preferred extended chart.

As with `TauCeti.morseIndex` and `TauCeti.IsManifoldNondegenerateCriticalPoint`, the definition
carries no smoothness or boundary hypotheses and is available at every point. It is specifically
the index computed in the preferred extended chart; the results below prove germ locality and
invariance under transport of the model by a continuous linear equivalence. For a model with
boundary or corners the unconstrained Hessian can depend on the behaviour of the chart inverse
off `range I`, and it is not the boundary Morse condition, which is a different theory. -/
noncomputable def manifoldMorseIndex (I : ModelWithCorners ℝ E H) (f : M → ℝ) (x : M) : ℕ :=
  morseIndex (f ∘ (extChartAt I x).symm) (extChartAt I x x)

/-- The manifold Morse index is the Morse index of the preferred coordinate expression. -/
theorem manifoldMorseIndex_def :
    manifoldMorseIndex I f x =
      morseIndex (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  (rfl)

/-- The manifold Morse index is at most the dimension of the model space. -/
theorem manifoldMorseIndex_le_finrank :
    manifoldMorseIndex I f x ≤ Module.finrank ℝ E :=
  morseIndex_le_finrank

namespace IsManifoldNondegenerateCriticalPoint

end IsManifoldNondegenerateCriticalPoint

end TauCeti

end
