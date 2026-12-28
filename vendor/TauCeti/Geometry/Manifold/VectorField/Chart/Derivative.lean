/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/VectorField/Chart/Derivative.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.MFDeriv.Chart.CoordChange
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The derivative of a vector field in a chart

Let `V` be a vector field on a manifold `M` modelled on `E`. Read in the extended chart `φ` at
`x`, it becomes the coordinate field `mpullback 𝓘(𝕜, E) I φ.symm V : E → E`, which on a
boundaryless manifold sends `φ p` to the image `dφ_p (V p)` of `V p` under the derivative of the
chart (`VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv`). The *chart derivative* of `V` at
`x` (`TauCeti.vectorFieldChartDerivative`) is the Fréchet derivative of this coordinate field at
`φ x`, an endomorphism of `E`.

The coordinate fields `U` and `W` of `V` in two charts `φ` and `ψ` are related by
`W (ψ p) = T p (U (φ p))`, where `T p` is the derivative at `φ p` of the transition map
`ψ ∘ φ.symm` (`TauCeti.mpullback_extChartAt_symm_apply_eq_tangentCoordChange`). Away from the zeros
of `V` the derivatives of `U` and `W` are not conjugate, because the derivative of the right side
also involves the variation of `T` applied to `U (φ p)`. At a zero of `V` that term vanishes, so
the derivatives of `U` and `W` at the zero are conjugate by `T`
(`TauCeti.fderiv_mpullback_extChartAt_symm_of_eq_zero`); only the continuity of `T`, that is `C¹`
transition maps, is needed. In particular the determinant of the chart derivative at a zero, and
hence over `ℝ` its sign, the local index of a nondegenerate zero in the Poincaré–Hopf theorem, does
not depend on the chart (`TauCeti.det_fderiv_mpullback_extChartAt_symm_of_eq_zero`). These results
assume the manifold boundaryless, so that coordinate fields are differentiable on a neighbourhood
of the zero rather than only within the range of the model.

On a model space, with its trivial chart, the chart derivative is the Fréchet derivative of the
field (`TauCeti.vectorFieldChartDerivative_modelSpace`). For instance, on `ℝ` the fields `x ↦ x`
and `x ↦ -x` have chart derivatives `1` and `-1` at their zero, while `x ↦ x²` has chart
derivative `0`, so its isolated zero is degenerate.

## Main definitions

* `TauCeti.vectorFieldChartDerivative I V x`: the derivative at the chart image of `x` of the
  coordinate field of `V` in the extended chart at `x`.

## Main results

* `TauCeti.mpullback_extChartAt_symm_apply_eq_tangentCoordChange`: the coordinate fields in two
  charts are related by the derivative of the transition map.
* `TauCeti.hasFDerivAt_mpullback_extChartAt_symm_of_eq_zero`,
  `TauCeti.fderiv_mpullback_extChartAt_symm_of_eq_zero`: at a zero of `V`, the derivative of the
  coordinate field in another chart is the chart derivative conjugated by the derivative of the
  transition map.
* `TauCeti.det_fderiv_mpullback_extChartAt_symm_of_eq_zero`: at a zero of `V`, the determinant of
  the derivative of the coordinate field does not depend on the chart.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965,
  §6 (the index of a zero of a vector field and its independence of the chart).
-/

public section

open Set Filter VectorField
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The **chart derivative** of a vector field `V` at `x`: the Fréchet derivative, at the chart
image of `x`, of the coordinate field of `V` in the extended chart at `x`. At a zero of a field
differentiable there, on a boundaryless `C¹` manifold, its determinant does not depend on the
chart (`TauCeti.det_fderiv_mpullback_extChartAt_symm_of_eq_zero`). -/
noncomputable def vectorFieldChartDerivative (V : (x : M) → TangentSpace I x) (x : M) :
    E →ₗ[𝕜] E :=
  (fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x)).toLinearMap

/-- The chart derivative of `V` at `x` is the derivative of its coordinate field in the extended
chart at `x`. -/
theorem vectorFieldChartDerivative_def (V : (x : M) → TangentSpace I x) (x : M) :
    vectorFieldChartDerivative I V x =
      (fderiv 𝕜 (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V) (extChartAt I x x)).toLinearMap :=
  (rfl)

section Boundaryless

variable [IsManifold I 1 M] [I.Boundaryless]

variable {V : (x : M) → TangentSpace I x} {x x' : M}

end Boundaryless

end TauCeti
