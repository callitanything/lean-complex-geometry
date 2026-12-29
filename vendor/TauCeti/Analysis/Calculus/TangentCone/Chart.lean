/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Analysis/Calculus/TangentCone/Chart.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
public import Mathlib.Geometry.Manifold.ChartedSpace
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Normed.Module.Complexification

/-!
# Tangent cones of sets flattened by a differentiable chart

A set `S` that some chart `e` flattens onto a closed linear subspace `L` (in the sense of
`TauCeti.IsSliceChart`) has, at each of its points `y`, a tangent cone which is a linear
subspace: it is the preimage of `L` under the derivative of `e` at `y`. This identifies Mathlib's
intrinsic `tangentConeAt` with the tangent space read off any flattening chart, so a condition
stated with tangent cones, such as the transversality of two submanifolds, does not depend on the
charts used to verify it.

## Main results

* `OpenPartialHomeomorph.exists_hasFDerivAt_of_chart`: a chart that is differentiable at a
  point, with inverse differentiable at the image point, has a derivative there represented by a
  continuous linear equivalence.
* `TauCeti.image_tangentConeAt_eq_tangentConeAt_preimage_symm`: the invertible derivative `A` of a
  chart at a point carries the tangent cone of a set there onto the tangent cone of its image.
* `TauCeti.image_tangentConeAt_eq_of_preimage_eq`: the same for a homeomorphism carrying one set
  onto another.
* `TauCeti.IsSliceChart.tangentConeAt_eq_preimage`: the tangent cone of a set flattened onto a
  closed subspace is the preimage of that subspace under the derivative of the chart.
* `TauCeti.IsSliceChart.span_tangentConeAt_eq_comap`: hence the span of the tangent cone is that
  preimage, viewed as a subspace, and it has the dimension of the model subspace
  (`TauCeti.IsSliceChart.finrank_span_tangentConeAt`).
* `TauCeti.IsSliceChart.eventually_forall_mem_span_tangentConeAt_inner_nonneg`: near a point
  where a `C¹` flattening chart is tangent to the identity, the tangent spaces of the flattened
  set stay in the cone where a quadratic form coercive on the model subspace is nonnegative.
* `TauCeti.IsSliceChart.tangentConeAt_eq_empty`: at a point of the source outside the flattened
  set, its tangent cone is empty, because a neighbourhood misses the set
  (`TauCeti.IsSliceChart.exists_mem_nhds_disjoint`); near such a point a `C^n` chart with `C^n`
  inverse flattens any set missing a neighbourhood onto the zero subspace
  (`TauCeti.exists_isSliceChart_bot_of_disjoint`).
-/

public section

open Filter Set Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace OpenPartialHomeomorph

/-- A chart which is differentiable at a point of its source, and whose inverse is differentiable
at the image point, has a derivative represented by a continuous linear equivalence. -/
theorem exists_hasFDerivAt_of_chart (e : OpenPartialHomeomorph E F) {y : E} (hy : y ∈ e.source)
    (he : DifferentiableAt 𝕜 e y) (hes : DifferentiableAt 𝕜 e.symm (e y)) :
    ∃ A : E ≃L[𝕜] F, HasFDerivAt e (A : E →L[𝕜] F) y := by
  obtain ⟨A, hA⟩ := e.isInvertible_fderiv hy he hes
  exact ⟨A, hA ▸ he.hasFDerivAt⟩

end OpenPartialHomeomorph

namespace TauCeti

namespace IsSliceChart

variable {e : OpenPartialHomeomorph E F} {L : Submodule 𝕜 F} {S : Set E} {y : E}
  {A : E ≃L[𝕜] F}

end IsSliceChart

namespace IsSliceChart

open scoped RealInnerProductSpace

end IsSliceChart

section Flatten

open scoped ContDiff

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

end Flatten

end TauCeti
