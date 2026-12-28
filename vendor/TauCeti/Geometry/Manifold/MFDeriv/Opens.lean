/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/MFDeriv/Opens.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Tangent images on open submanifolds

Restriction to an open source preserves the tangent image at each point. Inclusion of an open
target maps the tangent image by the canonical tangent-space equivalence. These identities let
pointwise conditions on tangent images be checked in open submanifolds. Since the differential of
the inclusion of an open subset is the identity of the model space, restricting a map to an open
source, or following a map into an open target by the inclusion, does not change its differential
applied to a tangent vector. Differentiability itself is local, so a map and its restriction to
an open source have vanishing differentials at the same points, with no differentiability
assumption. The same holds for the differential `mvfderiv` of a vector-valued function
(`TauCeti.Manifold.mvfderiv_comp_subtype_val`). Conversely, extending a map on an open subset to
the whole manifold, by arbitrary values off the subset, changes neither its smoothness nor its
differential at the points of the subset (`TauCeti.Manifold.contMDiffAt_extend_subtype_val_iff`,
`TauCeti.Manifold.mvfderiv_extend_subtype_val`). The differential of a `C¹` map on an open
subset of a normed space depends continuously on the point
(`TauCeti.Manifold.continuous_mfderiv_of_contMDiff_opens`). Likewise the restriction
`f⁻¹(U) → U` of a map to the preimage of an open subset has the differential of the map
(`TauCeti.Manifold.mfderiv_restrictPreimage`), and so the same tangent image
(`TauCeti.Manifold.mem_range_mfderiv_restrictPreimage_iff`). This restriction also preserves
manifold differentiability (`TauCeti.Manifold.mdifferentiable_restrictPreimage`).
Precomposing a linear map with the
differential of the inclusion of an open subset leaves it unchanged
(`ContinuousLinearMap.comp_mfderiv_subtype_val`), and the restriction of a continuous linear map
to an open subset of its domain has that map as its differential
(`ContinuousLinearMap.mvfderiv_comp_subtype_val`).

A map read in the coordinate of a chart of the maximal atlas, `x ↦ g (e x)`, is differentiable on
every open subset of the chart's source where `g` is differentiable at the chart image
(`TauCeti.Manifold.mdifferentiable_restrict_comp_chart`).

The inverse of a preferred extended chart of an open subset has the derivative of the inverse of
the ambient preferred extended chart (`TopologicalSpace.Opens.mfderivWithin_extChartAt_symm`).
-/

public section

open TopologicalSpace
open scoped Manifold

namespace TauCeti.Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]

/-- A map read in the coordinate of a chart `e` of the maximal atlas, `x ↦ g (e x)`, is
differentiable on every open subset `W` of the chart's source on which `g` is differentiable at the
chart image of each point. -/
theorem mdifferentiable_restrict_comp_chart {e : OpenPartialHomeomorph N H'}
    (he : e ∈ IsManifold.maximalAtlas J 1 N) {W : Opens N} (hW : (W : Set N) ⊆ e.source)
    {g : H' → M} (hg : ∀ x ∈ W, MDifferentiableAt J I g (e x)) :
    MDifferentiable J I fun x : W ↦ g (e x) := fun x ↦
  mdifferentiableAt_comp_subtype_val_iff.2
    ((hg x x.property).comp (x : N) (mdifferentiableAt_of_mem_maximalAtlas he (hW x.property)))

end TauCeti.Manifold

namespace TopologicalSpace.Opens

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  [TopologicalSpace M] [ChartedSpace H M]

end TopologicalSpace.Opens
