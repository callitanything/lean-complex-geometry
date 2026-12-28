/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ModelTransport/Finrank.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# Recharting a topological manifold between finite-dimensional model spaces of equal dimension

Any two finite-dimensional Hausdorff topological vector spaces `E` and `E'` of equal dimension over
a complete nontrivially normed field `𝕜` (in possibly different universes) are related by
`ContinuousLinearEquiv.ofFinrankEq`. Postcomposing charts with that continuous linear equivalence
(`Homeomorph.chartedSpaceComp`) transports a `ChartedSpace E M` structure to `ChartedSpace E' M`
(`ChartedSpace.ofFinrankEq`),
allowing topological-manifold theorems proved with `E` and `M` in a common universe to be
transferred to arbitrary model-space universes.

## Main definitions and results

* `ChartedSpace.ofFinrankEq`: rechart `M` from `E` to `E'` when `finrank 𝕜 E = finrank 𝕜 E'`.
* `ChartedSpace.chartAt_ofFinrankEq` and `ChartedSpace.atlas_ofFinrankEq`: the preferred charts and
  atlas of `ChartedSpace.ofFinrankEq`.
-/

public section

noncomputable section

open scoped Manifold

namespace ChartedSpace

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E] [T2Space E] [FiniteDimensional 𝕜 E]
  {E' : Type*} [AddCommGroup E'] [Module 𝕜 E'] [TopologicalSpace E'] [IsTopologicalAddGroup E']
  [ContinuousSMul 𝕜 E'] [T2Space E'] [FiniteDimensional 𝕜 E']

/-- Transport a `ChartedSpace E M` structure to `ChartedSpace E' M` along
`ContinuousLinearEquiv.ofFinrankEq` when `E` and `E'` have the same finite dimension over `𝕜`. -/
@[instance_reducible]
def ofFinrankEq (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
    (h : Module.finrank 𝕜 E = Module.finrank 𝕜 E') : ChartedSpace E' M :=
  (ContinuousLinearEquiv.ofFinrankEq h).toHomeomorph.chartedSpaceComp M

end ChartedSpace
