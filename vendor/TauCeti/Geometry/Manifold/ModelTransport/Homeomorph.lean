/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/ModelTransport/Homeomorph.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Changing the model space along a homeomorphism

Following every chart of a charted space `M` on `H` with an open partial homeomorphism
`e : OpenPartialHomeomorph H H'` defined on all of `H`, such as an open embedding, gives charts of
`M` on `H'` (`OpenPartialHomeomorph.chartedSpaceComp`), whose chart at a point is the chart of `M`
followed by `e` (`OpenPartialHomeomorph.chartAt_chartedSpaceComp`); its atlas consists of the
charts of `M` followed by `e` (`OpenPartialHomeomorph.atlas_chartedSpaceComp`).

The case of a homeomorphism `Φ : H ≃ₜ H'` is `Homeomorph.chartedSpaceComp`, with
`Homeomorph.chartAt_chartedSpaceComp` and `Homeomorph.atlas_chartedSpaceComp`;
`Homeomorph.chartedSpaceComp_def` identifies it with the general construction.
-/

public section

open Set
open scoped Manifold

variable {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']

namespace OpenPartialHomeomorph

/-- The charts of `M` modelled on `H'` obtained by following each chart of `M` with an open
partial homeomorphism `e` of models defined on all of `H`: the composite charts
`ChartedSpace.comp H' H M`, where `H` carries the single chart `e`. -/
@[instance_reducible]
def chartedSpaceComp (e : OpenPartialHomeomorph H H') (he : e.source = univ) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] : ChartedSpace H' M :=
  letI := e.singletonChartedSpace he
  ChartedSpace.comp H' H M

end OpenPartialHomeomorph

namespace Homeomorph

/-- The charts of `M` modelled on `H'` obtained by following each chart of `M` with a
homeomorphism of models `Φ`: the composite charts `ChartedSpace.comp H' H M`, where `H` carries
the single chart `Φ`. -/
@[instance_reducible]
def chartedSpaceComp (Φ : H ≃ₜ H') (M : Type*) [TopologicalSpace M] [ChartedSpace H M] :
    ChartedSpace H' M :=
  Φ.toOpenPartialHomeomorph.chartedSpaceComp (by simp) M

end Homeomorph
