/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Modified copy of TauCeti/Geometry/Manifold/Morse/ModelTransport.lean from
-- https://github.com/TauCetiProject/TauCeti at commit 8da081f38942c3b2b4930ac863f772106d6ef9d8.
-- Unused declarations were removed and imports adjusted; see vendor/README.md.
module

public import TauCeti.Geometry.Manifold.ModelTransport.Boundaryless
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Morse functions under boundaryless model transport

Passing from an arbitrary boundaryless model to its vector-space-valued atlas preserves
critical points, nondegenerate critical points, the Morse index, and the Morse property on any
subset.
These comparisons use the identical extended charts, not a new choice of Morse coordinates.
Thus self-modelled local constructions can be applied without changing the critical-point data.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti
namespace BoundarylessModel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M]

/-- Nondegenerate critical points are unchanged by the boundaryless model transport. -/
@[simp]
theorem isManifoldNondegenerateCriticalPoint_iff (f : M → ℝ) (x : BoundarylessModel I M) :
    IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) (f ∘ (homeomorph I M).symm) x ↔
      IsManifoldNondegenerateCriticalPoint I f ((homeomorph I M).symm x) := by
  rw [TauCeti.isManifoldNondegenerateCriticalPoint_iff,
    TauCeti.isManifoldNondegenerateCriticalPoint_iff, extChartAt_eq, coe_homeomorph_symm]
  rfl

/-- The Morse index is unchanged, since the extended coordinate expression is identical. -/
@[simp]
theorem manifoldMorseIndex_eq (f : M → ℝ) (x : BoundarylessModel I M) :
    manifoldMorseIndex 𝓘(ℝ, E) (f ∘ (homeomorph I M).symm) x =
      manifoldMorseIndex I f ((homeomorph I M).symm x) := by
  rw [manifoldMorseIndex_def, manifoldMorseIndex_def, extChartAt_eq, coe_homeomorph_symm]
  rfl

end BoundarylessModel
end TauCeti
