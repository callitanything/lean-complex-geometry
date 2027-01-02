module

import ComplexGeometry.Fibration.SurfaceFiber.SurfaceBetti
import ComplexGeometry.Surface.MinimalModel.Reduction
import ComplexGeometry.Surface.MinimalModel.Square
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.MinimalModel.Basic
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Topology.Betti.Euler

/-!
# Topological Euler characteristic and point contractions
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open TauCeti Module

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A compact connected Hausdorff class VII surface has Euler characteristic equal to its second
Betti number. The model and surface are in `Type` as in the surface Betti comparison. -/
theorem IsClassVII.eulerChar_eq_secondBetti (h : IsClassVII E X) :
    topologicalEulerChar X = (bettiNumber X 2).toNat := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.1.dimension
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  have he := surface_eulerChar (M := X) h.1.dimension
  simpa [h.2.2] using he

omit [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- The Euler characteristic of a compact connected Hausdorff class VII surface is nonnegative.
The model and surface are in `Type` as in the finite CW comparison for Betti numbers. -/
theorem IsClassVII.eulerChar_nonneg (h : IsClassVII E X) :
    0 ≤ topologicalEulerChar X := by
  exact (Int.natCast_nonneg _).trans_eq h.eulerChar_eq_secondBetti.symm

namespace MinimalModel

variable (M : MinimalModel E X)

omit [FiniteDimensional ℂ E] in
/-- A point contraction lowers the topological Euler characteristic by one on a compact connected
Hausdorff complex surface. The model and surface are in `Type` as in the surface Betti comparison. -/
theorem eulerChar_eq :
    topologicalEulerChar X = topologicalEulerChar M.Space + M.steps := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ M.minimal.dimension
  rw [surface_eulerChar M.minimal.dimension, surface_eulerChar M.minimal.dimension,
    M.firstBettiNumber_eq,M.steps_eq,Nat.cast_add,add_assoc]

omit [FiniteDimensional ℂ E] in
/-- On a compact connected Hausdorff complex surface, the sum of the canonical square and the
 topological Euler characteristic is unchanged by a contraction sequence. The model and surface
 are in `Type` as in the canonical-square comparison. -/
theorem canonicalSquare_add_eulerChar :
    canonicalSquare X M.minimal.dimension + topologicalEulerChar X =
      canonicalSquare M.Space M.minimal.dimension + topologicalEulerChar M.Space := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ M.minimal.dimension
  rw [M.eulerChar_eq,M.canonicalSquare_eq]
  omega

end MinimalModel

end ComplexGeometry
