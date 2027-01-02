module

import ComplexGeometry.Surface.AlgebraicDimension.PositivePencil
import ComplexGeometry.Sheaf.Comparison.Real.IrregularityBound
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection

/-!
# Full periods from the comparison on a positive class
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)

include d ha in
theorem firstBetti_eq_twice_irregularity_or_obstruction :
    firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ∨
    ∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) := by
  refine or_iff_not_imp_left.mpr fun h ↦ ?_
  obtain ⟨A,_,_,_,_,_,hp,_⟩ := exists_positive_pencil d ha
  exact ⟨A,hp,lt_of_le_of_ne (firstBetti_le_twice_irregularity E X) h⟩

end ComplexGeometry
