module

import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Canonical.Basic
public import ComplexGeometry.Manifold.Canonical.Ring.KodairaDimension
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension

/-!
# Plurigenera and Kodaira dimension in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]

theorem finrank_canonicalPower_le_one_of_algebraicDimension_zero
    (ha : algebraicDimension E X = 0) (m : ℤ) :
    finrank ℂ (canonicalPower E X m) ≤ 1 := by
  rw [← canonicalLine_sections]
  exact LineCocycle.finrank_sections_le_one_of_algebraicDimension_zero _ ha

theorem plurigenus_le_one_of_algebraicDimension_zero (ha : algebraicDimension E X = 0)
    (m : ℕ) : plurigenus E X m ≤ 1 :=
  finrank_canonicalPower_le_one_of_algebraicDimension_zero ha m

theorem kodairaDimension_le_zero_of_algebraicDimension_zero [T2Space X] [CompactSpace X]
    (ha : algebraicDimension E X = 0) : kodairaDimension E X ≤ 0 :=
  (kodairaDimension_le_zero_iff E X).mpr fun m _ ↦
    plurigenus_le_one_of_algebraicDimension_zero ha m

end ComplexGeometry
