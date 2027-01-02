module

import ComplexGeometry.Algebra.LinearMap.RealSpanBound
import ComplexGeometry.Sheaf.Comparison.Real.RealIndependence
import ComplexGeometry.Manifold.Topology.CompactHomology
import ComplexGeometry.Sheaf.Coherent.CartanSerre
import ComplexGeometry.Topology.Cohomology.Rational.RationalCohomologyRank
public import ComplexGeometry.Sheaf.Period.Rational.RationalHolomorphic

/-!
# The first Betti number and the irregularity of a compact complex manifold
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [PreconnectedSpace M] [T2Space M]
  [FiniteDimensional ℂ E]

variable (E M)

omit [FiniteDimensional ℂ E] in
theorem firstBetti_le_twice_card_of_span {J : Type} [Fintype J]
    (s : J → holomorphicCohomology E M 1)
    (h : ∀ x, rationalToHolomorphic E M 1 x ∈ Submodule.span ℂ (Set.range s)) :
    bettiNumber M 1 ≤ (↑(2 * Fintype.card J) : ℕ∞) := by
  classical
  let : FiniteDimensional ℚ (RationalCohomology M 1) :=
    (finiteDimensional_rationalCohomology_iff M 1).mpr (by
      rw [bettiNumber_eq_finrank_rationalCohomology_compact E M 1]
      simp)
  let b := Module.finBasis ℚ (RationalCohomology M 1)
  have hc := card_le_twice_card_of_realIndependent
    (fun i ↦ rationalToHolomorphic E M 1 (b i)) s
    (realIndependent_rationalToHolomorphic E b.linearIndependent) (fun i ↦ h (b i))
  rw [bettiNumber_eq_finrank_rationalCohomology_compact E M 1]
  simp only [Fintype.card_fin] at hc
  exact_mod_cast hc

/-- This inequality requires no Kähler hypothesis. -/
theorem firstBetti_le_twice_irregularity :
    bettiNumber M 1 ≤ (↑(2 * Module.finrank ℂ (holomorphicCohomology E M 1)) : ℕ∞) := by
  classical
  let : FiniteDimensional ℂ (holomorphicCohomology E M 1) :=
    (isCoherent_structureSheaf (E := E) (M := M)).finiteDimensional_cohomology 1
  let b := Module.finBasis ℂ (holomorphicCohomology E M 1)
  have hb (x : RationalCohomology M 1) :
      rationalToHolomorphic E M 1 x ∈ Submodule.span ℂ (Set.range b) := by
    rw [b.span_eq]
    trivial
  simpa only [Fintype.card_fin] using firstBetti_le_twice_card_of_span E M b hb

end ComplexGeometry
