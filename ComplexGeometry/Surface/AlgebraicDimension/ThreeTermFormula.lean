module

import ComplexGeometry.Surface.AlgebraicDimension.HigherComparison
public import ComplexGeometry.Manifold.Canonical.Ring.Plurigenus
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Surface.AlgebraicDimension.RiemannRoch

/-!
# Riemann–Roch expressed using only degrees zero to two
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable [ConnectedSpace M] (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2)

include ha

/-- A difference of three-term sums, independent of a vanishing theorem
for higher cohomology of the ambient surface. -/
theorem surfaceRiemannRoch_three_terms_of_algebraicDimension_two (B : LineCocycle E M ι) :
    2 * ((finrank ℂ B.sections : ℤ) - finrank ℂ (B.cohomology 1) +
        finrank ℂ (B.cohomology 2) -
      (1 - finrank ℂ (holomorphicCohomology E M 1) + finrank ℂ (holomorphicCohomology E M 2))) =
        B.intersectionNumber d B - (canonicalLine E M).intersectionNumber d B := by
  rw [← euler_difference_of_algebraicDimension_two d ha B]
  exact surfaceRiemannRoch_of_algebraicDimension_two d ha B

theorem plurigenus_estimate_with_second_cohomology (m : ℕ) :
    (m : ℤ) * (m - 1) * (canonicalLine E M).intersectionNumber d (canonicalLine E M) +
        2 * (1 - finrank ℂ (holomorphicCohomology E M 1) +
          finrank ℂ (holomorphicCohomology E M 2) : ℤ) ≤
      2 * ((plurigenus E M m : ℤ) + finrank ℂ (((canonicalLine E M).power m).cohomology 2)) := by
  have h := surfaceRiemannRoch_three_terms_of_algebraicDimension_two d ha ((canonicalLine E M).power m)
  rw [intersectionNumber_power_left, intersectionNumber_power_right,
    canonicalLine_sections] at h
  unfold plurigenus
  linarith only [h, Int.natCast_nonneg (finrank ℂ (((canonicalLine E M).power m).cohomology 1))]

end ComplexGeometry.LineCocycle
