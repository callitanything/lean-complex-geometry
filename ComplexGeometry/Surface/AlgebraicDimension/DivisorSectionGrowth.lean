module

import ComplexGeometry.Surface.Divisor.Degree.CompactDegreeIntersection
import ComplexGeometry.Surface.Divisor.Cohomology.CompactRiemannRoch
import ComplexGeometry.Sheaf.Cohomology.Euler.EulerBoundary
public import ComplexGeometry.Divisor.Structure.DivisorEuler
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.Sheaf.Coherent.CartanSerre

/-!
# Growth of holomorphic sections across an effective divisor
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)

namespace LineCocycle

namespace IsCompactDivisor

include D d

/-- The last boundary term in the partial Euler sum contributes with
a nonnegative sign to the lower bound. -/
theorem intersectionNumber_le_section_difference {κ : Type*} (M : LineCocycle E X κ) :
    M.intersectionNumber d A + 1 - arithmeticGenus s +
      finrank ℂ (M.cohomology 1) - finrank ℂ ((A.homLine M).cohomology 1) ≤
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections := by
  have h := moduleEulerChar_partial_sum (S := divisorSequence s M)
    (shortExact_divisorSequence M D.dense)
    (A.homLine M).isCoherent.finiteDimensional_cohomology
    M.isCoherent.finiteDimensional_cohomology (finiteDimensional_divisorModule s M) 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    pow_zero, one_mul, pow_one, neg_one_mul] at h
  change ((finrank ℂ ((A.homLine M).cohomology 0) : ℤ) + -↑(finrank ℂ
    ((A.homLine M).cohomology 1))) - (↑(finrank ℂ (M.cohomology 0)) +
    -↑(finrank ℂ (M.cohomology 1))) + (↑(finrank ℂ (moduleCohomology
    (divisorModule s M) 0)) + -↑(finrank ℂ (moduleCohomology (divisorModule s M) 1))) =
    -↑(_ : ℕ) at h
  rw [(A.homLine M).cohomologyZero.finrank_eq, M.cohomologyZero.finrank_eq] at h
  have hr := D.riemannRoch d M
  rw [D.degree_eq_intersectionNumber] at hr
  omega

end IsCompactDivisor

end LineCocycle

end ComplexGeometry
