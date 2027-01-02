module

import ComplexGeometry.Surface.Divisor.Cohomology.TwistCohomology
import ComplexGeometry.Surface.AlgebraicDimension.Zero.GenusOnePart
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.LineBundle.Sheaf.IsoSheaf
import ComplexGeometry.Surface.AlgebraicDimension.Zero.Intersection

/-!
# The first three dimensions after a numerically trivial twist
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  (ha : algebraicDimension E X = 0)

include ha

/-- The expression uses just the cohomology of the line in degrees zero
to two, regardless of higher vanishing on the ambient manifold. -/
theorem three_terms_of_nonneg (hs : s ≠ 0) (hsq : 0 ≤ L.intersectionNumber d L)
    (he : L.picardClass * K.picardClass = A.picardClass) :
    (finrank ℂ A.sections : ℤ) - finrank ℂ (A.cohomology 1) + finrank ℂ (A.cohomology 2) =
      (finrank ℂ K.sections : ℤ) - finrank ℂ (K.cohomology 1) + finrank ℂ (K.cohomology 2) := by
  obtain ⟨e⟩ := ((L.tensor K).picardClass_eq_iff A).mp ((L.picardClass_tensor _).trans he)
  have h := three_terms_sub_divisor d (dense_nonzero hs) A
  rw [intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq,
    arithmeticGenus_eq_one_of_nonneg d ha hs hsq,zero_add,sub_self,add_zero,
    ← moduleIndex01_eq_of_iso e.toHomLine.moduleIso,
    ← (moduleCohomologyEquiv 2 e.toHomLine.moduleIso).finrank_eq] at h
  rw [← A.cohomologyZero.finrank_eq,← K.cohomologyZero.finrank_eq]
  exact h

theorem section_bound_of_twist (hs : s ≠ 0) (hsq : 0 ≤ L.intersectionNumber d L)
    (he : L.picardClass * K.picardClass = A.picardClass) :
    finrank ℂ K.sections + finrank ℂ (K.cohomology 2) ≤
      1 + finrank ℂ (K.cohomology 1) + finrank ℂ (A.cohomology 2) := by
  have h := three_terms_of_nonneg d ha hs hsq he
  have := A.finrank_sections_le_one_of_algebraicDimension_zero ha
  omega

end ComplexGeometry.LineCocycle
