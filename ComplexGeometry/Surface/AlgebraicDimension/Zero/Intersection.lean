module

import ComplexGeometry.LineBundle.Meromorphic.AlgebraicDimensionZero
import ComplexGeometry.Surface.AlgebraicDimension.BoundedDivisorIntersection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# Nonnegative effective divisors in algebraic dimension zero
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

universe u

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type u} {A : LineCocycle E X ι} {s : A.sections}
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0) (hs : s ≠ 0)

include ha hs

/-- The conclusion applies to every holomorphic line, including those
without a divisor presentation. -/
theorem intersectionNumber_eq_zero_of_algebraicDimension_zero
    (hsq : 0 ≤ A.intersectionNumber d A) {κ : Type*} (L : LineCocycle E X κ) :
    L.intersectionNumber d A = 0 := by
  have D := IsCompactDivisor.of_dense (dense_nonzero hs)
  apply D.intersectionNumber_eq_zero_of_section_bound (r := 1) d hsq _ L
  intro μ M
  have := M.finrank_sections_le_one_of_algebraicDimension_zero ha
  omega

theorem selfIntersection_nonpos_of_algebraicDimension_zero :
    A.intersectionNumber d A ≤ 0 := by
  by_contra! h
  exact h.ne' (intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs h.le A)

theorem selfIntersection_neg_or_numerically_trivial :
    A.intersectionNumber d A < 0 ∨
      ∀ {κ : Type*} (L : LineCocycle E X κ), L.intersectionNumber d A = 0 := by
  rcases lt_or_ge (A.intersectionNumber d A) 0 with h|h
  · exact Or.inl h
  · exact Or.inr fun L ↦ intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs h L

end ComplexGeometry.LineCocycle
