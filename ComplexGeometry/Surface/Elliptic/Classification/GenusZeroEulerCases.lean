module

import ComplexGeometry.Surface.Elliptic.Classification.FiberChernTorsion
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroK3
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroVanishing
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Excluding Euler characteristic one over a rational base
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)

include f hb ha

/-- Relative minimality is unnecessary for this exclusion. -/
theorem euler_ne_one_of_genus_zero : structureEulerChar E X ≠ 1 := by
  intro h
  obtain ⟨_,_,_⟩ := f.base_properties
  let b := Classical.choice f.nonempty
  obtain ⟨_,β,_,hβ,_⟩ := exists_ne_zero_exponential_fiber f.holomorphic b ha
    f.connected f.dimension ((f.subsingleton_second_iff_of_genus_zero hb).mpr h.le)
  exact hβ (((f.subsingleton_first_iff_of_genus_zero hb).mpr h.ge).elim β 0)

theorem exists_fiber_exponent_of_genus_zero (h : structureEulerChar E X = 0) (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • ((CurveDivisor.line (CurveDivisor.point b)).pullback
      f.holomorphic).firstChern = 0 := by
  obtain ⟨_,_,_⟩ := f.base_properties
  exact exists_nsmul_firstChern_fiber_eq_zero f.holomorphic b ha f.connected f.dimension
    ((f.subsingleton_second_iff_of_genus_zero hb).mpr (by omega))

theorem genus_zero_euler_cases (hm : IsRelativelyMinimal E p) :
    IsProperlyEllipticSurface E X ∨ IsK3Surface E X ∨ structureEulerChar E X = 0 := by
  by_cases hk : kodairaDimension E X = 1
  · exact .inl (f.properlyElliptic_iff.mpr hk)
  have hn := f.structureEulerChar_nonneg hm
  have ho := f.euler_ne_one_of_genus_zero hb ha
  by_cases h : structureEulerChar E X = 0
  · exact .inr (.inr h)
  exact .inr (.inl (f.k3_of_two_le_of_ne_one hm hb (by omega) hk).1)

end ComplexGeometry.IsEllipticFibration
