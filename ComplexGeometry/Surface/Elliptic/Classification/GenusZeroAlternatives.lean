module

import ComplexGeometry.Surface.Elliptic.Betti.GenusZero
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroEulerCases
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.AnalyticClasses
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Classification.EllipticSurfaceClasses
import ComplexGeometry.Surface.Elliptic.Classification.GenusZeroKodaira

/-!
# The remaining alternatives for a relatively minimal elliptic fibration over genus zero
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

/-- The last alternative has a nontrivial finite canonical order.
Its connected canonical cover is treated separately. -/
theorem alternatives_of_genus_zero (hm : IsRelativelyMinimal E p) :
    IsProperlyEllipticSurface E X ∨ IsK3Surface E X ∨ IsClassVII E X ∨
      (firstBettiNumber X = 1 ∧ kodairaDimension E X = 0 ∧ structureEulerChar E X = 0 ∧
        (canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
          canonicalOrder E X = 4 ∨ canonicalOrder E X = 6)) := by
  rcases f.genus_zero_euler_cases hb ha hm with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  have h₁ := f.firstBettiNumber_of_genus_zero_euler_zero hb ha h hm
  rcases f.kodaira_cases_of_genus_zero hm hb with hk|hk|hk
  · exact .inr (.inr (.inl ⟨f.compactComplexSurface,hk,h₁⟩))
  · exact .inr (.inr (.inr ⟨h₁,hk,h,
      f.canonicalOrder_of_euler_zero_of_kodaira_zero hm hb h hk⟩))
  exact .inl (f.properlyElliptic_iff.mpr hk)

end ComplexGeometry.IsEllipticFibration
