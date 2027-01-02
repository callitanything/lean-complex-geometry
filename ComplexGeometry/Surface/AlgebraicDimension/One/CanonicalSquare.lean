module

import ComplexGeometry.Surface.Elliptic.Canonical.Square
import ComplexGeometry.Surface.AlgebraicDimension.One.Descent
import ComplexGeometry.Surface.MinimalModel.Square
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.MinimalModel.CanonicalSquare
public import ComplexGeometry.Surface.MinimalModel.Invariants
import ComplexGeometry.Surface.AlgebraicDimension.One.Fibration
import ComplexGeometry.Surface.Elliptic.Discriminant.EulerBound

/-!
# Canonical square and Euler characteristic in algebraic dimension one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]

/-- BHPV VI §5, p. 256, (i) and (ii), on a minimal surface. -/
theorem IsMinimalSurface.numerical_bounds_of_algebraicDimension_one
    (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1) :
    canonicalSquare X hm.dimension = 0 ∧ 0 ≤ structureEulerChar E X := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,f⟩ :=
    exists_ellipticFibration_of_algebraicDimension_one hm.dimension ha
  have hr := hm.isRelativelyMinimal p
  exact ⟨f.canonicalSquare_eq_zero hr,f.structureEulerChar_nonneg hr⟩

/-- Each contraction adds one to the canonical square, and the minimal
model has canonical square zero. -/
theorem MinimalModel.canonicalSquare_of_algebraicDimension_one
    (M : MinimalModel E X) (ha : algebraicDimension E X = 1) :
    canonicalSquare X M.finrank = -(M.steps : ℤ) := by
  have h := (M.minimal.numerical_bounds_of_algebraicDimension_one
    (M.algebraicDimension_eq_one ha)).1
  rw [M.canonicalSquare_eq] at h
  exact eq_neg_of_add_eq_zero_left h

end ComplexGeometry
