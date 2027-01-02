module

public import ComplexGeometry.Surface.Intersection.Pairing.RealIntersection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Symmetry of cup evaluation with real values on a compact surface
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory TauCeti Singular Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

variable (d : finrank ℂ E = 2)


theorem surfaceRealIntersectionForm_sum {I J : Type*} [Fintype I] [Fintype J]
    (v : I → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (w : J → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
    (x : I → ℝ) (y : J → ℝ) :
    surfaceRealIntersectionForm X d (∑ i, toRealValues X 2 (x i) (v i))
      (∑ j, toRealValues X 2 (y j) (w j)) =
      ∑ i, ∑ j, x i * y j * (surfaceIntersectionForm X d (v i) (w j) : ℝ) :=
  realIntersectionForm_sum (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d) v w x y

/-- The real intersection form of a compact Hausdorff complex surface is symmetric. -/
theorem surfaceRealIntersectionForm_comm
    (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b = surfaceRealIntersectionForm X d b a := by
  obtain ⟨v,hv⟩ := exists_surfaceRealIntersectionForm_expansion X d
  obtain ⟨x,hx,_⟩ := hv a
  obtain ⟨y,hy,_⟩ := hv b
  rw [hx,hy,surfaceRealIntersectionForm_sum,surfaceRealIntersectionForm_sum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [surfaceIntersectionForm_comm d, mul_comm (x i)]

end ComplexGeometry
