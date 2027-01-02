module

import ComplexGeometry.Surface.Orientation.DegreeOfFiber
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pullback of the cup pairing through a finite regular fiber
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.Singular

open TauCeti Topology CategoryTheory AlgebraicTopology Module

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))
  [CompactSpace X] [CompactSpace Y] [ConnectedSpace Y]

theorem intersectionForm_of_finite_regular_fiber {y : Y} (hy : (f ⁻¹' {y}).Finite)
    (hf : ∀ x, f x = y → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x)
    (hd : ∀ x, f x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x))
    (a b : (TopCat.of Y).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    surfaceIntersectionForm X hE
      (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 a)
      (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 b) =
    (f ⁻¹' {y}).ncard * surfaceIntersectionForm Y hF a b := by
  rw [surfaceIntersectionForm, surfaceIntersectionForm, intersectionForm_apply,
    intersectionForm_apply, TopCat.singularCup_naturality,
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.evalFundamentalClass_apply,
    mapFundamentalClass_of_finite_regular_fiber hE hF f hy hf hd,
    HomologicalOrientation.mapFundamentalClass_id]
  erw [map_zsmul]
  rfl

end ComplexGeometry.Singular
