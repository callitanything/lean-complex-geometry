module

import ComplexGeometry.Surface.Orientation.SurfaceDegree
public import ComplexGeometry.Surface.Intersection.Pairing.IntersectionCup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Pulling back the cup pairing through regular singleton fibers
-/

@[expose] public noncomputable section

open TauCeti Function Set Topology CategoryTheory AlgebraicTopology Module Filter
open scoped Topology Manifold ContDiff TauCeti.ComplexManifold

universe u v w

namespace ComplexGeometry.Singular

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2) (f : C(X,Y))
  [CompactSpace X] [CompactSpace Y]

theorem intersectionForm_of_regular (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f)
    (h : ∀ y, ∃ x, Joined (f x) y ∧ f ⁻¹' {f x} ⊆ {x} ∧
      Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x))
    (a b : (TopCat.of Y).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) :
    surfaceIntersectionForm X hE
      (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 a)
      (TopCat.singularCohomologyMap (TopCat.ofHom f) 2 b) =
    surfaceIntersectionForm Y hF a b := by
  rw [surfaceIntersectionForm, surfaceIntersectionForm, intersectionForm_apply,
    intersectionForm_apply, TopCat.singularCup_naturality,
    HomologicalOrientation.evalFundamentalClass_id_singularCohomologyMap,
    HomologicalOrientation.evalFundamentalClass_apply, HomologicalOrientation.evalFundamentalClass_apply,
    mapFundamentalClass_of_regular hE hF f hf h, HomologicalOrientation.mapFundamentalClass_id]

end ComplexGeometry.Singular
