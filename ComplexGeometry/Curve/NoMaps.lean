module

import ComplexGeometry.Curve.AlgebraicDimension
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Constancy of maps from a compact manifold of algebraic dimension zero to a curve
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] {p : X → B}

theorem not_surjective_to_curve_of_algebraicDimension_zero [CompactSpace B]
    (ha : algebraicDimension E X = 0) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) :
    ¬ Surjective p := by
  intro hs
  exact one_ne_zero (nonpos_iff_eq_zero.mp ((one_le_algebraicDimension_of_curve_map hp hs).trans ha.le))

/-- Compactness is required only on the source. -/
theorem curveMap_eq_of_algebraicDimension_zero [CompactSpace X] [PreconnectedSpace B]
    (ha : algebraicDimension E X = 0) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (x y : X) :
    p x = p y := by
  by_contra h
  have hs := surjective_of_proper_nonconstant_to_curve hp hp.continuous.isProperMap ⟨x,y,h⟩
  let := hs.compactSpace hp.continuous
  exact not_surjective_to_curve_of_algebraicDimension_zero ha hp hs

end ComplexGeometry
