module

import ComplexGeometry.Fibration.RegularFiber.ProductDivisor
import ComplexGeometry.Surface.Fibration.BaseChange.CartierFiberEuler
public import ComplexGeometry.LineBundle.Cohomology.HolomorphicEuler
public import ComplexGeometry.Manifold.Product.ComplexProductModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A line bundle on a product with a connected curve has constant Euler characteristic on slices
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

attribute [local instance] productCharts isManifold_product

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type*} (K : LineCocycle (E × ℂ) (X × B) ι)

/-- Only the first factor must be compact. There is no hypothesis on
the constancy of the individual cohomology dimensions. -/
theorem holomorphicEulerChar_product_eq [PreconnectedSpace B] (b c : B) :
    (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar =
      (K.pullback (contMDiff_product_incl c)).holomorphicEulerChar := by
  rw [← moduleEulerChar_product_slice K b, ← moduleEulerChar_product_slice K c]
  exact moduleEulerChar_fiberLine_eq contMDiff_product_snd b K
    (isDefiningSection_product_slice b).dense_ne_zero isProperMap_snd_of_compactSpace c
    (isDefiningSection_product_slice c).dense_ne_zero

end ComplexGeometry.LineCocycle
