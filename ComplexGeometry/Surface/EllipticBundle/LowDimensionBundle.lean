module

import ComplexGeometry.Surface.Bielliptic.Presentation.Dimension
import ComplexGeometry.Surface.EllipticBundle.Order
import ComplexGeometry.Surface.EllipticBundle.Torus
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.TorusCover.TorusRecognition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Elliptic bundles over elliptic curves in low algebraic dimension
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HasEllipticBundle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [ConnectedSpace X] [T2Space X] (h : HasEllipticBundle E X)
  (hd : Module.finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)

include h hd ha in
theorem primary_or_torus_of_algebraicDimension_le_one :
    IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X := by
  rcases h.classification hd with hb | ht
  · exact (hb.one_lt_algebraicDimension.not_ge ha).elim
  exact ht

include h hd ha in
theorem canonicalOrder_of_algebraicDimension_le_one :
    canonicalOrder E X = 1 := by
  rcases h.primary_or_torus_of_algebraicDimension_le_one hd ha with hk|ht
  · exact hk.canonicalOrder_eq_one
  exact ht.canonicalOrder_eq_one

end ComplexGeometry.HasEllipticBundle
