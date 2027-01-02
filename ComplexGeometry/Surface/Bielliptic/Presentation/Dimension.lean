module

import ComplexGeometry.Surface.Bielliptic.Presentation.HorizontalCurve
import ComplexGeometry.Surface.AlgebraicDimension.VerticalHypersurface
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Surface.Bielliptic.Albanese.Projection
import ComplexGeometry.Surface.Bielliptic.Group.Deck
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Excluding bi-elliptic surfaces in algebraic dimension at most one
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [ConnectedSpace X]

/-- A horizontal curve rules out algebraic dimension at most one.
This uses no upper bound on the transcendence degree. -/
theorem IsBiellipticSurface.one_lt_algebraicDimension (h : IsBiellipticSurface E X) :
    1 < algebraicDimension E X := by
  have := h.1.hausdorff
  have := h.1.compact
  obtain ⟨m,d,π,-,hπ,-⟩ := h.exists_product_cover
  obtain ⟨hd,hL⟩ := hπ.horizontal_lattice
  obtain ⟨p,⟨hp,hs,he⟩,-⟩ := hπ.existsUnique_horizontal
  obtain ⟨S,hS,hpS⟩ := hπ.exists_horizontal_hypersurface he
  let T := EllipticQuotient (horizontalPeriods (π ∘ d.project))
  have : ConnectedSpace T := hs.connectedSpace hp.continuous
  have : Infinite T := infinite_curve T
  by_contra! ha
  have hf := finite_image_hypersurface_of_algebraicDimension_le_one h.1.dimension ha hp hs hS
  rw [hpS] at hf
  exact infinite_univ hf

end ComplexGeometry
