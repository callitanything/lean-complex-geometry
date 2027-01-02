module

import ComplexGeometry.Surface.Bielliptic.Albanese.UniversalProperty
import ComplexGeometry.Surface.Bielliptic.Albanese.Submersion
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
public import ComplexGeometry.Torus.Albanese.Basic
import ComplexGeometry.Surface.Bielliptic.Albanese.Projection
import ComplexGeometry.Surface.Bielliptic.Group.Deck
import ComplexGeometry.Surface.Bielliptic.Presentation.ProductCover

/-!
# A submersive Albanese map for any bi-elliptic surface
-/

public section

open Function Set Module
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

universe v

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ Y]

theorem IsBiellipticSurface.exists_albaneseMap (h : IsBiellipticSurface E Y) :
    ∃ (B : Submodule ℤ ℂ) (_ : DiscreteTopology B) (_ : IsZLattice ℝ B)
      (p : Y → EllipticQuotient B), IsAlbaneseMap.{v} E p ∧ Surjective p ∧
      ∀ y, Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ) p y) := by
  obtain ⟨m, d, π, _, hπ, _⟩ := h.exists_product_cover
  obtain ⟨hdisc, hlat⟩ := hπ.horizontal_lattice
  let : DiscreteTopology (horizontalPeriods (π ∘ d.project)) := hdisc
  obtain ⟨p, ⟨hp, hs, he⟩, _⟩ := hπ.existsUnique_horizontal
  exact ⟨horizontalPeriods (π ∘ d.project), hdisc, hlat, p,
    hπ.isAlbaneseMap_horizontal hp hs he, hs, hπ.surjective_mfderiv_horizontal hp he⟩

end ComplexGeometry
