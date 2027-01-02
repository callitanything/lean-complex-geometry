module

import ComplexGeometry.Manifold.Quotient.QuotientModels
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Identifying quotients by the fibers of local diffeomorphisms

Surjective local diffeomorphisms with common domain and identical fibers
give diffeomorphic targets. This does not require compactness.
-/

public section

open Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {𝕜 E X Y Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]
  {π : X → Y} {p : X → Z}

theorem contMDiff_of_comp_surjective_localDiffeomorph
    (hπ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π) (hs : Surjective π)
    {f : Y → Z} (h : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ (f ∘ π)) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ f :=
  contMDiff_of_surjective_chart hπ hs h

theorem exists_diffeomorph_of_same_fibers
    (hπ : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ π) (hs : Surjective π)
    (hp : IsLocalDiffeomorph 𝓘(𝕜, E) 𝓘(𝕜, E) ∞ p) (ht : Surjective p)
    (he : ∀ x y, π x = π y ↔ p x = p y) :
    ∃ e : Y ≃ₘ⟮𝓘(𝕜, E), 𝓘(𝕜, E)⟯ Z, e ∘ π = p :=
  exists_diffeomorph_of_same_fibers_models hπ hs hp ht he

end ComplexGeometry
