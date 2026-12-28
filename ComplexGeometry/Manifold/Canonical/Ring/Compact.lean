module

public import ComplexGeometry.Manifold.Canonical.Coordinates.Basic
public import CompactSections

/-!
# Finiteness of the geometric genus

The top exterior forms give a complex line in each fibre. We apply finite dimensionality of
holomorphic sections over a compact base to this actual bundle of alternating forms.
-/

public section

open Bundle Module TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Holomorphic top forms on a compact complex manifold form a finite-dimensional space. -/
theorem CanonicalSection.finiteDimensional [T2Space M] [CompactSpace M] :
    FiniteDimensional ℂ (CanonicalSection E M) := by
  have : FiniteDimensional ℂ (TopForm E) := Module.finite_of_finrank_pos
    (show 0 < finrank ℂ (TopForm E) from
      (finBasis ℂ E).finrank_continuousAlternatingMap_eq_one.symm ▸ Nat.zero_lt_one)
  exact CompactSections.finiteDimensional_holomorphic_sections (E := E) (F := TopForm E)
    (CanonicalBundle 𝓘(ℂ, E) M)

end ComplexGeometry
