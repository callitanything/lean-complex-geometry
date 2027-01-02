module

public import ComplexGeometry.Topology.Covering.Deck.DeckInclusion
public import ComplexGeometry.Surface.Classification.Basic
public import ComplexGeometry.Surface.EllipticBundle.Coordinates
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# Towers of unramified covers starting with a primary Kodaira surface

The fundamental group of the primary surface has finite index in the
group of the final quotient. A common positive power of all elements
lies in the smaller group, even if it is not normal.
-/

@[expose] public section

open Function Filter Set Module
open scoped Manifold ContDiff Topology commutatorElement

namespace ComplexGeometry

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]
  {B F : Submodule ℤ ℂ} [DiscreteTopology B] [DiscreteTopology F] [IsZLattice ℝ F]
  {f : X → EllipticQuotient B} (t : EllipticCoordinates E B F f)
  {π : X → Y}

/-- An unramified covering by a primary Kodaira surface. The base may
itself be primary. -/
structure IsPrimaryKodairaCover (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] [ChartedSpace E Y] (π : X → Y) : Prop where
  primary : IsPrimaryKodairaSurface E X
  localDiffeomorph : IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ π
  surjective : Surjective π

namespace IsPrimaryKodairaCover

variable (h : IsPrimaryKodairaCover E π)

include h in
theorem compactSpace : CompactSpace Y := by
  have := h.primary.1.compact
  exact h.surjective.compactSpace h.localDiffeomorph.contMDiff.continuous

include h in
theorem connectedSpace : ConnectedSpace Y := by
  have := h.primary.1.connected
  exact h.surjective.connectedSpace h.localDiffeomorph.contMDiff.continuous

variable [T2Space Y]

include h in
theorem finiteCovering : IsCoveringMap π ∧ ∀ y, Finite {x // π x = y} := by
  have := h.primary.1.hausdorff
  have := h.primary.1.connected
  have := h.primary.1.compact
  have := h.connectedSpace
  exact finiteCovering_of_compact_localDiffeomorph h.localDiffeomorph

variable [T2Space X]

include h in
theorem quotient : IsQuotientCoveringMap (π ∘ t.proj) (deck (π ∘ t.proj)) :=
  isQuotientCoveringMap_comp_deck t.quotient.isCoveringMap h.finiteCovering.1
    t.surjective h.surjective

include h in
theorem finiteIndex : (deckPostcomp t.proj π).range.FiniteIndex :=
  finiteIndex_deckPostcomp h.finiteCovering.1 h.finiteCovering.2 t.quotient.continuous

include h in
theorem exists_power :
    ∃ n : ℕ, 0 < n ∧ ∀ g : deck (π ∘ t.proj), ∃ k : deck t.proj, deckPostcomp t.proj π k = g ^ n :=
  exists_pow_deckPostcomp h.finiteCovering.1 h.finiteCovering.2 t.quotient.continuous

include h in
theorem exists_conjugate_power :
    ∃ n : ℕ, 0 < n ∧ ∀ (g : deck (π ∘ t.proj)) (k : deck t.proj), ∃ l : deck t.proj,
      deckPostcomp t.proj π l = g * deckPostcomp t.proj π (k ^ n) * g⁻¹ := by
  obtain ⟨n, hn, H⟩ := h.exists_power t
  refine ⟨n, hn, fun g k ↦ ?_⟩
  obtain ⟨l, hl⟩ := H (g * deckPostcomp t.proj π k * g⁻¹)
  rw [conj_pow, ← map_pow] at hl
  exact ⟨l, hl⟩

end IsPrimaryKodairaCover

end ComplexGeometry
