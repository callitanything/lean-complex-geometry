module

public import ComplexGeometry.Surface.Classification.Basic
import ComplexGeometry.Surface.EllipticBundle.Group
import ComplexGeometry.Surface.Hopf.Deck
import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import ComplexGeometry.Manifold.PuncturedSpace.PuncturedProjection
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic
import ComplexGeometry.Algebra.GroupExtension.Central.VirtualNilpotence
import ComplexGeometry.Manifold.Canonical.Descent.CoverNorm
import ComplexGeometry.Manifold.Covering.FiniteCover
import ComplexGeometry.Topology.Covering.Components.FundamentalIndex

/-!
# Fundamental groups of primary and secondary Kodaira surfaces

The definition of a secondary Kodaira surface uses an unramified primary
cover, as on p. 245 of *Compact Complex Surfaces*. The covering need not
be normal. In both classes the fundamental group is virtually nilpotent
and cannot be virtually cyclic.
-/

@[expose] public section

open Function Module
open scoped Manifold ContDiff

namespace ComplexGeometry

universe u

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Y : Type u) [TopologicalSpace Y] [ChartedSpace E Y]

/-- A compact complex surface with a primary Kodaira cover, which is
itself not primary. The cover and base use the same model vector space. -/
def IsSecondaryKodairaSurface : Prop :=
  IsCompactComplexSurface E Y ∧ ¬IsPrimaryKodairaSurface E Y ∧
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : ChartedSpace E X),
      IsPrimaryKodairaSurface E X ∧
      ∃ p : X → Y, IsLocalDiffeomorph 𝓘(ℂ, E) 𝓘(ℂ, E) ∞ p ∧ Surjective p

variable {E Y}

theorem IsPrimaryKodairaSurface.fundamentalGroup (h : IsPrimaryKodairaSurface E Y) (y : Y) :
    Group.IsSolvable (FundamentalGroup Y y) ∧ Group.IsVirtuallyNilpotent (FundamentalGroup Y y) ∧
      ¬Group.IsVirtuallyCyclic (FundamentalGroup Y y) := by
  have := h.1.hausdorff
  exact h.2.2.fundamentalGroup y

theorem IsSecondaryKodairaSurface.fundamentalGroup (h : IsSecondaryKodairaSurface E Y) (y : Y) :
    Group.IsVirtuallyNilpotent (FundamentalGroup Y y) ∧
      ¬Group.IsVirtuallyCyclic (FundamentalGroup Y y) := by
  obtain ⟨hY, _, X, _, _, hX, p, hp, hs⟩ := h
  have := hY.connected
  have := hY.hausdorff
  have := hX.1.hausdorff
  have := hX.1.compact
  have := hX.1.connected
  have := ChartedSpace.locallyPathConnectedSpace E X
  have : PathConnectedSpace X := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨x, hx⟩ := hs y
  obtain ⟨d, hd, hloc⟩ := exists_finite_local_sheets hp
  have h' : HasLocalSheets E p d := hloc
  have hc := isCoveringMap_of_constant_card hp.isLocalHomeomorph hd h'.card_fiber
  let i := FundamentalGroup.mapOfEq ⟨p, hc.continuous⟩ hx
  have hi : i.range.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, index_fundamentalGroup_map hc hx, h'.card_fiber]
    exact hd.ne'
  obtain ⟨_, hn, hnc⟩ := hX.fundamentalGroup x
  exact ⟨virtuallyNilpotent_of_finiteIndex i hi hn, fun _ ↦ hnc
    (Group.IsVirtuallyCyclic.of_injective i (injective_fundamentalGroup_map hc hx))⟩

theorem IsSecondaryKodairaSurface.not_covering_hopf (h : IsSecondaryKodairaSurface E Y)
    {D Z : Type*} [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    [Nontrivial D] [TopologicalSpace Z] [ChartedSpace D Z] [CompactSpace Z] [T2Space Z]
    (hz : HasPuncturedCover D Z) (hd : 2 ≤ finrank ℂ D) (p : Y → Z) : ¬IsCoveringMap p := by
  intro hp
  have := h.1.connected
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  have := hz.isVirtuallyCyclic hd (p y)
  exact (h.fundamentalGroup y).2
    (Group.IsVirtuallyCyclic.of_injective _ (injective_fundamentalGroup_map hp (rfl : p y = p y)))

end ComplexGeometry
