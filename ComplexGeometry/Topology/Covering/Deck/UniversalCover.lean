module

import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
import ComplexGeometry.Topology.Map.LocalHomeomorphism.LocalCovering
public import Mathlib.Topology.Covering.Quotient
import ANNS.ChapterI.MonoUniversal
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Deck

/-!
# Existence of a universal covering

Use the path atlas of ANNS and the full group of deck transformations.
The latter uses the multiplication convention of Mathlib.
-/

public section

open Function Set

namespace ComplexGeometry

universe u

variable {X : Type u} [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A connected covering with simply connected total space, in the same universe. -/
theorem exists_universalCover
    (h : ∀ x : X, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsSimplyConnected U) :
    ∃ (T : Type u) (_ : TopologicalSpace T) (_ : SimplyConnectedSpace T)
      (_ : LocallyPathConnectedSpace T) (p : T → X), IsQuotientCoveringMap p (deck p) := by
  obtain ⟨o⟩ := (inferInstance : Nonempty X)
  have hh : ANNS.CousinData.Flat.SimpleNeighborhoods X := by
    intro x
    obtain ⟨U,hx,ho,hs⟩ := h x
    exact ⟨U,ho,hx,hs⟩
  let D := ANNS.CousinData.Flat.localPaths o hh
  let := D.universal
  let := locallyPathConnectedSpace_of_localHomeomorph D.covering.isLocalHomeomorph
  refine ⟨D.Cover,inferInstance,inferInstance,inferInstance,D.project,
    isQuotientCoveringMap_deck D.covering ?_⟩
  intro x
  let z := D.covering.monodromy (.mk (PathConnectedSpace.somePath o x)) D.origin
  exact ⟨z.val,z.property⟩

end ComplexGeometry
