module

import ComplexGeometry.Topology.Covering.Deck.DeckInclusion
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Covering.Deck
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Transport of a covering by a homeomorphism of its base
-/

public section

open Function

namespace ComplexGeometry

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem transport_cover {p : X → Y} (hp : IsCoveringMap p) {n : ℕ}
    (hf : ∀ y, Nat.card {x // p x = y} = n)
    {G : Type*} [Group G] (hg : Nonempty (G ≃* deck p)) (e : Y ≃ₜ Z) :
    IsCoveringMap (e ∘ p) ∧ (∀ z, Nat.card {x // (e ∘ p) x = z} = n) ∧
      Nonempty (G ≃* deck (e ∘ p)) := by
  obtain ⟨g⟩ := hg
  refine ⟨hp.homeomorph_comp e, ?_, ?_⟩
  · intro z
    obtain ⟨y, rfl⟩ := e.surjective z
    refine Eq.trans (Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)) (hf y)
    intro x
    exact e.injective.eq_iff
  · have hs : Surjective (deckPostcomp p e) := by
      intro a
      exact ⟨⟨a.val, funext fun x ↦ e.injective (deck.proj_smul a x)⟩, rfl⟩
    exact ⟨g.trans (MulEquiv.ofBijective _ ⟨deckPostcomp_injective p e, hs⟩)⟩

end ComplexGeometry
