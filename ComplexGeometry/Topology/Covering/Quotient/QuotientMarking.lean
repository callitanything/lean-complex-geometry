module

public import ComplexGeometry.Topology.Covering.Deck.CoverEquivalence
public import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
public import ComplexGeometry.Topology.Covering.Deck.DeckAction
public import Mathlib.Topology.Covering.Quotient

/-!
# Identifying the two groups of a conjugacy of quotient coverings
-/

@[expose] public noncomputable section

open Function

namespace ComplexGeometry

variable {U V X Y G H : Type*} [TopologicalSpace U] [TopologicalSpace V]
  [TopologicalSpace X] [TopologicalSpace Y] [Group G] [Group H]
  [MulAction G U] [MulAction H V] {p : U → X} {q : V → Y}

def quotientDeckEquiv [ConnectedSpace U] (hp : IsQuotientCoveringMap p G) : G ≃* deck p := by
  let := hp.toContinuousConstSMul
  exact MulEquiv.ofBijective (toDeck (fun g _ ↦ hp.map_smul g))
    (bijective_toDeck hp.isCoveringMap _ (existsUnique_smul_of_quotient hp))

theorem quotientDeckEquiv_smul [ConnectedSpace U] (hp : IsQuotientCoveringMap p G)
    (g : G) (x : U) : quotientDeckEquiv hp g • x = g • x := rfl

theorem exists_action_equiv_of_conjugacy [ConnectedSpace U] [ConnectedSpace V]
    (hp : IsQuotientCoveringMap p G) (hq : IsQuotientCoveringMap q H)
    (e : X ≃ₜ Y) (f : U ≃ₜ V) (he : q ∘ f = e ∘ p) :
    ∃ i : G ≃* H, ∀ g : G, ∀ x : U, f (g • x) = i g • f x := by
  obtain ⟨i,hi⟩ := exists_deck_equivalence_of_conjugacy e f he
  let a := quotientDeckEquiv hp
  let b := quotientDeckEquiv hq
  refine ⟨(a.trans i).trans b.symm, fun g x ↦ ?_⟩
  change f (a g • x) = b (b.symm (i (a g))) • f x
  rw [b.apply_symm_apply,hi]

end ComplexGeometry
