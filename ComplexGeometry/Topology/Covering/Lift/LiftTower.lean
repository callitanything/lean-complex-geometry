module

import ComplexGeometry.Topology.Covering.Deck.LiftedDeck
import ComplexGeometry.Topology.Covering.Deck.UniversalDeck
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
import ComplexGeometry.Topology.Covering.Deck.CoverTower

/-!
# Lifting a universal covering through a connected cover

The lift reaches all points of the intermediate space by path lifting.
The deck group of the composite identifies points in a fiber of the
lift by the uniqueness of lifts through the intermediate cover.
-/

public section

open Function

namespace ComplexGeometry

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : X → Z} {π : Y → Z} {q : X → Y}

theorem surjective_lift_of_covering [Nonempty X] [PathConnectedSpace Y]
    (hp : IsCoveringMap (π ∘ q)) (hπ : IsCoveringMap π) (hq : Continuous q) : Surjective q := by
  intro y
  obtain ⟨x⟩ : Nonempty X := inferInstance
  let γ := PathConnectedSpace.somePath (q x) y
  obtain ⟨Γ, he, h₀⟩ := hp.exists_path_lifts
    ⟨π ∘ γ, hπ.continuous.comp γ.continuous⟩ x (congrArg π γ.source)
  have hl : q ∘ Γ = γ := hπ.eq_of_comp_eq (hq.comp Γ.continuous) γ.continuous he 0
    (by rw [comp_apply, h₀, γ.source])
  exact ⟨Γ 1, (congrFun hl 1).trans γ.target⟩

theorem quotient_lift_of_covering [T2Space X] [ConnectedSpace X] [PathConnectedSpace Y]
    (hp : IsQuotientCoveringMap (π ∘ q) (deck (π ∘ q))) (hπ : IsCoveringMap π)
    (hq : Continuous q) : IsQuotientCoveringMap q (deck q) := by
  apply isQuotientCoveringMap_of_deck_transitive
    (hp.isCoveringMap.isLocalHomeomorph.of_comp hπ.isLocalHomeomorph hq)
    (surjective_lift_of_covering hp.isCoveringMap hπ hq)
  intro x y he
  obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hp x y (congrArg π he)
  have hk : q ∘ (g : X ≃ₜ X) = q :=
    hπ.eq_of_comp_eq (hq.comp g.val.continuous) hq g.property x
      ((congrArg q hg).trans he.symm)
  exact ⟨⟨g.val, hk⟩, hg⟩

theorem exists_quotient_lift_of_covering [T2Space X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace Y]
    (hp : IsCoveringMap p) (hs : Surjective p) (hπ : IsCoveringMap π) :
    ∃ q : X → Y, IsQuotientCoveringMap q (deck q) ∧ π ∘ q = p := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  obtain ⟨x, hx⟩ := hs (π y)
  obtain ⟨u, ⟨_, he⟩, _⟩ := hπ.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ x y hx.symm
  refine ⟨u, quotient_lift_of_covering ?_ hπ u.continuous, he⟩
  change π ∘ u = p at he
  rw [he]
  exact isQuotientCoveringMap_deck hp hs

end ComplexGeometry
