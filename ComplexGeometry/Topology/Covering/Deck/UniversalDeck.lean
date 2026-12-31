module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient

/-!
# Universal coverings and their deck groups
-/

public section

open Function

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] {p : X → Y}

/-- Two points of a fiber of a simply connected covering space are
related by a unique deck transformation. -/
theorem existsUnique_deck_smul (hp : IsCoveringMap p) (x y : X) (h : p x = p y) :
    ∃! g : deck p, g • x = y := by
  let P : C(X, Y) := ⟨p, hp.continuous⟩
  obtain ⟨F, hF, hFu⟩ := hp.existsUnique_continuousMap_lifts P x y h.symm
  obtain ⟨G, hG, hGu⟩ := hp.existsUnique_continuousMap_lifts P y x h
  have hGF : G ∘ F = id := by
    refine hp.eq_of_comp_eq (G.continuous.comp F.continuous) continuous_id ?_ x ?_
    · funext z
      exact (congrFun hG.2 (F z)).trans (congrFun hF.2 z)
    · simpa only [comp_apply, id_eq, hF.1] using hG.1
  have hFG : F ∘ G = id := by
    refine hp.eq_of_comp_eq (F.continuous.comp G.continuous) continuous_id ?_ y ?_
    · funext z
      exact (congrFun hF.2 (G z)).trans (congrFun hG.2 z)
    · simpa only [comp_apply, id_eq, hG.1] using hF.1
  let H : X ≃ₜ X :=
    { toFun := F
      invFun := G
      left_inv := fun z ↦ congrFun hGF z
      right_inv := fun z ↦ congrFun hFG z
      continuous_toFun := F.continuous
      continuous_invFun := G.continuous }
  have hH : H ∈ deck p := hF.2
  let g : deck p := ⟨H, hH⟩
  refine ⟨g, hF.1, ?_⟩
  intro g' hg'
  apply Subtype.ext
  apply Homeomorph.ext
  intro z
  have he : (g' : X ≃ₜ X) = H := by
    apply Homeomorph.ext
    intro w
    have hf' : (fun t ↦ (g' : X ≃ₜ X) t) = F := by
      refine hp.eq_of_comp_eq (g' : X ≃ₜ X).continuous F.continuous ?_ x ?_
      · exact g'.property.trans hF.2.symm
      · exact hg'.trans hF.1.symm
    exact congrFun hf' w
  exact congrFun (congrArg (fun u : X ≃ₜ X ↦ (u : X → X)) he) z

/-- The given projection is a quotient covering for the whole deck group. -/
theorem isQuotientCoveringMap_deck (hp : IsCoveringMap p) (hs : Surjective p) :
    IsQuotientCoveringMap p (deck p) := by
  let hfree : IsCancelSMul (deck p) X :=
    { left_cancel' := fun g x y h ↦ (g : X ≃ₜ X).injective h
      right_cancel' := by
        intro g g' x h
        exact (existsUnique_deck_smul hp x (g • x) (deck.proj_smul g x).symm).unique rfl h.symm }
  apply (isQuotientCoveringMap_iff_isCoveringMap_and p (deck p)).2
  refine ⟨hp, hs, inferInstance, hfree, ?_⟩
  intro x y
  constructor
  · intro h
    obtain ⟨g, hg, _⟩ := existsUnique_deck_smul hp y x h.symm
    exact ⟨g, hg⟩
  · rintro ⟨g, rfl⟩
    exact deck.proj_smul g y

end ComplexGeometry
