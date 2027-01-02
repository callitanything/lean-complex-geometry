module

import ComplexGeometry.Topology.Covering.Deck.DeckAction
public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# The deck sequence in a tower of regular coverings

The total space of the tower is connected. When the composite is regular,
its deck transformations map onto the lower group with kernel the upper group.
-/

public section

open Function

namespace ComplexGeometry

variable {X Y Z H G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Group H] [Group G] [MulAction H X] [MulAction G Y] {p : X → Y} {q : Y → Z}

theorem existsUnique_smul_of_quotient (hp : IsQuotientCoveringMap p H) (x y : X) (h : p x = p y) :
    ∃! g : H, g • x = y := by
  obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp h.symm)
  exact ⟨g, hg, fun a ha ↦ hp.isCancelSMul.right_cancel' a g x (ha.trans hg.symm)⟩

variable [ConnectedSpace X]

theorem exists_deck_projection (hp : Continuous p) (hq : IsQuotientCoveringMap q G) :
    ∃ φ : deck (q ∘ p) →* G, ∀ g x, φ g • p x = p (g • x) := by
  have := hq.toContinuousConstSMul
  have h (g : deck (q ∘ p)) : ∃ a : G, ∀ x, a • p x = p (g • x) :=
    (existsUnique_smul_lift hq.isCoveringMap (fun a _ ↦ hq.map_smul a)
      (existsUnique_smul_of_quotient hq) hp (hp.comp (continuous_const_smul g))
      (funext fun x ↦ (deck.proj_smul g x).symm)).exists
  choose φ hφ using h
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let f : deck (q ∘ p) →* G := {
    toFun := φ
    map_one' := hq.isCancelSMul.right_cancel' _ _ (p x) (by rw [hφ, one_smul, one_smul])
    map_mul' := fun a b ↦ hq.isCancelSMul.right_cancel' _ _ (p x)
      (by rw [hφ, mul_smul, mul_smul, hφ, hφ])
  }
  exact ⟨f, hφ⟩

/-- The two homomorphisms are specified by their action on points. -/
theorem exists_exact_deck_tower (hp : IsQuotientCoveringMap p H) (hq : IsQuotientCoveringMap q G)
    (hc : IsQuotientCoveringMap (q ∘ p) (deck (q ∘ p))) :
    ∃ (i : H →* deck (q ∘ p)) (φ : deck (q ∘ p) →* G),
      Injective i ∧ Surjective φ ∧ φ.ker = i.range ∧
      (∀ h (x : X), i h • x = h • x) ∧ ∀ g x, φ g • p x = p (g • x) := by
  have := hp.toContinuousConstSMul
  obtain ⟨φ, hφ⟩ := exists_deck_projection hp.continuous hq
  let i : H →* deck (q ∘ p) := toDeck (fun h x ↦ congrArg q (hp.map_smul h (e := x)))
  have hi (h : H) (x : X) : i h • x = h • x := rfl
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine ⟨i, φ, ?_, ?_, ?_, hi, hφ⟩
  · intro a b hab
    exact hp.isCancelSMul.right_cancel' a b x (congrArg (fun d : deck (q ∘ p) ↦ d • x) hab)
  · intro a
    obtain ⟨y, hy⟩ := hp.surjective (a • p x)
    have he : (q ∘ p) x = (q ∘ p) y := by simp only [comp_apply, hy, hq.map_smul]
    obtain ⟨g, hg, _⟩ := existsUnique_smul_of_quotient hc x y he
    refine ⟨g, hq.isCancelSMul.right_cancel' _ _ (p x) ?_⟩
    rw [hφ, hg, hy]
  · ext g
    constructor
    · intro hg
      have he : p ∘ id = p ∘ (fun z ↦ g • z) := by
        funext z
        rw [comp_apply, id_eq, comp_apply, ← hφ, MonoidHom.mem_ker.mp hg, one_smul]
      obtain ⟨h, hh, _⟩ := existsUnique_smul_lift hp.isCoveringMap
        (fun a _ ↦ hp.map_smul a) (existsUnique_smul_of_quotient hp)
        continuous_id (continuous_const_smul g) he
      exact ⟨h, Subtype.ext (Homeomorph.ext hh)⟩
    · rintro ⟨h, rfl⟩
      apply hq.isCancelSMul.right_cancel' _ _ (p x)
      rw [hφ, hi, hp.map_smul, one_smul]

end ComplexGeometry
