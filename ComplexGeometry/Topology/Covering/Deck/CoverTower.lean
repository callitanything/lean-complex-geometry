module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting

/-!
# Towers of coverings with simply connected total space

The covering property of a composite is obtained from its lifts. The
comparison with the deck group uses inversion to remove the opposite group
in the monodromy convention.
-/

public section

open Function Set Topology

namespace ComplexGeometry

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : X → Y} {q : Y → Z}

/-- Local injectivity and fiber transitivity suffice for the quotient
covering condition on a connected Hausdorff total space. -/
theorem isQuotientCoveringMap_of_deck_transitive [T2Space X] [PreconnectedSpace X]
    (hp : IsLocalHomeomorph p) (hs : Surjective p)
    (ht : ∀ x y, p x = p y → ∃ g : deck p, g • x = y) :
    IsQuotientCoveringMap p (deck p) where
  toIsQuotientMap := hp.isOpenMap.isQuotientMap hp.continuous hs
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit {x y} := by
    rw [MulAction.mem_orbit_iff]
    exact ⟨fun h ↦ ht y x h.symm, by rintro ⟨g, rfl⟩; exact deck.proj_smul g y⟩
  disjoint x := by
    obtain ⟨U, hU, hx, hinj⟩ := hp.isLocallyInjective x
    refine ⟨U, hU.mem_nhds hx, ?_⟩
    rintro g ⟨_, ⟨y, hy, rfl⟩, hgy⟩
    have he : g • y = y := hinj hgy hy (deck.proj_smul g y)
    have hg := (T2Space.isSeparatedMap p).eq_of_comp_eq hp.isLocallyInjective
      (continuous_const_smul g) continuous_id (deck.comp_eq g) y he
    exact Subtype.ext (Homeomorph.ext (congrFun hg))

variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

private theorem exists_lift_in_tower (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (x y : X) (h : q (p x) = q (p y)) :
    ∃ f : X → X, Continuous f ∧ f x = y ∧ (q ∘ p) ∘ f = q ∘ p := by
  obtain ⟨u, ⟨hu, he⟩, _⟩ := hq.existsUnique_continuousMap_lifts
    ⟨q ∘ p, hq.continuous.comp hp.continuous⟩ x (p y) h.symm
  obtain ⟨f, ⟨hf, hf'⟩, _⟩ := hp.existsUnique_continuousMap_lifts u x y hu.symm
  refine ⟨f, f.continuous, hf, ?_⟩
  rw [comp_assoc, hf']
  exact he

/-- The top space of the tower is a universal covering of the base. -/
theorem isQuotientCoveringMap_comp_deck [T2Space X] (hp : IsCoveringMap p)
    (hq : IsCoveringMap q) (hs : Surjective p) (ht : Surjective q) :
    IsQuotientCoveringMap (q ∘ p) (deck (q ∘ p)) := by
  have hc := hq.isLocalHomeomorph.comp hp.isLocalHomeomorph
  apply isQuotientCoveringMap_of_deck_transitive hc (ht.comp hs)
  intro x y h
  obtain ⟨f, hf, hxy, he⟩ := exists_lift_in_tower hp hq x y h
  obtain ⟨g, hg, hyx, hd⟩ := exists_lift_in_tower hp hq y x h.symm
  have hi : LeftInverse g f := by
    have hh : g ∘ f = id := (T2Space.isSeparatedMap _).eq_of_comp_eq hc.isLocallyInjective
      (hg.comp hf) continuous_id (by rw [← comp_assoc, hd, he, comp_id]) x
      (by rw [comp_apply, hxy, hyx, id_eq])
    exact congrFun hh
  have hj : RightInverse g f := by
    have hh : f ∘ g = id := (T2Space.isSeparatedMap _).eq_of_comp_eq hc.isLocallyInjective
      (hf.comp hg) continuous_id (by rw [← comp_assoc, he, hd, comp_id]) y
      (by rw [comp_apply, hyx, hxy, id_eq])
    exact congrFun hh
  let a : X ≃ₜ X := ⟨⟨f, g, hi, hj⟩, hf, hg⟩
  exact ⟨⟨a, he⟩, hxy⟩

omit [LocallyPathConnectedSpace X] in
theorem nonempty_fundamentalGroup_equiv_of_quotient {G : Type*} [Group G] [MulAction G X]
    (hp : IsQuotientCoveringMap p G) (y : Y) : Nonempty (FundamentalGroup Y y ≃* G) := by
  obtain ⟨x, hx⟩ := hp.surjective y
  exact ⟨(hp.fundamentalGroupEquiv ⟨x, hx⟩).trans (MulEquiv.inv' G).symm⟩

end ComplexGeometry
