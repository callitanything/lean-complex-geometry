module

import ComplexGeometry.Topology.Map.LocalHomeomorphism.CompactInjectivity
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Extending a section of a local homeomorphism across a compact set
-/

public section

open Filter Function Set
open scoped Topology
open TopologicalSpace

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
  {p : X → Y} (hp : IsLocalHomeomorph p)

include hp

theorem exists_section_near_compact {S : Set Y} (hS : IsCompact S)
    (v : S → X) (hv : Continuous v) (he : ∀ x, p (v x) = x.val) :
    ∃ (U : Opens Y) (h : S ⊆ U) (w : U → X), Continuous w ∧
      (∀ y, p (w y) = y.val) ∧ ∀ x : S, w ⟨x.val, h x.property⟩ = v x := by
  classical
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have hk : IsCompact (Set.range v) := isCompact_range hv
  have hi : InjOn p (Set.range v) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    have hab' : a = b := Subtype.ext (by simpa only [he] using hab)
    rw [hab']
  obtain ⟨V, hVo, hKV, hVi⟩ := injOn_open_of_compact_localHomeomorph hp hk hi
  let U : Opens Y := ⟨p '' V, hp.isOpenMap V hVo⟩
  have hSU : S ⊆ U := by
    intro y hy
    refine ⟨v ⟨y, hy⟩, hKV ⟨⟨y, hy⟩, rfl⟩, ?_⟩
    exact he ⟨y, hy⟩
  let q : V → U := fun x ↦ ⟨p x, ⟨x, x.property, rfl⟩⟩
  have hq : Bijective q := by
    constructor
    · intro a b hab
      apply Subtype.ext
      exact hVi a.property b.property (congrArg Subtype.val hab)
    · rintro ⟨y, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  have hqc : Continuous q := (hp.continuous.comp continuous_subtypeVal).subtype_mk _
  have hqo : IsOpenMap q := (hp.isOpenMap.comp hVo.isOpenMap_subtypeVal).codRestrict _
  let e : V ≃ₜ U := (Equiv.ofBijective q hq).toHomeomorphOfContinuousOpen hqc hqo
  refine ⟨U, hSU, fun y ↦ (e.symm y).val, continuous_subtypeVal.comp e.symm.continuous, ?_, ?_⟩
  · intro y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  · intro x
    change (e.symm ⟨x.val, hSU x.property⟩).val =
      (⟨v x, hKV ⟨x, rfl⟩⟩ : V).val
    apply congrArg Subtype.val
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    exact (he x).symm

end ComplexGeometry
