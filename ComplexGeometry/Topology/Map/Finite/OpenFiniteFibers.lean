module

import ComplexGeometry.Topology.Map.LocalHomeomorphism.FiniteFibers
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Covering.Basic

/-!
# Open maps with a constant finite number of points in each fiber
-/

public section

open Set Topology Function
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {π : X → Y} {d : ℕ} (hc : Continuous π) (ho : IsOpenMap π)

include hc ho in
theorem isLocalHomeomorph_of_open_of_constant_card
    (hf : ∀ y, Finite {x : X // π x = y})
    (hcard : ∀ y, Nat.card {x : X // π x = y} = d) : IsLocalHomeomorph π := by
  classical
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro x
  let I := {a : X // π a = π x}
  let : Finite I := hf (π x)
  obtain ⟨V, hv, hd⟩ := (show (π ⁻¹' {π x}).Finite from hf (π x)).t2_separation
  let W := ⋂ i : I, π '' V i.val
  have hw : IsOpen W := isOpen_iInter_of_finite (fun i ↦ ho _ (hv i.val).2)
  have hx : π x ∈ W := mem_iInter.mpr fun i ↦ ⟨_, (hv i.val).1, i.property⟩
  let U := V x ∩ π ⁻¹' W
  have hu : IsOpen U := (hv x).2.inter (hw.preimage hc)
  refine ⟨U, hu.mem_nhds ⟨(hv x).1, hx⟩, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp continuous_subtypeVal) (injOn_iff_injective.mp ?_) (ho.domRestrict hu)⟩
  intro a ha b hb he
  have hsel (i : I) : ∃ z ∈ V i.val, π z = π a := mem_iInter.mp ha.2 i
  choose g hg hπ using hsel
  let j : I → {z : X // π z = π a} := fun i ↦ ⟨g i, hπ i⟩
  have hj : Injective j := by
    intro i k h
    by_contra hik
    have hgEq : g i = g k := congrArg Subtype.val h
    exact (hd i.property k.property (fun heq ↦ hik (Subtype.ext heq))).le_bot
      ⟨hg i, hgEq ▸ hg k⟩
  have : Finite {z : X // π z = π a} := hf (π a)
  have hs : Surjective j := ((Nat.bijective_iff_injective_and_card j).2
    ⟨hj, (hcard _).trans (hcard _).symm⟩).2
  have huq (z : X) (hz : z ∈ U) (hz' : π z = π a) : z = g ⟨x, rfl⟩ := by
    obtain ⟨i, hi⟩ := hs ⟨z, hz'⟩
    have heq : g i = z := congrArg Subtype.val hi
    have hi' : i.val = x := of_not_not fun hn ↦ (hd i.property rfl hn).le_bot
      ⟨hg i, heq ▸ hz.1⟩
    exact heq.symm.trans (congrArg g (Subtype.ext hi'))
  exact (huq a ha rfl).trans (huq b hb he.symm).symm

include hc ho in
theorem isCoveringMap_of_open_of_constant_card (hd : 0 < d)
    (hcard : ∀ y, Nat.card {x : X // π x = y} = d) : IsCoveringMap π :=
  isCoveringMap_of_constant_card (isLocalHomeomorph_of_open_of_constant_card hc ho
    (fun y ↦ (Nat.card_pos_iff.mp ((hcard y).symm ▸ hd)).2) hcard) hd hcard

include hc ho in
/-- An open subfamily accounting for a constant finite number of points
in each fiber is also closed. No finiteness condition is needed outside it. -/
theorem isClopen_of_open_of_constant_card {U : Set X} (hu : IsOpen U)
    (hf : ∀ y, Finite {x : U // π x = y})
    (hcard : ∀ y, Nat.card {x : U // π x = y} = d) : IsClopen U := by
  obtain he | ⟨x, hx⟩ := U.eq_empty_or_nonempty
  · exact he ▸ isClopen_empty
  have hd : 0 < d := by
    rw [← hcard (π x)]
    exact Nat.card_pos_iff.mpr ⟨⟨⟨⟨x, hx⟩, rfl⟩⟩, hf _⟩
  have hp := isProperMap_of_constant_card
    (isLocalHomeomorph_of_open_of_constant_card (hc.comp continuous_subtypeVal)
      (ho.domRestrict hu) hf hcard) hd hcard
  have hi := isProperMap_of_comp_of_t2 (continuous_subtypeVal (p := fun x ↦ x ∈ U)) hc hp
  exact ⟨by simpa using hi.isClosedMap.isClosed_range, hu⟩

end ComplexGeometry
