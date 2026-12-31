module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local homeomorphisms with a constant finite number of sheets

Disjoint neighborhoods of the lifts of a point account for all lifts
over a common neighborhood when every fiber has the same finite cardinality.
This supplies properness before compactness of the total space is known.
-/

public section

open Set Function
open scoped Topology

namespace ComplexGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
  {π : X → Y} {d : ℕ} (hπ : IsLocalHomeomorph π) (hd : 0 < d)
  (hcard : ∀ y, Nat.card {x : X // π x = y} = d)

include hπ hd hcard in
theorem isProperMap_of_constant_card : IsProperMap π := by
  classical
  have hfinite (y : Y) : Finite {x : X // π x = y} :=
    (Nat.card_pos_iff.mp (by rw [hcard y]; exact hd)).2
  have hclosed : IsClosedMap π := by
    intro Z hZ
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro y hy
    let I := {x : X // π x = y}
    let : Finite I := hfinite y
    have hfin : (π ⁻¹' {y}).Finite := hfinite y
    obtain ⟨V, hV, hdisj⟩ := hfin.t2_separation
    let U : I → Set X := fun i ↦ V i.val ∩ Zᶜ
    have hU (i : I) : IsOpen (U i) := (hV i.val).2.inter hZ.isOpen_compl
    have hiU (i : I) : i.val ∈ U i := by
      refine ⟨(hV i.val).1, ?_⟩
      intro hiZ
      exact hy ⟨i.val, hiZ, i.property⟩
    let W : Set Y := ⋂ i : I, π '' U i
    have hW : IsOpen W := isOpen_iInter_of_finite (fun i ↦ hπ.isOpenMap _ (hU i))
    have hyW : y ∈ W := by
      apply mem_iInter.mpr
      intro i
      exact ⟨i.val, hiU i, i.property⟩
    apply Filter.mem_of_superset (hW.mem_nhds hyW)
    intro y' hy' hz
    obtain ⟨z, hzZ, hzy⟩ := hz
    have hsel (i : I) : ∃ x ∈ U i, π x = y' := mem_iInter.mp hy' i
    choose g hgU hgπ using hsel
    let j : I → {x : X // π x = y'} := fun i ↦ ⟨g i, hgπ i⟩
    have hj : Injective j := by
      intro i k he
      by_contra hik
      have hik' : i.val ≠ k.val := fun heq ↦ hik (Subtype.ext heq)
      have dis := hdisj i.property k.property hik'
      have hgEq : g i = g k := congrArg Subtype.val he
      exact dis.le_bot ⟨(hgU i).1, hgEq ▸ (hgU k).1⟩
    have : Finite {x : X // π x = y'} := hfinite y'
    have hsurj : Surjective j := (Nat.bijective_iff_injective_and_card j).2
      ⟨hj, (hcard y).trans (hcard y').symm⟩ |>.2
    obtain ⟨i, hi⟩ := hsurj ⟨z, hzy⟩
    have he : g i = z := congrArg Subtype.val hi
    exact (hgU i).2 (he ▸ hzZ)
  exact isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hπ.continuous, hclosed, fun y ↦ (show (π ⁻¹' {y}).Finite from hfinite y).isCompact⟩

include hπ hd hcard in
theorem isCoveringMap_of_constant_card : IsCoveringMap π := by
  apply isCoveringMap_iff_isCoveringMapOn_univ.mpr
  exact (isProperMap_of_constant_card hπ hd hcard).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
    (by
      intro y _
      have hf : Finite {x : X // π x = y} := (Nat.card_pos_iff.mp (by rw [hcard y]; exact hd)).2
      exact hf)
    hπ.isLocalHomeomorphOn

include hπ hd hcard in
theorem compactSpace_of_constant_card [CompactSpace Y] : CompactSpace X := by
  apply isCompact_univ_iff.mp
  simpa using (isProperMap_of_constant_card hπ hd hcard).isCompact_preimage
    (isCompact_univ : IsCompact (Set.univ : Set Y))

end ComplexGeometry
