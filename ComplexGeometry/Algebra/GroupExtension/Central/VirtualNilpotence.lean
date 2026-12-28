module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.VirtuallyCyclic

/-!
# Finite-index central extensions
-/

public section

open Function

namespace ComplexGeometry

variable {G H A C : Type*} [Group G] [Group H] [CommGroup A] [Group C]

theorem nilpotent_ker_of_commute (i : H →* G) (p : G →* A) (χ : G →* C)
    (he : p.ker = i.range) (hc : ∀ g : G, χ g = 1 → ∀ h : H, Commute g (i h)) :
    Group.IsNilpotent χ.ker := by
  have hcentral : _root_.commutator χ.ker ≤ Subgroup.center χ.ker := by
    intro k hk
    have hpk : p k.val = 1 :=
      Group.Abelianization.commutator_le_ker (p.comp χ.ker.subtype) hk
    have hm : k.val ∈ i.range := by
      rw [← he]
      exact hpk
    obtain ⟨h, hh⟩ := hm
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply Subtype.ext
    change t.val * k.val = k.val * t.val
    rw [← hh]
    exact (hc t.val t.property h).eq
  apply Subgroup.nilpotent_iff_lowerCentralSeries.mpr
  refine ⟨2, ?_⟩
  apply Subgroup.lowerCentralSeries_succ_eq_bot
  simpa only [Subgroup.top_lowerCentralSeries_one] using hcentral

theorem virtuallyNilpotent_of_finiteIndex (i : H →* G)
    (hi : i.range.FiniteIndex) (hh : Group.IsVirtuallyNilpotent H) :
    Group.IsVirtuallyNilpotent G := by
  obtain ⟨N, hN, hNfinite⟩ := hh
  let : Group.IsNilpotent N := hN
  let : N.FiniteIndex := hNfinite
  let K : Subgroup i.range := N.map i.rangeRestrict
  have hK : Group.IsNilpotent K :=
    Group.nilpotent_of_surjective (i.rangeRestrict.subgroupMap N)
      (i.rangeRestrict.subgroupMap_surjective N)
  let : K.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective N i.rangeRestrict_surjective
  let : Group.IsNilpotent K := hK
  let : i.range.FiniteIndex := hi
  refine ⟨K.map i.range.subtype, ?_, ?_⟩
  · exact Group.nilpotent_of_surjective (i.range.subtype.subgroupMap K)
      (i.range.subtype.subgroupMap_surjective K)
  · refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact Nat.mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := K))
      (Subgroup.FiniteIndex.index_ne_zero (H := i.range))

end ComplexGeometry
