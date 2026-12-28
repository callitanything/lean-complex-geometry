module

public import Mathlib.Topology.Covering.Quotient

/-!
# Restricting a quotient covering to a subspace
-/

@[expose] public section

open Function Set Filter

namespace ComplexGeometry

variable {T X G : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [Group G] [MulAction G T] {p : T → X}

@[implicit_reducible]
def restrictCoverAction (hp : IsQuotientCoveringMap p G) (S : Set X) : MulAction G (p ⁻¹' S) where
  smul a x := ⟨a • x.val,show p (a • x.val) ∈ S by rw [hp.map_smul]; exact x.property⟩
  one_smul _ := Subtype.ext (one_smul _ _)
  mul_smul g h _ := Subtype.ext (mul_smul g h _)

theorem isQuotientCoveringMap_restrict (hp : IsQuotientCoveringMap p G) (S : Set X) :
    let := restrictCoverAction hp S
    IsQuotientCoveringMap (S.restrictPreimage p) G := by
  let := restrictCoverAction hp S
  have hq := hp.isCoveringMap.restrictPreimage S
  have hs : Surjective (S.restrictPreimage p) := by
    intro y
    obtain ⟨z,hz⟩ := hp.surjective y.val
    exact ⟨⟨z,show p z ∈ S from hz.symm ▸ y.property⟩,Subtype.ext hz⟩
  refine { toIsQuotientMap := hq.isOpenMap.isQuotientMap hq.continuous hs
           continuous_const_smul := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro g
    exact ((hp.continuous_const_smul g).comp continuous_subtypeVal).subtype_mk _
  · intro z w
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro h
      have he : p z.val = p w.val := congrArg Subtype.val h
      obtain ⟨g,hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp he)
      exact ⟨g,Subtype.ext hg⟩
    · rintro ⟨g,rfl⟩
      exact Subtype.ext (hp.map_smul g)
  · intro z
    obtain ⟨U,hu,hd⟩ := hp.disjoint z.val
    refine ⟨Subtype.val ⁻¹' U,continuous_subtypeVal.continuousAt.preimage_mem_nhds hu,?_⟩
    rintro g ⟨_,⟨w,hw,rfl⟩,hw'⟩
    exact hd g ⟨_,⟨w.val,hw,rfl⟩,hw'⟩

end ComplexGeometry
