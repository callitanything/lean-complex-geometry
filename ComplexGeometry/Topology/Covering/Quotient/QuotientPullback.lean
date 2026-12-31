module

public import ComplexGeometry.Topology.Map.LocalHomeomorphism.CoverPullback
public import Mathlib.Topology.Covering.Quotient

/-!
# Base change of a covering by a free group action

No connectedness of the fiber product is required.
-/

@[expose] public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry

variable {T X Y G : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace Y] [Group G] [MulAction G T] {p : T → X}

/-- The action on the first coordinate of the fiber product. -/
@[implicit_reducible]
def pullbackCoverAction (hp : IsQuotientCoveringMap p G) (f : Y → X) :
    MulAction G {z : T × Y // p z.1 = f z.2} where
  smul g z := ⟨(g • z.val.1, z.val.2), (hp.map_smul g).trans z.property⟩
  one_smul _ := Subtype.ext (Prod.ext (one_smul _ _) rfl)
  mul_smul g h _ := Subtype.ext (Prod.ext (mul_smul g h _) rfl)

theorem isQuotientCoveringMap_pullback (hp : IsQuotientCoveringMap p G)
    {f : Y → X} (hf : Continuous f) :
    let := pullbackCoverAction hp f
    IsQuotientCoveringMap (fun z : {z : T × Y // p z.1 = f z.2} ↦ z.val.2) G := by
  let D := {z : T × Y // p z.1 = f z.2}
  let := pullbackCoverAction hp f
  let q : D → Y := fun z ↦ z.val.2
  have hq : IsCoveringMap q := isCoveringMap_pullback hp.isCoveringMap hf
  have hs : Surjective q := by
    intro y
    obtain ⟨t, ht⟩ := hp.surjective (f y)
    exact ⟨⟨(t, y), ht⟩, rfl⟩
  refine { toIsQuotientMap := hq.isOpenMap.isQuotientMap hq.continuous hs
           continuous_const_smul := ?_
           apply_eq_iff_mem_orbit := ?_
           disjoint := ?_ }
  · intro g
    exact (((hp.continuous_const_smul g).comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  · intro z w
    rw [MulAction.mem_orbit_iff]
    constructor
    · intro h
      have he : p z.val.1 = p w.val.1 := z.property.trans ((congrArg f h).trans w.property.symm)
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (hp.apply_eq_iff_mem_orbit.mp he)
      exact ⟨g, Subtype.ext (Prod.ext hg h.symm)⟩
    · rintro ⟨g, rfl⟩
      rfl
  · intro z
    obtain ⟨U, hu, hd⟩ := hp.disjoint z.val.1
    refine ⟨(fun w : D ↦ w.val.1) ⁻¹' U,
      (continuous_fst.comp continuous_subtypeVal).continuousAt.preimage_mem_nhds hu, ?_⟩
    rintro g ⟨_, ⟨w, hw, rfl⟩, hw'⟩
    exact hd g ⟨_, ⟨w.val.1, hw, rfl⟩, hw'⟩

end ComplexGeometry
