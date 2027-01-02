module

import ComplexGeometry.Topology.Covering.Components.CoveringComponent
public import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Identifying a connected component inside an embedded subspace

The ambient component is fixed first. A point in the embedded subspace
need only lie in it. When the intersection is preconnected, it is exactly
the corresponding component of the subspace.
-/

@[expose] public noncomputable section

open Function Set Topology MulAction
open scoped Pointwise

namespace ComplexGeometry

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {j : X → Y} {a : X} {b : Y} {S : Set Y}
  (hj : IsEmbedding j) (hr : Set.range j = S) (ha : j a ∈ connectedComponent b)
  (hc : IsPreconnected ((Subtype.val : connectedComponent b → Y) ⁻¹' S))

include hj hr ha hc

theorem preimage_connectedComponent_of_embedding :
    j ⁻¹' connectedComponent b = connectedComponent a := by
  let T := j ⁻¹' connectedComponent b
  have hC : IsPreconnected ((Subtype.val : connectedComponent b → Y) ''
      ((Subtype.val : connectedComponent b → Y) ⁻¹' S)) := hc.image _ continuous_subtypeVal.continuousOn
  have himage : j '' T = (Subtype.val : connectedComponent b → Y) ''
      ((Subtype.val : connectedComponent b → Y) ⁻¹' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨j x, hx⟩, hr ▸ ⟨x, rfl⟩, rfl⟩
    · rintro ⟨⟨y, hy⟩, hyS, rfl⟩
      have hyr : y ∈ Set.range j := hr.symm ▸ hyS
      obtain ⟨x, rfl⟩ := hyr
      exact ⟨x, hy, rfl⟩
  have hT : IsPreconnected T := hj.isInducing.isPreconnected_image.mp (himage.symm ▸ hC)
  apply Set.Subset.antisymm
  · exact hT.subset_connectedComponent ha
  · have heq : connectedComponent (j a) = connectedComponent b := (connectedComponent_eq ha).symm
    intro x hx
    have h := hj.continuous.mapsTo_connectedComponent a hx
    rw [heq] at h
    exact h

theorem stabilizer_component_of_embedding
    [Group G] [MulAction G X] [ContinuousConstSMul G X] [MulAction G Y] [ContinuousConstSMul G Y]
    (he : ∀ (g : G) x, j (g • x) = g • j x) :
    stabilizer G (connectedComponent a) = stabilizer G (connectedComponent b) := by
  apply Subgroup.ext
  intro g
  rw [mem_componentStabilizer_iff ⟨a, mem_connectedComponent⟩,
    mem_componentStabilizer_iff ⟨j a, ha⟩]
  change g • a ∈ connectedComponent a ↔ g • j a ∈ connectedComponent b
  rw [← preimage_connectedComponent_of_embedding hj hr ha hc]
  change j (g • a) ∈ connectedComponent b ↔ g • j a ∈ connectedComponent b
  rw [he]

/-- The homeomorphism retains the actual inclusion on points. -/
def embeddedComponentHomeomorph
    (hj : IsEmbedding j) (hr : Set.range j = S) (ha : j a ∈ connectedComponent b)
    (hc : IsPreconnected ((Subtype.val : connectedComponent b → Y) ⁻¹' S)) :
    connectedComponent a ≃ₜ ↥((Subtype.val : connectedComponent b → Y) ⁻¹' S) :=
  (show IsEmbedding
    (fun x : connectedComponent a ↦ (⟨⟨j x, by
      change x.val ∈ j ⁻¹' connectedComponent b
      rw [preimage_connectedComponent_of_embedding hj hr ha hc]
      exact x.property
    ⟩, by
      change j x.val ∈ S
      rw [← hr]
      exact ⟨x.val, rfl⟩
    ⟩ : ↥((Subtype.val : connectedComponent b → Y) ⁻¹' S))) from by
      apply (IsEmbedding.of_comp_iff (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)).mp
      exact hj.comp IsEmbedding.subtypeVal
  ).toHomeomorphOfSurjective (by
    intro y
    have hy : y.val.val ∈ Set.range j := hr.symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    have hxc : x ∈ connectedComponent a := by
      apply (preimage_connectedComponent_of_embedding hj hr ha hc).subset
      change j x ∈ connectedComponent b
      rw [hx]
      exact y.val.property
    refine ⟨⟨x, hxc⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact hx
  )

@[simp]
theorem embeddedComponentHomeomorph_val (x : connectedComponent a) :
    (embeddedComponentHomeomorph hj hr ha hc x).val.val = j x.val := by
  rfl

end ComplexGeometry
