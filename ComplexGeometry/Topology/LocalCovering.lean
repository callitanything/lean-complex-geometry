module

public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Local path connectivity through a local homeomorphism
-/

public section

open Set Filter
open scoped Topology

namespace ComplexGeometry

variable {U T : Type*} [TopologicalSpace U] [TopologicalSpace T] {p : T → U}

theorem locallyPathConnectedSpace_of_localHomeomorph [LocallyPathConnectedSpace U]
    (hp : IsLocalHomeomorph p) : LocallyPathConnectedSpace T := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro t S hS ht
  have hh := (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mp hp) t (mem_univ t)
  obtain ⟨e, hte, he⟩ := hh
  let : LocallyPathConnectedSpace e.source := e.isOpenEmbedding_restrict.locallyPathConnectedSpace
  let t' : e.source := ⟨t, hte⟩
  let S' : Set e.source := Subtype.val ⁻¹' S
  have hS' : IsOpen S' := hS.preimage continuous_subtypeVal
  have ht' : t' ∈ S' := ht
  let C := pathComponentIn S' t'
  have hC : IsOpen C := hS'.pathComponentIn t'
  have htC : t' ∈ C := mem_pathComponentIn_self ht'
  have hCp : IsPathConnected C := isPathConnected_pathComponentIn ht'
  have hImg : IsOpen ((Subtype.val : e.source → T) '' C) := e.open_source.isOpenMap_subtypeVal _ hC
  have hsub : ((Subtype.val : e.source → T) '' C) ⊆ pathComponentIn S t := by
    apply (hCp.image continuous_subtypeVal).subset_pathComponentIn
    · exact ⟨t', htC, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      change x ∈ pathComponentIn S' t' at hx
      have hh : x ∈ S' := pathComponentIn_subset hx
      exact hh
  exact Filter.mem_of_superset (hImg.mem_nhds ⟨t', htC, rfl⟩) hsub

end ComplexGeometry
