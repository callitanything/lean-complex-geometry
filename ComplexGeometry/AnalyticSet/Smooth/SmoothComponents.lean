module

import ComplexGeometry.Manifold.Embedding.SliceAtlas
public import Mathlib.Topology.Connected.LocallyConnected
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface

/-!
# Connected components of a smooth hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {S : Set M}

namespace IsSmoothHypersurface

variable (h : IsSmoothHypersurface F E S)

include h in
theorem of_isClopen {T : Set S} (ht : IsClopen T) :
    IsSmoothHypersurface F E (Subtype.val '' T : Set M) := by
  refine ⟨h.closed.isClosedEmbedding_subtypeVal.isClosedMap _ ht.isClosed,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp ht.isOpen
  have hu : x.val ∈ U := show x ∈ Subtype.val ⁻¹' U from he.symm ▸ hx
  obtain ⟨c,hc,hs⟩ := h.slice x x.property
  refine ⟨c,hc,?_⟩
  filter_upwards [ho.mem_nhds hu,hs] with y hy hy'
  rw [← hy']
  exact ⟨by rintro ⟨z,hz,rfl⟩; exact z.property, fun hz ↦
    ⟨⟨y,hz⟩,he ▸ (show (⟨y,hz⟩ : S) ∈ Subtype.val ⁻¹' U from hy),rfl⟩⟩

include h in
theorem finite_connected_cover (hs : IsCompact S) :
    ∃ T : Finset (Set M), (∀ C ∈ T, IsConnected C ∧ IsSmoothHypersurface F E C) ∧
      S = ⋃ C ∈ T, C := by
  classical
  let := h.embeddedAtlas.chartedSpace
  let := ChartedSpace.locallyPathConnectedSpace F S
  let : CompactSpace S := isCompact_iff_compactSpace.mp hs
  let D : ConnectedComponents S → Set M := fun q ↦
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {q} : Set S)
  let T := (Set.finite_range D).toFinset
  have hm (C : Set M) : C ∈ T ↔ C ∈ Set.range D := Set.Finite.mem_toFinset _
  refine ⟨T,?_,?_⟩
  · intro C hc
    obtain ⟨q,rfl⟩ := (hm C).mp hc
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe q
    unfold D
    rw [connectedComponents_preimage_singleton]
    exact ⟨isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn,
      h.of_isClopen isClopen_connectedComponent⟩
  · ext x
    simp only [mem_iUnion,hm]
    constructor
    · intro hx
      let y : S := ⟨x,hx⟩
      exact ⟨_,⟨ConnectedComponents.mk y,rfl⟩,y,rfl,rfl⟩
    · rintro ⟨_,⟨q,rfl⟩,y,_,rfl⟩
      exact y.property

end IsSmoothHypersurface

end ComplexGeometry
