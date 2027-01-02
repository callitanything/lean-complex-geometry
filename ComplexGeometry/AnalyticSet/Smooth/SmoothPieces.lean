module

import ComplexGeometry.AnalyticSet.Smooth.SmoothComponents
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface
import ComplexGeometry.Manifold.Embedding.SliceAtlas

/-!
# A connected smooth component as a local representative of the whole hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsSmoothHypersurface

variable {E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  {S : Set X} {x : X}

/-- A connected component of a smooth hypersurface is again a smooth
hypersurface, and agrees locally with the full hypersurface along itself. -/
theorem exists_connected_piece (h : IsSmoothHypersurface F E S) (hx : x ∈ S) :
    ∃ C ⊆ S, x ∈ C ∧ IsConnected C ∧ IsSmoothHypersurface F E C ∧
      ∀ y ∈ C, ∀ᶠ z in 𝓝 y, z ∈ S → z ∈ C := by
  let := h.embeddedAtlas.chartedSpace
  let := ChartedSpace.locallyPathConnectedSpace F S
  let b : S := ⟨x,hx⟩
  let T := connectedComponent b
  have ht : IsClopen T := isClopen_connectedComponent
  refine ⟨Subtype.val '' T,?_,⟨b,mem_connectedComponent,rfl⟩,
    isConnected_connectedComponent.image _ continuous_subtypeVal.continuousOn,
    h.of_isClopen ht,?_⟩
  · rintro y ⟨z,hz,rfl⟩
    exact z.property
  rintro _ ⟨y,hy,rfl⟩
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp ht.isOpen
  have hy' : y.val ∈ U := show y ∈ Subtype.val ⁻¹' U from he.symm ▸ hy
  filter_upwards [ho.mem_nhds hy'] with z hz hz'
  exact ⟨⟨z,hz'⟩,he ▸ (show (⟨z,hz'⟩ : S) ∈ Subtype.val ⁻¹' U from hz),rfl⟩

end IsSmoothHypersurface

end ComplexGeometry
