module

public import ComplexGeometry.Manifold.Embedding.EmbeddedDifferential
public import ComplexGeometry.AnalyticSet.Smooth.SmoothHypersurface

/-!
# The intrinsic complex structure on a subset given by holomorphic slices
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {S : Set M}

theorem IsHolomorphicSliceAt.exists_embeddedChart {x : M}
    (h : IsHolomorphicSliceAt F D E S x) : ∃ c : EmbeddedChart F E S, x ∈ c.source := by
  obtain ⟨c,hx,he⟩ := h
  obtain ⟨U,hu,ho,ha⟩ := mem_nhds_iff.mp (inter_mem (c.open_source.mem_nhds hx) he)
  have h₁ : U ⊆ c.source := fun _ h ↦ (hu h).1
  have h₂ (y : M) (hy : y ∈ U) : y ∈ S ↔ (c y).2 = 0 := (hu hy).2
  have hid (y : M) (hy : y ∈ U ∩ S) : ((c y).1,(0 : D)) = c y := by
    rw [← (h₂ y hy.1).mp hy.2]
  let V : Set F := {z | (z,(0 : D)) ∈ c.target ∧ c.symm (z,0) ∈ U}
  refine ⟨{
    source := U
    target := V
    toFun := fun y ↦ (c y).1
    invFun := fun z ↦ c.symm (z,0)
    open_source := ho
    open_target := (c.toOpenPartialHomeomorph.isOpen_inter_preimage_symm ho).preimage
      (continuous_id.prodMk continuous_const)
    regular := (contDiff_fst.contMDiff.contMDiffOn).comp (c.contMDiffOn_toFun.mono h₁)
      (fun _ hy ↦ c.map_source (h₁ hy))
    regular_inv := c.contMDiffOn_invFun.comp
      ((contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn)
      (fun _ hz ↦ hz.1)
    map_source := ?_
    map_target := ?_
    left_inv := ?_
    right_inv := ?_
  },ha⟩
  · intro y hy
    change ((c y).1,(0 : D)) ∈ c.target ∧ c.symm ((c y).1,0) ∈ U
    rw [hid y hy]
    exact ⟨c.map_source (h₁ hy.1),(c.left_inv (h₁ hy.1)).symm ▸ hy.1⟩
  · intro z hz
    exact ⟨hz.2,(h₂ _ hz.2).mpr (congrArg Prod.snd (c.right_inv hz.1))⟩
  · intro y hy
    change c.symm ((c y).1,0) = y
    rw [hid y hy]
    exact c.left_inv (h₁ hy.1)
  · intro z hz
    exact congrArg Prod.fst (c.right_inv hz.1)

def embeddedAtlasOfSlices (h : ∀ x ∈ S, IsHolomorphicSliceAt F D E S x) :
    EmbeddedAtlas F E S where
  chart x := ((h x x.property).exists_embeddedChart).choose
  mem_source x := ((h x x.property).exists_embeddedChart).choose_spec

def IsSmoothHypersurface.embeddedAtlas (h : IsSmoothHypersurface F E S) :
    EmbeddedAtlas F E S := embeddedAtlasOfSlices h.slice

end ComplexGeometry
