module

public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Restricting a map proper onto its image to an open subset of that image
-/

@[expose] public noncomputable section

open Function Filter Set
open scoped Topology

namespace ComplexGeometry

open Topology TopologicalSpace

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
  {f : X → B} (hf : Continuous f) {U : Opens B} (hU : (U : Set B) ⊆ range f)

include hU

theorem surjective_tubeProjection_of_subset_range : Surjective (tubeProjection hf U) := by
  intro y
  obtain ⟨x,hx⟩ := hU y.property
  have hxU : f x ∈ U := by rw [hx]; exact y.property
  exact ⟨⟨x,hxU⟩,Subtype.ext hx⟩

theorem isProperMap_tubeProjection_of_subset_range [T2Space B] [LocallyCompactSpace B]
    (hp : IsProperMap (Set.rangeFactorization f)) :
    IsProperMap (tubeProjection hf U) := by
  let := U.isOpen.locallyCompactSpace
  let j : U → range f := Set.inclusion hU
  have hj : Continuous j := continuous_subtypeVal.subtype_mk _
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_tubeProjection hf U,?_⟩
  intro K hK
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert hp.isCompact_preimage (hK.image hj) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨tubeProjection hf U y,hy,rfl⟩
  · rintro ⟨y,hy,he⟩
    have he' : y.val = f x := congrArg Subtype.val he
    have hx : f x ∈ U := by rw [← he']; exact y.property
    let z : fiberTube hf U := ⟨x,hx⟩
    have heq : y = tubeProjection hf U z := Subtype.ext he'
    exact ⟨z,show tubeProjection hf U z ∈ K from heq ▸ hy,rfl⟩

end ComplexGeometry
