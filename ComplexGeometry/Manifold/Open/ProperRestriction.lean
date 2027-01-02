module

import ComplexGeometry.Manifold.Chart.ChartCovers
public import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Geometry.Manifold.HasGroupoid
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Restriction near a set on which a map is proper

Over a second countable chart, only a countable union of open charts is
needed to cover the relevant portion of the set. The ambient map need
not be proper there.
-/

public section

open Set Topology TopologicalSpace

namespace ComplexGeometry

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {f : M → N} {S : Set M} {U : Opens M} {V : Opens N}

theorem isSigmaCompact_preimage_of_properMap {s : Set N} (hp : IsProperMap f)
    (h : IsSigmaCompact s) : IsSigmaCompact (f ⁻¹' s) := by
  obtain ⟨K,hK,rfl⟩ := h
  rw [preimage_iUnion]
  exact isSigmaCompact_iUnion_of_isCompact _ fun n ↦ hp.isCompact_preimage (hK n)

theorem isSigmaCompact_inter_preimage {s : Set N}
    (hp : IsProperMap (fun x : S ↦ f x.val)) (h : IsSigmaCompact s) :
    IsSigmaCompact (S ∩ f ⁻¹' s) := by
  have ht := (isSigmaCompact_preimage_of_properMap hp h).image continuous_subtypeVal
  convert ht using 1
  ext x
  exact ⟨fun hx ↦ ⟨⟨x,hx.1⟩,hx.2,rfl⟩, by rintro ⟨y,hy,rfl⟩; exact ⟨y.2,hy⟩⟩

theorem exists_secondCountable_neighborhood (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [ChartedSpace E M]
    (hS : IsLindelof S) (h : S ⊆ U) :
    ∃ W : Opens M, W ≤ U ∧ S ⊆ W ∧ SecondCountableTopology W := by
  let := ChartedSpace.locallyCompactSpace E M
  choose D hD hd hsc using fun x : S ↦ exists_secondCountable_open E (h x.2)
  obtain ⟨s,hs,hcover⟩ := hS.elim_countable_subcover (fun i ↦ (D i : Set M))
    (fun i ↦ (D i).isOpen) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x,hx⟩,hd _⟩)
  let W : Opens M := ⟨⋃ i ∈ s, (D i : Set M),
    isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (D i).isOpen⟩
  have hw : IsSigmaCompact (W : Set M) := by
    refine isSigmaCompact_biUnion hs fun i _ ↦ ?_
    let := (D i).isOpen.locallyCompactSpace
    let := hsc i
    exact isSigmaCompact_iff_sigmaCompactSpace.mpr inferInstance
  let := isSigmaCompact_iff_sigmaCompactSpace.mp hw
  exact ⟨W, iUnion₂_subset fun i _ ↦ hD i, hcover,
    ChartedSpace.secondCountable_of_sigmaCompact E W⟩

theorem isProperMap_restrict_set [T2Space N] [LocallyCompactSpace N] (hf : Continuous f)
    (hp : IsProperMap (fun x : S ↦ f x.val)) (i : MapsTo f U V)
    (h : S ∩ f ⁻¹' (V : Set N) ⊆ U) :
    IsProperMap (fun x : (Subtype.val ⁻¹' S : Set U) ↦ i.restrict f U V x.val) := by
  let := V.isOpen.locallyCompactSpace
  let D : Set U := Subtype.val ⁻¹' S
  let j : D → S := fun x ↦ ⟨x.val.val,x.2⟩
  have hj : IsEmbedding j := by
    apply (IsEmbedding.subtypeVal.of_comp_iff).mp
    change IsEmbedding ((Subtype.val : U → M) ∘ (Subtype.val : D → U))
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨(hf.comp (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _,?_⟩
  intro K hK
  apply hj.isCompact_iff.mpr
  convert hp.isCompact_preimage (hK.image continuous_subtypeVal) using 1
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,hy,rfl⟩
  · rintro ⟨y,hy,he⟩
    change y.val = f x.val at he
    have hx : x.val ∈ U := h ⟨x.2, show f x.val ∈ V from he ▸ y.2⟩
    let z : D := ⟨⟨x.val,hx⟩,x.2⟩
    exact ⟨z, show i.restrict f U V z.val ∈ K from (Subtype.ext he : y =
      i.restrict f U V z.val) ▸ hy,rfl⟩

end ComplexGeometry
