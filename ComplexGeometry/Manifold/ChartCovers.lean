module

public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Second countability on a chart and above an open set under a proper map
-/

public section

open Set Topology TopologicalSpace

namespace ComplexGeometry

variable (E : Type*) [TopologicalSpace E] [SecondCountableTopology E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

theorem exists_secondCountable_open [ChartedSpace E M] {x : M} {U : Opens M} (hx : x ∈ U) :
    ∃ V : Opens M, V ≤ U ∧ x ∈ V ∧ SecondCountableTopology V := by
  let e := chartAt E x
  let V := U ⊓ (⟨e.source,e.open_source⟩ : Opens M)
  let i : V → e.source := fun y ↦ ⟨y.val,y.property.2⟩
  have hi : IsOpenEmbedding i :=
    (e.open_source.isOpenEmbedding_subtypeVal.of_comp_iff i).mp V.isOpen.isOpenEmbedding_subtypeVal
  let := e.secondCountableTopology_source
  exact ⟨V,inf_le_left,⟨hx,mem_chart_source E x⟩,hi.isInducing.secondCountableTopology⟩

theorem sigmaCompactSpace_of_properMap [SigmaCompactSpace N] {f : M → N}
    (h : IsProperMap f) : SigmaCompactSpace M := by
  refine ⟨⟨fun n ↦ f ⁻¹' compactCovering N n,fun n ↦
    h.isCompact_preimage (isCompact_compactCovering N n),?_⟩⟩
  rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]

theorem secondCountable_of_properMap [ChartedSpace E M] [SigmaCompactSpace N] {f : M → N}
    (h : IsProperMap f) : SecondCountableTopology M := by
  let := sigmaCompactSpace_of_properMap h
  exact ChartedSpace.secondCountable_of_sigmaCompact E M

end ComplexGeometry
