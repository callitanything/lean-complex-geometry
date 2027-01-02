module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.AnalyticSet.AnalyticOpen
import ComplexGeometry.AnalyticSet.AnalyticOperations

/-!
# Irreducibility is preserved on an open neighborhood of the entire set
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ, E) ∞ M] {Z : Set M} {U : Opens M}

omit [FiniteDimensional ℂ E] in
theorem IsAnalyticSubset.image_subtypeVal_of_subset
    {A : Set U} (h : IsAnalyticSubset E A) (hz : IsClosed Z)
    (hi : Z ⊆ U) (ha : A ⊆ Subtype.val ⁻¹' Z) :
    IsAnalyticSubset E (Subtype.val '' A) := by
  apply isAnalyticSubset_of_onOpen
  intro x
  by_cases hx : x ∈ Z
  · refine ⟨U, hi hx, ?_⟩
    have heq : (Subtype.val ⁻¹' (Subtype.val '' A) : Set U) = A := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨z, hz, he⟩
        exact (Subtype.ext he) ▸ hz
      · intro hy
        exact ⟨y, hy, rfl⟩
    rw [heq]
    exact h
  · let W : Opens M := ⟨Zᶜ, hz.isOpen_compl⟩
    refine ⟨W, hx, ?_⟩
    have heq : (Subtype.val ⁻¹' (Subtype.val '' A) : Set W) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨z, hzA, he⟩
      exact y.property (he ▸ ha hzA)
    rw [heq]
    exact isAnalyticSubset_empty

theorem IsIrreducibleAnalyticSubset.onOpen
    (h : IsIrreducibleAnalyticSubset E Z) (hi : Z ⊆ U) :
    IsIrreducibleAnalyticSubset E (Subtype.val ⁻¹' Z : Set U) := by
  have hZ : IsAnalyticSubset E (Subtype.val ⁻¹' Z : Set U) := h.analytic.onOpen U
  refine ⟨hZ, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := h.nonempty
    exact ⟨⟨x, hi hx⟩, hx⟩
  · intro A B hA hB hcover
    let A' := A ∩ (Subtype.val ⁻¹' Z : Set U)
    let B' := B ∩ (Subtype.val ⁻¹' Z : Set U)
    have hA' : IsAnalyticSubset E (Subtype.val '' A') :=
      (hA.inter hZ).image_subtypeVal_of_subset h.analytic.isClosed hi inter_subset_right
    have hB' : IsAnalyticSubset E (Subtype.val '' B') :=
      (hB.inter hZ).image_subtypeVal_of_subset h.analytic.isClosed hi inter_subset_right
    have hc : Z ⊆ Subtype.val '' A' ∪ Subtype.val '' B' := by
      intro x hx
      have hxu : (⟨x, hi hx⟩ : U) ∈ Subtype.val ⁻¹' Z := hx
      rcases hcover hxu with ha | hb
      · exact Or.inl ⟨⟨x, hi hx⟩, ⟨ha, hx⟩, rfl⟩
      · exact Or.inr ⟨⟨x, hi hx⟩, ⟨hb, hx⟩, rfl⟩
    rcases h.subset_or_subset hA' hB' hc with ha | hb
    · left
      intro x hx
      obtain ⟨y, hy, he⟩ := ha hx
      exact (Subtype.ext he) ▸ hy.1
    · right
      intro x hx
      obtain ⟨y, hy, he⟩ := hb hx
      exact (Subtype.ext he) ▸ hy.1

end ComplexGeometry
