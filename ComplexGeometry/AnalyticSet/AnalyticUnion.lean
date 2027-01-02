module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.AnalyticSet.AnalyticOperations

/-!
# Locally finite unions of analytic subsets

At a point of an irreducible subset only finitely many members of the
cover need be retained. The union of the other members misses that point.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {I : Type*} {A : I → Set M} {S : Set M}

theorem isAnalyticSubset_iUnion_of_locallyFinite (hl : LocallyFinite A)
    (ha : ∀ i, IsAnalyticSubset E (A i)) : IsAnalyticSubset E (⋃ i, A i) := by
  apply isAnalyticSubset_of_chart_equations
  intro p
  obtain ⟨N, hN, hfinite⟩ := hl p
  let T : Set I := {i | (A i ∩ N).Nonempty}
  have hsub : IsAnalyticSubset E (⋃ i ∈ T, A i) :=
    isAnalyticSubset_biUnion_finite hfinite (fun i _ ↦ ha i)
  obtain ⟨n, g, hg, he⟩ := hsub.chart_equations p
  refine ⟨n, g, hg, ?_⟩
  filter_upwards [hN, he] with y hy heq
  have hh : y ∈ (⋃ i, A i) ↔ y ∈ ⋃ i ∈ T, A i := by
    constructor
    · intro hy'
      obtain ⟨i, hi⟩ := mem_iUnion.mp hy'
      exact mem_iUnion₂.mpr ⟨i, ⟨y, hi, hy⟩, hi⟩
    · intro hy'
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy'
      exact mem_iUnion.mpr ⟨i, hyi⟩
  exact hh.trans heq

theorem IsIrreducibleAnalyticSubset.exists_subset_of_locallyFinite_cover
    (h : IsIrreducibleAnalyticSubset E S) (hl : LocallyFinite A)
    (ha : ∀ i, IsAnalyticSubset E (A i)) (hs : S ⊆ ⋃ i, A i) :
    ∃ i, S ⊆ A i := by
  classical
  obtain ⟨x, hx⟩ := h.nonempty
  obtain ⟨N, hN, hfinite⟩ := hl x
  let T : Set I := {i | (A i ∩ N).Nonempty}
  let P : Set M := ⋃ i ∈ T, A i
  let A' : I → Set M := fun i ↦ if i ∈ T then ∅ else A i
  let Q : Set M := ⋃ i, A' i
  have hP : IsAnalyticSubset E P := isAnalyticSubset_biUnion_finite hfinite (fun i _ ↦ ha i)
  have hl' : LocallyFinite A' := hl.subset (fun i ↦ by
    by_cases hi : i ∈ T <;> simp [A', hi])
  have hQ : IsAnalyticSubset E Q := isAnalyticSubset_iUnion_of_locallyFinite hl' (fun i ↦ by
    by_cases hi : i ∈ T
    · simpa [A', hi] using (isAnalyticSubset_empty (E := E) (M := M))
    · simpa [A', hi] using ha i)
  have hcover : S ⊆ P ∪ Q := by
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hy)
    by_cases hit : i ∈ T
    · exact Or.inl (mem_iUnion₂.mpr ⟨i, hit, hi⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨i, by simpa [A', hit] using hi⟩)
  have hxQ : x ∉ Q := by
    intro hxQ
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxQ
    by_cases hit : i ∈ T
    · simp [A', hit] at hi
    · have hxi : x ∈ A i := by simpa [A', hit] using hi
      exact hit ⟨x, hxi, mem_of_mem_nhds hN⟩
  rcases h.subset_or_subset hP hQ hcover with hSP | hSQ
  · obtain ⟨i, hi, hsi⟩ := h.exists_subset_of_finite_cover hfinite (fun i _ ↦ ha i) hSP
    exact ⟨i, hsi⟩
  · exact (hxQ (hSQ hx)).elim

end ComplexGeometry
