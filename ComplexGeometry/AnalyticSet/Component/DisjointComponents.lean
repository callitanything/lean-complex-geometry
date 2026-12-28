module

public import ComplexGeometry.AnalyticSet.AnalyticComponents

/-!
# Analytic components of a finite disjoint union
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {I : Type*} {A : I → Set M} {s : Set I}

/-- For disjoint analytic sets, passage to the union neither merges components
nor creates new ones. -/
theorem analyticComponents_biUnion_of_disjoint (hs : s.Finite)
    (ha : ∀ i ∈ s, IsAnalyticSubset E (A i)) (hd : s.PairwiseDisjoint A) :
    analyticComponents E (⋃ i ∈ s, A i) = ⋃ i ∈ s, analyticComponents E (A i) := by
  have hindex {S : Set M} (hS : IsIrreducibleAnalyticSubset E S)
      {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hSi : S ⊆ A i) (hSj : S ⊆ A j) : i = j := by
    by_contra hij
    obtain ⟨x, hx⟩ := hS.nonempty
    exact Set.disjoint_left.mp (hd hi hj hij) (hSi hx) (hSj hx)
  ext S
  simp only [mem_iUnion]
  constructor
  · intro hS
    obtain ⟨i, hi, hSi⟩ := hS.1.1.exists_subset_of_finite_cover hs ha hS.1.2
    refine ⟨i, hi, ⟨⟨hS.1.1, hSi⟩, ?_⟩⟩
    intro T hT hST
    exact hS.2 ⟨hT.1, hT.2.trans (subset_iUnion_of_subset i (subset_iUnion_of_subset hi (Subset.refl _)))⟩ hST
  · rintro ⟨i, hi, hS⟩
    refine ⟨⟨hS.1.1, hS.1.2.trans (subset_iUnion_of_subset i (subset_iUnion_of_subset hi (Subset.refl _)))⟩, ?_⟩
    intro T hT hST
    obtain ⟨j, hj, hTj⟩ := hT.1.exists_subset_of_finite_cover hs ha hT.2
    have hij : i = j := hindex hS.1.1 hi hj hS.1.2 (hST.trans hTj)
    subst j
    exact hS.2 ⟨hT.1, hTj⟩ hST

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem pairwiseDisjoint_analyticComponents (hd : s.PairwiseDisjoint A) :
    s.PairwiseDisjoint (fun i ↦ analyticComponents E (A i)) := by
  intro i hi j hj hij
  apply Set.disjoint_left.mpr
  intro S hSi hSj
  obtain ⟨x, hx⟩ := hSi.1.1.nonempty
  exact Set.disjoint_left.mp (hd hi hj hij) (hSi.1.2 hx) (hSj.1.2 hx)

end ComplexGeometry
