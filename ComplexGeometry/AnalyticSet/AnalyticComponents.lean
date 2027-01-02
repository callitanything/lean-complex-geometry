module

import ComplexGeometry.AnalyticSet.AnalyticOperations
public import Mathlib.Topology.LocallyFinite
public import ComplexGeometry.AnalyticSet.Basic

/-!
# Irreducible analytic subsets and components

Components are maximal for inclusion. Their definition does not
require a choice of equations or a regular locus.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- Irreducibility among closed analytic subsets. -/
structure IsIrreducibleAnalyticSubset (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (S : Set M) : Prop where
  analytic : IsAnalyticSubset E S
  nonempty : S.Nonempty
  subset_or_subset : ∀ {A B : Set M}, IsAnalyticSubset E A → IsAnalyticSubset E B →
    S ⊆ A ∪ B → S ⊆ A ∨ S ⊆ B

/-- The maximal irreducible closed analytic subsets contained in a given set. -/
def analyticComponents (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E M] (Z : Set M) : Set (Set M) :=
  {S | Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) S}

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {S : Set M} {I : Type*} {A : I → Set M} {t : Set I}

theorem isAnalyticSubset_biUnion_finite (ht : t.Finite)
    (ha : ∀ i ∈ t, IsAnalyticSubset E (A i)) :
    IsAnalyticSubset E (⋃ i ∈ t, A i) := by
  induction t, ht using Set.Finite.induction_on with
  | empty => simpa using (isAnalyticSubset_empty (E := E) (M := M))
  | @insert i t hi ht ih =>
    rw [Set.biUnion_insert]
    exact (ha i (Set.mem_insert i t)).union (ih (fun j hj ↦ ha j (Set.mem_insert_of_mem i hj)))

theorem IsIrreducibleAnalyticSubset.exists_subset_of_finite_cover
    (h : IsIrreducibleAnalyticSubset E S) (ht : t.Finite)
    (ha : ∀ i ∈ t, IsAnalyticSubset E (A i)) (hs : S ⊆ ⋃ i ∈ t, A i) :
    ∃ i ∈ t, S ⊆ A i := by
  induction t, ht using Set.Finite.induction_on with
  | empty =>
    simp only [Set.biUnion_empty, Set.subset_empty_iff] at hs
    exact (h.nonempty.ne_empty hs).elim
  | @insert i t hi ht ih =>
    have hAi : IsAnalyticSubset E (A i) := ha i (Set.mem_insert i t)
    have hAt : ∀ j ∈ t, IsAnalyticSubset E (A j) :=
      fun j hj ↦ ha j (Set.mem_insert_of_mem i hj)
    have hsplit : S ⊆ A i ∨ S ⊆ ⋃ j ∈ t, A j :=
      h.subset_or_subset hAi (isAnalyticSubset_biUnion_finite ht hAt) (by
        simpa only [Set.biUnion_insert] using hs)
    rcases hsplit with hs | hs
    · exact ⟨i, Set.mem_insert i t, hs⟩
    · obtain ⟨j, hj, hSj⟩ := ih hAt hs
      exact ⟨j, Set.mem_insert_of_mem i hj, hSj⟩

end ComplexGeometry
