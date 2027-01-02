module

import ComplexGeometry.AnalyticSet.Component.DisjointComponents
import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
public import Mathlib.Data.Set.Card.Arithmetic
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic

/-!
# Counting components on compact disjoint unions
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M]
  {I : Type*} {A : I → Set M} {s : Set I}

theorem card_analyticComponents_biUnion (hs : s.Finite)
    (ha : ∀ i ∈ s, IsAnalyticHypersurface E (A i))
    (hk : ∀ i ∈ s, IsCompact (A i)) (hd : s.PairwiseDisjoint A) :
    Nat.card (analyticComponents E (⋃ i ∈ s, A i)) =
      ∑ i ∈ hs.toFinset, Nat.card (analyticComponents E (A i)) := by
  classical
  rw [analyticComponents_biUnion_of_disjoint hs (fun i hi ↦ (ha i hi).isAnalyticSubset) hd]
  simp only [Nat.card_coe_set_eq]
  rw [hs.ncard_biUnion (fun i hi ↦ (ha i hi).finite_analyticComponents (hk i hi))
    (pairwiseDisjoint_analyticComponents hd)]
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]

namespace IsAnalyticHypersurface

variable {Z : Set M} (h : IsAnalyticHypersurface E Z)

include h

theorem card_analyticComponents_pos (hk : IsCompact Z) (hn : Z.Nonempty) :
    0 < Nat.card (analyticComponents E Z) := by
  rw [Nat.card_coe_set_eq]
  apply (Set.ncard_pos (h.finite_analyticComponents hk)).mpr
  obtain ⟨x, hx⟩ := hn
  have hx' : x ∈ ⋃ S ∈ analyticComponents E Z, S := h.iUnion_analyticComponents.symm ▸ hx
  obtain ⟨S, hS, _⟩ := mem_iUnion₂.mp hx'
  exact ⟨S, hS⟩

theorem card_analyticComponents_eq_one_iff :
    Nat.card (analyticComponents E Z) = 1 ↔ IsIrreducibleAnalyticSubset E Z := by
  rw [Nat.card_coe_set_eq, Set.ncard_eq_one]
  constructor
  · rintro ⟨S, hS⟩
    have hmem : S ∈ analyticComponents E Z := hS.symm ▸ mem_singleton S
    have hZ : S = Z := by
      have hh := h.iUnion_analyticComponents
      rw [hS] at hh
      simpa using hh
    exact hZ ▸ hmem.1.1
  · intro hirr
    refine ⟨Z, ?_⟩
    ext S
    constructor
    · intro hS
      have hh : Z ⊆ S := hS.2 ⟨hirr, Subset.rfl⟩ hS.1.2
      exact mem_singleton_iff.mpr (Subset.antisymm hS.1.2 hh)
    · intro hS
      have he : S = Z := mem_singleton_iff.mp hS
      subst S
      refine ⟨⟨hirr, Subset.rfl⟩, ?_⟩
      intro T hT hZT
      exact hT.2

end IsAnalyticHypersurface

end ComplexGeometry
