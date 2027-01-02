module

public import ComplexGeometry.AnalyticSet.AnalyticComponents
import ComplexGeometry.Manifold.Modification.ProperDominant
import ComplexGeometry.AnalyticSet.Remmert

/-!
# Analytic images of connected manifolds
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  {M B : Type} [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M}

theorem isAnalyticSubset_of_isClopen {S : Set B} (F : Type*) [NormedAddCommGroup F]
    [NormedSpace ℂ F] [ChartedSpace F B] (hc : IsClopen S) : IsAnalyticSubset F S := by
  intro b
  by_cases hb : b ∈ S
  · exact ⟨⟨S,hc.isOpen⟩,hb,0,Fin.elim0,fun y ↦
      ⟨fun _ j ↦ Fin.elim0 j,fun _ ↦ y.property⟩⟩
  · refine ⟨⟨Sᶜ,hc.isClosed.isOpen_compl⟩,hb,1,fun _ ↦ ⟨fun _ ↦ 1,contMDiff_const⟩,fun y ↦ ?_⟩
    exact ⟨fun hy ↦ (y.property hy).elim,fun h ↦ (one_ne_zero (h 0)).elim⟩

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space B] [T2Space M]

theorem isIrreducibleAnalyticSubset_range [ConnectedSpace B]
    (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hp : IsProperMap i) :
    IsIrreducibleAnalyticSubset E (range i) := by
  refine ⟨isAnalyticSubset_range hi hp,range_nonempty _,?_⟩
  intro C D hC hD he
  by_cases h : i ⁻¹' C = univ
  · exact Or.inl (range_subset_iff.mpr fun b ↦ show b ∈ i ⁻¹' C from h.symm ▸ mem_univ b)
  have hd := (hC.preimage hi).dense_compl h
  have hs : (i ⁻¹' C)ᶜ ⊆ i ⁻¹' D := fun b hb ↦ (he (mem_range_self b)).resolve_left hb
  have ht := closure_minimal hs (hD.preimage hi).isClosed
  exact Or.inr (range_subset_iff.mpr fun b ↦ ht (hd b))

end ComplexGeometry
