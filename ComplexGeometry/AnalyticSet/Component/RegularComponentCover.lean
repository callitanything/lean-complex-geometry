module

import ComplexGeometry.AnalyticSet.Component.HypersurfacePieces
public import ComplexGeometry.AnalyticSet.Component.RegularComponents
public import Mathlib.Topology.Compactness.LocallyFinite
import ComplexGeometry.AnalyticSet.Component.RegularComponent

/-!
# Local finiteness and density of the regular components

Compactness of the hypersurface itself suffices for finiteness of the family.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {T : Set M}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E Z)
include h

theorem closure_regularComponent (ht : T ∈ regularComponents E Z) :
    IsAnalyticHypersurface E (closure T) := by
  have hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
      z ∈ hypersurfaceRegularLocus E Z →
        connectedComponentIn (hypersurfaceRegularLocus E Z) z =
          connectedComponentIn (hypersurfaceRegularLocus E Z) y :=
    fun y hy ↦ eventually_mem_regular_component hy
  rw [closure_eq_hypersurfacePiece ht]
  exact h.piece hl T

theorem finite_regularComponents (hk : IsCompact Z) : (regularComponents E Z).Finite := by
  have hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
      z ∈ hypersurfaceRegularLocus E Z →
        connectedComponentIn (hypersurfaceRegularLocus E Z) z =
          connectedComponentIn (hypersurfaceRegularLocus E Z) y :=
    fun y hy ↦ eventually_mem_regular_component hy
  have hf := (h.locallyFinite_piece hl).finite_nonempty_inter_compact hk
  apply hf.subset
  intro T ht
  obtain ⟨y, hy⟩ := (connected_of_mem_regularComponents ht).nonempty
  have hyc : y ∈ closure T := subset_closure hy
  have hyZ : y ∈ Z := by
    rw [← h.iUnion_piece hl]
    exact mem_iUnion.mpr ⟨T, by simpa only [← closure_eq_hypersurfacePiece ht] using hyc⟩
  exact ⟨y, by simpa only [← closure_eq_hypersurfacePiece ht] using hyc, hyZ⟩

theorem iUnion_closure_regularComponents :
    (⋃ T ∈ regularComponents E Z, closure T) = Z := by
  have hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
      z ∈ hypersurfaceRegularLocus E Z →
        connectedComponentIn (hypersurfaceRegularLocus E Z) z =
          connectedComponentIn (hypersurfaceRegularLocus E Z) y :=
    fun y hy ↦ eventually_mem_regular_component hy
  have hunion := h.iUnion_piece hl
  apply Set.Subset.antisymm
  · intro y hy
    obtain ⟨T, ht, hyT⟩ := mem_iUnion₂.mp hy
    apply hunion.subset
    exact mem_iUnion.mpr ⟨T, (closure_eq_hypersurfacePiece ht) ▸ hyT⟩
  · intro y hy
    have hy' : y ∈ ⋃ T, hypersurfacePiece E Z
        (connectedComponentIn (hypersurfaceRegularLocus E Z)) T := hunion.symm ▸ hy
    obtain ⟨T, hyT⟩ := mem_iUnion.mp hy'
    have ht : T ∈ regularComponents E Z := by
      by_contra hnot
      have he : {z ∈ hypersurfaceRegularLocus E Z |
          connectedComponentIn (hypersurfaceRegularLocus E Z) z = T} = ∅ := by
        ext z
        constructor
        · rintro ⟨hz, hze⟩
          exact (hnot ⟨z, hz, hze⟩).elim
        · simp
      change y ∈ closure {z ∈ hypersurfaceRegularLocus E Z |
          connectedComponentIn (hypersurfaceRegularLocus E Z) z = T} at hyT
      rw [he, closure_empty] at hyT
      exact hyT
    exact mem_iUnion₂.mpr ⟨T, ht, (closure_eq_hypersurfacePiece ht).symm ▸ hyT⟩

theorem closure_regularLocus : closure (hypersurfaceRegularLocus E Z) = Z := by
  apply le_antisymm
  · apply closure_minimal
    · exact fun y hy ↦ hy.1
    · exact h.isAnalyticSubset.isClosed
  · intro y hy
    have hh : y ∈ ⋃ T ∈ regularComponents E Z, closure T :=
      h.iUnion_closure_regularComponents.symm ▸ hy
    obtain ⟨T, ht, hyT⟩ := mem_iUnion₂.mp hh
    apply (closure_mono ?_) hyT
    obtain ⟨z, hz, rfl⟩ := ht
    exact connectedComponentIn_subset _ _

end IsAnalyticHypersurface

end ComplexGeometry
