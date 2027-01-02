module

import ComplexGeometry.AnalyticSet.Component.HypersurfaceComponents
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Component.RegularComponents
import ComplexGeometry.AnalyticSet.Component.HypersurfacePieces
import ComplexGeometry.AnalyticSet.Component.RegularComponent

/-!
# The regular part of each component is connected and dense

Local finiteness permits comparison with a single component at every
point that belongs to no other component.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {S T : Set M}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E Z)
include h

theorem inter_component_mem_regularComponents (hs : S ∈ analyticComponents E Z) :
    S ∩ hypersurfaceRegularLocus E Z ∈ regularComponents E Z := by
  rw [h.analyticComponents_eq] at hs
  obtain ⟨T, ht, rfl⟩ := hs
  simpa only [inter_regularLocus_eq ht] using ht

theorem closure_inter_component (hs : S ∈ analyticComponents E Z) :
    closure (S ∩ hypersurfaceRegularLocus E Z) = S := by
  rw [h.analyticComponents_eq] at hs
  obtain ⟨T, ht, rfl⟩ := hs
  rw [inter_regularLocus_eq ht]

theorem eq_component_of_regular (hs : S ∈ analyticComponents E Z)
    (ht : T ∈ analyticComponents E Z) (hx : x ∈ hypersurfaceRegularLocus E Z)
    (hxs : x ∈ S) (hxt : x ∈ T) : S = T := by
  have hs' := h.inter_component_mem_regularComponents hs
  have ht' := h.inter_component_mem_regularComponents ht
  have he : S ∩ hypersurfaceRegularLocus E Z = T ∩ hypersurfaceRegularLocus E Z :=
    regularComponents_eq_of_mem hs' ht' ⟨hxs, hx⟩ ⟨hxt, hx⟩
  calc
    S = closure (S ∩ hypersurfaceRegularLocus E Z) := (h.closure_inter_component hs).symm
    _ = closure (T ∩ hypersurfaceRegularLocus E Z) := congrArg closure he
    _ = T := h.closure_inter_component ht

theorem locallyFinite_analyticComponents :
    LocallyFinite (fun S : analyticComponents E Z ↦ S.val) := by
  let R := hypersurfaceRegularLocus E Z
  let k : analyticComponents E Z → Set M := fun S ↦ S.val ∩ R
  have hk : Injective k := by
    intro S T he
    apply Subtype.ext
    have hh := congrArg closure he
    change closure (S.val ∩ hypersurfaceRegularLocus E Z) =
      closure (T.val ∩ hypersurfaceRegularLocus E Z) at hh
    rw [h.closure_inter_component S.property, h.closure_inter_component T.property] at hh
    exact hh
  have hl : ∀ y ∈ R, ∀ᶠ z in 𝓝 y, z ∈ R → connectedComponentIn R z = connectedComponentIn R y :=
    fun _ hy ↦ eventually_mem_regular_component hy
  have hfin := (h.locallyFinite_piece hl).comp_injective hk
  have heq : (fun S : analyticComponents E Z ↦ S.val) =
      (fun S ↦ hypersurfacePiece E Z (connectedComponentIn R) (k S)) := by
    funext S
    rw [← closure_eq_hypersurfacePiece (h.inter_component_mem_regularComponents S.property)]
    exact (h.closure_inter_component S.property).symm
  rw [heq]
  exact hfin

theorem eventually_eq_of_unique_component (hs : S ∈ analyticComponents E Z)
    (hu : ∀ T ∈ analyticComponents E Z, T ≠ S → x ∉ T) :
    ∀ᶠ y in 𝓝 x, y ∈ Z ↔ y ∈ S := by
  let K := {T : analyticComponents E Z // T.val ≠ S}
  let B : Set M := ⋃ T : K, T.val.val
  have hB : IsClosed B := by
    apply (h.locallyFinite_analyticComponents.comp_injective (g := fun T : K ↦ T.val) Subtype.val_injective).isClosed_iUnion
    intro T
    have hm : Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) T.val.val := T.val.property
    exact hm.prop.1.analytic.isClosed
  have hxB : x ∉ B := by
    simp only [B, mem_iUnion]
    rintro ⟨T, hxT⟩
    exact hu T.val.val T.val.property T.property hxT
  filter_upwards [hB.isOpen_compl.mem_nhds hxB] with y hy
  constructor
  · intro hyZ
    have hy' : y ∈ ⋃ T ∈ analyticComponents E Z, T := h.iUnion_analyticComponents.symm ▸ hyZ
    obtain ⟨T, ht, hyT⟩ := mem_iUnion₂.mp hy'
    by_cases hTS : T = S
    · simpa [hTS] using hyT
    · exact (hy (mem_iUnion.mpr ⟨⟨⟨T, ht⟩, hTS⟩, hyT⟩)).elim
  · intro hyS
    have hm : Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) S := hs
    exact hm.prop.2 hyS

theorem connected_regularLocus (hi : IsIrreducibleAnalyticSubset E Z) :
    IsConnected (hypersurfaceRegularLocus E Z) := by
  have hz : Z ∈ analyticComponents E Z := by
    change Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) Z
    exact ⟨⟨hi, Subset.rfl⟩, fun A hA hZA ↦ hA.2⟩
  have hh := h.inter_component_mem_regularComponents hz
  have he : Z ∩ hypersurfaceRegularLocus E Z = hypersurfaceRegularLocus E Z :=
    inter_eq_right.mpr (fun _ hy ↦ hy.1)
  rw [he] at hh
  exact connected_of_mem_regularComponents hh

end IsAnalyticHypersurface

end ComplexGeometry
