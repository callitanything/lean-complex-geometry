module

import ComplexGeometry.AnalyticSet.AnalyticUnion
import ComplexGeometry.AnalyticSet.Component.IrreducibleClosure
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.AnalyticSet.Component.RegularComponents
import ComplexGeometry.AnalyticSet.Component.HypersurfacePieces
import ComplexGeometry.AnalyticSet.Component.RegularComponent
import ComplexGeometry.AnalyticSet.Component.RegularComponentCover

/-!
# The analytic components of a hypersurface

Maximal irreducible analytic subsets are exactly the closures of
connected components of the regular locus. Compactness is needed only
for the finiteness assertion.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] {x c : M} {Z : Set M} {f g : M → ℂ} {S : Set M}

namespace IsAnalyticHypersurface

variable (h : IsAnalyticHypersurface E Z)
include h

theorem exists_subset_closure_regularComponent (hs : IsIrreducibleAnalyticSubset E S)
    (hz : S ⊆ Z) : ∃ T ∈ regularComponents E Z, S ⊆ closure T := by
  classical
  have hl : ∀ y ∈ hypersurfaceRegularLocus E Z, ∀ᶠ z in 𝓝 y,
      z ∈ hypersurfaceRegularLocus E Z →
        connectedComponentIn (hypersurfaceRegularLocus E Z) z =
          connectedComponentIn (hypersurfaceRegularLocus E Z) y :=
    fun y hy ↦ eventually_mem_regular_component hy
  let K := {T : Set M // T ∈ regularComponents E Z}
  let A : K → Set M := fun T ↦ closure T.val
  have hloc : LocallyFinite A := by
    have hh := (h.locallyFinite_piece hl).comp_injective (g := fun T : K ↦ T.val) Subtype.val_injective
    have heq : A = (fun T : K ↦ hypersurfacePiece E Z
        (connectedComponentIn (hypersurfaceRegularLocus E Z)) T.val) := by
      funext T
      exact closure_eq_hypersurfacePiece T.property
    rw [heq]
    exact hh
  have han : ∀ T : K, IsAnalyticSubset E (A T) :=
    fun T ↦ (h.closure_regularComponent T.property).isAnalyticSubset
  have hcover : S ⊆ ⋃ T : K, A T := by
    intro y hy
    have hyZ := hz hy
    have hh : y ∈ ⋃ T ∈ regularComponents E Z, closure T :=
      h.iUnion_closure_regularComponents.symm ▸ hyZ
    obtain ⟨T, ht, hyT⟩ := mem_iUnion₂.mp hh
    exact mem_iUnion.mpr ⟨⟨T,ht⟩, hyT⟩
  obtain ⟨T, hT⟩ := hs.exists_subset_of_locallyFinite_cover hloc han hcover
  exact ⟨T.val, T.property, hT⟩

theorem analyticComponents_eq : analyticComponents E Z = closure '' regularComponents E Z := by
  ext S
  constructor
  · intro hs
    change Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) S at hs
    obtain ⟨T, ht, hST⟩ := h.exists_subset_closure_regularComponent hs.prop.1 hs.prop.2
    have hTZ : closure T ⊆ Z := by
      intro y hy
      have hh : y ∈ ⋃ U ∈ regularComponents E Z, closure U := mem_iUnion₂.mpr ⟨T, ht, hy⟩
      exact h.iUnion_closure_regularComponents ▸ hh
    exact ⟨T, ht, (hs.eq_of_subset ⟨h.irreducible_closure ht, hTZ⟩ hST).symm⟩
  · rintro ⟨T, ht, rfl⟩
    have hTZ : closure T ⊆ Z := by
      intro y hy
      have hh : y ∈ ⋃ U ∈ regularComponents E Z, closure U := mem_iUnion₂.mpr ⟨T, ht, hy⟩
      exact h.iUnion_closure_regularComponents ▸ hh
    change Maximal (fun A ↦ IsIrreducibleAnalyticSubset E A ∧ A ⊆ Z) (closure T)
    refine ⟨⟨h.irreducible_closure ht, hTZ⟩, ?_⟩
    intro A hA hTA
    obtain ⟨U, hu, hAU⟩ := h.exists_subset_closure_regularComponent hA.1 hA.2
    have he : T = U := regularComponents_eq_of_closure_subset ht hu (hTA.trans hAU)
    simpa only [← he] using hAU

theorem finite_analyticComponents (hk : IsCompact Z) : (analyticComponents E Z).Finite := by
  rw [h.analyticComponents_eq]
  exact (h.finite_regularComponents hk).image closure

theorem iUnion_analyticComponents : (⋃ S ∈ analyticComponents E Z, S) = Z := by
  have he : (⋃ S ∈ analyticComponents E Z, S) =
      ⋃ T ∈ regularComponents E Z, closure T := by
    ext y
    simp only [h.analyticComponents_eq, mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨S, ⟨T, ht, rfl⟩, hy⟩
      exact ⟨T, ht, hy⟩
    · rintro ⟨T, ht, hy⟩
      exact ⟨closure T, ⟨T, ht, rfl⟩, hy⟩
  exact he.trans h.iUnion_closure_regularComponents

theorem component (hs : S ∈ analyticComponents E Z) : IsAnalyticHypersurface E S := by
  rw [h.analyticComponents_eq] at hs
  obtain ⟨T, ht, rfl⟩ := hs
  exact h.closure_regularComponent ht

end IsAnalyticHypersurface

end ComplexGeometry
