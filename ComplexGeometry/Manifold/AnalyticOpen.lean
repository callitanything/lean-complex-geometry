module

public import ComplexGeometry.Manifold.AnalyticSubset

/-!
# Checking analyticity of a subset on open submanifolds
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {S : Set M}

theorem IsAnalyticSubset.onOpen (h : IsAnalyticSubset E S) (U : Opens M) :
    IsAnalyticSubset E (Subtype.val ⁻¹' S : Set U) :=
  h.preimage contMDiff_subtypeVal

theorem isAnalyticSubset_of_onOpen
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ IsAnalyticSubset E (Subtype.val ⁻¹' S : Set U)) :
    IsAnalyticSubset E S := by
  intro x
  obtain ⟨U,hx,hu⟩ := h x
  obtain ⟨V,hv,n,g,he⟩ := hu ⟨x,hx⟩
  let W : Opens M := ⟨Subtype.val '' (V : Set U), U.isOpen.isOpenMap_subtypeVal _ V.isOpen⟩
  have i : W ≤ U := by rintro _ ⟨y,_,rfl⟩; exact y.2
  let k : W → U := fun y ↦ ⟨y.val,i y.2⟩
  have hk : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ k :=
    (ContMDiff.subtypeVal_comp_iff U k).mp contMDiff_subtypeVal
  have hv' : ∀ y : W, k y ∈ V := by rintro ⟨_,y,hy,rfl⟩; exact hy
  let j : W → V := fun y ↦ ⟨k y,hv' y⟩
  have hj : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ j := (ContMDiff.subtypeVal_comp_iff V j).mp hk
  exact ⟨W,⟨⟨x,hx⟩,hv,rfl⟩,n,fun i ↦ holomorphicPullback hj (g i),fun y ↦ he (j y)⟩

end ComplexGeometry
