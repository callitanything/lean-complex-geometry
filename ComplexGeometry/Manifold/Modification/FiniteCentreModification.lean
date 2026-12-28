module

public import ComplexGeometry.Manifold.Extension.DiscreteHartogs
public import ComplexGeometry.Manifold.Modification.Basic
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Modifications with a finite centre

The inverse branch has dense image and is the entire inverse off a finite
subset. These two conditions are preserved under composition.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A proper holomorphic surjection which is biholomorphic over the
complement of a finite subset, with dense preimage of that complement. -/
structure IsModificationOffFinite {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X]
    [TopologicalSpace Y] [ChartedSpace E Y] (f : X → Y) : Prop where
  holomorphic : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f
  proper : IsProperMap f
  surjective : Surjective f
  inverse : ∃ (S : Set Y) (σ : Y → X), S.Finite ∧
    IsLocalDiffeomorphOn 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ Sᶜ ∧
    (∀ y ∈ Sᶜ, f (σ y) = y) ∧ (∀ x, f x ∈ Sᶜ → σ (f x) = x) ∧ Dense (σ '' Sᶜ)

namespace IsModificationOffFinite

variable {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
  [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z]

theorem id (X : Type*) [TopologicalSpace X] [ChartedSpace E X] :
    IsModificationOffFinite E (_root_.id : X → X) := by
  refine ⟨contMDiff_id,isProperMap_id,surjective_id,∅,_root_.id,finite_empty,?_,
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,?_⟩
  · exact fun x ↦ (Diffeomorph.refl 𝓘(ℂ,E) X ∞).isLocalDiffeomorph x
  · simp

variable {E} {f : X → Y} {g : Y → Z}

theorem comp [T1Space Y] (hg : IsModificationOffFinite E g) (hf : IsModificationOffFinite E f) :
    IsModificationOffFinite E (g ∘ f) := by
  obtain ⟨S,σ,hS,hσ,hr,hl,hd⟩ := hf.inverse
  obtain ⟨T,τ,hT,hτ,hr',hl',hd'⟩ := hg.inverse
  have ha : ∀ z ∈ (T ∪ g '' S)ᶜ, z ∈ Tᶜ ∧ τ z ∈ Sᶜ := by
    intro z hz
    have ht : z ∉ T := fun h ↦ hz (Or.inl h)
    exact ⟨ht,fun h ↦ hz (Or.inr ⟨τ z,h,hr' z ht⟩)⟩
  refine ⟨hg.holomorphic.comp hf.holomorphic,hg.proper.comp hf.proper,
    hg.surjective.comp hf.surjective,T ∪ g '' S,σ ∘ τ,hT.union (hS.image g),?_,?_,?_,?_⟩
  · rintro ⟨z,hz⟩
    exact (hτ ⟨z,(ha z hz).1⟩).comp 𝓘(ℂ,E) X (hσ ⟨τ z,(ha z hz).2⟩)
  · intro z hz
    simp only [comp_apply,hr _ (ha z hz).2,hr' _ (ha z hz).1]
  · intro x hx
    have ht : g (f x) ∉ T := fun h ↦ hx (Or.inl h)
    have hs : f x ∉ S := fun h ↦ hx (Or.inr ⟨f x,h,rfl⟩)
    rw [comp_apply,comp_apply,hl' _ ht,hl x hs]
  · suffices h : σ '' Sᶜ ⊆ closure ((σ ∘ τ) '' (T ∪ g '' S)ᶜ) from
      fun x ↦ closure_minimal h isClosed_closure (hd x)
    rintro _ ⟨y,hy,rfl⟩
    rw [mem_closure_iff_nhds]
    intro U hU
    have hV := inter_mem (hS.isClosed.isOpen_compl.mem_nhds hy)
      ((hσ ⟨y,hy⟩).contMDiffAt.continuousAt.preimage_mem_nhds hU)
    obtain ⟨_,⟨hs,hu⟩,z,hz,rfl⟩ := mem_closure_iff_nhds.mp (hd' y) _ hV
    refine ⟨σ (τ z),hu,z,?_,rfl⟩
    rintro (ht | ⟨w,hw,rfl⟩)
    · exact hz ht
    · exact hs ((hl' _ hz).symm ▸ hw)

end IsModificationOffFinite

end ComplexGeometry
