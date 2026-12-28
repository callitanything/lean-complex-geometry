module

public import ComplexGeometry.Manifold.Extension.CountableExtension
public import ComplexGeometry.Manifold.Modification.FiniteCentreModification
public import ComplexGeometry.Topology.Excision.ProperCollapse

/-!
# Holomorphic descent under a modification with finite centre

The projection is a closed quotient. Holomorphicity downstairs can be
tested after pullback on the inverse image of any open set.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace IsModificationOffFinite

variable {E F X Z : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℂ,F) ∞ Z]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T1Space Y] {π : X → Y} (H : IsModificationOffFinite E π)

include H

theorem contMDiffOn_iff {U : Set Y} (hU : IsOpen U) {g : Y → Z} :
    ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g U ↔
      ContMDiffOn 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ (g ∘ π) (π ⁻¹' U) := by
  refine ⟨fun h ↦ h.comp H.holomorphic.contMDiffOn (mapsTo_preimage π U),?_⟩
  intro h
  have hc : ContinuousOn g U := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    apply continuousAt_through_closed_map H.proper.isClosedMap H.surjective
    rintro x rfl
    exact h.continuousOn.continuousAt ((hU.preimage H.holomorphic.continuous).mem_nhds hy)
  obtain ⟨S,σ,hS,hσ,hr,_,_⟩ := H.inverse
  apply contMDiffOn_of_countable_exception hU hc hS.countable
  intro y hy hn
  have hx : σ y ∈ π ⁻¹' U := by rwa [mem_preimage,hr _ hn]
  have h₁ := h.contMDiffAt ((hU.preimage H.holomorphic.continuous).mem_nhds hx)
  have h₂ := h₁.comp y (hσ ⟨y,hn⟩).contMDiffAt
  apply (h₂.mdifferentiableAt (by simp)).congr_of_eventuallyEq
  filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hn] with z hz
  simp only [comp_apply,hr _ hz]

theorem contMDiff_iff {g : Y → Z} :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g ↔ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ (g ∘ π) := by
  simpa only [preimage_univ,contMDiffOn_univ] using H.contMDiffOn_iff (g := g) isOpen_univ

theorem existsUnique_descend {u : X → Z} (hu : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ u)
    (h : ∀ x x', π x = π x' → u x = u x') :
    ∃! g : Y → Z, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g ∧ g ∘ π = u := by
  obtain ⟨s,hs⟩ := H.surjective.hasRightInverse
  have hg : (u ∘ s) ∘ π = u := funext fun x ↦ h _ _ (hs (π x))
  exact ⟨u ∘ s,⟨H.contMDiff_iff.mpr (hg.symm ▸ hu),hg⟩,fun g h' ↦
    H.surjective.injective_comp_right (h'.2.trans hg.symm)⟩

end IsModificationOffFinite

end ComplexGeometry
