module

public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import ComplexGeometry.LineBundle.Section.Trivial

/-!
# Restricting ambient frames to the underlying set
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {Z : Set X}
  {ι : Type*} {L : LineCocycle E X ι}

theorem isSectionAlong_of_locally {w : X → ℂ}
    (h : ∀ x ∈ Z, ∃ (U : Opens X), x ∈ U ∧ w ∘ (Subtype.val : U → X) ∈ L.sectionsOn U) :
    L.IsSectionAlong Z w := by
  intro x hx
  obtain ⟨U,hU,hu⟩ := h x hx
  let z : U := ⟨x,hU⟩
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (L.coeff w (L.indexAt x) ∘ Subtype.val) z :=
    (L.restrict U).mem_sections_iff_at_index.mp hu z
  exact ⟨_,contMDiffAt_subtype_iff.mp hf,Eventually.of_forall fun _ _ ↦ rfl⟩

theorem exists_isSectionAlong_of_isTrivial {U : Opens X} (hU : Z ⊆ U)
    (h : (L.restrict U).IsTrivial) :
    ∃ w : X → ℂ, L.IsSectionAlong Z w ∧ ∀ x ∈ Z, w x ≠ 0 := by
  classical
  obtain ⟨s,hs⟩ := h
  let w := fun x ↦ if hx : x ∈ U then s.val ⟨x,hx⟩ else 0
  have he : w ∘ (Subtype.val : U → X) = s.val := funext fun x ↦ dite_eq_left x.property
  refine ⟨w,isSectionAlong_of_locally (fun x hx ↦ ⟨U,hU hx,?_⟩),?_⟩
  · rw [he]
    exact s.property
  · intro x hx
    exact (dite_eq_left (hU hx)).trans_ne (hs ⟨x,hU hx⟩)

end LineCocycle

end ComplexGeometry
