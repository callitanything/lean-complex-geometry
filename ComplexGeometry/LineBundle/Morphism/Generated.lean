module

public import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.LineBundle.Morphism.Iso

/-!
# Testing a multiplier on sections generating at each point
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module

variable {E M : Type*} {ι μ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {H : LineCocycle E M μ}

/-- Each point may have a different test section. The prescribed products
are global sections of the target. -/
theorem mem_hom_of_generating_sections (a : M → ℂ)
    (h : ∀ x, ∃ (s : L.sections) (u : H.sections), s.val x ≠ 0 ∧ ∀ y, a y * s.val y = u.val y) :
    a ∈ (L.homLine H).sections := by
  apply (L.mem_hom_iff_at_index H).mpr
  intro x
  obtain ⟨s,u,hs,he⟩ := h x
  have h₁ := H.mem_sections_iff_at_index.mp u.property x
  have h₂ := L.mem_sections_iff_at_index.mp s.property x
  have hn : L.coeff s.val (L.indexAt x) x ≠ 0 := by rwa [coeff_indexAt]
  apply (h₁.div₀ h₂ hn).congr_of_eventuallyEq
  filter_upwards [(isOpen_nonzero s).mem_nhds hs] with y hy
  change s.val y ≠ 0 at hy
  simp only [Pi.div_apply, coeff, ← he y]
  rw [← mul_assoc,mul_div_mul_right _ _ hy]

end ComplexGeometry.LineCocycle
