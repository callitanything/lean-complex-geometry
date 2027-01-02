module

public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
public import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# Ratios to a frame along a compact image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module
namespace LineCocycle

variable {E F M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace F B] {i : B → M} {S : Set M}
  {κ : Type*} {K : LineCocycle E M κ} {w : M → ℂ}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i) (hs : ∀ y, i y ∈ S)

theorem IsSectionAlong.mem_sections (hw : K.IsSectionAlong univ w) : w ∈ K.sections := by
  apply K.mem_sections_iff_at_index.mpr
  intro x
  obtain ⟨a,ha,he⟩ := hw x (mem_univ _)
  exact ha.congr_of_eventuallyEq (he.mono fun _ h ↦ h (mem_univ _))

include hs in
theorem IsSectionAlong.pullback_mem_sections (hw : K.IsSectionAlong S w) :
    w ∘ i ∈ (K.pullback hi).sections :=
  ((hw.pullback hi).mono (show univ ⊆ i ⁻¹' S from fun y _ ↦ hs y)).mem_sections

variable [IsManifold 𝓘(ℂ,F) ∞ B] [CompactSpace B]

include hs in
theorem IsSectionAlong.locallyConstant_ratio
    (hw : K.IsSectionAlong S w) (hn : ∀ x ∈ S, w x ≠ 0)
    (t : (K.pullback hi).sections) :
    IsLocallyConstant (fun y ↦ t.val y / w (i y)) := by
  let u : (K.pullback hi).sections := ⟨w ∘ i,hw.pullback_mem_sections hi hs⟩
  have hd : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ) ∞ (fun y ↦ t.val y / w (i y)) := by
    intro y
    obtain ⟨g,hg,he⟩ := ((K.pullback hi).isSectionAlong_val t univ).local_div
      (u := u) (fun z _ ↦ hn _ (hs z)) y (mem_univ _)
    exact hg.congr_of_eventuallyEq (he.mono fun _ h ↦ h (mem_univ _))
  exact (hd.mdifferentiable (by simp)).isLocallyConstant

end LineCocycle

end ComplexGeometry
