module

import ComplexGeometry.LineBundle.Root.Component.ComponentImage
import ComplexGeometry.Fibration.BaseChange.Root.RootBaseParameter
import ComplexGeometry.LineBundle.Root.Cover.IrreducibleRoot
import ComplexGeometry.Fibration.Curve.CurveSurjection
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.Fibration.RegularFiber.FiberHypersurface

/-!
# A connected unramified cover with reduced central fiber for a map to a coordinate domain
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hp hpr hc

theorem exists_rootPresentation_of_coordinate [ConnectedSpace M] [Nontrivial B]
    (b : B) (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b}))
    {t : B → ℂ} (ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ t)
    (he : Topology.IsOpenEmbedding t) (hb : t b = 0) :
    ∃ D : RootPresentation E (t ∘ p), D.IsReduced ∧ ConnectedSpace D.Cover ∧
      IsConnected (D.parameter ⁻¹' {0}) ∧ D.parameter ⁻¹' {0} = D.projection ⁻¹' (p ⁻¹' {b}) ∧
      ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), D.projection '' S = p ⁻¹' {b} := by
  have hs : Surjective p := by
    intro c
    obtain ⟨x, hx⟩ := (hc c).nonempty
    exact ⟨x, hx⟩
  have ho : IsOpenMap p := isOpenMap_of_surjective_to_curve hp hs
  have hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ (t ∘ p) := ht.comp hp
  have hzero : (t ∘ p) ⁻¹' {0} = p ⁻¹' {b} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
    rw [← hb]
    exact he.injective.eq_iff
  have hn : ∃ x, (t ∘ p) x ≠ 0 := by
    obtain ⟨c, hcne⟩ := exists_ne b
    obtain ⟨x, hx⟩ := hs c
    refine ⟨x, ?_⟩
    intro h
    apply hcne
    apply he.injective
    change t (p x) = 0 at h
    rw [← hx, h, hb]
  have hi' : IsIrreducibleAnalyticSubset E ((t ∘ p) ⁻¹' {0}) := by
    simpa only [hzero] using hi
  obtain ⟨D, hD⟩ := exists_reduced_rootPresentation hf hn hi'
  obtain ⟨hconn, hfiber, heq⟩ := D.connected_of_base_parameter hpr ho hc he hb
  refine ⟨D, hD, hconn, ?_, heq, ?_⟩
  · rw [heq]
    exact hfiber
  · intro S hS
    have hZ := isAnalyticHypersurface_fiber hf hn
    simpa only [hzero] using D.image_component_parameter hZ hi' hS

end ComplexGeometry
