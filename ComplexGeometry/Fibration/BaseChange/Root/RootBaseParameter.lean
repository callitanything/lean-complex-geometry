module

import ComplexGeometry.LineBundle.Root.Cover.ConnectedRootCover
import ComplexGeometry.Topology.Map.Compact.ProperImage
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Connected root covers for a proper open map in a base coordinate
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [FiniteDimensional ℂ E] [ConnectedSpace M]
  {B : Type} [TopologicalSpace B] {p : M → B}
  (hp : IsProperMap p) (ho : IsOpenMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  {t : B → ℂ} (ht : Topology.IsOpenEmbedding t) {b : B} (hb : t b = 0)

include hp ho hc ht hb

theorem connected_of_base_parameter (D : RootPresentation E (t ∘ p)) :
    ConnectedSpace D.Cover ∧ IsConnected (D.projection ⁻¹' (p ⁻¹' {b})) ∧
    D.parameter ⁻¹' {0} = D.projection ⁻¹' (p ⁻¹' {b}) := by
  have hpre (z : ℂ) : IsPreconnected ((t ∘ p) ⁻¹' {z}) := by
    by_cases hz : z ∈ Set.range t
    · obtain ⟨c, rfl⟩ := hz
      have he : (t ∘ p) ⁻¹' {t c} = p ⁻¹' {c} := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
        exact ht.injective.eq_iff
      rw [he]
      exact (hc c).isPreconnected
    · have he : (t ∘ p) ⁻¹' {z} = ∅ := by
        ext x
        simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, mem_empty_iff_false,
          iff_false]
        intro h
        exact hz ⟨p x, h⟩
      rw [he]
      exact isPreconnected_empty
  have hopen : IsOpenMap (t ∘ p) := ht.isOpenMap.comp ho
  have hproper : IsProperMap (Set.rangeFactorization (t ∘ p)) :=
    isProperMap_rangeFactorization_comp hp ht.isEmbedding
  have hzero : ∃ x, (t ∘ p) x = 0 := by
    obtain ⟨x, hx⟩ := (hc b).nonempty
    exact ⟨x, by change t (p x) = 0; rw [show p x = b from hx, hb]⟩
  have he : (t ∘ p) ⁻¹' {0} = p ⁻¹' {b} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff, Function.comp_apply]
    rw [← hb]
    exact ht.injective.eq_iff
  refine ⟨D.connectedSpace (fun z _ ↦ hpre z) hopen hproper hzero, ?_, ?_⟩
  · simpa only [he] using D.isConnected_preimage_zero (fun z _ ↦ hpre z) hopen hproper hzero
  · simpa only [he] using D.preimage_zero

end RootPresentation

end ComplexGeometry
