module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootFiberConnected
import ComplexGeometry.Topology.Map.Compact.ProperImage
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameterProper

/-!
# Fibers of a root parameter above a base coordinate
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

theorem injOn_projection_fiber {g : M → ℂ} (D : RootPresentation E g) {z : ℂ} (hz : z ≠ 0) :
    InjOn D.projection (D.parameter ⁻¹' {z}) := by
  intro r hr s hs he
  have h : z ^ D.multiplicity = g (D.projection r) :=
    (congrArg (fun u : ℂ ↦ u ^ D.multiplicity) (show D.parameter r = z from hr).symm).trans
      (D.parameter_pow r)
  exact (D.existsUnique_over_ne_zero _ _ hz h).unique ⟨rfl,hr⟩ ⟨he.symm,hs⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [T2Space M]
  {B : Type} [TopologicalSpace B] {p : M → B} {t : B → ℂ}

theorem parameter_fibers (D : RootPresentation E (t ∘ p))
    (hp : IsProperMap p) (ho : IsOpenMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (ht : Topology.IsOpenEmbedding t) :
    IsOpenMap D.parameter ∧ IsProperMap (rangeFactorization D.parameter) ∧
      ∀ z, IsPreconnected (D.parameter ⁻¹' {z}) := by
  have h := isProperMap_rangeFactorization_comp hp ht.isEmbedding
  have h' := ht.isOpenMap.comp ho
  refine ⟨D.isOpenMap_parameter h',D.isProperMap_parameter h,
    D.isPreconnected_fiber (fun z _ ↦ ?_) h' h⟩
  by_cases hz : ((t ∘ p) ⁻¹' {z}).Nonempty
  · obtain ⟨x,hx⟩ := hz
    have he : (t ∘ p) ⁻¹' {z} = p ⁻¹' {p x} := by
      ext y
      change t (p y) = z ↔ p y = p x
      rw [← show t (p x) = z from hx, ht.injective.eq_iff]
    exact he.symm ▸ (hc _).isPreconnected
  rw [Set.not_nonempty_iff_eq_empty.mp hz]
  exact isPreconnected_empty

end ComplexGeometry.RootPresentation
