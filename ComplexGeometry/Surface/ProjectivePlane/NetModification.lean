module

import ComplexGeometry.Surface.ProjectivePlane.FiniteNetFiber
import ComplexGeometry.Surface.Divisor.Component.ModificationCriterion
public import ComplexGeometry.Manifold.Modification.FiniteCenterModification
public import ComplexGeometry.Surface.Intersection.Pairing.LineIntersection
public import ComplexGeometry.Surface.ProjectivePlane.ThreeSections
import ComplexGeometry.Surface.ProjectivePlane.NetEquations
import ComplexGeometry.Surface.ProjectivePlane.NetNonzero

/-!
# The map of a generated net of square one is a modification
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] (e : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

theorem isModificationOffFinite_threeSectionMap (hu : H.intersectionNumber d H = 1) :
    IsModificationOffFinite E (e.symm ∘ threeSectionMap b h) := by
  have hi : Injective (affine 0).symm := fun _ _ hz ↦
    (affine 0).symm.injOn (mem_univ _) (mem_univ _) hz
  let : Infinite Y := Infinite.of_injective _ (e.symm.injective.comp hi)
  have hn : H.intersectionNumber d H ≠ 0 := by omega
  have hf (y : Y) : (e.symm ∘ threeSectionMap b h) ⁻¹' {y} =
      threeSectionMap b h ⁻¹' {e y} := by
    ext x
    change e.symm (threeSectionMap b h x) = y ↔ threeSectionMap b h x = e y
    exact e.symm_apply_eq
  refine isModificationOffFinite_of_fiber_equations (H := H)
    (e.symm.contMDiff.comp (contMDiff_threeSectionMap b h)) d
    (e.symm.surjective.comp (surjective_threeSectionMap_of_ne_zero b h hn)) ?_ ?_
  · intro y
    obtain ⟨i,hy⟩ := exists_mem_patch (e y)
    exact ⟨_,_,net_equation_ne_zero b h hn i _, (hf y).trans (threeSectionMap_fiber b h hy)⟩
  intro y hfin
  rw [hf] at hfin
  obtain ⟨x,hx,hl⟩ := regular_singleton_of_finite_threeSectionMap_fiber b h hu (e y) hfin
  exact ⟨x,(hf y).trans hx,hl.comp _ _ (e.symm.isLocalDiffeomorph _)⟩

end ComplexGeometry.LineCocycle
