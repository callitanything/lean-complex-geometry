module

import ComplexGeometry.LineBundle.Section.Ratio
public import ComplexGeometry.LineBundle.Basic
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Surface.ProjectivePlane.Atlas

/-!
# Holomorphic maps to the plane from three sections without common zeros
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
variable (s : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (s j).val x) ≠ 0)

/-- Projective coordinates in any preferred local frame. -/
def threeSectionMap (x : M) : ProjectivePlane :=
  Projectivization.mk ℂ (fun j ↦ (s j).val x) (h x)

theorem threeSectionMap_mem_affine (i : Fin 3) (x : M) :
    threeSectionMap s h x ∈ (affine i).source ↔ (s i).val x ≠ 0 :=
  mem_affine_source i _ (h x)

theorem affine_threeSectionMap (i : Fin 3) (x : M) :
    affine i (threeSectionMap s h x) = ratios i (fun j ↦ (s j).val x) :=
  affine_mk i _ (h x)

theorem threeSectionMap_in_patch (i : Fin 3) {x : M} (hx : (s i).val x ≠ 0) :
    (affine i).symm ∘ (fun y ↦ ratios i (fun j ↦ (s j).val y)) =ᶠ[𝓝 x]
      threeSectionMap s h := by
  filter_upwards [(isOpen_nonzero (s i)).mem_nhds hx] with y hy
  rw [comp_apply,← affine_threeSectionMap s h]
  exact (affine i).left_inv ((threeSectionMap_mem_affine s h i y).mpr hy)

theorem contMDiff_threeSectionMap :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap s h) := by
  intro x
  obtain ⟨i,hi⟩ := exists_mem_patch (threeSectionMap s h x)
  have hx := (threeSectionMap_mem_affine s h i x).mp hi
  have hd : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun y ↦ ratios i (fun j ↦ (s j).val y)) x :=
    (H.contMDiffAt_div (s _) (s i) hx).prodMk_space (H.contMDiffAt_div (s _) (s i) hx)
  exact (((isLocalDiffeomorph_affine_symm i) _).contMDiffAt.comp x hd).congr_of_eventuallyEq
    (threeSectionMap_in_patch s h i hx).symm

end ComplexGeometry.LineCocycle
