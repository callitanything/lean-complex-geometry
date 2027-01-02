module

public import ComplexGeometry.Surface.ProjectivePlane.ThreeSections
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Equations of a point fiber in the plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

open Module ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
variable {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)

include h in
theorem net_pivot_ne_zero (i : Fin 3) {x : X}
    (hj : (b (i.succAbove 0)).val x = 0) (hk : (b (i.succAbove 1)).val x = 0) :
    (b i).val x ≠ 0 := by
  intro hi
  apply h x
  ext1 j
  rcases coordinate_cases i j with rfl|rfl|rfl
  · exact hi
  · exact hj
  · exact hk

theorem threeSectionMap_fiber {i : Fin 3} {p : ProjectivePlane}
    (hp : p ∈ (affine i).source) :
    threeSectionMap b h ⁻¹' {p} =
      commonZeros (b (i.succAbove 0) - (affine i p).1 • b i)
        (b (i.succAbove 1) - (affine i p).2 • b i) := by
  ext x
  change threeSectionMap b h x = p ↔
    (b (i.succAbove 0)).val x - (affine i p).1 * (b i).val x = 0 ∧
    (b (i.succAbove 1)).val x - (affine i p).2 * (b i).val x = 0
  rw [sub_eq_zero,sub_eq_zero]
  constructor
  · intro he
    have hx := (threeSectionMap_mem_affine b h i x).mp (he.symm ▸ hp)
    have hr := (affine_threeSectionMap b h i x).symm.trans (congrArg (affine i) he)
    exact ⟨(div_eq_iff hx).mp (congrArg Prod.fst hr),(div_eq_iff hx).mp (congrArg Prod.snd hr)⟩
  · rintro ⟨hj,hk⟩
    have hx : (b i).val x ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hj hk
      exact net_pivot_ne_zero b h i hj hk hz
    apply (affine i).injOn ((threeSectionMap_mem_affine b h i x).mpr hx) hp
    rw [affine_threeSectionMap]
    exact Prod.ext ((div_eq_iff hx).mpr hj) ((div_eq_iff hx).mpr hk)

end ComplexGeometry.LineCocycle
