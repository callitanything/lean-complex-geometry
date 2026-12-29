module

public import ComplexGeometry.Surface.ProjectivePlane.PencilLines

/-!
# The affine part of each pencil line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  (i : Fin 2) (c : ℂ)

theorem mem_pencilLine_iff {x : X} (hx : x ≠ pencilCentre e) :
    x ∈ range (pencilLine e i c) ↔
      (coordinate e i.succ).val x ≠ 0 ∧ (affine i.succ (e x)).2 = c := by
  constructor
  · rintro ⟨z,rfl⟩
    induction z using OnePoint.rec with
    | infty => exact (hx rfl).elim
    | coe w =>
      refine ⟨pivot_pencilLine_coe e i c w,?_⟩
      rw [image_pencilLine_coe,(affine i.succ).right_inv (by simp)]
  · rintro ⟨hp,hs⟩
    refine ⟨↑(affine i.succ (e x)).1,?_⟩
    have hh : ((affine i.succ (e x)).1,c) = affine i.succ (e x) :=
      Prod.ext rfl hs.symm
    apply e.injective
    change e (pencilLine e i c _) = e x
    rw [image_pencilLine_coe,hh,(affine i.succ).left_inv ((coordinate_ne_zero_iff e _ _).mp hp)]

theorem mem_pencilLine_finite {x : X} (hx : x ≠ pencilCentre e) :
    x ∈ range (pencilLine e 1 c) ↔ (coordinate e 2).val x ≠ 0 ∧
      (coordinate e 1).val x / (coordinate e 2).val x = c := by
  rw [mem_pencilLine_iff e 1 c hx,coordinate_ratio]
  rfl

theorem mem_pencilLine_infinity {x : X} (hx : x ≠ pencilCentre e) :
    x ∈ range (pencilLine e 0 0) ↔ (coordinate e 2).val x = 0 := by
  rw [mem_pencilLine_iff e 0 0 hx]
  change (coordinate e 1).val x ≠ 0 ∧ (e x).rep 2 / (e x).rep 1 = 0 ↔ _
  rw [← coordinate_ratio]
  constructor
  · exact fun ⟨h,hz⟩ ↦ (div_eq_zero_iff.mp hz).resolve_right h
  intro h
  exact ⟨fun hz ↦ hx ((coordinate_common_iff e x).mp ⟨hz,h⟩),by rw [h,zero_div]⟩

end ComplexGeometry.ProjectivePlane
