module

public import ComplexGeometry.Surface.ProjectivePlane.CoordinatePair
public import ComplexGeometry.Curve.Sphere.Inversion
public import Mathlib.Analysis.InnerProductSpace.Basic
import ComplexGeometry.Surface.ProjectivePlane.Atlas

/-!
# Lines through the first coordinate point, including the point at infinity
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

/-- Pivot one gives [z:1:c] and pivot two gives [z:c:1]. The missing
point on either affine line is the center of the pencil. -/
def pencilLine (z : RiemannSphere) : X :=
  z.elim (pencilCenter e) fun w ↦ e.symm ((affine i.succ).symm (w,c))

@[simp] theorem pencilLine_infinity :
    pencilLine e i c RiemannSphere.infinity = pencilCenter e := rfl

theorem image_pencilLine_coe (z : ℂ) :
    e (pencilLine e i c ↑z) = (affine i.succ).symm (z,c) := e.apply_symm_apply _

theorem pivot_pencilLine_coe (z : ℂ) :
    (coordinate e i.succ).val (pencilLine e i c ↑z) ≠ 0 := by
  rw [coordinate_ne_zero_iff,image_pencilLine_coe]
  exact (affine _).map_target (by simp)

theorem pencilLine_coe_ne (z : ℂ) : pencilLine e i c ↑z ≠ pencilCenter e := by
  intro h
  have hn := pivot_pencilLine_coe e i c z
  rw [h,coordinate_at_center] at hn
  exact Fin.succ_ne_zero i hn

theorem injective_pencilLine : Injective (pencilLine e i c) := by
  intro x y h
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z => exact (pencilLine_coe_ne e i c z h.symm).elim
  | coe z =>
    induction y using OnePoint.rec with
    | infty => exact (pencilLine_coe_ne e i c z h).elim
    | coe w =>
      have h' : e (pencilLine e i c ↑z) = e (pencilLine e i c ↑w) := congrArg e h
      rw [image_pencilLine_coe,image_pencilLine_coe] at h'
      have hh := (affine i.succ).symm.injOn (by simp : (z,c) ∈ (affine i.succ).target)
        (by simp : (w,c) ∈ (affine i.succ).target) h'
      exact congrArg (fun a : ℂ ↦ (a : RiemannSphere)) (congrArg Prod.fst hh)

/-- The direction in the chart at the common center. -/
def direction (t : ℂ) : ℂ × ℂ := if i = 0 then (t,c * t) else (c * t,t)

theorem pencilLine_chart_zero {z : ℂ} (hz : z ≠ 0) :
    pencilLine e i c ↑z = e.symm ((affine 0).symm (direction i c z⁻¹)) := by
  have hs : (affine i.succ).symm (z,c) ∈ (affine 0).source := by
    rw [affine_symm,mem_affine_source]
    fin_cases i <;> simpa [normalized] using hz
  have hd : affine 0 ((affine i.succ).symm (z,c)) = direction i c z⁻¹ := by
    rw [affine_change]
    fin_cases i <;> simp [direction,ratios,normalized,div_eq_mul_inv]
  rw [← hd,(affine 0).left_inv hs]
  rfl

end ComplexGeometry.ProjectivePlane
