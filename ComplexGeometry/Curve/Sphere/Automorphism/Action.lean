module

import ComplexGeometry.Curve.Sphere.Automorphism.Pullback
public import ComplexGeometry.Curve.Sphere.Automorphism.Coordinates
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear
import ComplexGeometry.Curve.Sphere.Automorphism.Forms

/-!
# Matrix action on homogeneous coordinates of the Riemann sphere
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {a b c d : ℂ} (h : a * d - b * c ≠ 0)

theorem fractionalLinear_coordinates (z : RiemannSphere) :
    HasHomogeneousCoordinates (fractionalLinear a b c d h z)
      ((linearForm a b).val z) ((linearForm c d).val z) := by
  by_cases hz : (linearForm c d).val z = 0
  · rw [(fractionalLinear_eq_infinity_iff h z).mpr hz]
    have hn := numerator_ne_zero_of_denominator_zero (linearForm a b) (linearForm c d)
      ((commonZeros_linearForm_eq_empty_iff a b c d).mpr h) hz
    exact ⟨_,hn,by simp,by simp [hz]⟩
  have hf := pencilMap_finite (linearForm a b) (linearForm c d)
    ((commonZeros_linearForm_eq_empty_iff a b c d).mpr h) hz
  unfold fractionalLinear
  rw [hf]
  exact ⟨_,hz,by simp [mul_div_cancel₀ _ hz],by simp⟩

theorem HasHomogeneousCoordinates.fractionalLinear_apply {z : RiemannSphere} {x y : ℂ}
    (hx : HasHomogeneousCoordinates z x y) :
    HasHomogeneousCoordinates (fractionalLinear a b c d h z) (a*x+b*y) (c*x+d*y) := by
  obtain ⟨r,hr,rfl,rfl⟩ := hx
  have hh (u v : ℂ) :
      u * (r * (linearForm 1 0).val z) + v * (r * (linearForm 0 1).val z) =
        r * (linearForm u v).val z := by
    induction z using OnePoint.rec with
    | infty => simp [mul_comm]
    | coe w => simp; ring
  rw [hh,hh]
  exact (fractionalLinear_coordinates h z).scale hr

theorem fractionalLinear_comp {u v w t : ℂ} (k : u*t-v*w ≠ 0) :
    ∃ l : (a*u+b*w)*(c*v+d*t)-(a*v+b*t)*(c*u+d*w) ≠ 0,
      fractionalLinear a b c d h ∘ fractionalLinear u v w t k =
        fractionalLinear (a*u+b*w) (a*v+b*t) (c*u+d*w) (c*v+d*t) l := by
  apply fractionalLinear_of_linearForms
  intro z
  have he (i j : ℂ) :
      (linearForm (i*u+j*w) (i*v+j*t)).val z =
        i * (linearForm u v).val z + j * (linearForm w t).val z := by
    induction z using OnePoint.rec with
    | infty => simp
    | coe x => simp; ring
  rw [he,he]
  exact (fractionalLinear_coordinates k z).fractionalLinear_apply h

end ComplexGeometry.RiemannSphere
