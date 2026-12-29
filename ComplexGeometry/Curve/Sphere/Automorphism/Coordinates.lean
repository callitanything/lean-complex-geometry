module

public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear

/-!
# Homogeneous coordinates and common scaling on the projective line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

/-- A nonzero pair representing a point, with the numerator first. -/
def HasHomogeneousCoordinates (z : RiemannSphere) (u v : ℂ) : Prop :=
  ∃ r : ℂ, r ≠ 0 ∧ u = r * (linearForm 1 0).val z ∧ v = r * (linearForm 0 1).val z

theorem HasHomogeneousCoordinates.exists_scale {z : RiemannSphere} {u v x y : ℂ}
    (h : HasHomogeneousCoordinates z u v) (h' : HasHomogeneousCoordinates z x y) :
    ∃ r : ℂ, r ≠ 0 ∧ u = r * x ∧ v = r * y := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  obtain ⟨b,hb,rfl,rfl⟩ := h'
  exact ⟨a / b,div_ne_zero ha hb,by rw [← mul_assoc,div_mul_cancel₀ _ hb],
    by rw [← mul_assoc,div_mul_cancel₀ _ hb]⟩

theorem HasHomogeneousCoordinates.scale {z : RiemannSphere} {u v r : ℂ}
    (h : HasHomogeneousCoordinates z u v) (hr : r ≠ 0) :
    HasHomogeneousCoordinates z (r*u) (r*v) := by
  obtain ⟨a,ha,rfl,rfl⟩ := h
  exact ⟨r*a,mul_ne_zero hr ha,mul_assoc _ _ _ |>.symm,mul_assoc _ _ _ |>.symm⟩

theorem linearForm_scale_apply (r a b : ℂ) (z : RiemannSphere) :
    (linearForm (r*a) (r*b)).val z = r * (linearForm a b).val z := by
  induction z using OnePoint.rec with
  | infty => simp
  | coe z => rw [linearForm_coe,linearForm_coe,mul_add,mul_assoc]

end ComplexGeometry.RiemannSphere
