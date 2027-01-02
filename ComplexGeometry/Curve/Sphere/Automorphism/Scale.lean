module

import ComplexGeometry.Curve.Sphere.Automorphism.Action
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear
import ComplexGeometry.Curve.Sphere.Automorphism.Pullback

/-!
# The scalar ambiguity of a projective matrix representative
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

variable {a b c d : ℂ} (h : a * d - b * c ≠ 0) {u v w t : ℂ} (k : u * t - v * w ≠ 0)

theorem fractionalLinear_eq_iff :
    fractionalLinear u v w t k = fractionalLinear a b c d h ↔
      ∃ r : ℂ, r ≠ 0 ∧ u = r*a ∧ v = r*b ∧ w = r*c ∧ t = r*d := by
  constructor
  · intro he
    have hs (z : RiemannSphere) := fractionalLinear_coordinates k z
    rw [he] at hs
    obtain ⟨r,_,hu,hw⟩ := (hs infinity).exists_scale (fractionalLinear_coordinates h infinity)
    obtain ⟨s,_,hv,ht⟩ := (hs ↑(0 : ℂ)).exists_scale (fractionalLinear_coordinates h _)
    obtain ⟨l,hl,hx,hy⟩ := (hs ↑(1 : ℂ)).exists_scale (fractionalLinear_coordinates h _)
    simp only [linearForm_infinity,linearForm_coe,mul_zero,zero_add,mul_one] at hu hw hv ht hx hy
    rw [hu,hv] at hx
    rw [hw,ht] at hy
    have hr : r = l := sub_eq_zero.mp ((mul_eq_zero.mp (show (r-l)*(a*d-b*c) = 0 by
      linear_combination d*hx - b*hy)).resolve_right h)
    have hq : s = l := sub_eq_zero.mp ((mul_eq_zero.mp (show (s-l)*(a*d-b*c) = 0 by
      linear_combination a*hy - c*hx)).resolve_right h)
    subst r
    subst s
    exact ⟨l,hl,hu,hv,hw,ht⟩
  · rintro ⟨r,hr,rfl,rfl,rfl,rfl⟩
    symm
    suffices hh : ∃ m : (r*a)*(r*d)-(r*b)*(r*c) ≠ 0,
        fractionalLinear a b c d h = fractionalLinear (r*a) (r*b) (r*c) (r*d) m from
      hh.choose_spec
    apply fractionalLinear_of_linearForms
    intro z
    rw [linearForm_scale_apply,linearForm_scale_apply]
    exact (fractionalLinear_coordinates h z).scale hr

end ComplexGeometry.RiemannSphere
