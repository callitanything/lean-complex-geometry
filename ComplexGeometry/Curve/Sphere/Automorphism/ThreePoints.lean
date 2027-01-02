module

import ComplexGeometry.Curve.Sphere.Automorphism.Pullback
public import ComplexGeometry.Curve.Sphere.Automorphism.Coordinates
public import ComplexGeometry.Curve.Sphere.Automorphism.FractionalLinear

/-!
# A projective linear representative from three images
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

/-- Lift the images of infinity, zero and one independently. Two
determinants rescale the first two columns to a common representative. -/
theorem fractionalLinear_of_three_points
    (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) {a b c d x y : ℂ}
    (hi : HasHomogeneousCoordinates (f infinity) a c)
    (hz : HasHomogeneousCoordinates (f ↑(0 : ℂ)) b d)
    (ho : HasHomogeneousCoordinates (f ↑(1 : ℂ)) x y) :
    let r := x * d - b * y
    let s := a * y - x * c
    ∃ h : (r*a) * (s*d) - (s*b) * (r*c) ≠ 0,
      (f : RiemannSphere → RiemannSphere) = fractionalLinear (r*a) (s*b) (r*c) (s*d) h := by
  obtain ⟨A,B,C,D,hf⟩ := exists_linearForms_of_equiv f
  obtain ⟨hd,_⟩ := fractionalLinear_of_linearForms (f := f) hf
  obtain ⟨u,hu,ha,hc⟩ := hi.exists_scale (hf infinity)
  obtain ⟨v,hv,hb,hD⟩ := hz.exists_scale (hf ↑(0 : ℂ))
  obtain ⟨w,hw,hx,hy⟩ := ho.exists_scale (hf ↑(1 : ℂ))
  simp only [linearForm_infinity,linearForm_coe,mul_zero,zero_add,mul_one] at ha hb hc hD hx hy
  let k := u * v * w * (A * D - B * C)
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hu hv) hw) hd
  have hr : (x*d-b*y)*u = k := by rw [hx,hD,hb,hy]; unfold k; ring
  have hs : (a*y-x*c)*v = k := by rw [ha,hy,hx,hc]; unfold k; ring
  dsimp only
  apply fractionalLinear_of_linearForms (f := f)
  intro z
  rw [show (x*d-b*y)*a = k*A by rw [ha,← mul_assoc,hr],
    show (a*y-x*c)*b = k*B by rw [hb,← mul_assoc,hs],
    show (x*d-b*y)*c = k*C by rw [hc,← mul_assoc,hr],
    show (a*y-x*c)*d = k*D by rw [hD,← mul_assoc,hs],
    linearForm_scale_apply,linearForm_scale_apply]
  exact (hf z).scale hk

end ComplexGeometry.RiemannSphere
