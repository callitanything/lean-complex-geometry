module

public import ComplexGeometry.Curve.Degree.Basic
import ComplexGeometry.Curve.Sphere.LineBundle.Dimension
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
import ComplexGeometry.Curve.Sphere.LineBundle.Canonical
import ComplexGeometry.Curve.Sphere.LineBundle.Point
import ComplexGeometry.LineBundle.Picard.Order

/-!
# The degree isomorphism for the projective line

Every holomorphic line on the sphere now has a specified power of the
hyperplane class, with no assumption of a divisor presentation.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

/-- The hyperplane line on the Riemann sphere has degree one. -/
@[simp] theorem degree_hyperplane : hyperplane.degree = 1 := by
  exact (pointSection_isPointSection infinity).degree_eq_one

theorem picardClass_eq_pow_degree {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    L.picardClass = hyperplane.picardClass ^ L.degree := by
  obtain ⟨D, hD⟩ := L.exists_divisor
  have hd : CurveDivisor.degree D = L.degree := by
    exact (degree_divisor D).symm.trans (degree_eq_of_picardClass hD)
  rw [← hD, divisor_picardClass, hd]

theorem isTrivial_iff_degree_eq_zero {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    L.IsTrivial ↔ L.degree = 0 := by
  constructor
  · exact IsTrivial.degree_eq_zero
  · intro h
    apply (picardClass_eq_one_iff L).mp
    rw [picardClass_eq_pow_degree L, h, zpow_zero]

theorem finrank_eq_degree_add_one {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    Module.finrank ℂ L.sections = (L.degree + 1).toNat := by
  exact finrank_of_picardClass (picardClass_eq_pow_degree L)

theorem degree_canonicalLine : (canonicalLine ℂ RiemannSphere).degree = -2 := by
  have h : (canonicalLine ℂ RiemannSphere).picardClass =
      (hyperplane.power (-2)).picardClass := by
    rw [picardClass_power, canonical_picardClass]
  rw [degree_eq_of_picardClass h, degree_power, degree_hyperplane]
  norm_num

/-- Degree identifies the Picard group of the sphere with the integers. -/
def degreeEquiv : PicardGroup ℂ RiemannSphere ≃* Multiplicative ℤ where
  toFun := PicardGroup.degree RiemannSphere
  invFun n := hyperplane.picardClass ^ n.toAdd
  left_inv := by
    intro a
    obtain ⟨L, rfl⟩ := PicardGroup.exists_presentation a
    exact (picardClass_eq_pow_degree L).symm
  right_inv := by
    intro n
    change (PicardGroup.degree RiemannSphere) (hyperplane.picardClass ^ n.toAdd) = n
    rw [← picardClass_power]
    change Multiplicative.ofAdd ((hyperplane.power n.toAdd).degree) = n
    rw [degree_power, degree_hyperplane, mul_one]
    rfl
  map_mul' := by
    exact (PicardGroup.degree RiemannSphere).map_mul

theorem degreeEquiv_apply {ι : Type*} (L : LineCocycle ℂ RiemannSphere ι) :
    (degreeEquiv L.picardClass).toAdd = L.degree := by
  rfl

end ComplexGeometry.RiemannSphere
