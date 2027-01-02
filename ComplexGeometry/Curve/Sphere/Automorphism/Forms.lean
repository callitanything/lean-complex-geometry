module

import ComplexGeometry.Curve.Sphere.LineBundle.Picard
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.Surface.Intersection.Local.IntersectionAlgebra
import ComplexGeometry.Curve.Degree.DegreeOneZero

/-!
# The two coordinates of a hyperplane section and the determinant criterion
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

open LineCocycle

theorem eq_linearForm (s : hyperplane.sections) :
    s = linearForm (s.val infinity) (s.val ↑(0 : ℂ)) := by
  let t := s - linearForm (s.val infinity) (s.val ↑(0 : ℂ))
  have hi : t.val infinity = 0 := by simp [t]
  have hz : t.val ↑(0 : ℂ) = 0 := by simp [t]
  apply sub_eq_zero.mp
  by_contra hn
  exact (isPointSection_of_degree_one degree_hyperplane hn hi).away
    ↑(0 : ℂ) (by simp [infinity]) hz

theorem commonZeros_linearForm_eq_empty_iff (a b c d : ℂ) :
    commonZeros (linearForm a b) (linearForm c d) = ∅ ↔ a * d - b * c ≠ 0 := by
  constructor
  · intro h he
    have hn (z) (hu : (linearForm a b).val z = 0) (hv : (linearForm c d).val z = 0) :
        False := by
      have hz : z ∈ commonZeros (linearForm a b) (linearForm c d) := ⟨hu,hv⟩
      rw [h] at hz
      exact hz.elim
    by_cases ha : a = 0
    · by_cases hc : c = 0
      · exact hn infinity (by simpa) (by simpa)
      have hb : b = 0 := (mul_eq_zero.mp (by linear_combination -he + d * ha : b*c = 0)).resolve_right hc
      exact hn ↑(-d/c) (by simp [ha,hb]) (by simp [mul_div_cancel₀ _ hc])
    refine hn ↑(-b/a) (by simp [mul_div_cancel₀ _ ha]) ?_
    rw [linearForm_coe]
    field_simp
    linear_combination he
  · intro h
    apply Set.eq_empty_of_forall_notMem
    intro z hz
    have h₁ : (linearForm a b).val z = 0 := hz.1
    have h₂ : (linearForm c d).val z = 0 := hz.2
    apply h
    induction z using OnePoint.rec with
    | infty =>
      change (linearForm a b).val infinity = 0 at h₁
      change (linearForm c d).val infinity = 0 at h₂
      rw [linearForm_infinity] at h₁ h₂
      simp [h₁,h₂]
    | coe z =>
      rw [linearForm_coe] at h₁ h₂
      linear_combination a * h₂ - c * h₁

end ComplexGeometry.RiemannSphere
