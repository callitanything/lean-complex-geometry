module

import ComplexGeometry.Analysis.HalfPlane.ContinuousLog
public import ComplexGeometry.LineBundle.Continuous.ContinuousFrame
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
import ComplexGeometry.LineBundle.Picard.Order

/-!
# Continuous nontriviality of the nonzero powers of the hyperplane line
-/

public section

open Function Filter Set TopologicalSpace
open scoped Topology ContDiff Manifold

namespace ComplexGeometry.RiemannSphere

open CurveDivisor LineCocycle Function.locallyFinsuppWithin

theorem coe_mem_hyperplane_domain (a z : ℂ) :
    (↑z : RiemannSphere) ∈ hyperplane.domain ↑a := by
  refine ⟨OnePoint.coe_ne_infty z,mem_interior_iff_mem_nhds.mpr ?_⟩
  have ho : IsOpen ({infinity}ᶜ : Set RiemannSphere) := OnePoint.isClosed_infty.isOpen_compl
  filter_upwards [ho.mem_nhds (OnePoint.coe_ne_infty z)] with x hx
  exact Or.inr (by simp [infinityDivisor,single_apply,show x ≠ infinity from hx])

theorem reciprocal_mem_hyperplane_domain (z : ℂ) :
    reciprocal ↑z ∈ hyperplane.domain infinity := by
  refine ⟨atInfinity.map_target (show z ∈ atInfinity.target by simp),
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun x ↦ ?_)⟩
  by_cases h : x = infinity
  · exact Or.inl h
  · exact Or.inr (by simp [infinityDivisor,single_apply,h])

theorem power_coeff_finite (n : ℤ) (s : RiemannSphere → ℂ) (a z : ℂ) :
    (hyperplane.power n).coeff s ↑a ↑z = s ↑z := by
  have h := coeff_formValue_finite 0 1 a (coe_mem_hyperplane_domain a z)
  simp [LineCocycle.coeff,formValue] at h
  change hyperplane.factor (hyperplane.indexAt ↑z) ↑a ↑z ^ n * s ↑z = _
  rw [h,one_zpow,one_mul]

theorem power_coeff_reciprocal (n : ℤ) (s : RiemannSphere → ℂ) {z : ℂ} (hz : z ≠ 0) :
    (hyperplane.power n).coeff s infinity (reciprocal ↑(z⁻¹)) = (z⁻¹) ^ n * s ↑z := by
  have he : reciprocal ↑(z⁻¹) = (↑z : RiemannSphere) := by
    rw [reciprocal_coe (inv_ne_zero hz),inv_inv]
  have hm := reciprocal_mem_hyperplane_domain (z⁻¹)
  rw [he] at hm ⊢
  have h := coeff_formValue_infinity 0 1 hm
  simp [LineCocycle.coeff,formValue] at h
  change hyperplane.factor (hyperplane.indexAt ↑z) infinity ↑z ^ n * s ↑z = _
  rw [h]

theorem isContinuouslyTrivial_hyperplane_power_iff (n : ℤ) :
    (hyperplane.power n).IsContinuouslyTrivial ↔ n = 0 := by
  constructor
  · rintro ⟨s,hn,hc⟩
    let g := (hyperplane.power n).coeff s infinity
    have hg : Continuous (fun z : ℂ ↦ g (reciprocal ↑z)) :=
      (hc infinity).comp_continuous (continuous_reciprocal.comp OnePoint.continuous_coe)
        reciprocal_mem_hyperplane_domain
    have hf : Continuous (fun z : ℂ ↦ s ↑z) := by
      have h := (hc (↑(0 : ℂ))).comp_continuous OnePoint.continuous_coe
        (coe_mem_hyperplane_domain 0)
      exact h.congr (fun z ↦ power_coeff_finite n s 0 z)
    have hgn (z : ℂ) : g (reciprocal ↑z) ≠ 0 :=
      ((hyperplane.power n).coeff_eq_zero_iff s (reciprocal_mem_hyperplane_domain z)).not.mpr (hn _)
    exact exponent_eq_zero_of_continuous_split hf hg (fun _ ↦ hn _) hgn
      (fun _ hz ↦ power_coeff_reciprocal n s hz)
  · rintro rfl
    exact (hyperplane.isTrivial_power_iff 0 |>.mpr (dvd_zero _)).isContinuouslyTrivial

end ComplexGeometry.RiemannSphere
