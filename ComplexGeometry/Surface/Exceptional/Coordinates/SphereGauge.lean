module

import ComplexGeometry.Curve.Sphere.Transition
import ComplexGeometry.Analysis.Removable.RemovableBound
public import ComplexGeometry.Analysis.Cousin.GrowthPartition
public import ComplexGeometry.Curve.Sphere.LineBundle.LinearForm
public import ComplexGeometry.LineBundle.Section.Operations
public import ComplexGeometry.Manifold.Chart.ChartDifferential

/-!
# The two affine factors of the tangent and normal coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

namespace ExceptionalNeighborhood

open ProjectiveGrowth

def alongScale (a : RiemannSphere) (z : ℂ) : ℂ := a.elim (-(z ^ 2)) (fun _ ↦ 1)

def transverseScale (a : RiemannSphere) (z : ℂ) : ℂ := a.elim z (fun _ ↦ 1)

variable {a : RiemannSphere} {z : ℂ}

theorem analytic_alongScale (a : RiemannSphere) (z : ℂ) :
    AnalyticAt ℂ (alongScale a) z := by
  induction a using OnePoint.rec with
  | infty => exact (analyticAt_id.pow 2).neg
  | coe u => exact analyticAt_const

theorem analytic_transverseScale (a : RiemannSphere) (z : ℂ) :
    AnalyticAt ℂ (transverseScale a) z := by
  induction a using OnePoint.rec with
  | infty => exact analyticAt_id
  | coe u => exact analyticAt_const

theorem nonzero_transverseScale (ha : (↑z : RiemannSphere) ∈ (chartAt ℂ a).source) :
    transverseScale a z ≠ 0 := by
  induction a using OnePoint.rec with
  | infty => simpa [transverseScale] using ha
  | coe u => exact one_ne_zero

theorem nonzero_alongScale (ha : (↑z : RiemannSphere) ∈ (chartAt ℂ a).source) :
    alongScale a z ≠ 0 := by
  induction a using OnePoint.rec with
  | infty => exact neg_ne_zero.mpr (pow_ne_zero _ (nonzero_transverseScale ha))
  | coe u => exact one_ne_zero

theorem norm_alongScale (a : RiemannSphere) (z : ℂ) :
    ‖alongScale a z‖ = ‖transverseScale a z‖ ^ 2 := by
  induction a using OnePoint.rec <;> simp [alongScale,transverseScale,norm_pow]

theorem norm_transverseScale (a : RiemannSphere) (z : ℂ) :
    ‖transverseScale a z‖ ≤ weight z := by
  induction a using OnePoint.rec with
  | infty => exact norm_le_weight _
  | coe u => simpa [transverseScale] using one_le_weight z

theorem weight_in_chart (ha : (↑z : RiemannSphere) ∈ (chartAt ℂ a).source) :
    weight z = weight (chartAt ℂ a ↑z) * ‖transverseScale a z‖ := by
  induction a using OnePoint.rec with
  | infty =>
    have hz : z ≠ 0 := nonzero_transverseScale ha
    simp only [chartAt_infinity,atInfinity_coe]
    change weight z = weight z⁻¹ * ‖z‖
    rw [mul_comm,weight_inv hz]
  | coe u => simp [transverseScale]

theorem tangent_factor (ha : (↑z : RiemannSphere) ∈ (chartAt ℂ a).source) :
    (preferredToChart ha).symm 1 = alongScale a z := by
  change (preferredToChart ha).symm.toLinearMap 1 = _
  rw [← LinearMap.det_ring]
  change transition ℂ (↑z : RiemannSphere) a ↑z = _
  induction a using OnePoint.rec with
  | infty => exact transition_infinity z (nonzero_transverseScale ha)
  | coe u => exact transition_affine z u z

theorem normal_factor (ha : (↑z : RiemannSphere) ∈ hyperplane.domain a) :
    (hyperplane.power (-1)).factor (↑z : RiemannSphere) a ↑z = transverseScale a z := by
  change hyperplane.factor (↑z : RiemannSphere) a ↑z ^ (-1 : ℤ) = _
  have he : hyperplane.factor (↑z : RiemannSphere) a ↑z =
      hyperplane.coeff (formValue 0 1) a ↑z := by
    simp [LineCocycle.coeff,formValue]
    rfl
  rw [he,zpow_neg_one]
  induction a using OnePoint.rec with
  | infty => simp [coeff_formValue_infinity _ _ ha,transverseScale]
  | coe u => simp [coeff_formValue_finite _ _ _ ha,transverseScale,formValue]

end ExceptionalNeighborhood

end ComplexGeometry
