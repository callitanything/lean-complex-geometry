module

public import ComplexGeometry.Curve.Sphere.Basic
public import ComplexGeometry.Manifold.Canonical.Section.Power
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Canonical transition from the affine to the reciprocal coordinate

The multiplier is the derivative of the old coordinate as a
function of the new coordinate.
-/

public section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RiemannSphere

theorem transition_affine (a b z : ℂ) :
    transition ℂ (↑a : RiemannSphere) (↑b : RiemannSphere) (↑z : RiemannSphere) = 1 := by
  have he : transition ℂ (↑a : RiemannSphere) (↑b : RiemannSphere) (↑z : RiemannSphere) =
      transition ℂ (↑a : RiemannSphere) (↑a : RiemannSphere) (↑z : RiemannSphere) := by
    simp [transition]
  rw [he]
  apply transition_self
  simp [affine]

theorem transition_infinity (a : ℂ) {z : ℂ} (hz : z ≠ 0) :
    transition ℂ (↑a : RiemannSphere) infinity (↑z : RiemannSphere) = -(z ^ 2) := by
  have hinv : (affine ∘ atInfinity.symm) = (fun w : ℂ ↦ w⁻¹) := by
    funext w
    by_cases hw : w = 0
    · subst w; simp [atInfinity_symm, affine]
    · simp [atInfinity_symm, reciprocal_coe hw]
  have hd := (hasDerivAt_inv (inv_ne_zero hz)).hasFDerivAt.fderiv
  unfold transition
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    id_comp, chartAt_coe, chartAt_infinity, atInfinity_coe]
  change LinearMap.det (fderiv ℂ (affine ∘ atInfinity.symm) z⁻¹ : ℂ →ₗ[ℂ] ℂ) = _
  rw [hinv, hd]
  simp

end ComplexGeometry.RiemannSphere
