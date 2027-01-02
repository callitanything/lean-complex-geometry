module

import ComplexGeometry.Surface.ProjectivePlane.Atlas
public import Mathlib.Analysis.Complex.Liouville
public import ComplexGeometry.Analysis.PuncturedSpace.Hopf
public import ComplexGeometry.Surface.ProjectivePlane.Charts

/-!
# The inverse pivot change at infinity
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

open Bornology

/-- From pivot zero to pivot one on their common domain. -/
def pivotChange (w : ℂ × ℂ) : ℂ × ℂ := (w.1⁻¹,w.2 * w.1⁻¹)

theorem contDiffAt_pivotChange {w : ℂ × ℂ} (hw : w.1 ≠ 0) :
    ContDiffAt ℂ ∞ pivotChange w := by
  have h := (contDiff_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ) (n := ∞)).contDiffAt.inv hw
  exact h.prodMk (contDiff_snd.contDiffAt.mul h)

theorem affine_symm_pivotChange {w : ℂ × ℂ} (hw : w.1 ≠ 0) :
    (affine 1).symm (pivotChange w) = (affine 0).symm w := by
  have he : affine 1 ((affine 0).symm w) = pivotChange w := by
    rw [affine_change]
    change ((1 : ℂ) / w.1, w.2 / w.1) = _
    simp [pivotChange,div_eq_mul_inv]
  rw [← he,(affine 1).left_inv]
  rw [affine_symm,mem_affine_source]
  exact hw

private def pivotDerivative (b t : ℂ) : ℂ × ℂ →L[ℂ] ℂ × ℂ :=
  let a := -(t ^ 2) • ContinuousLinearMap.fst ℂ ℂ ℂ
  a.prod (b • a + t • ContinuousLinearMap.snd ℂ ℂ ℂ)

private theorem continuous_pivotDerivative (b : ℂ) : Continuous (pivotDerivative b) := by
  rw [continuous_clm_apply]
  intro v
  change Continuous fun t : ℂ ↦ (-(t ^ 2) * v.1,b * (-(t ^ 2) * v.1) + t * v.2)
  fun_prop

private theorem pivotDerivative_eq (b : ℂ) {z : ℂ} (hz : z ≠ 0) :
    fderiv ℂ pivotChange (z,b) = pivotDerivative b z⁻¹ := by
  have hf := (ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x := (z,b))
  have hh := (hasDerivAt_inv (show (ContinuousLinearMap.fst ℂ ℂ ℂ) (z,b) ≠ 0 from hz)).comp_hasFDerivAt (z,b) hf
  have he := (hh.prodMk ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.mul hh)).fderiv
  rw [pivotDerivative, inv_pow]
  exact he

theorem tendsto_jacobian_pivotChange (b : ℂ) :
    Tendsto (fun z : ℂ ↦ jacobian pivotChange (z,b)) (cobounded ℂ) (𝓝 0) := by
  have h := ((ContinuousLinearMap.continuous_det.comp
    (continuous_pivotDerivative b)).tendsto 0).comp tendsto_inv₀_cobounded
  have hz : pivotDerivative b 0 = 0 := by ext <;> simp [pivotDerivative]
  have h0 : (pivotDerivative b 0).det = 0 := by
    rw [hz]
    change LinearMap.det (0 : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) = 0
    simp [finrank_prod]
  rw [← h0]
  apply h.congr'
  filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z h
  have hn : z ≠ 0 := by simpa using h
  rw [jacobian,pivotDerivative_eq b hn]
  rfl

end ComplexGeometry.ProjectivePlane
