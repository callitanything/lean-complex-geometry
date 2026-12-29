module

public import ComplexGeometry.Surface.ProjectivePlane.Inversion

/-!
# Vanishing of a positive power coefficient on an affine patch
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module

open Bornology

/-- On every affine line with second coordinate fixed the first
coefficient tends to zero at infinity. -/
theorem zero_of_pivotChange {m : ℕ} (hm : 0 < m)
    {u v : ℂ × ℂ → ℂ} (hu : Differentiable ℂ u) (hv : ContinuousAt v (0,0))
    (he : ∀ w : ℂ × ℂ, w.1 ≠ 0 →
      jacobian pivotChange w ^ m * v (pivotChange w) = u w) (a b : ℂ) :
    u (a,b) = 0 := by
  have hd : Differentiable ℂ (fun z : ℂ ↦ u (z,b)) :=
    hu.comp (differentiable_id.prodMk (differentiable_const b))
  apply hd.apply_eq_of_tendsto_cocompact a
  rw [← Metric.cobounded_eq_cocompact]
  have hi := tendsto_inv₀_cobounded (α := ℂ)
  have hp : Tendsto (fun z : ℂ ↦ pivotChange (z,b)) (cobounded ℂ) (𝓝 (0,0)) := by
    simpa only [pivotChange,mul_zero] using hi.prodMk_nhds (hi.const_mul b)
  have h := ((tendsto_jacobian_pivotChange b).pow m).mul (hv.tendsto.comp hp)
  rw [zero_pow hm.ne',zero_mul] at h
  apply h.congr'
  filter_upwards [tendsto_inv₀_cobounded'.eventually self_mem_nhdsWithin] with z hz
  exact he (z,b) (by simpa using hz)

end ComplexGeometry.ProjectivePlane
