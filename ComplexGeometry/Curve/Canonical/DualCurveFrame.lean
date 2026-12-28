module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity
public import ComplexGeometry.LineBundle.Canonical.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# The velocity dual to a canonical frame of a curve
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

theorem curve_tangentCoordChange_apply (x a y : B) (w : ℂ) :
    tangentCoordChange 𝓘(ℂ) x a y w = transition ℂ a x y * w := by
  let l : ℂ →ₗ[ℂ] ℂ := (tangentCoordChange 𝓘(ℂ) x a y).toLinearMap
  have h : l = l 1 • LinearMap.id := by
    ext
    simp
  have hd : LinearMap.det l = l 1 := by
    rw [h,LinearMap.det_smul]
    simp
  change l w = LinearMap.det l * w
  rw [hd]
  exact DFunLike.congr_fun h w

theorem chartVelocity_reciprocal (s : (canonicalLine ℂ B).sections) {x a : B}
    (ha : x ∈ (chartAt ℂ a).source) :
    chartVelocity (fun y ↦ (s.val y)⁻¹) a x = ((canonicalLine ℂ B).coeff s.val a x)⁻¹ := by
  have ht := transition_comp (mem_chart_source ℂ x) ha (mem_chart_source ℂ x)
  rw [transition_self (mem_chart_source ℂ x)] at ht
  rw [chartVelocity,curve_tangentCoordChange_apply]
  change _ = (transition ℂ x a x * s.val x)⁻¹
  rw [mul_inv,← inv_eq_of_mul_eq_one_left ht.symm]

theorem isHolomorphicVectorFieldAt_reciprocal (s : (canonicalLine ℂ B).sections) {x : B}
    (hs : s.val x ≠ 0) : IsHolomorphicVectorFieldAt (fun y ↦ (s.val y)⁻¹) x := by
  have hx : x ∈ (canonicalLine ℂ B).domain x := mem_chart_source ℂ x
  have ho := ((canonicalLine ℂ B).domain x).isOpen.mem_nhds hx
  have hd := (s.property x x hx).contMDiffAt ho
  have hn := ((canonicalLine ℂ B).coeff_eq_zero_iff s.val hx).not.mpr hs
  apply (hd.inv₀ hn).congr_of_eventuallyEq
  filter_upwards [ho] with y hy
  exact chartVelocity_reciprocal s hy

end ComplexGeometry
