module

public import ComplexGeometry.Algebra.AlternatingForm.NormalDeterminant
import ComplexGeometry.Manifold.Derivative.LinearDeterminant
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Holomorphicity of the normal determinant

Use a fixed linear lift at the center, without any regularity assumption
on the choice of right inverses made in the definition at nearby points.
-/

public section

open Function Set
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X] {x : X}
  {u : X → F →ₗ[ℂ] E} {v : X → E →ₗ[ℂ] D}

theorem contMDiffAt_normalDeterminant (e : E ≃ₗ[ℂ] F × D)
    (hu : ∀ z, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun y ↦ u y z) x)
    (hv : ∀ z, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, D) ∞ (fun y ↦ v y z) x)
    (hex : ∀ᶠ y in 𝓝 x, Injective (u y) ∧ Surjective (v y) ∧ (v y).comp (u y) = 0) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y ↦ normalDeterminant e (u y) (v y)) x := by
  let w := normalLift (v x)
  have hw : (v x).comp w = LinearMap.id := comp_normalLift (v x) (hex.self_of_nhds).2.1
  have hne : LinearMap.det ((v x).comp w) ≠ 0 := by rw [hw, LinearMap.det_id]; exact one_ne_zero
  have hn := contMDiffAt_det_comp_coprod e w hu
  have hd := contMDiffAt_det_comp_lift w hv
  apply (hn.div₀ hd hne).congr_of_eventuallyEq
  have he : ∀ᶠ y in 𝓝 x, LinearMap.det ((v y).comp w) ≠ 0 := hd.continuousAt.eventually_ne hne
  filter_upwards [hex, he] with y hy hdy
  have h := det_coprod_eq_normalDeterminant_mul e hy.1 hy.2.1 hy.2.2 w
  change normalDeterminant e (u y) (v y) =
    LinearMap.det (e.toLinearMap.comp ((u y).coprod w)) / LinearMap.det ((v y).comp w)
  rw [h, mul_div_cancel_right₀ _ hdy]

end ComplexGeometry
