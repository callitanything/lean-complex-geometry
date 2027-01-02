module

import ComplexGeometry.Manifold.Canonical.Coordinates.Basic
public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Analysis.Complex.Basic

/-!
# Regularity of a determinant from evaluation on fixed vectors

The entries in a formula for a determinant may be merely linear maps.
The argument needs regularity only after evaluation on each vector.
-/

public section

open Function Module Set TauCeti
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {F D E : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace F X]
  {x : X}

omit [FiniteDimensional ℂ F] in
theorem contMDiffAt_det_of_apply {u : X → E →ₗ[ℂ] E}
    (h : ∀ v, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun y ↦ u y v) x) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y ↦ LinearMap.det (u y)) x := by
  let b := finBasis ℂ E
  have hb : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, TopForm E) ∞ (fun _ : X ↦ b.continuousDet) x :=
    contMDiffAt_const
  apply (hb.continuousAlternatingMap_apply (fun i ↦ h (b i))).congr_of_eventuallyEq
  filter_upwards [] with y
  rw [Module.Basis.continuousDet_apply]
  change LinearMap.det (u y) = b.det ((u y) ∘ b)
  rw [b.det_comp, b.det_self, mul_one]

theorem contMDiffAt_det_comp_coprod {u : X → F →ₗ[ℂ] E}
    (e : E ≃ₗ[ℂ] F × D) (w : D →ₗ[ℂ] E)
    (h : ∀ v, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fun y ↦ u y v) x) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞
      (fun y ↦ LinearMap.det (e.toLinearMap.comp ((u y).coprod w))) x := by
  apply contMDiffAt_det_of_apply
  intro z
  change ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, F × D) ∞ (fun y ↦ e (u y z.1 + w z.2)) x
  exact e.toLinearMap.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
    ((h z.1).add contMDiffAt_const)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem contMDiffAt_det_comp_lift {v : X → E →ₗ[ℂ] D}
    (w : D →ₗ[ℂ] E)
    (h : ∀ z, ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, D) ∞ (fun y ↦ v y z) x) :
    ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ (fun y ↦ LinearMap.det ((v y).comp w)) x := by
  apply contMDiffAt_det_of_apply
  intro z
  exact h (w z)

end ComplexGeometry
