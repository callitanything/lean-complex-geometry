module

import ComplexGeometry.Manifold.Derivative.LocalInverseCharts
import ComplexGeometry.Manifold.Embedding.SliceCoordinates
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Manifold.Derivative.LocalInverse

/-!
# The inverse function criterion for linearly isomorphic complex models
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {B D : Type*} [TopologicalSpace B] [NormedAddCommGroup D]
  [NormedSpace ℂ D] [ChartedSpace D B]
  [FiniteDimensional ℂ E] [FiniteDimensional ℂ D]
  [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,D) ∞ B]

theorem isLocalDiffeomorphAt_of_injective_mfderiv_models (e : E ≃ₗ[ℂ] D)
    {f : B → X} {b : B} (hf : ∀ᶠ y in 𝓝 b, ContMDiffAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ f y)
    (hi : Injective (mfderiv 𝓘(ℂ,D) 𝓘(ℂ,E) f b)) :
    IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,E) ∞ f b := by
  let q := e ∘ chartAt E (f b)
  have hq : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,D) ∞ q (f b) :=
    (isLocalDiffeomorphAt_chartAt (x := f b) (mem_chart_source E (f b))).comp 𝓘(ℂ,D) D
      (e.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph _)
  have hc := hf.self_of_nhds.continuousAt
  have h : IsLocalDiffeomorphAt 𝓘(ℂ,D) 𝓘(ℂ,D) ∞ (q ∘ f) b := by
    apply isLocalDiffeomorphAt_of_injective_mfderiv
    · filter_upwards [hf,hc.eventually (eventually_isLocalDiffeomorphAt hq)] with y hy hy'
      exact hy'.contMDiffAt.comp y hy
    · rw [mfderiv_comp b (hq.mdifferentiableAt (by simp))
        (hf.self_of_nhds.mdifferentiableAt (by simp))]
      exact (hq.mfderivToContinuousLinearEquiv (by simp)).injective.comp hi
  apply localDiffeomorphAt_congr_models
    (h.comp 𝓘(ℂ,E) X hq.localInverse_isLocalDiffeomorphAt)
  filter_upwards [hc.preimage_mem_nhds
    (hq.localInverse.open_target.mem_nhds hq.localInverse_mem_target)] with y hy
  exact hq.localInverse_left_inv hy

end ComplexGeometry
