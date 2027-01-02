module

import ComplexGeometry.LineBundle.Log.LogCoboundary
import ComplexGeometry.LineBundle.Exponential.ExponentiateCech
import ComplexGeometry.LineBundle.Log.LogPullback
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology

/-!
# First cohomology of the structure sheaf along a constant map
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

theorem holomorphicFirstPullback_const (c : N) (x : holomorphicCohomology F N 1) :
    holomorphicCohomologyPullback
      (contMDiff_const : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (fun _ : M ↦ c)) 1 x = 0 := by
  let hc : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ (fun _ : M ↦ c) := contMDiff_const
  obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
  rw [← hu, ← u.pullback_holomorphicClass hc]
  apply (u.pullback hc).holomorphicClass_eq_zero_of_primitive (fun _ _ ↦ 0)
  · intro i
    exact contMDiffOn_const
  · intro i j y hi hj
    change (0 : ℂ) - 0 = u.log c c c
    rw [u.self (u.mem c), sub_self]

end ComplexGeometry
