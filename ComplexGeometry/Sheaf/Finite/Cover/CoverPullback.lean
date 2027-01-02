module

import ComplexGeometry.LineBundle.Log.Period.LogAverage
import ComplexGeometry.LineBundle.Exponential.ExponentiateCech
public import ComplexGeometry.Sheaf.Function.HolomorphicCohomology
public import Mathlib.Topology.Covering.Basic

/-!
# Finite unramified covers detect first cohomology of the structure sheaf
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {N M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace M] [ChartedSpace E M] {p : N → M}
  (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) (hc : IsCoveringMap p)
  {d : ℕ} (hd : 0 < d) (hcard : ∀ y, Nat.card {x : N // p x = y} = d)

include hc hd hcard in
theorem injective_holomorphicFirstPullback_of_finite_cover :
    Injective (holomorphicCohomologyPullback hp.contMDiff 1) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro x hx
  obtain ⟨L, u, hu⟩ := LineCocycle.exists_logAtlas_holomorphicClass x
  rw [← hu] at hx ⊢
  exact u.eq_zero_of_finite_cover hp hc hd hcard hx

end ComplexGeometry
