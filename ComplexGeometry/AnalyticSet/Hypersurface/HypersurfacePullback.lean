module

public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Pulling back a hypersurface by a local biholomorphism
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {Z : Set M} {p : N → M}

theorem IsAnalyticHypersurface.preimage_of_localDiffeomorph
    (h : IsAnalyticHypersurface E Z)
    (hp : IsLocalDiffeomorph 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p) :
    IsAnalyticHypersurface F (p ⁻¹' Z) := by
  intro y
  obtain ⟨f, hf, hfreq, hsupport⟩ := h (p y)
  have hpy := hp y
  have hiy : hpy.localInverse (p y) = y :=
    hpy.localInverse_left_inv hpy.localInverse_mem_target
  have hit : Tendsto hpy.localInverse (𝓝 (p y)) (𝓝 y) := by
    simpa only [hiy] using hpy.continuousAt_localInverse.tendsto
  refine ⟨f ∘ p, hf.comp y hpy.contMDiffAt, ?_,
    hpy.contMDiffAt.continuousAt.tendsto.eventually hsupport⟩
  by_contra hn
  have hz : ∀ᶠ z in 𝓝 y, f (p z) = 0 := by
    simpa only [not_frequently, not_ne_iff, Function.comp_def] using hn
  have hz' := hit.eventually hz
  apply hfreq
  filter_upwards [hz', hpy.localInverse_eventuallyEq_right] with z hz hright
  simpa only [Function.comp_apply, id_eq, not_ne_iff] using
    (congrArg f hright).symm.trans hz

end ComplexGeometry
