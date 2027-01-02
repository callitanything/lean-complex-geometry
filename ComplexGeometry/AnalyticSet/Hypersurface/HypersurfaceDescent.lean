module

import ComplexGeometry.AnalyticSet.Hypersurface.HypersurfacePullback
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# Testing an analytic hypersurface on a surjective local biholomorphism
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {Z : Set M} {p : N → M}

theorem isAnalyticHypersurface_preimage_iff
    (hp : IsLocalDiffeomorph 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ p) (hs : Surjective p) :
    IsAnalyticHypersurface F (p ⁻¹' Z) ↔ IsAnalyticHypersurface E Z := by
  refine ⟨fun h x ↦ ?_,fun h ↦ h.preimage_of_localDiffeomorph hp⟩
  obtain ⟨y,rfl⟩ := hs x
  let a := hp y
  obtain ⟨g,hg,hn,he⟩ := h y
  have ha : a.localInverse (p y) = y := a.localInverse_left_inv a.localInverse_mem_target
  have ht : Tendsto a.localInverse (𝓝 (p y)) (𝓝 y) := by
    simpa only [ha] using a.continuousAt_localInverse.tendsto
  refine ⟨g ∘ a.localInverse,(ha ▸ hg).comp (p y) a.contMDiffAt_localInverse,?_,?_⟩
  · by_contra hz
    apply hn
    filter_upwards [a.contMDiffAt.continuousAt.tendsto.eventually (not_frequently.mp hz),
      a.localInverse_eventuallyEq_left] with z h0 h1
    simpa only [comp_apply,id_eq,show a.localInverse (p z) = z from h1] using h0
  · filter_upwards [ht.eventually he,a.localInverse_eventuallyEq_right] with z hz h'
    simpa only [mem_preimage,comp_apply,id_eq, show p (a.localInverse z) = z from h'] using hz

end ComplexGeometry
