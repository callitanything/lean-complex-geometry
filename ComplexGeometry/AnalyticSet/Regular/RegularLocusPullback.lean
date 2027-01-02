module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.Manifold.Covering.Lift.LocalLift

/-!
# The regular locus of a hypersurface under a local biholomorphism
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  {Z : Set M} {p : N → M}

theorem mem_regularLocus_preimage_iff {y : N}
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p y) :
    y ∈ hypersurfaceRegularLocus F (p ⁻¹' Z) ↔ p y ∈ hypersurfaceRegularLocus E Z := by
  have hleft : hp.localInverse (p y) = y := hp.localInverse_left_inv hp.localInverse_mem_target
  have hti : Tendsto hp.localInverse (𝓝 (p y)) (𝓝 y) := by
    simpa only [hleft] using hp.continuousAt_localInverse.tendsto
  constructor
  · rintro ⟨hy, f, hf, hz, d, hd, hdiff, hord⟩
    refine ⟨hy, f ∘ hp.localInverse, ?_, ?_, p ∘ d, ?_, ?_, ?_⟩
    · exact (hleft ▸ hf).comp (p y) hp.contMDiffAt_localInverse
    · filter_upwards [hti.eventually hz, hp.localInverse_eventuallyEq_right] with x hx hx'
      change p (hp.localInverse x) = x at hx'
      simpa only [mem_preimage, Function.comp_apply, hx'] using hx
    · simp only [Function.comp_apply, hd]
    · have hpp : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p (d 0) := by simpa only [hd] using hp.contMDiffAt
      exact hpp.comp 0 hdiff
    · have he : ((f ∘ hp.localInverse) ∘ (p ∘ d)) =ᶠ[𝓝 (0 : ℂ)] f ∘ d := by
        have hd' : Tendsto d (𝓝 (0 : ℂ)) (𝓝 y) := by simpa only [hd] using hdiff.continuousAt.tendsto
        filter_upwards [hd'.eventually hp.localInverse_eventuallyEq_left] with z hz
        change hp.localInverse (p (d z)) = d z at hz
        simp only [Function.comp_apply, hz]
      exact (analyticOrderAt_congr he).trans hord
  · rintro ⟨hy, f, hf, hz, d, hd, hdiff, hord⟩
    refine ⟨hy, f ∘ p, hf.comp y hp.contMDiffAt, ?_, hp.localInverse ∘ d, ?_, ?_, ?_⟩
    · exact hp.contMDiffAt.continuousAt.tendsto.eventually hz
    · simpa only [Function.comp_apply, hd] using hleft
    · have hi : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ∞ hp.localInverse (d 0) := by
        simpa only [hd] using hp.contMDiffAt_localInverse
      exact hi.comp 0 hdiff
    · have he : ((f ∘ p) ∘ (hp.localInverse ∘ d)) =ᶠ[𝓝 (0 : ℂ)] f ∘ d := by
        have hd' : Tendsto d (𝓝 (0 : ℂ)) (𝓝 (p y)) := by simpa only [hd] using hdiff.continuousAt.tendsto
        filter_upwards [hd'.eventually hp.localInverse_eventuallyEq_right] with z hz
        change p (hp.localInverse (d z)) = d z at hz
        simp only [Function.comp_apply, hz]
      exact (analyticOrderAt_congr he).trans hord

end ComplexGeometry
