module

public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Pullback of a reduced equation by a local biholomorphism
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {Z : Set M} {f : M → ℂ}

theorem IsReducedEquationAt.pullback {F : Type*} {N : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
    {p : N → M} {y : N} (hf : IsReducedEquationAt E Z f (p y))
    (hp : IsLocalDiffeomorphAt 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ p y) :
    IsReducedEquationAt F (p ⁻¹' Z) (f ∘ p) y := by
  have hpcont := hp.contMDiffAt
  have hi := hp.contMDiffAt_localInverse
  have hiy : hp.localInverse (p y) = y := hp.localInverse_left_inv hp.localInverse_mem_target
  have hit : Tendsto hp.localInverse (𝓝 (p y)) (𝓝 y) := by
    simpa only [hiy] using hp.continuousAt_localInverse.tendsto
  refine ⟨hf.regular.comp y hpcont, ?_, hpcont.continuousAt.tendsto.eventually hf.support, ?_⟩
  · by_contra hn
    have hz : ∀ᶠ z in 𝓝 y, f (p z) = 0 := by
      simpa only [not_frequently, not_ne_iff, Function.comp_def] using hn
    have hz' := hit.eventually hz
    apply hf.nonzero
    filter_upwards [hz', hp.localInverse_eventuallyEq_right] with z hz hright
    simpa only [Function.comp_apply, id_eq, not_ne_iff] using (congrArg f hright).symm.trans hz
  · intro g hg hgz
    have hg' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ (g ∘ hp.localInverse) (p y) := by
      have hgat : ContMDiffAt 𝓘(ℂ, F) 𝓘(ℂ) ∞ g (hp.localInverse (p y)) := by
        simpa only [hiy] using hg
      exact hgat.comp (p y) hi
    have hgz' : ∀ᶠ z in 𝓝 (p y), z ∈ Z → (g ∘ hp.localInverse) z = 0 := by
      filter_upwards [hit.eventually hgz,
        hp.localInverse_eventuallyEq_right] with z hz hright hzZ
      apply hz
      change p (hp.localInverse z) ∈ Z
      change p (hp.localInverse z) = z at hright
      rw [hright]
      exact hzZ
    obtain ⟨h, hh, he⟩ := hf.divides (g ∘ hp.localInverse) hg' hgz'
    refine ⟨h ∘ p, hh.comp y hpcont, ?_⟩
    filter_upwards [hpcont.continuousAt.tendsto.eventually he,
      hp.localInverse_eventuallyEq_left] with z hz hleft
    change hp.localInverse (p z) = z at hleft
    simpa only [Function.comp_apply, Pi.mul_apply, hleft] using hz

end ComplexGeometry
