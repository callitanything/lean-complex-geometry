module

public import ComplexGeometry.LineBundle.Euler.LineEulerClass
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Pullback of the Euler class through a map of complex manifolds
-/

@[expose] public noncomputable section

open CategoryTheory Bundle FiberBundle TauCeti
open scoped Manifold ContDiff

namespace ComplexGeometry.LineCocycle

variable {E F ι : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N] (L : LineCocycle E M ι)
  {f : N → M} (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)

/-- Identity on preferred fiber coordinates. -/
def pullbackBundleEquiv (x : N) :
    (L.pullback hf).bundleCore.Fiber x ≃L[ℂ] L.bundleCore.Fiber (f x) :=
  ContinuousLinearEquiv.refl ℂ ℂ

theorem continuous_pullbackBundleEquiv :
    Continuous fun v : TotalSpace ℂ (L.pullback hf).bundleCore.Fiber ↦
      TotalSpace.mk' ℂ (E := L.bundleCore.Fiber) (f v.proj) (L.pullbackBundleEquiv hf v.proj v.snd) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ (continuousAt_totalSpace ℂ _).mpr ?_
  have h := (continuousAt_totalSpace ℂ (id : TotalSpace ℂ (L.pullback hf).bundleCore.Fiber → _)
    (x₀ := v)).mp continuousAt_id
  exact ⟨hf.continuous.continuousAt.comp h.1, h.2⟩

/-- The Euler class of a line bundle commutes with pullback. -/
theorem eulerClass_pullback :
    (L.pullback hf).eulerClass =
      TopCat.singularCohomologyMap (TopCat.ofHom (⟨f,hf.continuous⟩ : C(N,M))) 2 L.eulerClass := by
  rw [eulerClass_eq_firstChernClass, eulerClass_eq_firstChernClass]
  exact firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (φ := L.pullbackBundleEquiv hf) (L.continuous_pullbackBundleEquiv hf)

end ComplexGeometry.LineCocycle
