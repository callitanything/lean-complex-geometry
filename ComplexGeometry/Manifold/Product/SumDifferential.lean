module

public import ComplexGeometry.Manifold.Product.ProductDifferential

/-!
# Differentials of sums and centered functions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {f g : M → ℂ}

theorem modelDifferential_add (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (v : E) :
    modelDifferential E ℂ (f + g) x v =
      modelDifferential E ℂ f x v + modelDifferential E ℂ g x v := by
  have h := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.add
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun F : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ F v) h

theorem modelDifferential_sub_const (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (c : ℂ) :
    modelDifferential E ℂ (fun y ↦ f y - c) x = modelDifferential E ℂ f x := by
  have he := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.sub
    (hasMFDerivAt_const (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) c x)).mfderiv
  apply LinearMap.ext
  intro v
  exact (DFunLike.congr_fun he v).trans (sub_zero _)

end ComplexGeometry
