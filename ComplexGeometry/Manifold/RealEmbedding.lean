module

public import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
public import TauCeti.Geometry.Manifold.Immersion.Differential
public import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A holomorphic embedding as a real smooth embedding
-/

public section

open Function Manifold
open scoped ContDiff Manifold

namespace ComplexGeometry

variable {E F X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]

theorem isSmoothEmbedding_real {f : X → Y}
    (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f) (he : Topology.IsEmbedding f)
    (hd : ∀ x, Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) f x)) :
    IsSmoothEmbedding 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
  let := FiniteDimensional.trans ℝ ℂ F
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,E) ∞ X)
  let := IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ,F) ∞ Y)
  have hr : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f := by
    simpa only [modelWithCornersSelf_restrictScalars] using hf.restrictScalars ℝ
  refine ⟨hr.isImmersion_of_injective_mfderiv (by simp) ?_, he⟩
  intro x u v h
  have h' := ((hf x).mdifferentiableAt (by simp)).mfderiv_modelWithCornersSelf_restrictScalars_apply ℝ
  exact hd x ((h' u).symm.trans (h.trans (h' v)))

end ComplexGeometry
