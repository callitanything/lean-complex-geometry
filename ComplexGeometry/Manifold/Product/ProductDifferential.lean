module

public import ComplexGeometry.LineBundle.Section.Differential.ZeroSet

/-!
# Comparing the differentials of two product expressions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {f g r u : X → ℂ}

theorem modelDifferential_mul (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (v : E) :
    modelDifferential E ℂ (f * g) x v =
      f x * modelDifferential E ℂ g x v + g x * modelDifferential E ℂ f x v := by
  have h := ((hf.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hg.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact congrArg (fun F : TangentSpace 𝓘(ℂ,E) x →L[ℂ] ℂ ↦ F v) h

theorem modelDifferential_of_eq_products (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (hr : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ r x)
    (hu : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u x)
    (he : f * g =ᶠ[𝓝 x] r * u) (hgz : g x = 0) (hrz : r x = 0) (v : E) :
    f x * modelDifferential E ℂ g x v = u x * modelDifferential E ℂ r x v := by
  have h : modelDifferential E ℂ (f * g) x v = modelDifferential E ℂ (r * u) x v :=
    DFunLike.congr_fun (he.mfderiv_eq (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ))) v
  simpa only [modelDifferential_mul hf hg,modelDifferential_mul hr hu,hgz,hrz,
    zero_mul,add_zero,zero_add] using h

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem chartDifferential_scalar {y : X} (hm : y ∈ (chartAt E x).source)
    (v : E) : chartDifferential E ℂ f x y v =
      modelDifferential E ℂ f y ((preferredToChart hm).symm v) := by
  change tangentCoordChange 𝓘(ℂ) (f y) (f x) (f y) _ = _
  have he : tangentCoordChange 𝓘(ℂ) (f y) (f x) (f y) =
      tangentCoordChange 𝓘(ℂ) (f y) (f y) (f y) := rfl
  rw [he,tangentCoordChange_self (by simp)]
  rfl

end ComplexGeometry
