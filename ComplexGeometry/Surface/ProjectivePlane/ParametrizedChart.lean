module

public import ComplexGeometry.Surface.ProjectivePlane.Atlas
public import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
public import ComplexGeometry.Curve.Sphere.Charts
public import ComplexGeometry.Surface.ProjectivePlane.Charts
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
import ComplexGeometry.Curve.Sphere.Basic
import ComplexGeometry.Manifold.Derivative.LocalInverse
public import ComplexGeometry.Surface.Exceptional.Basic

/-!
# Recognizing a smooth parametrization in an affine plane chart
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.ProjectivePlane

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

/-- One linear coordinate of the parametrization recovers the parameter.
The assertion is local and applies in either chart of the sphere. -/
theorem immersion_of_affine_parameter {i : RiemannSphere → X} {b : RiemannSphere}
    (k : Fin 3) {g : ℂ → ℂ × ℂ} (hg : ContDiff ℂ ∞ g) (l : ℂ × ℂ →L[ℂ] ℂ)
    (hl : LeftInverse l g)
    (he : i =ᶠ[𝓝 b] (e.symm ∘ (affine k).symm) ∘ g ∘ chartAt ℂ b) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ i b ∧ Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b) := by
  let f := e.symm ∘ (affine k).symm
  have hf : IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ f := fun z ↦
    (isLocalDiffeomorph_affine_symm k z).comp _ _ (e.symm.isLocalDiffeomorph _)
  let a := chartAt ℂ b
  have ha := isLocalDiffeomorphAt_chartAt (mem_chart_source ℂ b)
  have h := hg.contMDiff.contMDiffAt.comp b ha.contMDiffAt
  refine ⟨((hf _).contMDiffAt.comp b h).congr_of_eventuallyEq he,?_⟩
  have hin : Injective (modelDifferential ℂ (ℂ × ℂ) (g ∘ a) b) := by
    intro v w hv
    have hh : Injective (modelDifferential ℂ ℂ a b) :=
      (ha.mfderivToContinuousLinearEquiv (by simp)).injective
    apply hh
    have hh' : l ∘ g ∘ a = a := funext fun z ↦ hl (a z)
    have hd (u : ℂ) : modelDifferential ℂ ℂ a b u =
        l (modelDifferential ℂ (ℂ × ℂ) (g ∘ a) b u) :=
      (congrArg (fun f ↦ modelDifferential ℂ ℂ f b u) hh'.symm).trans
        (modelDifferential_linear_comp l h u)
    rw [hd,hd w,hv]
  rw [he.mfderiv_eq,mfderiv_comp _ ((hf _).contMDiffAt.mdifferentiableAt (by simp))
    (h.mdifferentiableAt (by simp))]
  exact ((hf _).mfderivToContinuousLinearEquiv (by simp)).injective.comp hin

end ComplexGeometry.ProjectivePlane
