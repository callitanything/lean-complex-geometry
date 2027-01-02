module

import ComplexGeometry.AnalyticSet.Equation.ReducedRegularPoint
import ComplexGeometry.LineBundle.Root.Presentation.Projection
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.AnalyticSet.Regular.RegularLocusPullback
import ComplexGeometry.Manifold.Extension.RootRegularity
public import ComplexGeometry.LineBundle.Root.Presentation.Basic

/-!
# Submersivity of the parameter on a reduced root cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {g : M → ℂ} (D : RootPresentation E g) {r : D.Cover}

theorem surjective_parameter_of_ne_zero (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
    (hr : D.parameter r ≠ 0) (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g (D.projection r))) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) D.parameter r) := by
  have hp := D.isLocalDiffeomorph_projection r
  have ha := isLocalDiffeomorphAt_pow hr D.positive
  have he : g ∘ D.projection = (fun z : ℂ ↦ z ^ D.multiplicity) ∘ D.parameter :=
    funext fun y ↦ (D.parameter_pow y).symm
  have h := mfderiv_comp r (hg.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))
  rw [he,mfderiv_comp r (ha.mdifferentiableAt (by simp))
    (D.contMDiff_parameter.mdifferentiableAt (by simp))] at h
  intro w
  obtain ⟨v,hv⟩ := hd (ha.mfderivToContinuousLinearEquiv (by simp) w)
  obtain ⟨u,hu⟩ := (hp.mfderivToContinuousLinearEquiv (by simp)).surjective v
  refine ⟨u,(ha.mfderivToContinuousLinearEquiv (by simp)).injective ?_⟩
  exact (DFunLike.congr_fun h u).trans ((congrArg
    (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g (D.projection r)) hu).trans hv)

theorem surjective_parameter_of_regularLocus [FiniteDimensional ℂ E] (hD : D.IsReduced)
    (hr : D.projection r ∈ hypersurfaceRegularLocus E (g ⁻¹' {0})) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) D.parameter r) := by
  apply (D.reduced_parameter hD r).surjective_of_mem_regularLocus
  have h : D.parameter ⁻¹' {0} = D.projection ⁻¹' (g ⁻¹' {0}) := by
    ext y
    exact D.parameter_eq_zero_iff y
  rw [h]
  exact (mem_regularLocus_preimage_iff (D.isLocalDiffeomorph_projection r)).mpr hr

end ComplexGeometry.RootPresentation
