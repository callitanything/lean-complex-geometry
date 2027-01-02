module

import ComplexGeometry.Curve.Chart.OpenParameterChart
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.AnalyticSet.Regular.RegularLocusPullback
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameter
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameterRegular
import ComplexGeometry.Manifold.Open.OpenRestriction

/-!
# A smooth support gives a submersion on the root cover
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RootPresentation

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) {b : B} {U : Opens B}
  (A : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b (p x.val)))

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] in
theorem parameter_eq_zero_iff_tube (hu : (U : Set B) ⊆ (chartAt ℂ b).source) (r : A.Cover) :
    A.parameter r = 0 ↔ p (A.projection r).val = b :=
  (A.parameter_eq_zero_iff r).trans (curveParameter_eq_zero_iff (hu (A.projection r).property))

theorem surjective_parameter_tube (hu : (U : Set B) ⊆ (chartAt ℂ b).source)
    (hA : A.IsReduced) (hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b})
    (hd : ∀ x, p x ∈ U → p x ≠ b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (r : A.Cover) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) A.parameter r) := by
  let M := fiberTube hp.continuous U
  let q := tubeProjection hp.continuous U
  let t : U → ℂ := fun z ↦ curveParameter b z.val
  by_cases hz : A.parameter r = 0
  · apply A.surjective_parameter_of_regularLocus hA
    have he : (fun x : M ↦ curveParameter b (p x.val)) ⁻¹' {0} =
        (Subtype.val : M → X) ⁻¹' (p ⁻¹' {b}) := by
      ext x
      exact curveParameter_eq_zero_iff (hu x.property)
    rw [he, mem_regularLocus_preimage_iff (isLocalDiffeomorph_subtypeVal
      (𝕜 := ℂ) (E := E) M (A.projection r)),hr]
    exact (A.parameter_eq_zero_iff_tube hp hu r).mp hz
  have ht : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ t := isLocalDiffeomorphAt_openCurveParameter hu
  have hq := contMDiff_tubeProjection hp U
  apply A.surjective_parameter_of_ne_zero (ht.contMDiff.comp hq) hz
  let x := A.projection r
  have hx := surjective_mfderiv_tubeProjection hp x
    (hd _ x.property (mt (A.parameter_eq_zero_iff_tube hp hu r).mpr hz))
  change Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (t ∘ q) x)
  rw [mfderiv_comp x ((ht (q x)).mdifferentiableAt (by simp)) (hq.mdifferentiableAt (by simp))]
  exact ((ht (q x)).mfderivToContinuousLinearEquiv (by simp)).surjective.comp hx

end ComplexGeometry.RootPresentation
