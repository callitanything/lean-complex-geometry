module

public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Fibration.BaseChange.Parameter.RootParameterFibers
import ComplexGeometry.Fibration.Connected.GeneralFibers
import ComplexGeometry.Fibration.Curve.CurveSurjection
import ComplexGeometry.Fibration.Curve.OpenCurveParameter
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper

/-!
# Properness and connected fibers after taking roots on a coordinate tube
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

theorem parameter_fibers_tube [T2Space X] [T2Space B] (hpr : IsProperMap p)
    (hc : ∀ z, IsConnected (p ⁻¹' {z})) (hb : b ∈ U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b).source) :
    IsOpenMap A.parameter ∧ IsProperMap (rangeFactorization A.parameter) ∧
      ∀ z, IsPreconnected (A.parameter ⁻¹' {z}) := by
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    connectedSpace_fiberTube hp.continuous hpr hc hU
  let : Nonempty U := ⟨⟨b,hb⟩⟩
  let : Infinite U := infinite_curve U
  let : Nontrivial U := inferInstance
  have hs : Surjective p := fun z ↦ (hc z).nonempty
  exact parameter_fibers (t := fun z : U ↦ curveParameter b z.val)
    (p := tubeProjection hp.continuous U) A (isProperMap_tubeProjection hp.continuous hpr U)
    (isOpenMap_of_surjective_to_curve (contMDiff_tubeProjection hp U)
      (surjective_tubeProjection hp.continuous hs U))
    (fun z ↦ isConnected_fiber_tubeProjection hp.continuous z (hc z.val))
    (isOpenEmbedding_curveParameter hu)

end ComplexGeometry.RootPresentation
