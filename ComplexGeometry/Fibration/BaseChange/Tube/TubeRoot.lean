module

import ComplexGeometry.Fibration.BaseChange.Parameter.RootCoordinate
import ComplexGeometry.Fibration.Curve.OpenCurveParameter
import ComplexGeometry.Fibration.Tube.Filling.IrreducibleTubeFiber
import ComplexGeometry.Fibration.Tube.Filling.TubeProjection
import ComplexGeometry.Topology.FiberBundle.Restriction.TubeProper
import ComplexGeometry.Fibration.Connected.GeneralFibers
public import ComplexGeometry.AnalyticSet.AnalyticComponents
public import ComplexGeometry.Curve.Chart.CurveParameter
public import ComplexGeometry.LineBundle.Root.Presentation.Basic
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube

/-!
# Root cover of the inverse image of a coordinate neighborhood
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))

include hp hpr hc

theorem exists_rootPresentation_tube {U : Opens B} (b : U) (hU : IsConnected (U : Set B))
    (hu : (U : Set B) ⊆ (chartAt ℂ b.val).source)
    (hi : IsIrreducibleAnalyticSubset E (p ⁻¹' {b.val})) :
    let q := tubeProjection hp.continuous U
    ∃ D : RootPresentation E (fun x : fiberTube hp.continuous U ↦ curveParameter b.val (p x.val)),
      D.IsReduced ∧ ConnectedSpace D.Cover ∧ IsConnected (D.parameter ⁻¹' {0}) ∧
      D.parameter ⁻¹' {0} = D.projection ⁻¹' (q ⁻¹' {b}) ∧
      ∀ S ∈ analyticComponents E (D.parameter ⁻¹' {0}), D.projection '' S = q ⁻¹' {b} := by
  let : ConnectedSpace (fiberTube hp.continuous U) :=
    connectedSpace_fiberTube hp.continuous hpr hc hU
  let : Nonempty U := ⟨b⟩
  let : Infinite U := infinite_curve U
  let : Nontrivial U := inferInstance
  have ht : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun z : U ↦ curveParameter b.val z.val) := by
    intro z
    exact ((contMDiffOn_curveParameter b.val) z.val (hu z.property)).contMDiffAt
      ((chartAt ℂ b.val).open_source.mem_nhds (hu z.property)) |>.comp z contMDiff_subtypeVal.contMDiffAt
  have hb : curveParameter b.val b.val = 0 := by simp [curveParameter]
  exact exists_rootPresentation_of_coordinate (contMDiff_tubeProjection hp U)
    (isProperMap_tubeProjection hp.continuous hpr U)
    (fun a ↦ isConnected_fiber_tubeProjection hp.continuous a (hc a.val)) b
    (hi.tubeProjection b hp.continuous) ht (isOpenEmbedding_curveParameter hu) hb

end ComplexGeometry
