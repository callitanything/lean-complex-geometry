module

public import ComplexGeometry.Manifold.Topology.LocalIndex.ChangeModel
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import ComplexGeometry.Manifold.Topology.LocalIndex.SurfaceZero

/-!
# Transport of tangent fields and their transverse orders
-/

@[expose] public noncomputable section

open Bundle Filter Function Module Set IsManifold
open scoped Topology Manifold ContDiff
namespace ComplexGeometry

namespace SurfaceIndex

variable {E F X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  (L : E ≃L[ℂ] F)

variable [IsManifold 𝓘(ℂ, E) ∞ X]
  {V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y}

/-- The coordinates of a field in the recharted model. -/
def transport (V : ∀ y : X, TangentSpace 𝓘(ℂ, E) y) :
    letI := rechart L X
    ∀ y : X, TangentSpace 𝓘(ℂ, F) y :=
  fun y ↦ L (V y)

theorem continuous_transport (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y)) :
    letI := rechart L X
    letI := rechart_isManifold (X := X) L
    Continuous fun y ↦ TotalSpace.mk' F y (transport L V y) := by
  let := rechart L X
  let := rechart_isManifold (X := X) L
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [FiberBundle.continuousAt_section F]
  have he := (FiberBundle.continuousAt_section E (s := V) x).mp hV.continuousAt
  apply (L.continuousAt.comp he).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  exact coordChange_apply L hy (V y)

theorem transport_zero {x : X} {m : ℕ} (h : SurfaceZero V x m) :
    letI := rechart L X
    letI := rechart_isManifold (X := X) L
    SurfaceZero (transport L V) x m := by
  let := rechart L X
  let := rechart_isManifold (X := X) L
  obtain ⟨A, u, g, hA, hb, hu, hx, hd, hg, hg₀, hm, he⟩ := h
  let a := chartAt E x x
  let B (t : F) := L.toContinuousLinearMap.comp (A (L.symm t))
  have hcA : ContinuousAt A (L.symm (L a)) := by rwa [L.symm_apply_apply]
  have hu' : AnalyticAt ℂ u (L.symm (L a)) := by rwa [L.symm_apply_apply]
  have hdu : HasFDerivAt u (fderiv ℂ u a) (L.symm (L a)) := by
    rw [L.symm_apply_apply]
    exact hu.hasStrictFDerivAt.hasFDerivAt
  refine ⟨B, u ∘ L.symm, g, ?_, ?_, ?_, ?_, ?_, hg, hg₀, hm, ?_⟩
  · exact continuousAt_const.clm_comp (hcA.comp L.symm.continuousAt)
  · change Bijective (B (L a))
    dsimp only [B]
    rw [L.symm_apply_apply]
    exact L.bijective.comp hb
  · exact hu'.comp (L.symm.toContinuousLinearMap.analyticAt (L a))
  · change u (L.symm (L a)) = 0
    rwa [L.symm_apply_apply]
  · change Bijective (fderiv ℂ (u ∘ L.symm) (L a))
    rw [(hdu.comp _ L.symm.hasFDerivAt).fderiv]
    exact hd.comp L.symm.bijective
  · filter_upwards [he, (chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy hys
    change mfderiv 𝓘(ℂ, E) 𝓘(ℂ, E) (chartAt E x) y (V y) = _ at hy
    change mfderiv 𝓘(ℂ, F) 𝓘(ℂ, F) (chartAt F x) y (transport L V y) =
      L (A (L.symm (L (chartAt E x y)))
        (g (u (L.symm (L (chartAt E x y)))).1, (u (L.symm (L (chartAt E x y)))).2))
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ, F))
      (show y ∈ (chartAt F x).source from hys), L.symm_apply_apply]
    rw [mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ, E)) hys] at hy
    exact (coordChange_apply L hys (V y)).trans (congrArg L hy)

end SurfaceIndex
end ComplexGeometry
