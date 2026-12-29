module

public import ComplexGeometry.Surface.Intersection.Twisted.TangentCore
public import ComplexGeometry.Manifold.Topology.LocalIndex.Transport
public import ComplexGeometry.Manifold.Chart.RechartEquiv
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Transport of a holomorphic field to an equivalent model
-/

public noncomputable section

open Function Filter Metric Module Set TauCeti Topology
open scoped Manifold ContDiff
namespace ComplexGeometry.SurfaceIndex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {n : ℕ}

variable {X ι : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι)
open Bundle TopologicalSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
   (e : E ≃L[ℂ] F)

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem transport_field (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y)
    (hv : HolomorphicField L V) :
    letI := rechart e X
    letI := rechart_isManifold (X := X) e
    HolomorphicField (L.pullback (rechartEquiv e X).symm.contMDiff) (transport e V) := by
  let := rechart e X
  let := rechart_isManifold (X := X) e
  let φ := (rechartEquiv e X).symm
  intro x
  apply (e.contDiff.contMDiff.contMDiffAt.comp x ((hv x).comp x (φ.contMDiff x))).congr_of_eventuallyEq
  filter_upwards [(chartAt E x).open_source.mem_nhds (mem_chart_source E x)] with y hy
  change L.factor (L.indexAt x) (L.indexAt y) y •
      mfderiv 𝓘(ℂ,F) 𝓘(ℂ,F) (chartAt F x) y (e (V y)) =
    e (L.factor (L.indexAt x) (L.indexAt y) y •
      mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E) (chartAt E x) y (V y))
  have hy' : y ∈ (chartAt F x).source := hy
  erw [e.map_smul, mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,E)) hy,
      mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℂ,F)) hy']
  exact congrArg (_ • ·) (coordChange_apply e hy (V y))

end ComplexGeometry.SurfaceIndex
