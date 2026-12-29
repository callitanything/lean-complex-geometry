module

public import ComplexGeometry.Manifold.VectorField.ChartVelocity

/-!
# A continuous field in preferred tangent coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Bundle Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {V W : X → E} {x : X}

theorem continuous_tangent_iff_chartVelocity :
    Continuous (fun x ↦ TotalSpace.mk' (E := TangentSpace 𝓘(ℂ,E)) E x (V x)) ↔
    ∀ x, ContinuousAt (chartVelocity V x) x := by
  rw [continuous_iff_continuousAt]
  exact forall_congr' fun x ↦ FiberBundle.continuousAt_section E (E := TangentSpace 𝓘(ℂ,E))
    (s := fun y ↦ (V y : TangentSpace 𝓘(ℂ,E) y)) x

theorem continuousAt_chartVelocity_add (hv : ContinuousAt (chartVelocity V x) x)
    (hw : ContinuousAt (chartVelocity W x) x) :
    ContinuousAt (chartVelocity (V + W) x) x := by
  apply (hv.add hw).congr_of_eventuallyEq
  filter_upwards [] with y
  exact map_add (tangentCoordChange 𝓘(ℂ,E) y x y) _ _

theorem continuousAt_chartVelocity_zero (h : ∀ᶠ y in 𝓝 x, V y = 0) :
    ContinuousAt (chartVelocity V x) x := by
  apply (continuousAt_const (y := (0 : E))).congr_of_eventuallyEq
  filter_upwards [h] with y hy
  rw [chartVelocity,hy,map_zero]

theorem continuousAt_chartVelocity_of_fixed {a : X} (hx : x ∈ (chartAt E a).source)
    (hv : ContinuousAt (chartVelocity V a) x) :
    ContinuousAt (chartVelocity V x) x := by
  have h := continuousOn_tangentCoordChange (I := 𝓘(ℂ,E)) a x
  rw [extChartAt_source,extChartAt_source] at h
  have hn := inter_mem ((chartAt E a).open_source.mem_nhds hx)
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))
  apply ((h.continuousAt hn).clm_apply hv).congr_of_eventuallyEq
  filter_upwards [hn] with y hy
  exact (chartVelocity_change V hy.1 hy.2).symm

end ComplexGeometry
