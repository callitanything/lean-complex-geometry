module

public import ComplexGeometry.Surfaces.ContractionOutside

/-!
# Comparing the chart at the contracted point with the standard plane
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

variable [T2Space X]


theorem centredChart_apply (y : D.Space) :
    PointBlowup.centredChart e D.centre y = e (D.coordinate y) := by
  rw [PointBlowup.centredChart_apply,D.chartAt_centre]
  change e (D.coordinate y - D.coordinate D.centre) = _
  rw [D.coordinate_centre,sub_zero]

theorem centredChart_source :
    (centredChart e D.centre).source = D.centreChart.source := by
  change (chartAt E D.centre).source = _
  rw [D.chartAt_centre]

omit [T2Space X] in
theorem planeCentredChart (e : E ≃L[ℂ] ℂ × ℂ) (v : E) :
    centredChart e (0 : E) v = e v := by
  rw [PointBlowup.centredChart_apply]
  change e (v - 0) = _
  rw [sub_zero]

def modelPoint (p : PointBlowup e D.centre) : PointBlowup e (0 : E) where
  base := D.coordinate p.base
  direction := p.direction
  outside := by
    intro h
    have hn : p.base ≠ D.centre := fun he ↦ h (he.symm ▸ D.coordinate_centre)
    rw [p.outside hn,Function.comp_apply,Function.comp_apply,D.centredChart_apply,
      planeCentredChart]

theorem modelPoint_mem {p : PointBlowup e D.centre} (hp : p.base ∈ D.centreChart.source) :
    D.modelPoint p ∈ D.localMap.source :=
  (D.lift_base_mem _).mp (D.centreChart.map_source hp)

theorem project_modelPoint {p : PointBlowup e D.centre} (hp : p.base ∈ D.centreChart.source) :
    D.project (D.localMap (D.modelPoint p)) = p.base :=
  (D.param_base (D.modelPoint p)).symm.trans (D.param_coordinate hp)

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem contMDiffAt_modelPoint {p : PointBlowup e D.centre} (hp : p.base ∈ D.centreChart.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.modelPoint p := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.coordinate p.base := by
    have hm : D.centreChart ∈ maximalAtlas 𝓘(ℂ,E) ∞ D.Space := by
      rw [← D.chartAt_centre]
      exact chart_mem_maximalAtlas _
    exact contMDiffAt_of_mem_maximalAtlas hm hp
  rw [PointBlowup.contMDiffAt_iff]
  exact ⟨hc.comp (f := blowdown e D.centre) p (contMDiff_blowdown _ _ p),
    fun _ ↦ contMDiffAt_direction_on e D.centre (p := p) (D.centredChart_source.symm.le hp)⟩

end Contraction

end ComplexGeometry
