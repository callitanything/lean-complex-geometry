module

public import ComplexGeometry.Surface.Contraction.Atlas
import ComplexGeometry.Surface.Blowup.PointBlowupManifold
import ComplexGeometry.Surface.Contraction.Manifold
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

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


theorem centeredChart_apply (y : D.Space) :
    PointBlowup.centeredChart e D.center y = e (D.coordinate y) := by
  rw [PointBlowup.centeredChart_apply,D.chartAt_center]
  change e (D.coordinate y - D.coordinate D.center) = _
  rw [D.coordinate_center,sub_zero]

theorem centeredChart_source :
    (centeredChart e D.center).source = D.centerChart.source := by
  change (chartAt E D.center).source = _
  rw [D.chartAt_center]

omit [T2Space X] in
theorem planeCenteredChart (e : E ≃L[ℂ] ℂ × ℂ) (v : E) :
    centeredChart e (0 : E) v = e v := by
  rw [PointBlowup.centeredChart_apply]
  change e (v - 0) = _
  rw [sub_zero]

def modelPoint (p : PointBlowup e D.center) : PointBlowup e (0 : E) where
  base := D.coordinate p.base
  direction := p.direction
  outside := by
    intro h
    have hn : p.base ≠ D.center := fun he ↦ h (he.symm ▸ D.coordinate_center)
    rw [p.outside hn,Function.comp_apply,Function.comp_apply,D.centeredChart_apply,
      planeCenteredChart]

theorem modelPoint_mem {p : PointBlowup e D.center} (hp : p.base ∈ D.centerChart.source) :
    D.modelPoint p ∈ D.localMap.source :=
  (D.lift_base_mem _).mp (D.centerChart.map_source hp)

theorem project_modelPoint {p : PointBlowup e D.center} (hp : p.base ∈ D.centerChart.source) :
    D.project (D.localMap (D.modelPoint p)) = p.base :=
  (D.param_base (D.modelPoint p)).symm.trans (D.param_coordinate hp)

variable [IsManifold 𝓘(ℂ,E) ∞ X]

theorem contMDiffAt_modelPoint {p : PointBlowup e D.center} (hp : p.base ∈ D.centerChart.source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.modelPoint p := by
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ D.coordinate p.base := by
    have hm : D.centerChart ∈ maximalAtlas 𝓘(ℂ,E) ∞ D.Space := by
      rw [← D.chartAt_center]
      exact chart_mem_maximalAtlas _
    exact contMDiffAt_of_mem_maximalAtlas hm hp
  rw [PointBlowup.contMDiffAt_iff]
  exact ⟨hc.comp (f := blowdown e D.center) p (contMDiff_blowdown _ _ p),
    fun _ ↦ contMDiffAt_direction_on e D.center (p := p) (D.centeredChart_source.symm.le hp)⟩

end Contraction

end ComplexGeometry
