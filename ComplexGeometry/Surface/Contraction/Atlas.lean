module

public import ComplexGeometry.Surface.Contraction.Chart
import ComplexGeometry.Surface.Blowup.PointBlowupManifold

/-!
# A chart family for the contraction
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

def patch : Option X → OpenPartialHomeomorph D.Space E
  | none => D.centerChart
  | some x => D.outside.trans (chartAt E x)

open scoped Classical in
def patchIndex (y : D.Space) : Option X :=
  if y = D.center then none else some (D.rep y)

theorem mem_patch (y : D.Space) : y ∈ (D.patch (D.patchIndex y)).source := by
  by_cases h : y = D.center
  · subst y
    rw [patchIndex, ite_eq_left rfl]
    exact D.center_mem
  · rw [patchIndex, ite_eq_right h]
    exact ⟨h,mem_chart_source E (D.rep y)⟩

instance : ChartedSpace E D.Space where
  atlas := range D.patch
  chartAt y := D.patch (D.patchIndex y)
  mem_chart_source := D.mem_patch
  chart_mem_atlas y := ⟨D.patchIndex y,rfl⟩

theorem chartAt_center : chartAt E D.center = D.centerChart := by
  change D.patch (D.patchIndex D.center) = _
  rw [patchIndex,ite_eq_left rfl]
  rfl

theorem chartAt_outside {y : D.Space} (hy : y ≠ D.center) :
    chartAt E y = D.outside.trans (chartAt E (D.rep y)) :=
  congrArg D.patch (ite_eq_right hy : D.patchIndex y = some (D.rep y))

omit [T2Space X] in
theorem contMDiffAt_coordinate_project {x : X} (hx : x ∈ D.localMap.target) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (D.coordinate ∘ D.project) x := by
  rw [show D.coordinate ∘ D.project = blowdown e (0 : E) ∘ D.localMap.symm from
    funext D.coordinate_project]
  exact (contMDiff_blowdown _ _ _).comp x
    (D.localMap.symm.contMDiffOn.contMDiffAt (D.localMap.open_target.mem_nhds hx))

theorem contMDiffAt_rep_project {x : X} (hx : x ∉ range i) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (D.rep ∘ D.project) x := by
  apply contMDiffAt_id.congr_of_eventuallyEq
  filter_upwards [D.compact_range.isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact D.rep_project hy

theorem contMDiffAt_rep_param {v : E} (hv : v ∈ D.centerChart.target)
    (hne : D.param v ≠ D.center) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (D.rep ∘ D.param) v := by
  have hn : v ≠ 0 := fun h ↦ hne (h.symm ▸ D.param_zero)
  have hm : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (D.localMap ∘ lift e (0 : E)) v :=
    (D.localMap.contMDiffOn.contMDiffAt (D.localMap.open_source.mem_nhds hv)).comp v
      (contMDiffAt_lift _ _ hn)
  have hx : (D.localMap ∘ lift e (0 : E)) v ∉ range i := mt D.project_eq_center.mpr hne
  exact (D.contMDiffAt_rep_project hx).comp (f := D.localMap ∘ lift e (0 : E)) v hm

end Contraction

end ComplexGeometry
