module

public import ComplexGeometry.Surface.OneForm.DeRham.ChartChange
import ComplexGeometry.Surface.OneForm.DeRham.Change
import ComplexGeometry.Surface.OneForm.DeRham.Primitive

/-!
# Local holomorphic primitives of sections of the canonical bundle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicDeRham

open Module Metric

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a b : X} {α β : X → E →L[ℂ] ℂ}
  (e : Basis (Fin 2) ℂ E)

/-- A covector in a fixed chart, expressed in the preferred frames. -/
def fromChart (a : X) (η : E → E →L[ℂ] ℂ) (y : X) : E →L[ℂ] ℂ :=
  (η (chartAt E a y)).comp (tangentCoordChange 𝓘(ℂ,E) y a y)

variable {η : E → E →L[ℂ] ℂ}

theorem chartCovector_fromChart (ha : x ∈ (chartAt E a).source) :
    chartCovector (fromChart a η) a x = η (chartAt E a x) := by
  ext v
  simp only [chartCovector, fromChart, ContinuousLinearMap.comp_apply]
  rw [tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨ha,mem_chart_source E x⟩,ha⟩), tangentCoordChange_self (by simpa using ha)]

theorem inChart_fromChart (ha : x ∈ (chartAt E a).source) :
    inChart (fromChart a η) a =ᶠ[𝓝 (chartAt E a x)] η := by
  filter_upwards [(chartAt E a).open_target.eventually_mem ((chartAt E a).map_source ha)] with z hz
  rw [inChart,comp_apply,chartCovector_fromChart ((chartAt E a).map_target hz),
    (chartAt E a).right_inv hz]

theorem regularAt_fromChart (ha : x ∈ (chartAt E a).source)
    (hη : ContDiffAt ℂ ∞ η (chartAt E a x)) : RegularAt (fromChart a η) x := by
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ha
  apply regularAt_of_chart ha
  apply (hη.contMDiffAt.comp x hs).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.eventually_mem ha] with y hy
  exact chartCovector_fromChart hy

variable [FiniteDimensional ℂ E]

theorem exists_local_top_primitive {s : X → ℂ} (h : ∀ᶠ y in 𝓝 x,
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun z ↦ transition E z x z * s z) y) :
    ∃ α : X → E →L[ℂ] ℂ, ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = s y := by
  let c := chartAt E x
  have hx := mem_chart_source E x
  let f : X → ℂ := fun z ↦ transition E z x z * s z
  have hc : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℂ ∞ (f ∘ c.symm) z := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hx),
      (c.tendsto_symm hx).eventually h] with z hz hf
    have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ c.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz
    exact (hf.comp z hs).contDiffAt
  obtain ⟨η,hη⟩ := exists_primitive_two e hc
  refine ⟨fromChart x η,?_⟩
  filter_upwards [c.open_source.eventually_mem hx, (c.continuousAt hx).eventually hη] with y hy hh
  have ha := regularAt_fromChart hy hh.1
  refine ⟨ha, mul_left_cancel₀ (transition_ne_zero (mem_chart_source E y) hy) ?_⟩
  rw [← exterior_inChart e ha hy, exterior_congr e (inChart_fromChart hy),hh.2,comp_apply,
    c.left_inv hy]

end ComplexGeometry.HolomorphicDeRham
