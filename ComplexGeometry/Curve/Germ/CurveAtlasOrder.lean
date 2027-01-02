module

public import ComplexGeometry.Curve.Germ.CurveOrder
public import Mathlib.Analysis.InnerProductSpace.Basic
import TauCeti.Geometry.Manifold.Complex.Chart

/-!
# Orders of germs in arbitrary compatible curve charts
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {y : D} {c : OpenPartialHomeomorph D ℂ} (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 D)
  (hy : y ∈ c.source)

include hc hy

theorem analyticAt_comp_curveChart {f : D → ℂ} (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f y) :
    AnalyticAt ℂ (f ∘ c.symm) (c y) := by
  have hf' := (analyticAt_symm_curveChart_iff y (mem_chart_source ℂ y)).mpr hf
  have ha := TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  apply (hf'.comp_of_eq ha (by rw [comp_apply, c.left_inv hy])).congr
  have h := (c.continuousAt_symm (c.map_source hy)).tendsto
  rw [c.left_inv hy] at h
  filter_upwards [h.eventually ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))]
    with z hz
  simp only [comp_apply, (chartAt ℂ y).left_inv hz]

theorem contMDiffAt_comp_curveChart {f : ℂ → ℂ} (hf : AnalyticAt ℂ f (c y)) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f ∘ c) y := by
  apply (analyticAt_symm_curveChart_iff y (mem_chart_source ℂ y)).mp
  have ha := TauCeti.analyticAt_symm_trans (chart_mem_maximalAtlas y) hc (mem_chart_source ℂ y) hy
  exact hf.comp_of_eq ha (by rw [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])

theorem analyticOrderAt_comp_curveChart (f : D → ℂ) :
    analyticOrderAt (f ∘ c.symm) (c y) = curveOrderAt f y := by
  have ha := TauCeti.analyticAt_symm_trans hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  have hd := TauCeti.deriv_symm_trans_ne_zero hc (chart_mem_maximalAtlas y) hy (mem_chart_source ℂ y)
  have he := analyticOrderAt_comp_of_deriv_ne_zero (f := f ∘ (chartAt ℂ y).symm) ha hd
  rw [comp_apply, c.left_inv hy] at he
  refine Eq.trans (analyticOrderAt_congr ?_) he
  have h := (c.continuousAt_symm (c.map_source hy)).tendsto
  rw [c.left_inv hy] at h
  filter_upwards [h.eventually ((chartAt ℂ y).open_source.mem_nhds (mem_chart_source ℂ y))]
    with z hz
  simp only [comp_apply, (chartAt ℂ y).left_inv hz]

end ComplexGeometry
