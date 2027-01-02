module

import ComplexGeometry.Surface.OneForm.DeRham.Gradient
import ComplexGeometry.Surface.OneForm.DeRham.Primitive
public import ComplexGeometry.Surface.OneForm.DeRham.ChartChange
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local holomorphic primitives of closed one-forms on complex surfaces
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

theorem chartCovector_injective (ha : x ∈ (chartAt E a).source)
    (he : chartCovector α a x = chartCovector β a x) : α x = β x := by
  rw [← chartCovector_self α x, ← chartCovector_self β x,
    chartCovector_change α (mem_chart_source E x) ha,
    chartCovector_change β (mem_chart_source E x) ha, he]

theorem exists_local_primitive (h : ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = 0) :
    ∃ f : X → ℂ, ∀ᶠ y in 𝓝 x,
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ mvfderiv 𝓘(ℂ,E) f y = α y := by
  let c := chartAt E x
  have hx := mem_chart_source E x
  have hc : ∀ᶠ z in 𝓝 (c x), ContDiffAt ℂ ∞ (inChart α x) z ∧ exterior e (inChart α x) z = 0 := by
    filter_upwards [c.open_target.eventually_mem (c.map_source hx),
      (c.tendsto_symm hx).eventually h] with z hz hα
    have ha := hα.1.inChart (c.map_target hz)
    have hd := exterior_inChart e hα.1 (c.map_target hz)
    rw [c.right_inv hz] at ha hd
    exact ⟨ha, hd.trans (by rw [hα.2,mul_zero])⟩
  obtain ⟨g,hg⟩ := exists_primitive_one e hc
  refine ⟨g ∘ c,?_⟩
  filter_upwards [c.open_source.eventually_mem hx, (c.continuousAt hx).eventually hg] with y hy hh
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ c y :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hy
  refine ⟨hh.1.contMDiffAt.comp y hs,chartCovector_injective hy ?_⟩
  exact (gradient_comp_chart hy hh.1).trans (hh.2.trans (inChart_apply hy))

end ComplexGeometry.HolomorphicDeRham
