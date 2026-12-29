module

public import ComplexGeometry.Surface.OneForm.DeRham.ChartChange

/-!
# Linearity and regularity of the exterior differential on a surface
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

theorem RegularAt.add (h : RegularAt α x) (k : RegularAt β x) : RegularAt (α + β) x :=
  ContMDiffAt.add h k

theorem RegularAt.smul (z : ℂ) (h : RegularAt α x) : RegularAt (z • α) x := by
  have hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun _ : X ↦ z) x := contMDiffAt_const
  exact hz.smul h

theorem differential_add (h : RegularAt α x) (k : RegularAt β x) :
    differential e (α + β) x = differential e α x + differential e β x :=
  exterior_add e ((h.inChart (mem_chart_source E x)).differentiableAt (by simp))
    ((k.inChart (mem_chart_source E x)).differentiableAt (by simp))

theorem differential_smul (z : ℂ) (h : RegularAt α x) :
    differential e (z • α) x = z • differential e α x :=
  exterior_smul e z ((h.inChart (mem_chart_source E x)).differentiableAt (by simp))

theorem differential_regular (h : ∀ᶠ y in 𝓝 x, RegularAt α y)
    (ha : x ∈ (chartAt E a).source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ transition E y a y * differential e α y) x := by
  have hd := exterior_regular e (h.self_of_nhds.inChart ha)
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ha
  apply (hd.contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [h, (chartAt E a).open_source.eventually_mem ha] with y hy hy'
  exact (exterior_inChart e hy hy').symm

end ComplexGeometry.HolomorphicDeRham
