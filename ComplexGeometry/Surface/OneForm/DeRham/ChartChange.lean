module

public import ComplexGeometry.Surface.OneForm.DeRham.Chart
import ComplexGeometry.Surface.OneForm.DeRham.Change
public import ComplexGeometry.Manifold.Canonical.Section.Power
public import ComplexGeometry.Surface.OneForm.DeRham.Exterior

/-!
# The coordinate law for the exterior derivative on a surface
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

theorem inChart_change (α : X → E →L[ℂ] ℂ)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    let u := chartAt E b ∘ (chartAt E a).symm
    inChart α a =ᶠ[𝓝 (chartAt E a x)] fun y ↦ (inChart α b (u y)).comp (fderiv ℂ u y) := by
  intro u
  filter_upwards [(chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha),
    ((chartAt E a).tendsto_symm ha).eventually ((chartAt E b).open_source.eventually_mem hb)]
    with y hy hy'
  have ht : tangentCoordChange 𝓘(ℂ,E) a b ((chartAt E a).symm y) = fderiv ℂ u y := by
    rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    exact congrArg (fderiv ℂ u) ((chartAt E a).right_inv hy)
  change chartCovector α a ((chartAt E a).symm y) =
    (inChart α b (chartAt E b ((chartAt E a).symm y))).comp (fderiv ℂ u y)
  rw [inChart_apply hy',← ht,chartCovector_change α ((chartAt E a).map_target hy) hy']

/-- Exterior derivative stored in the preferred canonical frames. -/
def differential (α : X → E →L[ℂ] ℂ) (x : X) : ℂ :=
  exterior e (inChart α x) (chartAt E x x)

theorem differential_congr (h : α =ᶠ[𝓝 x] β) :
    differential e α x = differential e β x :=
  exterior_congr e (inChart_congr h (mem_chart_source E x))

theorem exterior_inChart (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    exterior e (inChart α a) (chartAt E a x) = transition E x a x * differential e α x := by
  have hx := mem_chart_source E x
  let u := chartAt E x ∘ (chartAt E a).symm
  have he : u (chartAt E a x) = chartAt E x x := congrArg _ ((chartAt E a).left_inv ha)
  have hu : ContDiffAt ℂ ∞ u (chartAt E a x) := by
    have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm (chartAt E a x) :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)
        ((chartAt E a).map_source ha)
    exact ((contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ,E)) (chart_mem_maximalAtlas x)
      hx).comp_of_eq hs ((chartAt E a).left_inv ha)).contDiffAt
  have hv : DifferentiableAt ℂ (inChart α x) (u (chartAt E a x)) := by
    rw [he]
    exact (h.inChart hx).differentiableAt (by simp)
  refine (exterior_congr e (inChart_change α ha hx)).trans
    ((exterior_pullback e hu hv).trans ?_)
  rw [he, transition, tangentCoordChange_def, modelWithCornersSelf_coe, range_id,
    fderivWithin_univ]
  rfl

end ComplexGeometry.HolomorphicDeRham
