module

public import ComplexGeometry.Sheaf.HolomorphicForm.Regular
public import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Cotangent.Canonical

/-!
# The exterior derivative of holomorphic forms

The derivative is taken in the preferred chart at each point and stored
there. The pullback formula shows that every chart containing the point
gives the same form. The convention is Mathlib's: the value on
`v₀, ..., vₚ` is the sum over `i` of `(-1)ⁱ` times the derivative in the
direction `vᵢ` of the value on the other vectors, without a factor `1/(p+1)`.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.HolomorphicForm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {p : ℕ} {x a b : X} {α β : X → E [⋀^Fin p]→L[ℂ] ℂ}

/-- The form in the coordinates of the chart at `a`. -/
def inChart (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (a : X) : E → E [⋀^Fin p]→L[ℂ] ℂ :=
  inFrame α a ∘ (chartAt E a).symm

theorem inChart_apply (ha : x ∈ (chartAt E a).source) :
    inChart α a (chartAt E a x) = inFrame α a x := by
  rw [inChart,comp_apply,(chartAt E a).left_inv ha]

theorem inChart_congr (he : α =ᶠ[𝓝 x] β) (ha : x ∈ (chartAt E a).source) :
    inChart α a =ᶠ[𝓝 (chartAt E a x)] inChart β a := by
  filter_upwards [((chartAt E a).tendsto_symm ha).eventually he] with y hy
  simp only [inChart,comp_apply,inFrame,hy]

theorem RegularAt.inChart (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    ContDiffAt ℂ ∞ (inChart α a) (chartAt E a x) := by
  have hs : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm (chartAt E a x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)
      ((chartAt E a).map_source ha)
  exact (((regularAt_iff_chart ha).mp h).comp_of_eq hs ((chartAt E a).left_inv ha)).contDiffAt

/-- A change of charts pulls back the coordinate form. -/
theorem inChart_change (α : X → E [⋀^Fin p]→L[ℂ] ℂ)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    let u := chartAt E b ∘ (chartAt E a).symm
    inChart α a =ᶠ[𝓝 (chartAt E a x)]
      fun y ↦ (inChart α b (u y)).compContinuousLinearMap (fderiv ℂ u y) := by
  intro u
  filter_upwards [(chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha),
    ((chartAt E a).tendsto_symm ha).eventually ((chartAt E b).open_source.eventually_mem hb)]
    with y hy hy'
  have ht : tangentCoordChange 𝓘(ℂ,E) a b ((chartAt E a).symm y) = fderiv ℂ u y := by
    rw [tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
    exact congrArg (fderiv ℂ u) ((chartAt E a).right_inv hy)
  change inFrame α a ((chartAt E a).symm y) =
    (inChart α b (chartAt E b ((chartAt E a).symm y))).compContinuousLinearMap (fderiv ℂ u y)
  rw [inChart_apply hy',← ht,inFrame_change α ((chartAt E a).map_target hy) hy']

/-- The exterior derivative, stored in the preferred chart at each point. -/
def differential (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (x : X) : E [⋀^Fin (p + 1)]→L[ℂ] ℂ :=
  extDeriv (inChart α x) (chartAt E x x)

theorem differential_congr (h : α =ᶠ[𝓝 x] β) : differential α x = differential β x :=
  (inChart_congr h (mem_chart_source E x)).extDeriv_eq

/-- The derivative may be computed in any chart containing the point. -/
theorem extDeriv_inChart (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    extDeriv (inChart α a) (chartAt E a x) = inFrame (differential α) a x := by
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
  refine (inChart_change α ha hx).extDeriv_eq.trans ((extDeriv_pullback hv hu (by simp)).trans ?_)
  rw [he,inFrame,tangentCoordChange_def,modelWithCornersSelf_coe,range_id,fderivWithin_univ]
  rfl

theorem inChart_differential (h : ∀ᶠ y in 𝓝 x, RegularAt α y) (ha : x ∈ (chartAt E a).source) :
    inChart (differential α) a =ᶠ[𝓝 (chartAt E a x)] extDeriv (inChart α a) := by
  have hs := (chartAt E a).tendsto_symm ha
  filter_upwards [(chartAt E a).open_target.mem_nhds ((chartAt E a).map_source ha),
    hs.eventually h] with y hy hr
  have hh := extDeriv_inChart hr ((chartAt E a).map_target hy)
  rw [(chartAt E a).right_inv hy] at hh
  exact hh.symm

/-- The exterior derivative of a holomorphic form is holomorphic. -/
theorem regularAt_differential (h : ∀ᶠ y in 𝓝 x, RegularAt α y) :
    RegularAt (differential α) x := by
  have hx := mem_chart_source E x
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E x) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hx
  apply ((TauCeti.contDiffAt_extDeriv (r := ∞) (h.self_of_nhds.inChart hx) (by simp)).contMDiffAt.comp x hc).congr_of_eventuallyEq
  filter_upwards [h,(chartAt E x).open_source.eventually_mem hx] with y hy hy'
  exact (extDeriv_inChart hy hy').symm

/-- The exterior derivative applied twice is zero. -/
theorem differential_differential (h : ∀ᶠ y in 𝓝 x, RegularAt α y) :
    differential (differential α) x = 0 := by
  have hx := mem_chart_source E x
  exact (inChart_differential h hx).extDeriv_eq.trans
    (extDeriv_extDeriv_apply (h.self_of_nhds.inChart hx) (by simp))

theorem differential_add (h : RegularAt α x) (k : RegularAt β x) :
    differential (α + β) x = differential α x + differential β x :=
  extDeriv_add ((h.inChart (mem_chart_source E x)).differentiableAt (by simp))
    ((k.inChart (mem_chart_source E x)).differentiableAt (by simp))

theorem differential_smul (c : ℂ) (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (x : X) :
    differential (c • α) x = c • differential α x :=
  extDeriv_smul c (inChart α x)

end ComplexGeometry.HolomorphicForm
