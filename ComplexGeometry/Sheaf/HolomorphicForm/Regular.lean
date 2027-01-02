module

public import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import ComplexGeometry.Manifold.OneForm.Holomorphic.Coordinates

/-!
# Holomorphic alternating forms near a point

A form of degree `p` is stored at each point as an alternating form on the
model space, read in the preferred chart at that point. Holomorphy is
tested after expressing nearby values in one fixed chart. The degree may
exceed the dimension, and no closedness condition is imposed.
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

/-- The form at `x` in the coordinates of the chart at `a`. The arguments are
transported from that chart to the preferred chart at `x`, so this is only
meaningful when `x` lies in the source of the chart at `a`. -/
def inFrame (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (a x : X) : E [⋀^Fin p]→L[ℂ] ℂ :=
  (α x).compContinuousLinearMap (tangentCoordChange 𝓘(ℂ,E) a x x)

theorem inFrame_apply (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (a x : X) (v : Fin p → E) :
    inFrame α a x v = α x (fun i ↦ tangentCoordChange 𝓘(ℂ,E) a x x (v i)) := rfl

theorem inFrame_self (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (x : X) : inFrame α x x = α x := by
  ext v
  rw [inFrame_apply]
  congr 1
  funext i
  exact tangentCoordChange_self (by simp)

theorem inFrame_change (α : X → E [⋀^Fin p]→L[ℂ] ℂ)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    inFrame α a x =
      (inFrame α b x).compContinuousLinearMap (tangentCoordChange 𝓘(ℂ,E) a b x) := by
  ext v
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,inFrame_apply,inFrame_apply]
  congr 1
  funext i
  exact (tangentCoordChange_comp (by
    simp only [extChartAt_source]
    exact ⟨⟨ha,hb⟩,mem_chart_source E x⟩)).symm

theorem inFrame_injective (ha : x ∈ (chartAt E a).source)
    (h : inFrame α a x = inFrame β a x) : α x = β x := by
  rw [← inFrame_self α x,← inFrame_self β x,inFrame_change α (mem_chart_source E x) ha,
    inFrame_change β (mem_chart_source E x) ha,h]

/-- Holomorphy of the coefficients in the chart at the point in question. -/
def RegularAt (α : X → E [⋀^Fin p]→L[ℂ] ℂ) (x : X) : Prop :=
  ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E [⋀^Fin p]→L[ℂ] ℂ) ∞ (inFrame α x) x

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- A constant linear equivalence of the values does not change holomorphy. -/
theorem contMDiffAt_equiv_comp_iff {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G] (L : F ≃L[ℂ] G) {f : X → F} :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,G) ∞ (L ∘ f) x ↔ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ f x :=
  L.toDiffeomorph.contMDiffAt_diffeomorph_comp_iff le_rfl

theorem RegularAt.congr (h : RegularAt α x) (he : α =ᶠ[𝓝 x] β) : RegularAt β x := by
  apply ContMDiffAt.congr_of_eventuallyEq h
  filter_upwards [he] with y hy
  rw [inFrame,inFrame,hy]

omit [IsManifold 𝓘(ℂ,E) ∞ X] in
theorem contMDiffAt_pullback {f : X → E [⋀^Fin p]→L[ℂ] ℂ} {L : X → E →L[ℂ] E}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E [⋀^Fin p]→L[ℂ] ℂ) ∞ f x)
    (hL : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) ∞ L x) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E [⋀^Fin p]→L[ℂ] ℂ) ∞
      (fun y ↦ (f y).compContinuousLinearMap (L y)) x := by
  have hc : ContDiff ℂ ∞ (ContinuousAlternatingMap.compContinuousLinearMapCLM :
      (E →L[ℂ] E) → (E [⋀^Fin p]→L[ℂ] ℂ) →L[ℂ] (E [⋀^Fin p]→L[ℂ] ℂ)) :=
    ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM ∞
  exact (hc.contMDiff.contMDiffAt.comp x hL).clm_apply hf

/-- Holomorphy may be tested in any chart containing the point. -/
theorem regularAt_iff_chart (ha : x ∈ (chartAt E a).source) :
    RegularAt α x ↔ ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E [⋀^Fin p]→L[ℂ] ℂ) ∞ (inFrame α a) x := by
  have hx := mem_chart_source E x
  constructor
  · intro h
    apply (contMDiffAt_pullback h
      (contMDiffAt_tangentCoordChange_complex ha hx)).congr_of_eventuallyEq
    filter_upwards [(chartAt E a).open_source.mem_nhds ha,
      (chartAt E x).open_source.mem_nhds hx] with y hy hy'
    exact inFrame_change _ hy hy'
  · intro h
    apply (contMDiffAt_pullback h
      (contMDiffAt_tangentCoordChange_complex hx ha)).congr_of_eventuallyEq
    filter_upwards [(chartAt E a).open_source.mem_nhds ha,
      (chartAt E x).open_source.mem_nhds hx] with y hy hy'
    exact inFrame_change _ hy' hy

theorem RegularAt.add (h : RegularAt α x) (k : RegularAt β x) : RegularAt (α + β) x :=
  ContMDiffAt.add h k

theorem RegularAt.smul {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (h : RegularAt α x) : RegularAt (fun y ↦ f y • α y) x :=
  ContMDiffAt.smul hf h

theorem regularAt_zero : RegularAt (0 : X → E [⋀^Fin p]→L[ℂ] ℂ) x :=
  contMDiffAt_const (c := (0 : E [⋀^Fin p]→L[ℂ] ℂ))

end ComplexGeometry.HolomorphicForm
