module

public import ComplexGeometry.Manifold.OneForm.Holomorphic.Basic

/-!
# Change of frame for holomorphic one-forms
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a b : X}

/-- The derivative of the fixed transition is holomorphic on the overlap. -/
theorem contMDiffAt_tangentCoordChange_complex (ha : x ∈ (chartAt E a).source)
    (hb : x ∈ (chartAt E b).source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] E) ∞ (tangentCoordChange 𝓘(ℂ,E) a b) x := by
  have h₁ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a) x :=
    contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas a) ha
  have h₂ : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (chartAt E a).symm (chartAt E a x) :=
    contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas a)
      ((chartAt E a).map_source ha)
  have hc : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (chartAt E b ∘ (chartAt E a).symm) (chartAt E a x) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas b) hb).comp_of_eq
      h₂ ((chartAt E a).left_inv ha)
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ (chartAt E b ∘ (chartAt E a).symm)) (chartAt E a x) :=
    hc.contDiffAt.fderiv_right (by simp)
  apply (hd.contMDiffAt.comp x h₁).congr_of_eventuallyEq
  filter_upwards with y
  rw [tangentCoordChange_def, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  rfl

namespace holomorphicOneForms

theorem contMDiffAt_chartCovector (α : holomorphicOneForms E X)
    (ha : x ∈ (chartAt E a).source) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E →L[ℂ] ℂ) ∞ (chartCovector α.val a) x := by
  have hx := mem_chart_source E x
  apply ((α.property x).clm_comp
    (contMDiffAt_tangentCoordChange_complex ha hx)).congr_of_eventuallyEq
  filter_upwards [(chartAt E a).open_source.mem_nhds ha,
    (chartAt E x).open_source.mem_nhds hx] with y hy hy'
  exact chartCovector_change _ hy hy'

theorem contMDiffAt_apply (α : holomorphicOneForms E X)
    (ha : x ∈ (chartAt E a).source) (v : E) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ chartCovector α.val a y v) x :=
  (contMDiffAt_chartCovector α ha).clm_apply contMDiffAt_const

end holomorphicOneForms

end ComplexGeometry
