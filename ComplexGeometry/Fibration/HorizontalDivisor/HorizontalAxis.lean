module

import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalDisc
public import ComplexGeometry.AnalyticSet.Arc.TransverseArc
public import ComplexGeometry.Fibration.HorizontalDivisor.HorizontalBox

/-!
# The central transverse germ in a horizontal box
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric Manifold

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

namespace HorizontalBox

variable (H : HorizontalBox E p b x)

/-- The central disc parametrized by the second coordinate. Only its germ is used. -/
def axis (z : ℂ) : X := H.chart.symm ((H.chart x).1,z)

theorem axis_zero : H.axis 0 = x := H.point_center

theorem eventually_axis_mem :
    ∀ᶠ z in 𝓝 (0 : ℂ), H.axis z ∈ H.disc (H.chart x).1 := by
  filter_upwards [closedBall_mem_nhds 0 H.pos] with z hz
  exact ⟨z,hz,rfl⟩

theorem axis_transverse : IsTransverseArc E (p ⁻¹' {b}) H.axis := by
  have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (fun z : ℂ ↦ ((H.chart x).1,z)) 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.prodMk contDiffAt_id)
  have h₂ := (H.chart.symm.isLocalDiffeomorphAt _ _ _
    (H.inside (H.mem_box H.center_mem (mem_closedBall_self H.pos.le)))).contMDiffAt
  refine ⟨h₂.comp 0 h₁,fun y ↦ (H.chart y).2,?_,?_,?_⟩
  · rw [H.axis_zero]
    exact (contDiff_snd.contMDiff.contMDiffAt).comp x
      (H.chart.isLocalDiffeomorphAt _ _ _ H.source).contMDiffAt
  · rw [H.axis_zero]
    have hc := (H.chart.isLocalDiffeomorphAt _ _ _ H.source).contMDiffAt.continuousAt
    filter_upwards [H.chart.open_source.mem_nhds H.source,
      hc.preimage_mem_nhds (closedBall_mem_nhds _ H.pos)] with y hy hy'
    have h := H.fiber (H.chart y) hy'
    change p y = b ↔ (H.chart y).2 = 0
    erw [H.chart.left_inv hy] at h
    exact h
  · have he : ((fun y ↦ (H.chart y).2) ∘ H.axis) =ᶠ[𝓝 (0 : ℂ)] id := by
      filter_upwards [closedBall_mem_nhds 0 H.pos] with z hz
      exact congrArg Prod.snd (H.disc_chart H.center_mem hz)
    exact (analyticOrderAt_congr he).trans analyticOrderAt_id

end HorizontalBox

end ComplexGeometry
