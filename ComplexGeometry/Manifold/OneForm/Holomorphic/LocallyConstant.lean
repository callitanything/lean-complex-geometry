module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Local constancy of a primitive of the zero form
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {x : X} {u : X → ℂ}

/-- A scalar function with vanishing differential on a neighborhood
of the point is constant on a possibly smaller neighborhood. -/
theorem eventually_eq_of_mvfderiv_zero
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u y ∧ mvfderiv 𝓘(ℂ,E) u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  let e := chartAt E x
  have hm : x ∈ e.source := mem_chart_source E x
  have ht := e.map_source hm
  have hd : ∀ᶠ z in 𝓝 (e x), DifferentiableAt ℂ (u ∘ e.symm) z ∧
      fderiv ℂ (u ∘ e.symm) z = 0 := by
    have he := e.continuousAt_symm ht
    rw [ContinuousAt, e.left_inv hm] at he
    filter_upwards [e.open_target.eventually_mem ht, he.eventually h] with z hz hu
    have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ e.symm z :=
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz
    refine ⟨(contMDiffAt_iff_contDiffAt.mp (hu.1.comp z hg)).differentiableAt (by simp), ?_⟩
    have hh := mvfderiv_comp z (hu.1.mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))
    rw [mvfderiv_eq_fderiv, hu.2] at hh
    exact hh.trans (by ext; rfl)
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hd
  let U := Metric.ball (e x) r
  have hs : DifferentiableOn ℂ (u ∘ e.symm) U := fun z hz ↦
    (hU hz).1.differentiableWithinAt
  have hzero : EqOn (fderiv ℂ (u ∘ e.symm)) 0 U := fun _ hz ↦ (hU hz).2
  filter_upwards [e.open_source.eventually_mem hm,
    (e.continuousAt hm).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hr)] with y hy hy'
  have h' := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected hs hzero hy' (Metric.mem_ball_self hr)
  simpa only [comp_apply,e.left_inv hy,e.left_inv hm] using h'

end ComplexGeometry
