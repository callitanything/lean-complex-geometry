module

import Mathlib.Analysis.Calculus.MeanValue
public import ComplexGeometry.Manifold.OneForm.Integral.RealOneForm
import ComplexGeometry.Manifold.OneForm.Integral.OneFormPullback
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Local constancy of the difference of smooth primitives
-/

@[expose] public noncomputable section

open Function Filter Set IsManifold
open scoped Topology Manifold ContDiff

namespace ComplexGeometry

namespace RealOneForm

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M} {α η : RealOneForm E M}
  {u v : M → ℝ}

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem HasPrimitiveAt.constant_of_zero (h : (0 : RealOneForm E M).HasPrimitiveAt u x) :
    ∀ᶠ y in 𝓝 x, u y = u x := by
  let e := chartAt E x
  have hm : x ∈ e.source := mem_chart_source E x
  have ht := e.map_source hm
  have hx : (0 : RealOneForm E M).HasPrimitiveAt u (e.symm (e x)) := by
    rwa [e.left_inv hm]
  have he : ∀ᶠ z in 𝓝 (e x), ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm z :=
    (e.open_target.eventually_mem ht).mono fun _ hz ↦
      contMDiffAt_symm_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hz
  have hc := hx.pullback he
  have hd := hx.coeff_eventuallyEq he
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp (hc.eventually.and hd)
  let g := u ∘ e.symm
  let U := Metric.ball (e x) r
  have hs : DifferentiableOn ℝ g U := fun z hz ↦
    ((contMDiffAt_iff_contDiffAt.mp (hU hz).1.smooth).differentiableAt (by simp)).differentiableWithinAt
  have hzero : EqOn (fderiv ℝ g) 0 U := by
    intro z hz
    exact (hU hz).2.symm.trans rfl
  filter_upwards [e.open_source.eventually_mem hm,
    (e.continuousAt hm).preimage_mem_nhds (Metric.ball_mem_nhds (e x) hr)] with y hy hy'
  have h' := Metric.isOpen_ball.is_const_of_fderiv_eq_zero
    (convex_ball (e x) r).isPreconnected hs hzero hy' (Metric.mem_ball_self hr)
  simpa only [g,comp_apply,e.left_inv hy,e.left_inv hm] using h'

theorem HasPrimitiveAt.sub_eventually_eq (h : α.HasPrimitiveAt u x)
    (k : α.HasPrimitiveAt v x) : ∀ᶠ y in 𝓝 x, u y - v y = u x - v x := by
  have hh := h.sub k
  rw [sub_self] at hh
  exact hh.constant_of_zero

end RealOneForm

end ComplexGeometry
