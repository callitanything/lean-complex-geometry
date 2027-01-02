module

import ComplexGeometry.Manifold.Chart.ChartFunctions
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# Order of a scalar holomorphic germ on a curve

Compute the order in the chart at the point. The value at a germ
that vanishes identically is infinity. Use the order laws for germs
that are holomorphic at the given point.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B]
  {f g : B → ℂ} {b : B}

/-- Vanishing order, with the conventions of Mathlib's `analyticOrderAt`. -/
def curveOrderAt (f : B → ℂ) (b : B) : ℕ∞ :=
  analyticOrderAt (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b)

theorem analyticAt_symm_curveChart_iff (a : B) (ha : b ∈ (chartAt ℂ a).source) :
    AnalyticAt ℂ (f ∘ (chartAt ℂ a).symm) (chartAt ℂ a b) ↔
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b :=
  analyticAt_symm_chart_iff a ha

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem curveOrderAt_congr (h : f =ᶠ[𝓝 b] g) :
    curveOrderAt f b = curveOrderAt g b := by
  apply analyticOrderAt_congr
  have ht : Tendsto (chartAt ℂ b).symm (𝓝 (chartAt ℂ b b)) (𝓝 b) := by
    have hh := (chartAt ℂ b).continuousAt_symm ((chartAt ℂ b).map_source (mem_chart_source ℂ b))
    change Tendsto (chartAt ℂ b).symm (𝓝 (chartAt ℂ b b)) (𝓝 ((chartAt ℂ b).symm (chartAt ℂ b b))) at hh
    rwa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)] at hh
  exact h.comp_tendsto ht

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem curveOrderAt_eq_top :
    curveOrderAt f b = ⊤ ↔ ∀ᶠ z in 𝓝 b, f z = 0 := by
  rw [curveOrderAt, analyticOrderAt_eq_top]
  constructor
  · intro h
    have hh := ((chartAt ℂ b).continuousAt (mem_chart_source ℂ b)).eventually h
    filter_upwards [hh, (chartAt ℂ b).open_source.mem_nhds (mem_chart_source ℂ b)] with z hz hz'
    simpa only [Function.comp_apply, (chartAt ℂ b).left_inv hz'] using hz
  · intro h
    have ht : Tendsto (chartAt ℂ b).symm (𝓝 (chartAt ℂ b b)) (𝓝 b) := by
      have hh := (chartAt ℂ b).continuousAt_symm ((chartAt ℂ b).map_source (mem_chart_source ℂ b))
      change Tendsto (chartAt ℂ b).symm (𝓝 (chartAt ℂ b b)) (𝓝 ((chartAt ℂ b).symm (chartAt ℂ b b))) at hh
      rwa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)] at hh
    exact ht.eventually h

theorem curveOrderAt_eq_zero (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) :
    curveOrderAt f b = 0 ↔ f b ≠ 0 := by
  have ha := (analyticAt_symm_curveChart_iff (f := f) b (mem_chart_source ℂ b)).mpr hf
  rw [curveOrderAt, ha.analyticOrderAt_eq_zero]
  simp only [Function.comp_apply, (chartAt ℂ b).left_inv (mem_chart_source ℂ b)]

/-- The order of a product is the sum of the orders. -/
theorem curveOrderAt_mul (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b)
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b) :
    curveOrderAt (fun z ↦ f z * g z) b = curveOrderAt f b + curveOrderAt g b := by
  have hfa := (analyticAt_symm_curveChart_iff (f := f) b (mem_chart_source ℂ b)).mpr hf
  have hga := (analyticAt_symm_curveChart_iff (f := g) b (mem_chart_source ℂ b)).mpr hg
  exact analyticOrderAt_mul hfa hga

/-- The order of a power is its exponent times the order. -/
theorem curveOrderAt_pow (hf : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f b) (n : ℕ) :
    curveOrderAt (fun z ↦ f z ^ n) b = (n : ℕ∞) * curveOrderAt f b := by
  have hfa := (analyticAt_symm_curveChart_iff (f := f) b (mem_chart_source ℂ b)).mpr hf
  change analyticOrderAt ((f ∘ (chartAt ℂ b).symm) ^ n) _ = _
  simpa [curveOrderAt, nsmul_eq_mul] using analyticOrderAt_pow hfa n

/-- On the complex line, curve order is analytic order. -/
@[simp] theorem curveOrderAt_model (F : ℂ → ℂ) (z : ℂ) :
    curveOrderAt F z = analyticOrderAt F z := by
  simp [curveOrderAt, chartAt_self_eq]

end ComplexGeometry
