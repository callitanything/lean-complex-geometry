module

import ComplexGeometry.AnalyticSet.Arc.DetectingArc
import ComplexGeometry.AnalyticSet.Arc.ArcDilation
import ComplexGeometry.Curve.Germ.CurveDivisibility
public import ComplexGeometry.Analysis.HalfPlane.UpperDisc
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# A holomorphic disc through a point avoiding an analytic equation off the center
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Metric

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ, E) ∞ M]

theorem exists_filling_disk_of_equation {x : M} {V : Opens M} {f : M → ℂ}
    (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f x)
    (hn : ¬ f =ᶠ[𝓝 x] 0)
    (hv : ∀ᶠ y in 𝓝 x, f y ≠ 0 → y ∈ V) :
    ∃ d : ℂ → M, d 0 = x ∧ ContMDiffOn 𝓘(ℂ) 𝓘(ℂ, E) ∞ d (ball 0 1) ∧
      ∃ j : C(UpperDisc.disc, V), ∀ z, (j z).val = d z.val := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℂ E
  obtain ⟨c, hc0, hc, hne, _⟩ := exists_detecting_arc hf hf hn hn
  have hfc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (f ∘ c) 0 := by
    have hf' : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ f (c 0) := hc0.symm ▸ hf
    exact hf'.comp 0 hc
  have hord : curveOrderAt (f ∘ c) 0 ≠ ⊤ := by
    intro h
    exact hne (curveOrderAt_eq_top.mp h)
  have hv' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), c z ∈ V := by
    have ht : Tendsto c (𝓝 (0 : ℂ)) (𝓝 x) := hc0 ▸ hc.continuousAt.tendsto
    filter_upwards [(ht.eventually hv).filter_mono nhdsWithin_le_nhds,
      eventually_ne_zero_of_curveOrderAt_ne_top hfc hord] with z hz hnz
    exact hz hnz
  obtain ⟨r, hr, hd, j, hj⟩ := exists_filling_disk_of_arc hc hv'
  refine ⟨fun z ↦ c (r * z), ?_, hd, j, hj⟩
  simpa using hc0

end ComplexGeometry
