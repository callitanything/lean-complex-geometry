module

public import ComplexGeometry.AnalyticSet.Equation.ReducedEquation
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# Dividing a reduced local equation by a holomorphic unit
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {Z : Set M} {f : M → ℂ}

theorem IsReducedEquationAt.div_unit {x : M} (hf : IsReducedEquationAt E Z f x)
    {u : M → ℂ} (hu : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ) ∞ u x) (hn : u x ≠ 0) :
    IsReducedEquationAt E Z (fun y ↦ f y / u y) x := by
  have hu_ne : ∀ᶠ y in 𝓝 x, u y ≠ 0 := hu.continuousAt.eventually_ne hn
  refine ⟨hf.regular.div₀ hu hn, ?_, ?_, ?_⟩
  · exact (hf.nonzero.and_eventually hu_ne).mono (fun y hy ↦ div_ne_zero hy.1 hy.2)
  · filter_upwards [hf.support, hu_ne] with y hy hu'
    simpa [div_eq_zero_iff, hu'] using hy
  · intro g hg hzg
    obtain ⟨h, hh, he⟩ := hf.divides g hg hzg
    refine ⟨u * h, hu.mul hh, ?_⟩
    filter_upwards [he, hu_ne] with y hy hu'
    change g y = f y * h y at hy
    change g y = (f y / u y) * (u y * h y)
    rw [hy]
    field_simp

end ComplexGeometry
