module

import ComplexGeometry.Analysis.Hypersurface.Path.ZeroSetPaths
import ComplexGeometry.Analysis.CriticalLocus.CountableCriticalValues
import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Local constancy of a holomorphic function on its critical locus
-/

public section

open Set Filter
open scoped Topology

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {x : E} {f : E → ℂ}

/-- Every sufficiently nearby critical point has the central value.
A path in the critical set has connected image inside a countable set.
This argument requires no smoothness of the selected path. -/
theorem eventually_eq_of_fderiv_eq_zero (ha : AnalyticAt ℂ f x) :
    ∀ᶠ y in 𝓝 x, fderiv ℂ f y = 0 → f y = f x := by
  by_cases hx : fderiv ℂ f x = 0
  · let V := {z | AnalyticAt ℂ f z}
    have hv : V ∈ 𝓝 x := ha.eventually_analyticAt
    filter_upwards [eventually_joinedIn_zero_set ha.fderiv hx hv] with y hy he
    obtain ⟨γ,hγ⟩ := hy he
    have hA : AnalyticOnNhd ℂ f (range γ) := by
      rintro _ ⟨t,rfl⟩
      exact (hγ t).1
    have hC : ∀ z ∈ range γ, fderiv ℂ f z = 0 := by
      rintro _ ⟨t,rfl⟩
      exact (hγ t).2
    have hs := (countable_image_of_fderiv_eq_zero hA hC).isTotallyDisconnected _
      (Subset.refl _) ((isPreconnected_range γ.continuous).image f hA.continuousOn)
    exact hs (mem_image_of_mem _ ⟨1,γ.target⟩) (mem_image_of_mem _ ⟨0,γ.source⟩)
  exact (ha.fderiv.continuousAt.eventually_ne hx).mono fun _ h he ↦ (h he).elim

end ComplexGeometry
