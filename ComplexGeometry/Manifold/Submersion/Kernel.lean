module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The kernel model of a surjective linear map
-/

public section

open Function Module

namespace ComplexGeometry

/-- The source of a surjective linear map between finite-dimensional complex normed spaces is
linearly equivalent to the product of its kernel and target. -/
theorem nonempty_linearEquiv_ker_prod {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] [NormedAddCommGroup D] [NormedSpace ℂ D] [FiniteDimensional ℂ D]
    (L : E →L[ℂ] D) (hL : Surjective L) :
    Nonempty (E ≃ₗ[ℂ] (LinearMap.ker L.toLinearMap) × D) := by
  let f : E →ₗ[ℂ] D := L.toLinearMap
  let F := LinearMap.ker f
  have hf : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr hL
  have hdim : finrank ℂ E = finrank ℂ (F × D) := by
    have hr := LinearMap.finrank_range_add_finrank_ker f
    rw [hf, finrank_top] at hr
    rw [finrank_prod]
    exact hr.symm.trans (Nat.add_comm _ _)
  exact FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hdim

end ComplexGeometry
