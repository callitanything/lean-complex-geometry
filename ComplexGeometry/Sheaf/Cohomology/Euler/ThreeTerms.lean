module

import ComplexGeometry.Sheaf.Cohomology.Euler.EulerBoundary
public import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import ComplexGeometry.Sheaf.Cohomology.Euler.Index01
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The first three cohomology dimensions in a short exact sequence
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}

/-- Only the quotient is assumed acyclic in degree two. The first
two terms may have cohomology in arbitrarily high degrees. -/
theorem moduleIndex01_add_finrank_two (hS : S.ShortExact)
    (h₁ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₁ q))
    (h₂ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₂ q))
    (h₃ : ∀ q, FiniteDimensional ℂ (moduleCohomology S.X₃ q))
    (hz : Subsingleton (moduleCohomology S.X₃ 2)) :
    moduleIndex01 S.X₂ + (finrank ℂ (moduleCohomology S.X₂ 2) : ℤ) =
      moduleIndex01 S.X₁ + (finrank ℂ (moduleCohomology S.X₁ 2) : ℤ) +
        moduleIndex01 S.X₃ := by
  have h := moduleEulerChar_partial_sum hS h₁ h₂ h₃ 2
  have hδ : (moduleCohomologyδ hS 2).range = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    ext x
    rw [hz.elim x 0,map_zero,LinearMap.zero_apply]
  have h₀ : finrank ℂ (moduleCohomology S.X₃ 2) = 0 := finrank_zero_of_subsingleton
  rw [hδ,finrank_bot] at h
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,pow_zero,pow_one,
    neg_one_sq,one_mul,neg_one_mul,zero_add,Nat.cast_zero,h₀] at h
  unfold moduleIndex01
  omega

/-- Exactness bounds the first cohomology of the quotient by the
neighboring two terms, without any vanishing assumption. -/
theorem finrank_quotient_one_le (hS : S.ShortExact)
    [FiniteDimensional ℂ (moduleCohomology S.X₂ 1)]
    [FiniteDimensional ℂ (moduleCohomology S.X₃ 1)]
    [FiniteDimensional ℂ (moduleCohomology S.X₁ 2)] :
    finrank ℂ (moduleCohomology S.X₃ 1) ≤ finrank ℂ (moduleCohomology S.X₂ 1) +
      finrank ℂ (moduleCohomology S.X₁ 2) := by
  have h := (moduleCohomologyδ hS 1).finrank_range_add_finrank_ker
  rw [(moduleCohomologyMap_exact_δ hS 1).linearMap_ker_eq] at h
  rw [← h,add_comm]
  exact add_le_add (LinearMap.finrank_range_le _) (Submodule.finrank_le _)

theorem surjective_cohomologyδ_one_of_subsingleton (hS : S.ShortExact)
    (hz : Subsingleton (moduleCohomology S.X₂ 2)) :
    Surjective (moduleCohomologyδ hS 1) :=
  fun y ↦ (moduleCohomologyδ_exact hS 1 y).mp (hz.elim _ _)

end ComplexGeometry
