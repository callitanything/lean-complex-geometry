module

import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Short exactness on cohomology after a surjective quotient map
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}

theorem injective_moduleCohomologyMap_succ (hS : S.ShortExact) (q : ℕ)
    (h : Surjective (moduleCohomologyMap q S.g)) :
    Injective (moduleCohomologyMap (q+1) S.f) :=
  (LinearMap.injective_iff_eq_zero_of_exact (moduleCohomologyδ_exact hS q)).mpr
    ((LinearMap.surjective_iff_eq_zero_of_exact (moduleCohomologyMap_exact_δ hS q)).mp h)

theorem surjective_moduleCohomologyMap_of_subsingleton (hS : S.ShortExact) (q : ℕ)
    (hz : Subsingleton (moduleCohomology S.X₁ (q+1))) :
    Surjective (moduleCohomologyMap q S.g) :=
  fun x ↦ (moduleCohomologyMap_exact_δ hS q x).mp (hz.elim _ _)

/-- The two quotient maps being onto is enough to add dimensions at the
second of the two degrees. Finiteness of the middle term follows from exactness. -/
theorem finrank_moduleCohomology_succ_of_surjective (hS : S.ShortExact) (q : ℕ)
    [FiniteDimensional ℂ (moduleCohomology S.X₁ (q+1))]
    [FiniteDimensional ℂ (moduleCohomology S.X₃ (q+1))]
    (h : Surjective (moduleCohomologyMap q S.g))
    (h' : Surjective (moduleCohomologyMap (q+1) S.g)) :
    finrank ℂ (moduleCohomology S.X₂ (q+1)) =
      finrank ℂ (moduleCohomology S.X₁ (q+1)) + finrank ℂ (moduleCohomology S.X₃ (q+1)) := by
  have he := moduleCohomologyMap_exact hS (q+1)
  let : FiniteDimensional ℂ (moduleCohomology S.X₂ (q+1)) := Module.Finite.of_exact he h'
  have hr := (moduleCohomologyMap (q+1) S.g).finrank_range_add_finrank_ker
  rw [he.linearMap_ker_eq,LinearMap.range_eq_top.mpr h',finrank_top,
    LinearMap.finrank_range_of_inj (injective_moduleCohomologyMap_succ hS q h),add_comm] at hr
  exact hr.symm

end ComplexGeometry
