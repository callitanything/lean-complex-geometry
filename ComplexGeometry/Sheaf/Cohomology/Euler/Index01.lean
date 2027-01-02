module

import ComplexGeometry.Sheaf.Cohomology.Connecting.Basic
import Mathlib.Algebra.Exact.Sequence
public import ComplexGeometry.Sheaf.Cohomology.Basic

/-!
# Additivity of the difference of the first two cohomology dimensions

The six terms in degrees zero and one suffice when the last arrow
is surjective. No hypothesis on higher cohomology is needed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

/-- The integer `h⁰ − h¹`, without a vanishing assertion in higher degrees. -/
def moduleIndex01 (A : SheafOfModules.{0} (holomorphicStructureSheaf E M)) : ℤ :=
  (Module.finrank ℂ (moduleCohomology A 0) : ℤ) - Module.finrank ℂ (moduleCohomology A 1)

theorem moduleIndex01_eq_of_iso (e : A ≅ B) : moduleIndex01 A = moduleIndex01 B := by
  unfold moduleIndex01
  rw [(moduleCohomologyEquiv 0 e).finrank_eq, (moduleCohomologyEquiv 1 e).finrank_eq]

variable [FiniteDimensional ℂ (moduleCohomology S.X₁ 0)]
  [FiniteDimensional ℂ (moduleCohomology S.X₁ 1)]
  [FiniteDimensional ℂ (moduleCohomology S.X₂ 0)]
  [FiniteDimensional ℂ (moduleCohomology S.X₂ 1)]

theorem moduleIndex01_add_of_surjective (hS : S.ShortExact)
    [FiniteDimensional ℂ (moduleCohomology S.X₃ 0)]
    [FiniteDimensional ℂ (moduleCohomology S.X₃ 1)]
    (h₁ : Function.Surjective (moduleCohomologyMap 1 S.g)) :
    moduleIndex01 S.X₂ = moduleIndex01 S.X₁ + moduleIndex01 S.X₃ := by
  have he := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six
    (moduleCohomologyMap 0 S.f) (moduleCohomologyMap 0 S.g) (moduleCohomologyδ hS 0)
    (moduleCohomologyMap 1 S.f) (moduleCohomologyMap 1 S.g)
    (moduleCohomologyMap_injective_zero hS) (moduleCohomologyMap_exact hS 0)
    (moduleCohomologyMap_exact_δ hS 0) (moduleCohomologyδ_exact hS 0)
    (moduleCohomologyMap_exact hS 1) h₁
  change (Module.finrank ℂ (moduleCohomology S.X₁ 0) : ℤ) -
      Module.finrank ℂ (moduleCohomology S.X₂ 0) + Module.finrank ℂ (moduleCohomology S.X₃ 0) -
      Module.finrank ℂ (moduleCohomology S.X₁ 1) + Module.finrank ℂ (moduleCohomology S.X₂ 1) -
      Module.finrank ℂ (moduleCohomology S.X₃ 1) = 0 at he
  unfold moduleIndex01
  omega

theorem moduleIndex01_add_one (hS : S.ShortExact)
    (h₀ : Module.finrank ℂ (moduleCohomology S.X₃ 0) = 1)
    (h₁ : Subsingleton (moduleCohomology S.X₃ 1)) :
    moduleIndex01 S.X₂ = moduleIndex01 S.X₁ + 1 := by
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 0) :=
    Module.finite_of_finrank_pos (by rw [h₀]; exact Nat.zero_lt_one)
  let : Subsingleton (moduleCohomology S.X₃ 1) := h₁
  let : FiniteDimensional ℂ (moduleCohomology S.X₃ 1) := inferInstance
  have hs : Function.Surjective (moduleCohomologyMap 1 S.g) :=
    Function.surjective_to_subsingleton _
  have he := moduleIndex01_add_of_surjective hS hs
  have hz : Module.finrank ℂ (moduleCohomology S.X₃ 1) = 0 := Module.finrank_zero_of_subsingleton
  simpa [moduleIndex01, h₀, hz] using he

end ComplexGeometry
