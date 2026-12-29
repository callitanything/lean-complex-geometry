module

public import ComplexGeometry.Algebra.AbelianGroup.PrimitiveInteger
public import ComplexGeometry.Topology.Period.Character.CochainCharacters
public import ComplexGeometry.Topology.Betti.Basic

/-!
# An integral cohomology class with a period equal to one
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open Module ANNS.AlgebraicTopology

variable (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralHomology X 1)]

theorem exists_integral_period_one (h : 0 < firstBettiNumber X) :
    ∃ (a : SingularCohomology X ℤ 1) (z : FirstHomology X), cohomologyOneEquiv X ℤ a z = 1 := by
  have hf : 0 < finrank ℤ (IntegralHomology X 1) := by
    rw [firstBettiNumber, bettiNumber_eq_of_equiv_finite X
      (AddEquiv.refl (IntegralHomology X 1))] at h
    exact_mod_cast h
  obtain ⟨f,z,hf⟩ := exists_integer_functional_eq_one (IntegralHomology X 1) hf
  exact ⟨(cohomologyOneEquiv X ℤ).symm f,z,by rw [AddEquiv.apply_symm_apply,hf]⟩

end ComplexGeometry.Singular
