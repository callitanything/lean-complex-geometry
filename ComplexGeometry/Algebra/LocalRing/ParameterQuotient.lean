module

public import ComplexGeometry.Algebra.LocalRing.ParameterAction

/-!
# Cokernel dimension for multiplication on a finite free module
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry

open Module

variable (k : Type*) [Field k] {R : Type*} [CommRing R] [Algebra k R]
  (M : Type*) [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]

variable {k} [IsDomain R] [Free R M] [Module.Finite R M]

theorem finiteDimensional_quotient_parameterAction (ε : R →ₐ[k] k)
    {t : R} (ht : ∀ u, t ∣ u ↔ ε u = 0) :
    FiniteDimensional k (M ⧸ (parameterAction k M t).range) ∧
      finrank k (M ⧸ (parameterAction k M t).range) = finrank R M := by
  let e := Free.chooseBasis R M
  let f := basisSpecialization e ε
  let q := (Submodule.quotEquivOfEq _ _ (ker_basisSpecialization e ε ht).symm).trans
    (f.quotKerEquivOfSurjective (surjective_basisSpecialization e ε))
  refine ⟨q.symm.finiteDimensional, ?_⟩
  rw [q.finrank_eq,finrank_pi,finrank_eq_card_basis e]

end ComplexGeometry
