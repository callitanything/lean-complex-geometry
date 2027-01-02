module

import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation
public import TauCeti.CategoryTheory.Linear.Int
public import ComplexGeometry.Topology.Homology.Singular.SimplicialChains
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker

/-!
# Detecting a cohomology class with divisible values on integral cycles
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory

open ANNS.AlgebraicTopology

/-- The chain coefficients stay integral. Divisibility is used only
on the target of the cochains, and no finiteness of homology is needed. -/
theorem injective_singularKronecker_divisible
    (X G : Type) [TopologicalSpace X] [AddCommGroup G] [IsDivisibleBy G ℕ] (n : ℕ) :
    Function.Injective ((TopCat.of X).singularKronecker (R := integerCoefficients.{0})
      (M := ModuleCat.of ℤ G) ℤ n) := by
  suffices ∀ L : Linear ℤ (ModuleCat.{0} ℤ),
      Function.Injective (@TopCat.singularKronecker _ _ _ _ integerCoefficients.{0}
        (ModuleCat.of ℤ G) (TopCat.of X) ℤ _ L n) from this Linear.preadditiveIntLinear
  intro L
  rw [Subsingleton.elim L ModuleCat.instLinear]
  intro x y he
  apply (singularCohomologyEquiv X G n).injective
  apply (singularCohomologyDivisibleEquiv X G n).injective
  ext c
  exact (evaluation_singularCohomologyEquiv G n X x c).trans
    ((ConcreteCategory.congr_hom he c).trans (evaluation_singularCohomologyEquiv G n X y c).symm)

end ComplexGeometry.Singular
