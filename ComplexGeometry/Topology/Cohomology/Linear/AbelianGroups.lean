module

public import ComplexGeometry.Topology.Cohomology.Integral.IntegralCohomology
public import TauCeti.CategoryTheory.Linear.Int

/-!
# The two integral linear structures on the category of abelian groups

Transport from the scalar action on modules to the integer action
induced by the preadditive category, preserving evaluation.
-/

@[expose] public noncomputable section

open CategoryTheory

namespace ComplexGeometry.Singular

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- Identifies the two integral linear structures on singular cohomology. -/
def integralEvaluationEquiv :
    IntegralCohomology X n ≃ₗ[ℤ]
      (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} n :=
  (eqToIso (congrArg (fun L : Linear ℤ (ModuleCat.{0} ℤ) ↦
    @TopCat.singularCohomology _ _ _ _ integerCoefficients.{0} ℤ _ L
      integerCoefficients.{0} (TopCat.of X) n)
    (Subsingleton.elim ModuleCat.instLinear Linear.preadditiveIntLinear))).toLinearEquiv

/-- Kronecker evaluation is preserved by the change of integral linear structure. -/
theorem singularKronecker_integralEvaluationEquiv (a : IntegralCohomology X n) :
    (TopCat.of X).singularKronecker ℤ n (integralEvaluationEquiv X n a) =
      @TopCat.singularKronecker _ _ _ _ integerCoefficients.{0} integerCoefficients.{0}
        (TopCat.of X) ℤ _ ModuleCat.instLinear n a :=
  TopCat.singularKronecker_eqToHom integerCoefficients.{0} integerCoefficients.{0}
    ModuleCat.instLinear Linear.preadditiveIntLinear (Subsingleton.elim _ _) (TopCat.of X) n a

end ComplexGeometry.Singular
