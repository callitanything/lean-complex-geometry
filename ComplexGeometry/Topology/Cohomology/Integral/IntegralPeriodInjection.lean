module

public import ComplexGeometry.Topology.Cohomology.Integral.RationalPeriods
public import ComplexGeometry.Topology.Period.Character.CochainCharacters

/-!
# Rationalization in degree one is injective
-/

public section

open CategoryTheory

namespace ComplexGeometry

open ANNS.AlgebraicTopology

theorem Singular.injective_withRationalCoefficients_one (X : Type) [TopologicalSpace X] :
    Function.Injective (Singular.withRationalCoefficients X 1) := by
  intro a b hab
  apply (Singular.cohomologyOneEquiv X ℤ).injective
  ext u
  rw [Singular.cohomologyOneEquiv_apply, Singular.cohomologyOneEquiv_apply]
  have hh := congrArg (fun z ↦ (TopCat.singularCohomologyDualEquiv (TopCat.of X) (k := ℚ) 1 z)
    (IntegralHomology.toRational X 1 u)) hab
  rw [Singular.withRationalCoefficients_eval, Singular.withRationalCoefficients_eval] at hh
  exact_mod_cast hh

end ComplexGeometry
