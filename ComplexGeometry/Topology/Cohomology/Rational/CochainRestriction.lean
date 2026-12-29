module

public import ComplexGeometry.Topology.Cohomology.Rational.RationalComparison
public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars

/-!
# Rational cohomology by restriction to integral simplices
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory AlgebraicTopology HomologicalComplex MonoidalCategory
open ANNS.AlgebraicTopology
open scoped Simplicial

variable (X : Type) [TopologicalSpace X] (n : ℕ)

/-- The cochain complex dual to rational singular chains. -/
abbrev rationalCochains :=
  (TopCat.of X).singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)

/-- Restrict a rational cochain to integral chains, then take its ordinary class. -/
def rationalCochainEquiv :
    RationalCohomology X n ≃ₗ[ℤ] SingularCohomology X ℚ n :=
  let e := (asIso ((TopCat.of X).restrictScalarsCohomologyMap (algebraMap ℤ ℚ)
    (ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ)) n)).toLinearEquiv.toAddEquiv
  (e.trans (singularCohomologyEquiv X ℚ n).toAddEquiv).toIntLinearEquiv

/-- Change between the coordinates obtained by restriction and by dualizing
flat base change. Both are additive, hence their composite is rational linear. -/
def rationalCochainCoordinates :
    RationalCohomology X n ≃ₗ[ℚ] RationalCohomology X n :=
  let e := (rationalCochainEquiv X n).trans (rationalCohomologyEquiv X n).symm
  { e.toAddEquiv with map_smul' := map_rat_smul e }

theorem rationalCohomologyEquiv_coordinates (a : RationalCohomology X n) :
    rationalCohomologyEquiv X n (rationalCochainCoordinates X n a) = rationalCochainEquiv X n a :=
  (rationalCohomologyEquiv X n).apply_symm_apply _

end ComplexGeometry.Singular
