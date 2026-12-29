module

public import ComplexGeometry.Topology.Cohomology.Rational.CochainRestriction
public import ComplexGeometry.Topology.Cohomology.Rational.CocycleValues

/-!
# The simplicial representative of a rational cohomology class
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology
open HomologicalComplex MonoidalCategory
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

attribute [local instance 2000] ModuleCat.instLinear

variable {X : Type} [TopologicalSpace X] {n : ℕ} (φ : (rationalCochains X).cycles n)

/-- The restricted cycle in the complex of integral chains with rational values. -/
def restrictRationalCocycle :
    ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ ℚ)).cycles n :=
  cyclesMap ((TopCat.of X).restrictScalarsCochainMap (algebraMap ℤ ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ))) n
    ((((rationalCochains X).sc n).mapCyclesIso
      (ModuleCat.restrictScalars (algebraMap ℤ ℚ))).inv φ)

/-- View a rational cocycle as a function on singular simplices. -/
def rationalCocycle : SC (G := ℚ) (singularSet X) n :=
  cocycleOnSimplices X ℚ n (restrictRationalCocycle φ)

theorem ordinaryClass_rationalCocycle :
    ordinaryClass (TopCat.of X) ℚ n (rationalCocycle φ) =
      rationalCochainEquiv X n ((rationalCochains X).homologyπ n φ) := by
  refine (ordinaryClass_cocycleOnSimplices X ℚ n (restrictRationalCocycle φ)).trans ?_
  have h := (ConcreteCategory.congr_hom
    ((TopCat.of X).map_homologyπ_restrictScalarsCohomologyMap (algebraMap ℤ ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ)) n) φ).symm
  exact congrArg (singularCohomologyEquiv X ℚ n) h

end ComplexGeometry.Singular
