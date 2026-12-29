module

public import ComplexGeometry.Topology.Cohomology.Evaluation.CochainEvaluation
public import ComplexGeometry.Topology.Cohomology.Evaluation.ChainEvaluation

/-!
# Values on singular simplices of a cocycle on integral chains
-/

@[expose] public noncomputable section

open Function Set

namespace ComplexGeometry.Singular

open CategoryTheory ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial

attribute [local instance 2000] ModuleCat.instLinear

variable (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] (n : ℕ)
  (φ : ((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ A)).cycles n)

/-- Evaluate a categorical cocycle on singular simplices. -/
def cocycleOnSimplices : SC (G := A) (singularSet X) n :=
  ANNS.Integral.NonnegativeCohomology.cyclesEquiv
    (integralDifferential (singularSet X) A) (differential (singularSet X) A)
    (functionEquiv (singularSet X) A) (functionEquiv_differential (singularSet X) A) n
    ((complexCyclesEquiv (chains X) A n).symm (cocycleFunctional (chains X) A n φ))

theorem cocycleOnSimplices_apply (s : (singularSet X) _⦋n⦌) :
    (cocycleOnSimplices X A n φ).val s =
      (((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ A)).iCycles n φ).hom
        ((singularSet X).ιChainComplex (R := integerCoefficients.{0}) s ⟨1⟩) := by
  change functionEquiv (singularSet X) A n (cocycleFunctional (chains X) A n φ).val s = _
  rw [functionEquiv_apply, cocycleFunctional_apply]

theorem ordinaryClass_cocycleOnSimplices :
    ordinaryClass (TopCat.of X) A n (cocycleOnSimplices X A n φ) =
      singularCohomologyEquiv X A n
        (((chains X).linearYonedaObj ℤ (ModuleCat.of ℤ A)).homologyπ n φ) := by
  let t := (complexCyclesEquiv (chains X) A n).symm (cocycleFunctional (chains X) A n φ)
  have he := ANNS.Integral.NonnegativeCohomology.cohomologyEquiv_classOf
    (integralDifferential (singularSet X) A) (integralDifferential_square (singularSet X) A)
    (differential (singularSet X) A) (differential_square (singularSet X) A)
    (functionEquiv (singularSet X) A) (functionEquiv_differential (singularSet X) A) n t
  change functionCohomologyEquiv (singularSet X) A n _ =
    scClass A _ n (cocycleOnSimplices X A n φ) at he
  change complexCohomologyEquiv (chains X) A n
    ((functionCohomologyEquiv (singularSet X) A n).symm
      (scClass A _ n (cocycleOnSimplices X A n φ))) =
    cohomologyEquivQuotient (chains X) A n _
  rw [← he, LinearEquiv.symm_apply_apply, cohomologyEquivQuotient_homologyπ]
  exact complexCohomologyEquiv_classOf (chains X) A n t

end ComplexGeometry.Singular
