module

public import ComplexGeometry.Sheaf.Cohomology.Scalar.Constants
public import ComplexGeometry.Sheaf.Cohomology.Scalar.LinearEquiv
import ComplexGeometry.Topology.Homology.Singular.SingularPairing
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import ANNS.ChapterII.SingularEdgeSpaces
public import ComplexGeometry.Topology.Homology.DegreeOne.FirstHomology

/-!
# Evaluating the cohomology of the complex constant sheaf on integral homology
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.SheafScalars

open CategoryTheory Opposite Module ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (hX : LocallyContractibleSpace X) (q : ℕ)

/-- The comparison is linear for the scalar action on the coefficient
sheaf and the pointwise scalar action on integral characters. -/
def constantEvaluation :
    (constant X).H q ≃ₗ[ℂ] (IntegralHomology X q →ₗ[ℤ] ℂ) :=
  (constant X).linearEquiv q ((SingularEdge.sheaf (X := TopCat.of X) hX ℂ q).trans
    (singularCohomologyDivisibleEquiv X ℂ q).toAddEquiv) (by
    intro c v
    let e := SingularEdge.sheaf (X := TopCat.of X) hX ℂ q
    let f := (c • LinearMap.id : ℂ →ₗ[ℤ] ℂ)
    ext z
    change evalSingular X ℂ q (e (Sheaf.H.map (coefficient (TopCat.of X) f) q v)) z =
      c • evalSingular X ℂ q (e v) z
    exact (congrArg (fun x ↦ evalSingular X ℂ q x z)
      (SingularEdge.sheaf_natural (X := TopCat.of X) hX f v)).trans (Singular.evalSingular_coeff f (e v) z))

/-- The same comparison after extension of the chain coefficients. -/
def constantDual :
    (constant X).H q ≃ₗ[ℂ] Dual ℂ (TensorProduct ℤ ℂ (IntegralHomology X q)) :=
  (constantEvaluation hX q).trans (LinearMap.liftBaseChangeEquiv ℂ)

end ComplexGeometry.SheafScalars
