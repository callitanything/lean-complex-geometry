module

public import Mathlib.CategoryTheory.Abelian.Basic
public import ComplexGeometry.Topology.Orientation.Curve.CircleCoordinate
public import Mathlib.LinearAlgebra.Complex.Orientation
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart

/-!
# The oriented homology isomorphism on the circle
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology Metric TauCeti

namespace ComplexGeometry.Singular

/-- In the sphere isomorphism for the complex orientation, a
counterclockwise turn has coordinate minus one. -/
theorem sphereIsoOfOrientation_expLoop :
    (reducedSingularHomologySphereIsoOfOrientation integerCoefficients.{0}
      (n := 1) Complex.orientation Complex.finrank_real_complex).hom
      (((reducedSingularHomologySuccIso integerCoefficients.{0} 0).app (TopCat.of Circle)).inv
        positiveTurn) = ULift.up (-1 : ℤ) := by
  rw [reducedSingularHomologySphereIsoOfOrientation_eq _ _ _ Complex.orthonormalBasisOneI
    (by rw [Complex.toBasis_orthonormalBasisOneI]; rfl)]
  exact circleCoordinate_expLoop

end ComplexGeometry.Singular
